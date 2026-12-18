"""Build the Paper I v3 reading copy with the shared numbered-paper pipeline."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(ROOT / "papers/tex"))
import _build as builder
import _clean_hrule
import _postprocess


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def postprocess_proofs(target, expected):
    raw = Path(target["tex"])
    raw.write_text(_postprocess.split_explicit_proofs(raw.read_text(encoding="utf-8"), expected),
                   encoding="utf-8", newline="\n")
    original = _postprocess.end_here

    def proof_boundary(line, stop_at_proof=False):
        return line.strip().startswith(r"\begin{proof}") or original(line, stop_at_proof=True)

    try:
        _postprocess.end_here = proof_boundary
        _postprocess.process(target["tex"], target["arxiv"], target["title"])
    finally:
        _postprocess.end_here = original


def main():
    profile = PACKAGE / "reader-profile.v3.json"
    profile_bytes = profile.read_bytes()
    config = json.loads(profile_bytes)
    paper = ROOT / "papers/paper1"
    source = paper / "Paper I.md"
    bibliography = paper / config["bibliography"]
    output = ROOT / "output/paper1-v3/reader"
    output.mkdir(parents=True, exist_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper1"), "canonical Paper I source not found")
    target = builder.PAPERS["paper1"]
    source_bytes = source.read_bytes()
    text = source_bytes.decode("utf-8")
    inputs = [source, bibliography, profile, Path(__file__), Path(builder.__file__),
              Path(_postprocess.__file__), Path(_clean_hrule.__file__),
              ROOT / "figures/paper1/render.py", ROOT / "figures/style.py",
              PACKAGE / "results/figure_data.json"]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    before[source.relative_to(ROOT).as_posix()] = hashlib.sha256(source_bytes).hexdigest()
    before[profile.relative_to(ROOT).as_posix()] = hashlib.sha256(profile_bytes).hexdigest()
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == text.count(r"\square"), "each source proof needs one explicit end")
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    geometry = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(geometry) == 1, "shared geometry contract changed")
    tex = tex.replace(geometry, rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}")
    require(tex.count(r"\bibliographystyle{plain}") == 1, "shared bibliography style changed")
    tex = tex.replace(r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}")
    bib_path = os.path.relpath(bibliography.with_suffix(""), output).replace(os.sep, "/")
    tex, count = re.subn(r"\\bibliography\{[^}\n]+\}", lambda _: r"\bibliography{" + bib_path + "}", tex)
    require(count == 1, "expected one paper-owned bibliography")
    figures = []

    def figure_path(match):
        relative = match.group(1)
        asset = ROOT / "figures" / relative
        if not asset.is_file() and asset.suffix == ".pdf":
            asset = asset.with_suffix(".png")
        require(asset.is_file(), f"missing manuscript figure: {asset}")
        figures.append(asset)
        return "{" + os.path.relpath(asset, output).replace(os.sep, "/") + "}"

    tex = re.sub(r"\{\.\./\.\./figures/([^}]+)\}", figure_path, tex)
    require(len(figures) == 3, "expected the three retained manuscript figures")
    tex = re.sub(
        r"\\includegraphics\[([^\]]*)\](\{[^}]*fig3_phase_cancellation\.png\})",
        lambda match: r"\includegraphics[" + re.sub(
            r"width=[^,\]]+", rf"width={config['phase_figure_width']}\\textwidth", match.group(1))
        + "]" + match.group(2), tex)
    tex = re.sub(
        r"\\includegraphics\[([^\]]*)\](\{[^}]*fig4_symmetry_breaking\.png\})",
        lambda match: r"\includegraphics[" + re.sub(
            r"width=[^,\]]+", rf"width={config['broken_face_figure_width']}\\textwidth", match.group(1))
        + "]" + match.group(2), tex)
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}", 1)
    for marker, lines in ((r"The eigenvalues depend only on \(w=|u|\):", 9),
                          (r"\subsection{Block Label Sets}", 11),
                          (r"\begin{proposition}[Partition-Integrality Certificate]", 11)):
        require(tex.count(marker) == 1, f"reader layout marker missing: {marker}")
        tex = tex.replace(marker, rf"\Needspace{{{lines}\baselineskip}}" + "\n" + marker)
    expected_statements = re.findall(r"^### (?:Theorem|Lemma|Corollary|Proposition) \d+\.\d+", text, re.M)
    named = re.findall(r"\\begin\{(?:theorem|lemma|corollary|proposition)\}\[[^\]\n]+\]", tex)
    require(len(named) == len(expected_statements), "named mathematical statement count differs")
    require(tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
            "proof blocks were not preserved")
    for _, content in re.findall(r"\\begin\{(theorem|lemma|corollary|proposition)\}([\s\S]*?)\\end\{\1\}", tex):
        require(r"\begin{proof}" not in content, "proof nested in a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract heading is not unique and unnumbered")
    require("RIME Paper I, version 3.0" in tex, "version identity is missing from reader")
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    inputs.extend(figures)
    before.update({path.relative_to(ROOT).as_posix(): sha(path) for path in figures})
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during source conversion")
    require(builder.compile_pdf(str(tex_path)), "XeLaTeX/BibTeX reader build failed")
    log = tex_path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    blg = tex_path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    overfull = [float(value) for value in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)]
    require(max(overfull, default=0) <= 0.5, f"overfull reader box: {max(overfull, default=0)}pt")
    require("Missing character:" not in log, "missing reader glyph")
    require(not re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log),
            "unresolved reader reference")
    require(not re.search(r"(?m)^Warning--", blg), "BibTeX warning")
    bbl = tex_path.with_suffix(".bbl").read_text(encoding="utf-8")
    require(len(re.findall(r"\\bibitem\{", bbl)) == config["bibliography_entries"],
            "bibliography entry count differs from the reader profile")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during PDF compilation")
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER1_V3_READER_BUILD", "publication_identity": None,
        "version": "3.0", "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(destination),
        "named_statements": len(named), "proof_blocks": proof_count, "figure_count": len(figures),
        "max_overfull_pt": max(overfull, default=0),
        "bibliography_entries": config["bibliography_entries"],
        "bibliography_style": "plainurl",
    }
    receipt_path = ROOT / "output/paper1-v3/reader-build.run.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
