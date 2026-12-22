"""Build Paper IV v3 with the shared numbered-paper conversion and typography."""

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


def postprocess_proofs(target, count):
    raw = Path(target["tex"])
    raw.write_text(_postprocess.split_explicit_proofs(raw.read_text(encoding="utf-8"), count),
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
    config = json.loads(profile.read_bytes())
    require(config["pdf_name"] == "paper4_v3_arxiv.pdf", "historical reader paths must not be overwritten")
    paper = ROOT / "papers/paper4"
    source = paper / "Paper IV.md"
    bibliography = paper / config["bibliography"]
    output = ROOT / "output/paper4-v3/reader"
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output.parent / "reader-build.run.json"
    receipt_path.unlink(missing_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    inputs = [source, bibliography, profile, Path(__file__), Path(builder.__file__),
              Path(_postprocess.__file__), Path(_clean_hrule.__file__)]
    figures = [ROOT / "figures/paper4" / (name + ".png") for name in config["figure_widths"]]
    inputs.extend(figures)
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    text = source.read_text(encoding="utf-8")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == text.count(r"\square") == 14, "source proof boundaries differ")
    statements = re.findall(r"^\*\*(?:Theorem|Proposition|Corollary|Definition) (\d+\.\d+) \(", text, re.M)
    require(statements == ["2.1", "2.2", "2.3", "2.4", "3.1", "3.2", "4.1", "4.2", "5.1", "5.2",
                           "7.1", "7.2", "7.3", "7.4", "7.5", "7.6", "8.1", "8.2"],
            "source statement sequence differs")
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper4"), "canonical Paper IV source not found")
    target = builder.PAPERS["paper4"]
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
    rendered = []

    def figure_path(match):
        asset = ROOT / "figures/paper4" / match.group(1)
        if asset.suffix == ".pdf" and not asset.is_file():
            asset = asset.with_suffix(".png")
        require(asset in figures, f"unexpected reader figure: {asset}")
        rendered.append(asset)
        path = os.path.relpath(asset, output).replace(os.sep, "/")
        return rf"\includegraphics[width={config['figure_widths'][asset.stem]}\textwidth]{{{path}}}"

    tex = re.sub(r"\\includegraphics\[[^\]]*\]\{[^}]*figures/paper4/([^}]+)\}", figure_path, tex)
    require(len(rendered) == len(set(rendered)) == 3, "expected three retained manuscript figures")
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}", 1)
    for block in config["keep_blocks"]:
        marker = block["marker"]
        require(tex.count(marker) == 1, f"reader layout marker missing: {marker}")
        tex = tex.replace(marker, rf"\Needspace{{{block['lines']}\baselineskip}}" + "\n" + marker)
    named = re.findall(r"\\begin\{(?:theorem|proposition|corollary|definition)\}\[[^\]\n]+\]", tex)
    require(len(named) == len(statements), "named statement titles were lost")
    require(tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
            "proof blocks were not preserved")
    for _, content in re.findall(r"\\begin\{(theorem|proposition|corollary|definition)\}([\s\S]*?)\\end\{\1\}", tex):
        require(r"\begin{proof}" not in content, "proof nested inside a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract heading differs")
    require("RIME Paper IV, version 3.0" in tex, "reader version identity is missing")
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during conversion")
    require(builder.compile_pdf(str(tex_path)), "XeLaTeX/BibTeX reader build failed")
    log = tex_path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    blg = tex_path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    overfull = [float(value) for value in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)]
    require(max(overfull, default=0) <= 0.5, f"reader overflow: {max(overfull, default=0)}pt")
    require("Missing character:" not in log, "missing reader glyph")
    require(not re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log),
            "unresolved reader reference")
    require(not re.search(r"(?m)^Warning--", blg), "BibTeX warning")
    bbl = tex_path.with_suffix(".bbl").read_text(encoding="utf-8")
    require(len(re.findall(r"\\bibitem\{", bbl)) == config["bibliography_entries"], "bibliography entry count differs")
    aux = tex_path.with_suffix(".aux").read_text(encoding="utf-8")
    for label, number in {
        "thm:paper4-general-collision": "3.1", "thm:paper4-spectral-quotient": "3.2",
        "prop:paper4-rational-collisions": "4.1", "prop:paper4-rectangular-family": "4.2",
        "thm:paper4-nine-point-census": "5.1", "cor:paper4-weighted-quotient": "5.2",
        "prop:paper4-operator-admissibility": "7.1", "prop:paper4-joint-decomposition": "7.2",
        "prop:paper4-averaging-identity": "7.3", "thm:paper4-interpolation-eigenspaces": "7.4",
        "cor:paper4-exact-rubik": "7.5", "cor:paper4-critical-spectra": "7.6",
        "prop:paper4-diagonal-negative-control": "8.1",
        "prop:paper4-triangle-support": "8.2",
    }.items():
        require(r"\newlabel{" + label + "}{{" + number + "}" in aux, f"statement number drift: {label}")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during compilation")
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER4_V3_READER_BUILD", "publication_identity": None, "version": "3.0",
        "inputs": before, "reader_pdf": destination.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(destination),
        "named_statements": len(named), "proof_blocks": proof_count, "figure_count": len(rendered),
        "max_overfull_pt": max(overfull, default=0), "bibliography_entries": config["bibliography_entries"],
        "bibliography_style": "plainurl", "lean_acceptance": "NOT_ASSESSED_BY_READER_BUILD",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
