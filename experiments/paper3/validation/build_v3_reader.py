"""Build the Paper III v3 reader through the shared Paper I/II TeX pipeline."""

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
    receipt_path = ROOT / "output/paper3-v3/reader-build.run.json"
    receipt_path.unlink(missing_ok=True)
    profile = PACKAGE / "reader-profile.v3.json"
    config = json.loads(profile.read_bytes())
    paper = ROOT / "papers/paper3"
    source = paper / "Paper III.md"
    bibliography = paper / config["bibliography"]
    figure = ROOT / "figures/paper3/fig1_composition_obstruction.png"
    old_reader = paper / "paper3_v2_arxiv.pdf"
    output = ROOT / "output/paper3-v3/reader"
    output.mkdir(parents=True, exist_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    inputs = [source, bibliography, figure, old_reader, profile, Path(__file__),
              Path(builder.__file__), Path(_postprocess.__file__), Path(_clean_hrule.__file__)]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    text = source.read_text(encoding="utf-8")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == text.count(r"\square") == 6, "source proof boundaries differ")
    statements = re.findall(
        r"^\*\*(?:Theorem|Proposition|Corollary|Definition) (\d+\.\d+) \(", text, re.M)
    require(statements == ["2.1", "2.2", "2.3", "3.1", "3.2", "3.3", "3.4", "3.5",
                           "4.1", "4.2", "4.3", "4.4", "4.5", "5.1"],
            "source statement numbering differs")
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper3"), "canonical Paper III source not found")
    target = builder.PAPERS["paper3"]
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
    figure_path = os.path.relpath(figure, output).replace(os.sep, "/")
    tex, count = re.subn(
        r"\\includegraphics\[[^\]]*\]\{[^}]*fig1_composition_obstruction\.(?:png|pdf)\}",
        lambda _: rf"\includegraphics[width={config['figure_width']}\textwidth]{{{figure_path}}}", tex)
    require(count == 1, "expected the retained composition figure")
    named = re.findall(r"\\begin\{(?:theorem|proposition|corollary|definition)\}\[[^\]\n]+\]", tex)
    require(len(named) == len(statements), "named statement titles were lost")
    require(tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
            "proof blocks were not preserved")
    for _, content in re.findall(
            r"\\begin\{(theorem|proposition|corollary|definition)\}([\s\S]*?)\\end\{\1\}", tex):
        require(r"\begin{proof}" not in content, "proof nested in a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract heading differs")
    require("RIME Paper III, version 3.0" in tex, "reader version identity is missing")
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
    require(len(re.findall(r"\\bibitem\{", bbl)) == config["bibliography_entries"],
            "bibliography entry count differs")
    aux = tex_path.with_suffix(".aux").read_text(encoding="utf-8")
    for label, number in (("def:paper3-support-graph", "2.1"),
                          ("prop:paper3-transport-noninvariance", "2.2"),
                          ("prop:paper3-composition-implies-path", "3.3"),
                          ("thm:paper3-image-kernel", "4.1"),
                          ("thm:paper3-block-composition", "4.2"),
                          ("prop:paper3-canonical-five", "5.1")):
        require(r"\newlabel{" + label + "}{{" + number + "}" in aux,
                f"reader statement number drift: {label}")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during compilation")
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER3_V3_READER_BUILD", "publication_identity": None,
        "version": "3.0", "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(destination),
        "named_statements": len(named), "proof_blocks": proof_count, "figure_count": 1,
        "max_overfull_pt": max(overfull, default=0),
        "bibliography_entries": config["bibliography_entries"], "bibliography_style": "plainurl",
        "lean_acceptance": "NOT_ASSESSED_BY_READER_BUILD",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
