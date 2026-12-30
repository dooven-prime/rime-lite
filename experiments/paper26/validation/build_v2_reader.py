"""Build the Paper XXVI v2 reading copy using the shared numbered-paper pipeline."""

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


STATEMENTS = [
    "2.1", "2.2", "2.3", "2.4",
    "4.1", "4.2", "4.3", "4.4", "4.5", "4.6",
    "5.1", "5.2", "5.3",
    "6.1", "6.2", "6.3", "6.4", "6.5", "6.6", "6.7", "6.8", "6.9",
    "A.1", "A.2",
]
PROOF_BLOCKS = 22
SQUARE_MARKS = 22


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def postprocess_proofs(target, count):
    raw = Path(target["tex"])
    raw.write_text(
        _postprocess.split_explicit_proofs(raw.read_text(encoding="utf-8"), count),
        encoding="utf-8",
        newline="\n",
    )
    original = _postprocess.end_here

    def proof_boundary(line, stop_at_proof=False):
        return line.strip().startswith(r"\begin{proof}") or original(line, stop_at_proof=True)

    try:
        _postprocess.end_here = proof_boundary
        _postprocess.process(target["tex"], target["arxiv"], target["title"])
    finally:
        _postprocess.end_here = original


def main():
    profile = PACKAGE / "reader-profile.v2.json"
    config = json.loads(profile.read_bytes())
    paper = ROOT / "papers/paper26"
    source = paper / "Paper XXVI.md"
    bibliography = paper / config["bibliography"]
    figure = ROOT / config["figure"]
    require(figure.is_file(), f"missing manuscript figure: {figure}")
    output = ROOT / "output/paper26-v2/reader"
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output.parent / "reader-build.run.json"
    receipt_path.unlink(missing_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    inputs = [
        source, bibliography, profile, figure, Path(__file__),
        Path(builder.__file__), Path(_postprocess.__file__), Path(_clean_hrule.__file__),
    ]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    text = source.read_text(encoding="utf-8")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == PROOF_BLOCKS, f"source proof count differs: {proof_count}")
    require(text.count(r"\square") == SQUARE_MARKS, "source square count differs")
    source_statements = re.findall(
        r"^(?:### |\*\*)(?:Definition|Lemma|Example|Theorem|Proposition|Corollary) ([A0-9.]+)(?: \(|\*\*)",
        text,
        re.M,
    )
    require(source_statements == STATEMENTS, f"source statement sequence differs: {source_statements}")
    v1_copy = paper / "paper26_v1_arxiv.pdf"
    require(
        sha(v1_copy) == "fbe14856a4458d5982a88d64638fcae628048f80dc7929944d59c89f278613cf",
        "published v1 reader bytes drifted",
    )
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper26"), "canonical Paper XXVI source not found")
    target = builder.PAPERS["paper26"]
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    geometry = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(geometry) == 1, "shared geometry contract changed")
    tex = tex.replace(
        geometry,
        rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}" + "\n" + r"\usepackage{needspace}",
    )
    intro = r"\section{Introduction}"
    require(tex.count(intro) == 1, "expected one introduction")
    tex = tex.replace(intro, "\\clearpage\n" + intro)
    appendix_numbering = r"\renewcommand{\thetheorem}{\Alph{section}.\arabic{theorem}}"
    if appendix_numbering not in tex:
        appendix = "\\appendix\n"
        require(tex.count(appendix) == 1, "expected one appendix entry")
        tex = tex.replace(appendix, appendix + appendix_numbering + "\n")
    first_proposition = r"\begin{proposition}[exactness]"
    require(tex.count(first_proposition) == 1, "expected the exactness proposition")
    tex = tex.replace(first_proposition, r"\Needspace{4\baselineskip}" + "\n" + first_proposition)
    require(tex.count(r"\bibliographystyle{plain}") == 1, "shared bibliography style changed")
    tex = tex.replace(r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}")
    bib_path = os.path.relpath(bibliography.with_suffix(""), output).replace(os.sep, "/")
    tex, count = re.subn(
        r"\\bibliography\{[^}\n]+\}",
        lambda _: r"\bibliography{" + bib_path + "}",
        tex,
    )
    require(count == 1, "expected one paper-owned bibliography")
    figure_path = os.path.relpath(figure, output).replace(os.sep, "/")
    tex, count = re.subn(
        rf"\\includegraphics\[[^\]]*\]\{{[^}}]*{re.escape(figure.name)}\}}",
        lambda _: rf"\includegraphics[width={config['figure_width']}\textwidth]{{{figure_path}}}",
        tex,
    )
    require(count == 1, f"expected the v2 figure {figure.name}")
    tex = tex.replace(r"\begin{figure}[htbp]", r"\begin{figure}[!tbp]")
    require(tex.count(r"\begin{figure}[!tbp]") == 1, "figure placement differs")
    named = re.findall(
        r"\\begin\{(?:definition|lemma|example|theorem|proposition|corollary)\}\[[^\]\n]+\]",
        tex,
    )
    require(len(named) == len(STATEMENTS), f"named statement titles were lost: {named}")
    require(
        tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
        "proof blocks were not preserved",
    )
    for _, content in re.findall(
        r"\\begin\{(definition|lemma|example|theorem|proposition|corollary)\}([\s\S]*?)\\end\{\1\}",
        tex,
    ):
        require(r"\begin{proof}" not in content, "proof nested inside a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract heading differs")
    require(r"\section*{Notation Table}" in tex, "notation table was numbered")
    require("RIME Paper XXVI, version 2.0" in tex, "reader version identity is missing")
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    require(
        {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
        "reader inputs changed during conversion",
    )
    require(builder.compile_pdf(str(tex_path.resolve())), "XeLaTeX/BibTeX reader build failed")
    log = tex_path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    blg = tex_path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    overfull = [float(value) for value in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)]
    require(max(overfull, default=0) <= 0.5, f"reader overflow: {max(overfull, default=0)}pt")
    require("Missing character:" not in log, "missing reader glyph")
    require(
        not re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log),
        "unresolved reader reference",
    )
    require(not re.search(r"(?m)^Warning--", blg), "BibTeX warning")
    bbl = tex_path.with_suffix(".bbl").read_text(encoding="utf-8")
    require(
        len(re.findall(r"\\bibitem\{", bbl)) == config["bibliography_entries"],
        "bibliography entry count differs",
    )
    require(
        {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
        "reader inputs changed during compilation",
    )
    require(
        sha(v1_copy) == "fbe14856a4458d5982a88d64638fcae628048f80dc7929944d59c89f278613cf",
        "published v1 reader bytes drifted",
    )
    destination = paper / config["pdf_name"]
    require(destination.name != "paper26_arxiv.pdf", "refusing to overwrite the published v1 reader")
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER26_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(),
        "reader_pdf_sha256": sha(destination),
        "named_statements": len(named),
        "proof_blocks": proof_count,
        "figure_count": 1,
        "max_overfull_pt": max(overfull, default=0),
        "bibliography_entries": config["bibliography_entries"],
        "bibliography_style": "plainurl",
        "margin_mm": config["margin_mm"],
        "lean_acceptance": "NOT_ASSESSED_BY_READER_BUILD",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
