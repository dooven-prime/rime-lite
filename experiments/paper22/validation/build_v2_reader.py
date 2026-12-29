"""Build the Paper XXII v2 reading copy using the shared numbered-paper pipeline."""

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


STATEMENTS = ["1", "2", "3", "4", "5", "6"]
AUXILIARY_STATEMENTS = [
    "2.1", "2.2", "2.3", "2.4", "2.5",
    "3.1", "3.2", "3.3", "3.4",
    "5.1", "5.2", "5.3", "5.4",
    "6.1", "6.2", "6.3", "6.4",
]
FIGURES = ("fig1_reroot_attach_leaf", "fig2_old_new_stabilization")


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
    paper = ROOT / "papers/paper22"
    source = paper / "Paper XXII.md"
    bibliography = paper / config["bibliography"]
    figures = []
    for name in FIGURES:
        pdf = ROOT / "figures/paper22" / f"{name}.pdf"
        png = ROOT / "figures/paper22" / f"{name}.png"
        asset = pdf if pdf.is_file() else png
        require(asset.is_file(), f"missing manuscript figure: {name}")
        figures.append(asset)
    output = ROOT / "output/paper22-v2/reader"
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output.parent / "reader-build.run.json"
    receipt_path.unlink(missing_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    inputs = [
        source, bibliography, profile, *figures, Path(__file__),
        Path(builder.__file__), Path(_postprocess.__file__), Path(_clean_hrule.__file__),
    ]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    text = source.read_text(encoding="utf-8")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == text.count(r"\square") == 21, "source proof boundaries differ")
    source_statements = re.findall(
        r"^(?:### |\*\*)(?:Theorem|Corollary) (\d+)(?: \(|\*\*)",
        text,
        re.M,
    )
    require(source_statements == STATEMENTS, f"source statement sequence differs: {source_statements}")
    auxiliary = re.findall(r"^### (?:Definition|Lemma) (\d+\.\d+) \(", text, re.M)
    require(auxiliary == AUXILIARY_STATEMENTS, f"auxiliary statement sequence differs: {auxiliary}")
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper22"), "canonical Paper XXII source not found")
    target = builder.PAPERS["paper22"]
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    geometry = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(geometry) == 1, "shared geometry contract changed")
    tex = tex.replace(
        geometry,
        rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}",
    )
    require(tex.count(r"\bibliographystyle{plain}") == 1, "shared bibliography style changed")
    tex = tex.replace(r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}")
    bib_path = os.path.relpath(bibliography.with_suffix(""), output).replace(os.sep, "/")
    tex, count = re.subn(
        r"\\bibliography\{[^}\n]+\}",
        lambda _: r"\bibliography{" + bib_path + "}",
        tex,
    )
    require(count == 1, "expected one paper-owned bibliography")
    for name, figure in zip(FIGURES, figures):
        figure_path = os.path.relpath(figure, output).replace(os.sep, "/")
        tex, count = re.subn(
            rf"\\includegraphics\[[^\]]*\]\{{[^}}]*{name}\.(?:png|pdf)\}}",
            lambda _, figure_path=figure_path, name=name: (
                rf"\includegraphics[width={config['figure_widths'][name]}\textwidth]{{{figure_path}}}"
            ),
            tex,
        )
        require(count == 1, f"expected the retained figure {name}")
    tex = tex.replace(r"\begin{figure}[htbp]", r"\begin{figure}[H]")
    require(tex.count(r"\begin{figure}[H]") == len(FIGURES), "figure pinning failed")
    if config["separate_introduction"]:
        marker = r"\section{Introduction}"
        require(tex.count(marker) == 1, "reader Introduction heading missing")
        tex = tex.replace(marker, r"\clearpage" + "\n" + marker)
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}", 1)
    for title, lines in config["keep_theorems"].items():
        marker = rf"\begin{{theorem}}[{title}]"
        require(tex.count(marker) == 1, f"reader layout marker missing: {title}")
        tex = tex.replace(marker, rf"\Needspace{{{lines}\baselineskip}}" + "\n" + marker)
    named = re.findall(
        r"\\begin\{(?:theorem|corollary|definition|lemma)\}\[[^\]\n]+\]",
        tex,
    )
    require(len(named) == len(STATEMENTS) + len(AUXILIARY_STATEMENTS),
            f"named statement titles were lost: {named}")
    require(
        tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
        "proof blocks were not preserved",
    )
    for _, content in re.findall(
        r"\\begin\{(theorem|corollary|definition|lemma)\}([\s\S]*?)\\end\{\1\}",
        tex,
    ):
        require(r"\begin{proof}" not in content, "proof nested inside a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract heading differs")
    require("RIME Paper XXII, version 2.0" in tex, "reader version identity is missing")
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
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER22_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(),
        "reader_pdf_sha256": sha(destination),
        "named_statements": len(named),
        "proof_blocks": proof_count,
        "figure_count": len(FIGURES),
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
