"""Build the version-matched Paper XXVII reader and mathematical supplement."""

from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]
sys.path.insert(0, str(ROOT / "papers/tex"))
import _build as builder
import _clean_hrule
import _postprocess


STATEMENTS = [
    "3.1", "3.2", "3.3", "3.4", "3.5",
    "4.1", "4.2", "4.3", "4.4",
    "5.1", "5.2", "5.3",
    "6.1", "6.2", "6.3", "6.4", "6.5",
    "7.1", "7.2", "7.3",
    "8.1",
]
PROOF_BLOCKS = 3
SQUARE_MARKS = 3
SUPPLEMENT_SECTIONS = [f"S.{i}" for i in range(1, 6)]
SUPPLEMENT_TABLE_ROWS = [5, 5, 5, 5, 4, 9, 17, 17, 40, 15, 17, 5, 5, 24, 5]
SUPPLEMENT_COLUMN_WIDTHS = {
    3: (0.08, 0.27, 0.32, 0.12, 0.21),
    6: (0.19, 0.12, 0.08, 0.61),
    12: (0.06, 0.25, 0.15, 0.40, 0.14),
}
V1_READER_SHA256 = "b8054ea6e02c5cf4d64ba3516d1523d140a1eb1c3843378386ec23b416d16a81"
V1_MANUSCRIPT_SHA256 = "5c354764e8eff08a03c2d26838ddb9d80a5c2e60692f01c8e3b88bcc7a49b419"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def allow_texttt_breaks(tex):
    def repl(match):
        inner = match.group(1)
        if r"\allowbreak" in inner:
            return match.group(0)
        broken = inner
        for token in (r"\_", ".", "/", "-"):
            broken = broken.replace(token, token + r"\allowbreak{}")
        return r"\texttt{" + broken + "}"

    return re.sub(r"\\texttt\{([^{}]*)\}", repl, tex)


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


def pdf_layout(tex_path, label):
    log = tex_path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    overfull = max(
        (float(value) for value in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)),
        default=0,
    )
    require(overfull <= 0.5, f"{label} overflow: {overfull}pt")
    require("Missing character:" not in log, f"missing {label} glyph")
    require(
        not re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log),
        f"unresolved {label} reference",
    )
    pages = re.search(r"Output written on [^(]+\((\d+) pages?", log)
    require(pages, f"missing {label} page count")
    return {"pages": int(pages[1]), "max_overfull_pt": overfull}


def build_supplement(source, output, config, reader_url):
    command = ["pandoc", "--from=markdown+tex_math_single_backslash", "--to=json", str(source)]
    parsed = subprocess.run(command, capture_output=True, encoding="utf-8", errors="replace")
    require(parsed.returncode == 0, f"supplement conversion failed: {parsed.stderr}")
    document = json.loads(parsed.stdout)
    title, *blocks = document["blocks"]
    require(title["t"] == "Header" and title["c"][0] == 1, "missing supplement title")
    document["meta"]["title"] = {"t": "MetaInlines", "c": title["c"][2]}
    document["blocks"] = blocks

    sections = []
    tables = []
    for block in blocks:
        if block["t"] == "Header":
            if block["c"][0] == 2:
                sections.append(block["c"][2][0]["c"])
                block["c"][0] = 1
            else:
                block["c"][0] = 2
        elif block["t"] == "Table":
            tables.append(block["c"])
    require(sections == SUPPLEMENT_SECTIONS, f"supplement section sequence differs: {sections}")
    rows = [sum(len(body[3]) for body in table[4]) for table in tables]
    require(rows == SUPPLEMENT_TABLE_ROWS, f"supplement table sizes differ: {rows}")
    for index, widths in SUPPLEMENT_COLUMN_WIDTHS.items():
        for column, width in zip(tables[index - 1][2], widths, strict=True):
            column[1] = {"t": "ColWidth", "c": width}

    tex = output / "five_cell_supplement.tex"
    command = [
        "pandoc", "--from=json", "--to=latex", "--standalone", "--no-highlight",
        "--metadata=author:WuJun Chen", "--metadata=lang:en",
        "--variable=fontsize:11pt", "--variable=papersize:a4",
        f"--variable=geometry:margin={config['margin_mm']}mm",
        "--variable=colorlinks:true", "--variable=urlcolor:blue",
        "--output", str(tex),
    ]
    written = subprocess.run(
        command, input=json.dumps(document), capture_output=True, encoding="utf-8",
        errors="replace",
    )
    require(written.returncode == 0, f"supplement TeX generation failed: {written.stderr}")
    contents = tex.read_text(encoding="utf-8")
    require(rf"\href{{{reader_url}}}" in contents, "supplement missing the versioned reader link")
    require(contents.count(r"\begin{longtable}") == len(tables), "supplement lost a table")
    require(builder.compile_pdf(str(tex.resolve())), "XeLaTeX supplement build failed")
    return tex.with_suffix(".pdf"), {
        **pdf_layout(tex, "supplement"),
        "sections": sections,
        "table_rows": rows,
    }


def main():
    profile = PACKAGE / "reader-profile.v2.json"
    config = json.loads(profile.read_bytes())
    paper = ROOT / "papers/paper27"
    source = paper / "Paper XXVII.md"
    supplement = paper / "Five-Cell Elimination Supplement.md"
    repository = "https://github.com/dooven-prime/rime-lite"
    tag_base = f"{repository}/blob/{config['content_tag']}/papers/paper27"
    reader_url = f"{tag_base}/{config['pdf_name']}"
    supplement_url = f"{tag_base}/{config['supplement_pdf_name']}"
    bibliography = paper / config["bibliography"]
    figure = ROOT / config["figure"]
    figure_source = ROOT / config["figure_source"]
    require(figure.is_file(), f"missing manuscript figure: {figure}")
    output = ROOT / "output/paper27-v2/reader"
    output.mkdir(parents=True, exist_ok=True)
    receipt_path = output.parent / "reader-build.run.json"
    receipt_path.unlink(missing_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    inputs = [
        source, supplement, bibliography, profile, figure, figure_source, Path(__file__),
        Path(builder.__file__), Path(_postprocess.__file__), Path(_clean_hrule.__file__),
    ]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    text = source.read_text(encoding="utf-8")
    require(f"]({supplement_url})" in text, "reader must link to the supplement at the content tag")
    require(r"\boxed" not in text, "source still contains display boxes")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == PROOF_BLOCKS, f"source proof count differs: {proof_count}")
    require(text.count(r"\square") == SQUARE_MARKS, "source square count differs")
    source_statements = re.findall(
        r"^(?:### |\*\*)(?:Definition|Lemma|Example|Theorem|Proposition|Corollary) ([A0-9.]+)(?: \(|\*\*)",
        text,
        re.M,
    )
    require(source_statements == STATEMENTS, f"source statement sequence differs: {source_statements}")
    historical = {
        paper / "paper27_v1_arxiv.pdf": V1_READER_SHA256,
    }
    historical_source = paper / "paper27_v1.md"
    if historical_source.is_file():
        historical[historical_source] = V1_MANUSCRIPT_SHA256
    for path, digest in historical.items():
        require(sha(path) == digest, f"published v1 bytes drifted: {path.name}")
    supplement_pdf, supplement_layout = build_supplement(supplement, output, config, reader_url)
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper27"), "canonical Paper XXVII source not found")
    target = builder.PAPERS["paper27"]
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    geometry = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(geometry) == 1, "shared geometry contract changed")
    tex = tex.replace(
        geometry,
        rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}"
        + "\n"
        + r"\usepackage{needspace}"
        + "\n"
        + r"\emergencystretch=3em",
    )
    intro = r"\section{Introduction}"
    require(tex.count(intro) == 1, "expected one introduction")
    tex = tex.replace(intro, "\\clearpage\n" + intro)
    first_lemma = r"\begin{lemma}[short-entry normal form]"
    require(tex.count(first_lemma) == 1, "expected the short-entry lemma")
    tex = tex.replace(first_lemma, r"\Needspace{4\baselineskip}" + "\n" + first_lemma)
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
    tex = tex.replace(r"\begin{figure}[htbp]", r"\begin{figure}[H]")
    require(tex.count(r"\begin{figure}[H]") == 1, "figure placement differs")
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
    require("RIME Paper XXVII, version 2.0" in tex, "reader version identity is missing")
    require(r"\boxed" not in tex, "reader TeX still contains display boxes")
    require(rf"\href{{{supplement_url}}}" in tex, "reader TeX lost the versioned supplement link")
    require("Five-Cell%20Elimination%20Supplement.md" not in tex, "relative supplement link")
    tex = allow_texttt_breaks(tex)
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    require(
        {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
        "reader inputs changed during conversion",
    )
    require(builder.compile_pdf(str(tex_path.resolve())), "XeLaTeX/BibTeX reader build failed")
    blg = tex_path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    reader_layout = pdf_layout(tex_path, "reader")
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
    for path, digest in historical.items():
        require(sha(path) == digest, f"published v1 bytes drifted: {path.name}")
    destination = paper / config["pdf_name"]
    require(destination.name not in {"paper27_arxiv.pdf", "paper27_v1_arxiv.pdf"},
            "refusing to overwrite the published v1 reader")
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    supplement_destination = paper / config["supplement_pdf_name"]
    require(supplement_destination != destination, "supplement destination equals the reader")
    require(supplement_destination not in historical, "supplement would overwrite a v1 file")
    shutil.copyfile(supplement_pdf, supplement_destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER27_V2_READER_BUILD",
        "publication_identity": None,
        "version": "2.0",
        "content_tag": config["content_tag"],
        "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(),
        "reader_pdf_sha256": sha(destination),
        "reader_tag_url": reader_url,
        "supplement": {
            "pdf": supplement_destination.relative_to(ROOT).as_posix(),
            "sha256": sha(supplement_destination),
            "tag_url": supplement_url,
            **supplement_layout,
        },
        "named_statements": len(named),
        "proof_blocks": proof_count,
        "figure_count": 1,
        **reader_layout,
        "bibliography_entries": config["bibliography_entries"],
        "bibliography_style": "plainurl",
        "margin_mm": config["margin_mm"],
        "lean_acceptance": "NOT_ASSESSED_BY_READER_BUILD",
    }
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
