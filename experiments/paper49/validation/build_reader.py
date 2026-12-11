"""Build the XLIX reader with the mirrored, fixed numbered-paper pipeline."""

from __future__ import annotations

import hashlib
import importlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys


PACKAGE = Path(__file__).resolve().parents[1]
ROOT = PACKAGE.parents[1]


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    receipt_path = PACKAGE / "results/reader-build.v1.json"
    receipt_path.unlink(missing_ok=True)
    config_path = PACKAGE / "reader-profile.json"
    config = json.loads(config_path.read_text(encoding="utf-8"))
    paper = ROOT / "papers/paper49"
    work = ROOT / "output/tex/paper49-reader"
    scratch = work / "workspace/papers"
    helpers = scratch / "tex"
    helpers.mkdir(parents=True, exist_ok=True)
    inputs = [config_path, Path(__file__), paper / "Paper XLIX.md", paper / "references-v1.bib"]
    for original, expected in config["builder_files"].items():
        source = ROOT / config["builder_mirrors"][original]
        if digest(source) != expected:
            raise ValueError(f"frozen builder digest drift: {original}")
        shutil.copyfile(source, helpers / source.name)
        inputs.append(source)
    scratch_paper = scratch / "paper49"
    scratch_paper.mkdir(parents=True, exist_ok=True)
    for name in ("Paper XLIX.md", "references-v1.bib"):
        shutil.copyfile(paper / name, scratch_paper / name)
    sys.path.insert(0, str(helpers))
    builder = importlib.import_module("_build")
    post = importlib.import_module("_postprocess")
    builder.configure_output_dir(str(work))
    if not builder.discover_paper("paper49"):
        raise ValueError("expected one canonical XLIX manuscript")
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    target = builder.PAPERS["paper49"]
    if not builder.run_pandoc(target["md"], target["tex"]):
        raise ValueError("Pandoc conversion failed")
    inherited_end = post.end_here
    post.end_here = lambda line, stop_at_proof=False: inherited_end(line, stop_at_proof=True)
    post._strip_manual_qed = lambda body: body
    builder.postprocess(target["tex"], target["arxiv"], target["title"])
    path = Path(target["arxiv"])
    tex = post.split_explicit_proofs(path.read_text(encoding="utf-8"), expected_count=4)
    replacements = (
        (r"\usepackage[a4paper,margin=1in]{geometry}",
         rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}"),
        (r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}"),
        (r"\newtheorem{theorem}{Theorem}[section]", r"\newtheorem{theorem}{Theorem}"),
        (r"\newtheorem{corollary}[theorem]{Corollary}", r"\newtheorem{corollary}{Corollary}[theorem]"),
        (r"\usepackage{array}", "\\usepackage{array}\n\\usepackage{needspace}"),
        (r"\section{A Dynamical Lower Bound}",
         "\\Needspace{9\\baselineskip}\n\\section{A Dynamical Lower Bound}"),
        (r"p{0.14\textwidth}", r"p{0.24\textwidth}"),
        (r"p{0.18\textwidth}", r"p{0.26\textwidth}"),
        ("The readout gap gives a sufficient error budget",
         "\\Needspace{8\\baselineskip}\nThe readout gap gives a sufficient error budget"),
    )
    for before, after in replacements:
        if tex.count(before) != 1:
            raise ValueError(f"unexpected numbered-reader setting: {before}")
        tex = tex.replace(before, after)
    named = re.findall(r"\\begin\{(?:theorem|corollary)\}\[([^\]\n]+)\]", tex)
    if len(named) != 4 or tex.count(r"\begin{proof}") != 4:
        raise ValueError("theorem headings or proof boundaries are incomplete")
    path.write_text(tex, encoding="utf-8", newline="\n")
    if not builder.compile_pdf(str(path)):
        raise ValueError("XeLaTeX/BibTeX failed")
    log = path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    blg = path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    overfull = [float(x) for x in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)]
    if (max(overfull, default=0) > 0.5 or "Missing character:" in log or
            re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log) or
            re.search(r"(?m)^Warning--", blg)):
        raise ValueError(f"reader diagnostics failed: {path.with_suffix('.log')}")
    output = paper / config["pdf_name"]
    shutil.copyfile(path.with_suffix(".pdf"), output)
    receipt = {"status": "PASS_LOCAL_READER_BUILD", "publication_identity": None,
               "builder_commit": config["builder_commit"], "builder_files": config["builder_files"],
               "inputs": {p.relative_to(ROOT).as_posix(): digest(p) for p in inputs},
               "reader_pdf": output.relative_to(ROOT).as_posix(), "reader_pdf_sha256": digest(output),
               "named_statements": named, "proof_count": 4, "max_overfull_pt": max(overfull, default=0),
               "bibliography_style": "plainurl", "margin_mm": config["margin_mm"],
               "undefined_citations": False, "missing_characters": False,
               "numbering": config["main_theorem_numbering"],
               "tool_versions": {
                   "pandoc": subprocess.check_output(["pandoc", "--version"], text=True, encoding="utf-8", errors="replace").splitlines()[0],
                   "xelatex": subprocess.check_output([builder._find_exe("xelatex"), "--version"], text=True, encoding="utf-8", errors="replace").splitlines()[0]}}
    (PACKAGE / "results").mkdir(exist_ok=True)
    receipt_path.write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS XLIX reader: {output}")


if __name__ == "__main__":
    main()
