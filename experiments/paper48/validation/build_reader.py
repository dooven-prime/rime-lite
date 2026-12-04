"""Build XLVIII with a fixed revision of the shared numbered-paper pipeline."""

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


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    profile_path = PACKAGE / "reader-profile.json"
    profile = json.loads(profile_path.read_text(encoding="utf-8"))
    work = ROOT / "output/tex/paper48-reader"
    frozen = work / "workspace"
    helpers = frozen / "papers/tex"
    helpers.mkdir(parents=True, exist_ok=True)
    for path, expected in profile["builder_files"].items():
        raw = subprocess.check_output(["git", "show", f"{profile['builder_commit']}:{path}"], cwd=ROOT)
        if hashlib.sha256(raw).hexdigest() != expected:
            raise ValueError(f"frozen builder digest drift: {path}")
        (helpers / Path(path).name).write_bytes(raw)
    paper = ROOT / "papers/paper48"
    scratch_paper = frozen / "papers/paper48"
    scratch_paper.mkdir(parents=True, exist_ok=True)
    for name in ("Paper XLVIII.md", "references-v1.bib"):
        shutil.copyfile(paper / name, scratch_paper / name)
    sys.path.insert(0, str(helpers))
    builder = importlib.import_module("_build")
    builder.configure_output_dir(str(work))
    if not builder.discover_paper("paper48"):
        raise ValueError("expected one canonical XLVIII manuscript")
    os.environ["SOURCE_DATE_EPOCH"] = str(profile["source_date_epoch"])
    target = builder.PAPERS["paper48"]
    if not builder.run_pandoc(target["md"], target["tex"]):
        raise ValueError("Pandoc conversion failed")
    postprocessor = importlib.import_module("_postprocess")
    inherited_end = postprocessor.end_here
    # Paper-local admission of the pipeline's existing explicit-proof convention.
    postprocessor.end_here = lambda line, stop_at_proof=False: inherited_end(line, stop_at_proof=True)
    postprocessor._strip_manual_qed = lambda body: body
    builder.postprocess(target["tex"], target["arxiv"], target["title"])
    path = Path(target["arxiv"])
    tex = path.read_text(encoding="utf-8")
    tex = postprocessor.split_explicit_proofs(tex, expected_count=7)
    narrow = (r"p{0.12\textwidth}>{\raggedright\arraybackslash}"
              r"p{0.12\textwidth}>{\raggedright\arraybackslash}X")
    if tex.count(narrow) != 1:
        raise ValueError("minimal-summary product table setting changed")
    tex = tex.replace(narrow, narrow.replace("0.12", "0.19"))
    for before, after in (
        (r"\usepackage[a4paper,margin=1in]{geometry}",
         rf"\usepackage[a4paper,margin={profile['margin_mm']}mm]{{geometry}}"),
        (r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}"),
    ):
        if tex.count(before) != 1:
            raise ValueError(f"unexpected numbered-paper setting: {before}")
        tex = tex.replace(before, after)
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
    output = paper / profile["pdf_name"]
    shutil.copyfile(path.with_suffix(".pdf"), output)
    named = re.findall(r"\\begin\{(?:theorem|lemma|proposition|corollary)\}\[([^\]\n]+)\]", tex)
    if len(named) != 7 or tex.count(r"\begin{proof}") != 7:
        raise ValueError(f"unexpected theorem/proof conversion: {len(named)} named statements")
    receipt = {
        "status": "PASS_LOCAL_READER_BUILD", "publication_identity": None,
        "builder_commit": profile["builder_commit"], "builder_files": profile["builder_files"],
        "inputs": {p.relative_to(ROOT).as_posix(): sha(p) for p in
                   (paper / "Paper XLVIII.md", paper / "references-v1.bib", profile_path, Path(__file__))},
        "reader_pdf": output.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(output),
        "named_statements": named, "proof_count": 7, "max_overfull_pt": max(overfull, default=0),
        "undefined_citations": False, "missing_characters": False,
        "bibliography_style": "plainurl", "margin_mm": profile["margin_mm"],
        "tool_versions": {
            "pandoc": subprocess.check_output(["pandoc", "--version"], text=True, encoding="utf-8", errors="replace").splitlines()[0],
            "xelatex": subprocess.check_output([builder._find_exe("xelatex"), "--version"], text=True, encoding="utf-8", errors="replace").splitlines()[0],
        },
    }
    (PACKAGE / "results").mkdir(exist_ok=True)
    (PACKAGE / "results/reader-build.v1.json").write_text(
        json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"PASS reader: {output}")


if __name__ == "__main__":
    main()
