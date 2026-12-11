"""Build the XLV v2 reader using the shared numbered-paper pipeline."""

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


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def postprocess_proofs(target, proof_count):
    raw = Path(target["tex"])
    raw.write_text(_postprocess.split_explicit_proofs(raw.read_text(encoding="utf-8"), proof_count),
                   encoding="utf-8", newline="\n")
    original_end = _postprocess.end_here
    def proof_boundary(line, stop_at_proof=False):
        return line.strip().startswith(r"\begin{proof}") or original_end(line, stop_at_proof=True)
    try:
        _postprocess.end_here = proof_boundary
        _postprocess.process(target["tex"], target["arxiv"], target["title"])
    finally:
        _postprocess.end_here = original_end


def main():
    profile = PACKAGE / "reader-profile.v2.json"
    config = json.loads(profile.read_text(encoding="utf-8"))
    paper = ROOT / "papers/paper45"
    source = paper / "Paper XLV.md"
    bib = paper / config["bibliography"]
    output = ROOT / "output/paper45-v2/reader"
    output.mkdir(parents=True, exist_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper45"), "canonical Paper XLV source not found")
    target = builder.PAPERS["paper45"]
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    source_text = source.read_text(encoding="utf-8")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", source_text, re.M))
    require(proof_count == source_text.count(r"\square"), "each source proof needs one explicit end")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    original = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(original) == 1, "shared geometry contract changed")
    tex = tex.replace(original, rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}")
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}", 1)
    tail_heading = r"\subsection{The Rank-One Tail and Unique Existence}"
    require(tex.count(tail_heading) == 1, "rank-one tail section missing or duplicated")
    tex = tex.replace(tail_heading, "\\Needspace{13\\baselineskip}\n" + tail_heading)
    require(tex.count(r"\bibliographystyle{plain}") == 1, "shared bibliography style changed")
    tex = tex.replace(r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}")
    bibliography = os.path.relpath(bib.with_suffix(""), output).replace(os.sep, "/")
    tex, replacements = re.subn(r"\\bibliography\{[^}\n]+\}", lambda _: r"\bibliography{" + bibliography + "}", tex)
    require(replacements == 1, "expected one versioned bibliography")
    expected = re.findall(r"^### (?:Theorem|Lemma|Corollary|Proposition) \d+\.\d+", source.read_text(encoding="utf-8"), re.M)
    named = re.findall(r"\\begin\{(?:theorem|lemma|corollary|proposition)\}\[[^\]\n]+\]", tex)
    require(len(named) == len(expected), f"named statement mismatch: {len(named)} versus {len(expected)}")
    require(tex.count(r"\begin{proof}") == tex.count(r"\end{proof}"), "unbalanced proof environments")
    require(tex.count(r"\begin{proof}") == proof_count, "proof blocks were not preserved")
    for _, content in re.findall(r"\\begin\{(theorem|lemma|corollary|proposition)\}([\s\S]*?)\\end\{\1\}", tex):
        require(r"\begin{proof}" not in content, "proof nested inside statement")
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    require(builder.compile_pdf(str(tex_path)), "XeLaTeX/BibTeX build failed")
    log = tex_path.with_suffix(".log").read_text(encoding="utf-8", errors="replace")
    blg = tex_path.with_suffix(".blg").read_text(encoding="utf-8", errors="replace")
    bbl = tex_path.with_suffix(".bbl").read_text(encoding="utf-8")
    overfull = [float(value) for value in re.findall(r"Overfull \\[hv]box \(([\d.]+)pt", log)]
    require(max(overfull, default=0) <= 0.5, f"overfull reader box: {max(overfull, default=0)}pt")
    require("Missing character:" not in log, "missing reader glyph")
    require(not re.search(r"(?:Citation|Reference) .+ undefined|There were undefined", log), "unresolved reader reference")
    require(not re.search(r"(?m)^Warning--", blg), "BibTeX warning")
    require("10.5281/zenodo.24826632" in bbl and "10.5281/zenodo.24187197" in bbl,
            "versioned XLVIII or XLV v1 citation missing")
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    inputs = [source, bib, profile, Path(__file__), Path(builder.__file__),
              Path(_postprocess.__file__), Path(_clean_hrule.__file__)]
    receipt = {"status": "PASS_LOCAL_READER_V2", "publication_identity": None,
               "inputs": {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs},
               "reader_pdf": destination.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(destination),
               "named_statements": len(named), "proof_blocks": proof_count, "max_overfull_pt": max(overfull, default=0),
               "bibliography_style": "plainurl", "version": "2.0"}
    receipt_path = ROOT / "output/paper45-v2/reader-build.run.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
