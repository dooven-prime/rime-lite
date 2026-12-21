"""Build Paper L with a byte-frozen snapshot of the shared numbered-paper pipeline."""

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
sys.path.insert(0, str(PACKAGE / "reader-build"))
import _build as builder
import _clean_hrule
import _postprocess

builder.ROOT = str(ROOT)
builder.PAPERS.clear()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_manuscript(text, config):
    displays = [re.sub(r"\s+", " ", match.strip())
                for match in re.findall(r"\$\$(.*?)\$\$", text, re.S)]
    digest = hashlib.sha256(json.dumps(displays, ensure_ascii=True,
                                      separators=(",", ":")).encode()).hexdigest()
    require(len(displays) == config["display_math_count"] and
            digest == config["expected_display_math_sha256"],
            "displayed mathematics differs from the declared reader baseline")
    statements = re.findall(r"^\*\*((?:Theorem|Corollary) \d+\.\d+ \([^)]+\))\.\*\*", text, re.M)
    require(statements == config["statements"], "mathematical statement inventory differs")
    proof_count = len(re.findall(r"^\*\*Proof\.\*\*", text, re.M))
    require(proof_count == text.count(r"\square") == config["proof_blocks"],
            "each explicit proof needs one end marker")
    return proof_count


def postprocess_proofs(target, proof_count):
    raw = Path(target["tex"])
    raw.write_text(_postprocess.split_explicit_proofs(raw.read_text(encoding="utf-8"), proof_count),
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
    paper = ROOT / "papers/paper50"
    profile = PACKAGE / "reader-profile.v1.json"
    profile_bytes = profile.read_bytes()
    config = json.loads(profile_bytes)
    source = paper / "Paper L.md"
    source_bytes = source.read_bytes()
    bibliography = paper / config["bibliography"]
    proof_count = check_manuscript(source_bytes.decode("utf-8"), config)
    inputs = [source, bibliography, profile, PACKAGE / "FORMALIZATION_MAP.md",
              PACKAGE / "source-manifest.v1.json", Path(__file__), Path(builder.__file__),
              Path(_postprocess.__file__), Path(_clean_hrule.__file__),
              PACKAGE / "reader-build/provenance.v1.json"]
    before = {path.relative_to(ROOT).as_posix(): sha(path) for path in inputs}
    require(before[source.relative_to(ROOT).as_posix()] == hashlib.sha256(source_bytes).hexdigest()
            and before[profile.relative_to(ROOT).as_posix()] == hashlib.sha256(profile_bytes).hexdigest(),
            "reader inputs changed during inspection")
    output = ROOT / "output/paper50-v1/reader"
    output.mkdir(parents=True, exist_ok=True)
    os.environ["SOURCE_DATE_EPOCH"] = str(config["source_date_epoch"])
    builder.configure_output_dir(str(output))
    require(builder.discover_paper("paper50"), "canonical Paper L source not found")
    target = builder.PAPERS["paper50"]
    require(builder.run_pandoc(target["md"], target["tex"]), "Pandoc conversion failed")
    postprocess_proofs(target, proof_count)
    tex_path = Path(target["arxiv"])
    tex = tex_path.read_text(encoding="utf-8")
    geometry = r"\usepackage[a4paper,margin=1in]{geometry}"
    require(tex.count(geometry) == 1, "shared geometry contract changed")
    tex = tex.replace(geometry, rf"\usepackage[a4paper,margin={config['margin_mm']}mm]{{geometry}}")
    require(tex.count(r"\bibliographystyle{plain}") == 1, "shared bibliography contract changed")
    tex = tex.replace(r"\bibliographystyle{plain}", r"\bibliographystyle{plainurl}")
    tex, count = re.subn(r"Proposition\s+3\.3", "Proposition~3.3", tex)
    require(count == 2, "upstream proposition references differ")
    bib_path = os.path.relpath(bibliography.with_suffix(""), output).replace(os.sep, "/")
    require(config["bibliography_font"] == "small", "unexpected bibliography font profile")
    bib_command = "\\begingroup\n\\small\n\\bibliography{" + bib_path + "}\n\\endgroup"
    tex, count = re.subn(r"\\bibliography\{[^}\n]+\}", lambda _: bib_command, tex)
    require(count == 1, "expected one paper-owned bibliography")
    tex = tex.replace(r"\begin{document}", "\\usepackage{needspace}\n\\begin{document}", 1)
    for marker, lines in (
        (r"Let \(D_0\) use one canonical pair per comparison pattern.", 9),
        (r"\begin{corollary}[upper bound on the first dimension drop]", 12),
        ("At a fixed subcritical gap, three questions remain:", 5),
    ):
        require(tex.count(marker) == 1, f"reader layout marker missing: {marker}")
        tex = tex.replace(marker, rf"\Needspace{{{lines}\baselineskip}}" + "\n" + marker)
    named = re.findall(r"\\begin\{(?:theorem|corollary)\}\[[^\]\n]+\]", tex)
    require(len(named) == len(config["statements"]), "named mathematical statement count differs")
    require(tex.count(r"\begin{proof}") == tex.count(r"\end{proof}") == proof_count,
            "explicit proof blocks were not preserved")
    for _, content in re.findall(r"\\begin\{(theorem|corollary)\}([\s\S]*?)\\end\{\1\}", tex):
        require(r"\begin{proof}" not in content, "proof nested in a statement")
    require(tex.count(r"\section*{Abstract}") == 1, "abstract must be unique and unnumbered")
    require("RIME Paper L, version 1.0" in tex, "reader version identity missing")
    tex_path.write_text(tex, encoding="utf-8", newline="\n")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during conversion")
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
            "bibliography count differs from the reader profile")
    aux = tex_path.with_suffix(".aux").read_text(encoding="utf-8")
    numbers = re.findall(r"\\newlabel\{(?:thm|cor):[^}]+\}\{\{([^}]+)\}", aux)
    expected = [re.search(r"\d+\.\d+", name).group() for name in config["statements"]]
    require(numbers == expected, "rendered theorem/corollary numbers differ from the source")
    require({path.relative_to(ROOT).as_posix(): sha(path) for path in inputs} == before,
            "reader inputs changed during compilation")
    destination = paper / config["pdf_name"]
    shutil.copyfile(tex_path.with_suffix(".pdf"), destination)
    receipt = {
        "status": "PASS_LOCAL_PAPER50_READER_BUILD", "publication_identity": None,
        "version": config["version"], "inputs": before,
        "reader_pdf": destination.relative_to(ROOT).as_posix(), "reader_pdf_sha256": sha(destination),
        "display_math_count": config["display_math_count"], "named_statements": len(named),
        "statement_numbers": numbers, "proof_blocks": proof_count,
        "max_overfull_pt": max(overfull, default=0),
        "bibliography_entries": config["bibliography_entries"], "bibliography_style": "plainurl",
        "scope": "Reader conversion and layout checks; not Lean build or proof acceptance.",
    }
    receipt_path = ROOT / "output/paper50-v1/reader-build.run.json"
    receipt_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(json.dumps(receipt, indent=2))


if __name__ == "__main__":
    main()
