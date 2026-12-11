"""Create the PDF-free Paper XLIX Lean companion from its accepted Git snapshot."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory
import zipfile


SUPPORT = Path(__file__).resolve().parent
ROOT = SUPPORT.parents[2]
SOURCE = "d95f414e2a8b2996481e3a1c1ed1f17b324ad938"
PACKAGE = "experiments/paper49"
DOI = "10.5281/zenodo.25043370"
RUN = "48513775702"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2) + "\n").encode("utf-8")


def git_bytes(path):
    return subprocess.check_output(["git", "show", f"{SOURCE}:{path}"], cwd=ROOT)


def materialize(evidence):
    candidate_bytes = git_bytes(f"{PACKAGE}/candidate-manifest.v1.json")
    candidate = json.loads(candidate_bytes)
    local = json.loads(git_bytes(f"{PACKAGE}/results/lean-replay.v1.json"))
    finite = json.loads(git_bytes(f"{PACKAGE}/results/local-controls.v1.json"))
    required = set(local["inputs"]) | set(finite["inputs"])
    required |= {f"{PACKAGE}/results/lean-replay.v1.json", f"{PACKAGE}/results/local-controls.v1.json",
                 f"{PACKAGE}/.gitattributes", f"{PACKAGE}/.gitignore"}
    payload = {}
    for path in sorted(required):
        require(path.startswith(f"{PACKAGE}/"), f"non-code input requested: {path}")
        data = git_bytes(path)
        require(sha(data) == candidate["files"][path], f"candidate Git bytes differ: {path}")
        payload[path] = data
    acceptance_bytes = (evidence / "paper49-ci-acceptance.json").read_bytes()
    ci_bytes = (evidence / "paper49-lean-replay.json").read_bytes()
    acceptance = json.loads(acceptance_bytes)
    require(acceptance["status"] == "PASS_GITHUB_CANDIDATE_REPLAY" and
            acceptance["commit"] == SOURCE and acceptance["run_id"] == RUN and
            acceptance["manifest_sha256"] == sha(candidate_bytes) and
            acceptance["fresh_lean_receipt_sha256"] == sha(ci_bytes), "unexpected CI evidence")
    payload["evidence/github-ci-acceptance.json"] = acceptance_bytes
    payload["evidence/github-lean-replay.json"] = ci_bytes
    check = subprocess.check_output(
        [sys.executable, "-B", "tools/release/verify_zenodo_anchor.py", "--doi", DOI,
         "--local", "papers/paper49/paper49_arxiv.pdf"], cwd=ROOT, text=True, encoding="utf-8")
    publication = json.loads(check)
    require(publication["anchor_status"] == "PASS" and
            publication["remote_sha256"] == candidate["files"]["papers/paper49/paper49_arxiv.pdf"],
            "published paper differs from the accepted candidate")
    payload["evidence/paper-pdf-byte-check.json"] = encoded(publication)
    payload["LICENSE"] = git_bytes(f"{PACKAGE}/LICENSE")
    payload["README.md"] = (SUPPORT / "ARCHIVE_README.md").read_bytes().replace(b"@SOURCE_COMMIT@", SOURCE.encode("ascii"))
    payload["replay.py"] = (SUPPORT / "replay.py").read_bytes()
    payload["tests/test_replay.py"] = (SUPPORT / "companion_checks.py").read_bytes()
    mapping = git_bytes(f"{PACKAGE}/FORMALIZATION_MAP.md").decode("utf-8")
    mapping = mapping.replace("[Manuscript](../../papers/paper49/Paper%20XLIX.md)", f"[Paper](https://doi.org/{DOI})")
    mapping = mapping.replace("[Reproduction](README.md)", "[Reproduction](../../README.md)")
    mapping = mapping.replace("[candidate-manifest.v1.json](candidate-manifest.v1.json)",
                              f"[candidate manifest at the fixed source commit](https://github.com/dooven-prime/rime-lite/blob/{SOURCE}/{PACKAGE}/candidate-manifest.v1.json)")
    payload[f"{PACKAGE}/FORMALIZATION_MAP.md"] = mapping.encode("utf-8")
    require(not any(path.lower().endswith(".pdf") or path.startswith("papers/") for path in payload),
            "the companion must not include paper files")
    manifest = {"schema": "rime.paper49.lean-companion.source-manifest.v1", "archive_version": "1.0",
                "proof_source_git_commit": SOURCE, "candidate_manifest_sha256": sha(candidate_bytes),
                "related_paper": {"title": "Dynamical Dimension Inflation in Circular Fusion Histories",
                                  "version": "1.0", "doi": DOI, "record_url": "https://zenodo.org/records/25043370",
                                  "pdf_sha256": publication["remote_sha256"], "bundled": False},
                "github_run_url": f"https://github.com/dooven-prime/rime-lite/actions/runs/{RUN}",
                "archive_support_identity": "README, replay wrapper, tests and navigation-adjusted map are archive-bound support; no earlier Git commit asserted for their new bytes",
                "proof_scope": "code-point geometry, actual-model dimension scale and affine upper bound; continuous-ball, local/hybrid constructions and matching margin lower bound remain paper proofs",
                "excluded_runtime_files": ["replay-output/lean-replay.run.json", "replay-output/companion-replay.run.json"],
                "files": {path: sha(data) for path, data in sorted(payload.items())}}
    payload["source-manifest.v1.json"] = encoded(manifest)
    return payload


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--ci-evidence", type=Path, default=ROOT / f"output/ci/paper49-{RUN}-1")
    parser.add_argument("--output", type=Path, default=ROOT / "output/releases/Paper_XLIX_v1.0_Lean_Companion.zip")
    parser.add_argument("--lake", help="strictly rebuild from the independent ZIP extraction")
    parser.add_argument("--dependency-cache", type=Path)
    args = parser.parse_args()
    require(not args.dependency_cache or args.lake, "--dependency-cache requires --lake")
    output = args.output.resolve()
    output.parent.mkdir(parents=True, exist_ok=True)
    output.with_suffix(".zip.sha256").unlink(missing_ok=True)
    output.with_suffix(".verification.json").unlink(missing_ok=True)
    payload = materialize(args.ci_evidence)
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for path, data in sorted(payload.items()):
            info = zipfile.ZipInfo(path, (2026, 12, 10, 0, 0, 0))
            info.compress_type = zipfile.ZIP_DEFLATED
            info.create_system = 3
            info.external_attr = 0o100644 << 16
            archive.writestr(info, data, compresslevel=9)
    with TemporaryDirectory(prefix="paper49-lean-extraction-", dir=output.parent) as directory:
        extracted = Path(directory).resolve()
        require(extracted.is_relative_to(output.parent), "extraction escaped its output directory")
        with zipfile.ZipFile(output) as archive:
            require(sorted(archive.namelist()) == sorted(payload), "archive member-set mismatch")
            archive.extractall(extracted)
        commands = [[sys.executable, "-O", "-B", "replay.py", "--verify-inputs-only"],
                    [sys.executable, "-B", "-m", "unittest", "discover", "-s", "tests", "-v"]]
        for command in commands:
            subprocess.run(command, cwd=extracted, check=True)
        command = [sys.executable, "-O", "-B", "replay.py"]
        if args.lake:
            command += ["--lake", args.lake]
            if args.dependency_cache:
                command += ["--dependency-cache", str(args.dependency_cache.resolve(strict=True))]
        else:
            command += ["--controls-only"]
        with output.with_suffix(".replay.log").open("w", encoding="utf-8") as log:
            subprocess.run(command, cwd=extracted, stdout=log, stderr=subprocess.STDOUT, check=True)
        replay_receipt = None
        if args.lake:
            replay_receipt = json.loads((extracted / "replay-output/companion-replay.run.json").read_text(encoding="utf-8"))
            require(replay_receipt["status"] == "PASS_COMPANION_KERNEL_AND_CONTROLS", "incomplete independent replay")
        subprocess.run([sys.executable, "-O", "-B", "replay.py", "--verify-inputs-only"], cwd=extracted, check=True)
    checksum = sha(output.read_bytes())
    output.with_suffix(".zip.sha256").write_text(f"{checksum}  {output.name}\n", encoding="ascii", newline="\n")
    receipt = {"status": "PASS_STANDALONE_CODE_ARCHIVE", "archive": output.name,
               "archive_sha256": checksum, "source_manifest_sha256": sha(payload["source-manifest.v1.json"]),
               "archive_members": len(payload), "paper_pdf_bundled": False, "proof_source_git_commit": SOURCE,
               "paper_doi": DOI, "wrapper_rejection_tests": 8,
               "fresh_kernel_rebuild": replay_receipt is not None, "fresh_kernel_receipt": replay_receipt}
    output.with_suffix(".verification.json").write_bytes(encoded(receipt))
    print(f"PASS standalone Lean companion: {len(payload)} members; no paper PDF")
    print(f"SHA-256 {checksum}")
    print(output)


if __name__ == "__main__":
    main()
