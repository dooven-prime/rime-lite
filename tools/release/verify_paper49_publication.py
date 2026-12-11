"""Verify the separate XLIX paper/code deposits without changing frozen inputs."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
import time
from urllib.request import Request, urlopen
import zipfile


ROOT = Path(__file__).resolve().parents[2]
ANCHOR = ROOT / "docs/release-anchors/paper49-v1.0-publication.json"
SUPPORT = ROOT / "tools/release/paper49_lean"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_url(url):
    for attempt in range(3):
        try:
            request = Request(url, headers={"User-Agent": "rime-lite-publication-verifier/1.0"})
            with urlopen(request, timeout=30) as response:
                return response.read()
        except OSError:
            if attempt == 2:
                raise
            time.sleep(5 * (attempt + 1))


def verify_tag(anchor):
    tag = anchor["release_tag"]
    if tag is None:
        return
    require(tag["name"] == "paper49-v1.0", "wrong release tag name")
    ref = f"refs/tags/{tag['name']}"
    kind = subprocess.check_output(["git", "cat-file", "-t", ref], cwd=ROOT, text=True).strip()
    require(kind == "tag", "release tag must be annotated")
    object_sha = subprocess.check_output(["git", "rev-parse", "--verify", ref], cwd=ROOT, text=True).strip()
    require(object_sha == tag["tag_object_sha"], "release tag object differs")
    commit = subprocess.check_output(["git", "rev-parse", "--verify", f"{ref}^{{commit}}"], cwd=ROOT, text=True).strip()
    require(commit == tag["commit"] == anchor["content_commit"], "release tag source differs")


def verify_source(anchor):
    require(anchor["schema"] == "rime.paired-paper-lean-publication-anchor.v1", "wrong publication schema")
    require(anchor["content_commit"] == "d95f414e2a8b2996481e3a1c1ed1f17b324ad938", "wrong accepted source")
    verify_tag(anchor)
    declaration = anchor["candidate_manifest"]
    frozen = subprocess.check_output(["git", "show", f"{anchor['content_commit']}:{declaration['path']}"], cwd=ROOT)
    require(sha(frozen) == declaration["sha256"] and (ROOT / declaration["path"]).read_bytes() == frozen,
            "frozen candidate manifest drift")
    candidate = json.loads(frozen)
    for relative, expected in candidate["files"].items():
        require(sha((ROOT / relative).read_bytes()) == expected, f"frozen source drift: {relative}")
    require(len(candidate["files"]) == declaration["bound_files"], "candidate file count differs")
    for row in anchor["paper"]["deposited_files"]:
        require(candidate["files"][row["source_path"]] == row["sha256"], "paper does not match its source")
    return candidate


def verify_record(record, declared):
    require(record["doi"] == declared["doi"] and record["status"] == "published", "record is not the declared publication")
    require(record["metadata"]["version"] == declared["version"], "publication version differs")
    require(record["metadata"]["publication_date"] == declared["publication_date"], "publication date differs")
    payloads = {}
    for row in declared["deposited_files"]:
        matches = [f for f in record["files"] if f["key"] == row["filename"]]
        require(len(matches) == 1, f"missing or duplicate deposit: {row['filename']}")
        item = matches[0]
        require(item["size"] == row["bytes"] and item["checksum"] == row["zenodo_checksum"], "deposit metadata differs")
        data = read_url(item["links"]["self"])
        require(len(data) == row["bytes"] and sha(data) == row["sha256"], f"deposited byte drift: {row['filename']}")
        payloads[row["filename"]] = data
    return payloads


def has_relation(record, relation, doi):
    return any(item.get("relation") == relation and item.get("identifier") == doi
               for item in record["metadata"].get("related_identifiers", []))


def verify_archive(data, anchor, candidate):
    declared = anchor["companion"]
    require(sha(data) == declared["deposited_files"][0]["sha256"], "code ZIP hash differs")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) == declared["archive_members"], "archive member count differs")
        for name in names:
            path = PurePosixPath(name)
            require(not path.is_absolute() and ".." not in path.parts and ":" not in name and "\\" not in name,
                    f"unsafe archive path: {name}")
            require(path.suffix.lower() != ".pdf" and not name.startswith("papers/"), "paper files are bundled in the code ZIP")
        manifest_bytes = archive.read("source-manifest.v1.json")
        require(sha(manifest_bytes) == declared["source_manifest_sha256"], "archive source manifest differs")
        manifest = json.loads(manifest_bytes)
        require(set(names) == set(manifest["files"]) | {"source-manifest.v1.json"}, "archive file-set differs")
        require(len(manifest["files"]) == declared["bound_files"] and
                sum(name.endswith(".lean") for name in names) == declared["lean_source_files"], "archive inventory counts differ")
        require(manifest["proof_source_git_commit"] == anchor["content_commit"] and
                manifest["candidate_manifest_sha256"] == anchor["candidate_manifest"]["sha256"] and
                manifest["related_paper"]["doi"] == anchor["paper"]["doi"], "archive source/publication identity differs")
        for path, expected in manifest["files"].items():
            require(sha(archive.read(path)) == expected, f"archive digest drift: {path}")
        for path in ("experiments/paper49/results/lean-replay.v1.json", "experiments/paper49/results/local-controls.v1.json"):
            receipt = json.loads(archive.read(path))
            require(manifest["files"][path] == candidate["files"][path], "retained evidence differs from accepted source")
            for source, expected in receipt["inputs"].items():
                require(candidate["files"].get(source) == manifest["files"].get(source) == expected,
                        f"archive input differs from the accepted snapshot: {source}")
        require(sha(archive.read("evidence/github-ci-acceptance.json")) == anchor["accepted_ci"]["receipt_sha256"],
                "archived CI identity differs")
        require((SUPPORT / "replay.py").read_bytes() == archive.read("replay.py") and
                (SUPPORT / "companion_checks.py").read_bytes() == archive.read("tests/test_replay.py"),
                "archive support source differs")
        expected_readme = (SUPPORT / "ARCHIVE_README.md").read_bytes().replace(b"@SOURCE_COMMIT@", anchor["content_commit"].encode("ascii"))
        require(expected_readme == archive.read("README.md"), "archive README template differs")
        with TemporaryDirectory(prefix="paper49-publication-") as directory:
            extracted = Path(directory).resolve()
            require(extracted.parent == Path(directory).parent.resolve(), "unexpected temporary root")
            archive.extractall(extracted)
            subprocess.run([sys.executable, "-O", "-B", "replay.py", "--controls-only"], cwd=extracted, check=True)
            subprocess.run([sys.executable, "-B", "-m", "unittest", "discover", "-s", "tests", "-v"], cwd=extracted, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-remote", action="store_true")
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    anchor = json.loads(ANCHOR.read_text(encoding="utf-8"))
    candidate = verify_source(anchor)
    if args.check_remote:
        records = {role: json.loads(read_url(f"https://zenodo.org/api/records/{anchor[role]['record_id']}"))
                   for role in ("paper", "companion")}
        deposited = {role: verify_record(records[role], anchor[role]) for role in records}
        require(has_relation(records["companion"], "isSupplementTo", anchor["paper"]["doi"]), "missing software-to-paper relation")
        reverse = has_relation(records["paper"], "isSupplementedBy", anchor["companion"]["doi"])
        if anchor["related_records"]["paper_is_supplemented_by_companion_verified"]:
            require(reverse, "previously verified reciprocal relation is missing")
        verify_archive(deposited["companion"][anchor["companion"]["deposited_files"][0]["filename"]], anchor, candidate)
        if not reverse:
            print("NOTE paper record has no reciprocal isSupplementedBy relation yet")
        print("PASS XLIX published paper PDF and separate code ZIP/sidecar: exact remote bytes")
    elif args.archive:
        verify_archive(args.archive.read_bytes(), anchor, candidate)
        print("PASS XLIX source identity and local archive bytes; remote records were not downloaded")
    else:
        print("PASS XLIX frozen source identity; remote deposits and archive were not rechecked")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        print(f"FAIL XLIX publication: {error}", file=sys.stderr)
        raise SystemExit(1)
