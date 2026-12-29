"""Verify Paper VII's paired deposits against its immutable content tag."""

from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import time
import urllib.error
import urllib.request
import zipfile

import package_companion as package


ROOT = Path(__file__).resolve().parents[3]
ANCHOR = ROOT / "docs/release-anchors/paper7-v3.0-publication.json"
COMMIT = "be455ee1453593c63ce8b08cffeaacbb6edb3f1f"
TAG = "paper7-v3.0"
ZIP_NAME = "Paper_VII_v3.0_Lean_Companion.zip"
PAPER_DOI = "10.5281/zenodo.25708565"
SOFTWARE_DOI = "10.5281/zenodo.25709529"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def frozen(name):
    package.safe_name(name)
    return git("show", f"{COMMIT}:{name}")


def load_anchor():
    value = json.loads(ANCHOR.read_bytes())
    require(value["schema"] == "rime.paired-paper-lean-publication-anchor.v1" and
            value["paper_id"] == "PAPER7" and value["release_version"] == "3.0" and
            value["status"] == "PUBLISHED_DEPOSIT_BYTES_VERIFIED" and value["content_commit"] == COMMIT,
            "wrong publication identity")
    require(value["paper"]["doi"] == PAPER_DOI and value["companion_archive"]["doi"] == SOFTWARE_DOI,
            "paper and software DOIs differ from the published pair")
    require(value["paper"]["filename"] == "paper7_v3_arxiv.pdf" and
            value["companion_archive"]["filename"] == ZIP_NAME and
            value["companion_archive"]["checksum_sidecar"]["filename"] == ZIP_NAME + ".sha256" and
            value["companion_archive"]["source_commit"] == COMMIT, "wrong deposit filenames or source owner")
    tag = value["release_tag"]
    require(tag["name"] == TAG and tag["commit"] == COMMIT and
            git("cat-file", "-t", f"refs/tags/{TAG}").strip() == b"tag", "wrong annotated content tag")
    require(git("rev-parse", f"refs/tags/{TAG}").decode().strip() == tag["tag_object_sha"] and
            git("rev-parse", f"refs/tags/{TAG}^{{commit}}").decode().strip() == COMMIT,
            "content tag identity drift")
    candidate = frozen(value["candidate_manifest"]["path"])
    require(sha(candidate) == value["candidate_manifest"]["sha256"], "tagged candidate manifest drift")
    candidate = json.loads(candidate)
    require(len(candidate["files"]) == value["candidate_manifest"]["bound_files"] == 88,
            "tagged candidate inventory differs")
    paper = value["paper"]
    data = frozen(paper["source_path"])
    check_bytes(data, paper)
    require(candidate["files"][paper["source_path"]] == sha(data), "tagged reader binding differs")
    ci = value["accepted_content_ci"]
    require(ci["source_commit"] == COMMIT and ci["bound_files"] == 88 and
            ci["candidate_manifest_sha256"] == sha(frozen(value["candidate_manifest"]["path"])) and
            ci["audited_declarations"] == 53 and ci["warning_count"] == 0, "wrong accepted content evidence")
    return value, candidate


def check_bytes(data, row):
    digest = row.get("sha256", row.get("local_sha256"))
    require(len(data) == row["bytes"] and sha(data) == digest, f"deposited byte drift: {row['filename']}")
    require("md5:" + hashlib.md5(data).hexdigest() == row["zenodo_checksum"],
            f"deposited checksum differs: {row['filename']}")


def check_archive(path, row, candidate):
    data = path.read_bytes()
    check_bytes(data, row)
    with zipfile.ZipFile(path) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) == row["archive_members"] == 44, "archive member count differs")
        for name in names:
            package.safe_name(name)
            require(not name.startswith("papers/") and "/.lake/" not in name and
                    not name.endswith((".pdf", ".olean", ".ilean", ".zip")), f"non-source archive member: {name}")
        raw = archive.read("source-manifest.json")
        require(sha(raw) == row["manifest_sha256"], "companion manifest differs")
        manifest = json.loads(raw)
        require(manifest["schema"] == "rime.paper7.lean-companion.v3" and manifest["source_commit"] == COMMIT and
                manifest["software_publication_identity"] is None and
                manifest["paper"] == {"doi": PAPER_DOI, "included": False}, "wrong frozen companion identity")
        require(len(manifest["files"]) == row["manifest_bound_inputs"] == 43 and
                set(names) == set(manifest["files"]) | {"source-manifest.json"}, "companion inventory differs")
        for name, expected in manifest["files"].items():
            require(sha(archive.read(name)) == expected, f"archive input drift: {name}")
        expected = {name: digest for name, digest in candidate["files"].items() if name.startswith(package.PROJECT)
                    and (name.endswith(".lean") or name.removeprefix(package.PROJECT) in
                         {"lean-toolchain", "lakefile.toml", "lake-manifest.json"})}
        found = {name: digest for name, digest in manifest["files"].items() if name.startswith(package.PROJECT)}
        require(found == expected and len(found) == 37 and
                sum(name.endswith(".lean") for name in found) == row["lean_modules"] == 34,
                "proof closure does not match the accepted source")
        for name, digest in expected.items():
            require(sha(frozen(name)) == digest, f"tagged Lean source differs: {name}")
        require(archive.read("LICENSE") == frozen("LICENSE"), "archive license differs from fixed Git bytes")
        require(archive.read("README.md") == (package.SUPPORT / "ARCHIVE_README.md").read_bytes() and
                archive.read("replay_lean.py") == (package.SUPPORT / "replay_lean.py").read_bytes(),
                "archive support does not match its repository copy")
        provenance = archive.read("PROVENANCE.json")
        require(sha(provenance) == row["provenance_sha256"], "archive provenance differs")
        provenance = json.loads(provenance)
        require(provenance["lean_files"] == expected and provenance["upstream"] == candidate["upstream"] and
                provenance["audit_targets"] == candidate["audit_targets"], "proof owner or audit inventory differs")
        require(len(provenance["audit_targets"]) == 53, "audit target count differs")
    return len(names)


def fetch(url):
    error = None
    for attempt in range(3):
        try:
            with urllib.request.urlopen(url, timeout=30) as response:
                return response.read()
        except (OSError, urllib.error.URLError) as caught:
            error = caught
            if attempt < 2:
                time.sleep(2 * (attempt + 1))
    raise OSError(f"public deposit fetch failed: {url}: {error}")


def check_record(record, expected_doi, rows, required_relation):
    require(record["doi"] == expected_doi and record["metadata"]["version"] == "3.0", "wrong public record")
    files = {item["key"]: item for item in record["files"]}
    require(len(files) == len(record["files"]) and set(files) == {row["filename"] for row in rows},
            "public deposit file inventory differs")
    for row in rows:
        item = files[row["filename"]]
        require(item["size"] == row["bytes"] and item["checksum"] == row["zenodo_checksum"],
                f"public checksum metadata differs: {row['filename']}")
    require(any(item.get("relation") == required_relation[0] and
                item.get("identifier") == required_relation[1]
                for item in record["metadata"].get("related_identifiers", [])), "missing reciprocal supplement relation")
    return files


def verify(archive_path, *, check_remote=False, download=False):
    value, candidate = load_anchor()
    software = value["companion_archive"]
    sidecar = software["checksum_sidecar"]
    records = {}
    if check_remote or download:
        for key, row, rows, relation in (
            ("paper", value["paper"], [value["paper"]], ("isSupplementedBy", SOFTWARE_DOI)),
            ("software", software, [software, sidecar], ("isSupplementTo", PAPER_DOI)),
        ):
            record = json.loads(fetch("https://zenodo.org/api/records/" + row["record_id"]))
            records[key] = check_record(record, row["doi"], rows, relation)
            if key == "software":
                require(any(item.get("relation") == "isDerivedFrom" and item.get("identifier") ==
                            f"https://github.com/dooven-prime/rime-lite/tree/{COMMIT}/experiments/paper7/lean"
                            for item in record["metadata"].get("related_identifiers", [])),
                        "software source relation differs")
    if download:
        folder = ROOT / "output/paper7-publication/deposits"
        folder.mkdir(parents=True, exist_ok=True)
        for key, rows in (("paper", [value["paper"]]), ("software", [software, sidecar])):
            for row in rows:
                data = fetch(records[key][row["filename"]]["links"]["self"])
                check_bytes(data, row)
                (folder / row["filename"]).write_bytes(data)
        archive_path = folder / software["filename"]
    members = check_archive(archive_path, software, candidate)
    sidecar_path = archive_path.with_suffix(".zip.sha256")
    check_bytes(sidecar_path.read_bytes(), sidecar)
    require(sidecar_path.read_text(encoding="ascii").strip() == software["sha256"] + "  " + software["filename"],
            "checksum sidecar target differs")
    return {"status": "PASS_PAPER7_V3_PAIRED_PUBLICATION", "content_commit": COMMIT,
            "paper_doi": PAPER_DOI, "software_doi": SOFTWARE_DOI, "archive_members": members,
            "manifest_bound_inputs": 43, "lean_modules": 34, "tag": TAG,
            "remote_metadata_checked": check_remote or download, "public_deposits_downloaded": download,
            "proof_rebuild_performed": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archive", type=Path, default=ROOT / "output/releases" / ZIP_NAME)
    parser.add_argument("--check-remote", action="store_true")
    parser.add_argument("--download-deposits", action="store_true")
    args = parser.parse_args()
    print(json.dumps(verify(args.archive, check_remote=args.check_remote, download=args.download_deposits), indent=2))


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        print(f"FAIL Paper VII publication: {error}", file=sys.stderr)
        raise SystemExit(1)
