"""Verify the published Paper III v3 PDF and separate Lean archive against its tag."""

from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import subprocess
import sys
import time
from http.client import IncompleteRead
from urllib.error import HTTPError
from urllib.parse import quote
from urllib.request import Request, urlopen
import zipfile


ROOT = Path(__file__).resolve().parents[3]
SOURCE = "15529e0cd8e848d13dde339bd7bfd032eba37e4d"
TAG = "paper3-v3.0"
PACKAGE = "experiments/paper3"
ANCHOR = ROOT / "docs/release-anchors/paper3-v3.0-publication.json"
COMPANION = f"{PACKAGE}/companion-manifest.v3.json"
PROVENANCE = f"{PACKAGE}/companion-provenance.v3.json"
TAGGED_MANIFEST = f"{PACKAGE}/source-manifest.v3.json"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def frozen(path):
    return git("show", f"refs/tags/{TAG}:{path}")


def check_source(anchor):
    require(anchor["schema"] == "rime.paired-paper-lean-publication-anchor.v1"
            and anchor["paper_id"] == "PAPER3" and anchor["release_version"] == "3.0"
            and anchor["anchor_role"] == "DOWNSTREAM_PUBLICATION_METADATA"
            and anchor["content_commit"] == SOURCE, "wrong publication identity")
    tag = anchor["release_tag"]
    require(tag["name"] == TAG and git("cat-file", "-t", f"refs/tags/{TAG}").strip() == b"tag",
            "release tag is not the declared annotated tag")
    require(git("rev-parse", f"refs/tags/{TAG}").decode().strip() == tag["tag_object_sha"],
            "release tag object differs")
    require(git("rev-parse", f"refs/tags/{TAG}^{{commit}}").decode().strip() == tag["commit"] == SOURCE,
            "release tag does not resolve to the accepted content")
    declaration = anchor["candidate_manifest"]
    data = frozen(declaration["path"])
    require(sha(data) == declaration["sha256"], "candidate manifest identity differs")
    candidate = json.loads(data)
    require(len(candidate["files"]) == declaration["bound_files"] == 60
            and candidate["status"] == declaration["historical_status"]
            and candidate["publication_package"] == {
                "kind": "PDF_ONLY", "pdf": "papers/paper3/paper3_v3_arxiv.pdf", "lean_archive": False},
            "candidate scope differs")
    for name, expected in candidate["files"].items():
        require(sha(frozen(name)) == expected and sha((ROOT / name).read_bytes()) == expected,
                f"frozen source drift: {name}")
    for item in anchor["paper"]["deposited_files"]:
        require(candidate["files"][item["source_path"]] == item["sha256"], "paper/source binding differs")
    require(anchor["accepted_ci"]["source_commit"] == SOURCE and
            anchor["accepted_ci"]["audited_declarations"] == 63 and
            anchor["accepted_ci"]["warning_count"] == 0 and
            anchor["accepted_ci"]["ci_archive_matches_deposited_zip"] is False,
            "CI source or scope differs")
    return candidate


def check_archive(data, anchor, candidate):
    declaration = anchor["companion"]
    require(len(data) == declaration["deposited_files"][0]["bytes"] and
            sha(data) == declaration["deposited_files"][0]["sha256"], "archive bytes differ")
    with zipfile.ZipFile(io.BytesIO(data)) as archive:
        names = archive.namelist()
        require(len(names) == len(set(names)) == declaration["archive_members"] == 39,
                "archive member count differs")
        for name in names:
            path = PurePosixPath(name)
            require(not path.is_absolute() and ".." not in path.parts and ":" not in name
                    and "\\" not in name, f"unsafe archive path: {name}")
            require(not name.startswith("papers/") and path.suffix.lower() not in
                    {".pdf", ".olean", ".ilean"} and ".lake" not in path.parts,
                    f"paper/cache file bundled in the Lean archive: {name}")
        require(TAGGED_MANIFEST not in names and PROVENANCE in names, "companion provenance inventory differs")
        manifest_path = declaration["source_manifest_path"]
        manifest_bytes = archive.read(manifest_path)
        require(sha(manifest_bytes) == declaration["source_manifest_sha256"], "companion manifest differs")
        manifest = json.loads(manifest_bytes)
        require(set(names) == set(manifest["files"]) | {manifest_path} and
                len(manifest["files"]) == declaration["bound_files"] == 38 and
                sum(name.endswith(".lean") for name in names) == declaration["lean_source_files"] == 29,
                "source archive inventory differs")
        provenance = json.loads(archive.read(PROVENANCE))
        require(manifest["schema"] == "rime.paper3.lean-companion.v3"
                and manifest["source_commit"] == provenance["source_commit"] == SOURCE
                and manifest["source_tag"] == provenance["source_tag"] == TAG,
                "companion source identity differs")
        require(provenance["schema"] == "rime.paper3.lean-companion-provenance.v3"
                and provenance["tagged_git_manifest"]["included"] is False
                and provenance["tagged_git_manifest"]["sha256"] == candidate["files"][TAGGED_MANIFEST]
                and "path" not in provenance["archive_origin"]
                and len(provenance["lean"]["audit_targets"]) == 63
                and provenance["lean"]["audit_targets"] ==
                    json.loads(frozen(TAGGED_MANIFEST))["lean"]["audit_targets"],
                "companion provenance differs")
        for name, expected in manifest["files"].items():
            payload = archive.read(name)
            require(sha(payload) == expected, f"archive digest drift: {name}")
            if name in candidate["files"]:
                require(payload == frozen(name) and expected == candidate["files"][name],
                        f"archive source drift: {name}")
            if not name.endswith(".py"):
                text = payload.decode("utf-8")
                require("E:\\Downloads" not in text and "E:/Downloads" not in text
                        and "PycharmProjects" not in text,
                        f"local filesystem path in archive member: {name}")
        require(manifest["separate_paper"]["included"] is False and
                manifest["separate_paper"]["pdf_sha256"] == anchor["paper"]["deposited_files"][0]["sha256"] and
                manifest["separate_paper"]["doi"] == anchor["paper"]["doi"],
                "separate paper identity differs")
        require(manifest["provenance_entrypoint"] == declaration["provenance_path"] == PROVENANCE,
                "companion provenance entrypoint differs")


def read_url(url, *, headers=None):
    for attempt in range(3):
        try:
            request = Request(url, headers={"User-Agent": "rime-lite-publication-verifier/1.0", **(headers or {})})
            with urlopen(request, timeout=30) as response:
                return response.read()
        except HTTPError as error:
            if error.code == 403 or attempt == 2:
                raise
        except (OSError, IncompleteRead):
            if attempt == 2:
                raise
        time.sleep(2 * (attempt + 1))


def download(record, item):
    try:
        return read_url(item["links"].get("content") or item["links"]["self"])
    except HTTPError as error:
        if error.code != 403:
            raise
    key = quote(item["key"], safe="")
    metadata = json.loads(read_url(f"https://zenodo.org/api/records/{record['id']}/files/{key}"))
    require(all(metadata.get(k) == item.get(k) for k in ("key", "size", "checksum")),
            "bucket fallback file identity differs")
    return read_url(f"https://zenodo.org/api/files/{metadata['bucket_id']}/{key}",
                    headers={"Range": f"bytes=0-{item['size']-1}"})


def check_remote(anchor, candidate):
    records = {}
    deposited = {}
    for role in ("paper", "companion"):
        declared = anchor[role]
        record = json.loads(read_url(f"https://zenodo.org/api/records/{declared['record_id']}"))
        records[role] = record
        metadata = record["metadata"]
        resource = metadata["resource_type"]
        resource_type = resource["type"] + ("-" + resource["subtype"] if "subtype" in resource else "")
        require(record["status"] == "published" and record["doi"] == declared["doi"] and
                metadata["version"] == declared["version"] and
                metadata["publication_date"] == declared["publication_date"] and
                resource_type == declared["resource_type"] and metadata["license"]["id"] == declared["license"],
                f"published {role} metadata differs")
        require({item["key"] for item in record["files"]} ==
                {item["filename"] for item in declared["deposited_files"]}, "deposited file-set differs")
        for row in declared["deposited_files"]:
            item = next(item for item in record["files"] if item["key"] == row["filename"])
            require(item["size"] == row["bytes"] and item["checksum"] == row["zenodo_checksum"],
                    "published file metadata differs")
            data = download(record, item)
            require(len(data) == row["bytes"] and sha(data) == row["sha256"],
                    f"published bytes differ: {row['filename']}")
            deposited[row["filename"]] = data
    for role, relation, target in (("paper", "isSupplementedBy", "companion"),
                                  ("companion", "isSupplementTo", "paper")):
        require(any(row.get("relation") == relation and row.get("identifier") == anchor[target]["doi"]
                    for row in records[role]["metadata"].get("related_identifiers", [])),
                "reciprocal supplement relation is missing")
    require(any(row.get("relation") == "isDerivedFrom" and
                row.get("identifier") ==
                f"https://github.com/dooven-prime/rime-lite/tree/{TAG}"
                for row in records["companion"]["metadata"].get("related_identifiers", [])),
            "companion derived-from relation is missing")
    rows = anchor["companion"]["deposited_files"]
    require(deposited[rows[1]["filename"]].decode("ascii").strip() ==
            f"{rows[0]['sha256']}  {rows[0]['filename']}", "checksum sidecar differs")
    check_archive(deposited[rows[0]["filename"]], anchor, candidate)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check-remote", action="store_true")
    parser.add_argument("--archive", type=Path)
    args = parser.parse_args()
    anchor = json.loads(ANCHOR.read_bytes())
    candidate = check_source(anchor)
    if args.check_remote:
        check_remote(anchor, candidate)
        print("PASS Paper III v3: tagged source, both public deposits, ZIP closure and reciprocal relations")
    elif args.archive:
        check_archive(args.archive.read_bytes(), anchor, candidate)
        print("PASS Paper III v3: tagged source and separate local Lean archive")
    else:
        print("PASS Paper III v3: tagged source identity; remote deposits were not rechecked")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError, zipfile.BadZipFile) as error:
        raise SystemExit(f"FAIL Paper III v3 publication: {error}")
