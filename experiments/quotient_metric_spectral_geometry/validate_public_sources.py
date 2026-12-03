"""Validate the QMSG public selection and its exact archived proof identities."""

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys


BASE = Path(__file__).resolve().parent
ROOT = BASE.parents[1]
MANIFEST = BASE / "public-sources.v1.json"
ARCHIVE_INDEX = "docs/release-anchors/qmsg-lean-companions-v1.json"
OWNED_ROOTS = (
    "experiments/quotient_metric_spectral_geometry",
    "papers/unnumbered/quotient_metric_spectral_geometry",
    "papers/unnumbered/finite_heisenberg_geodesic_multiplicities",
    "papers/unnumbered/symmetry_reduced_moment_reconstruction",
)
OWNED_FILES = (
    ARCHIVE_INDEX, "papers/unnumbered/.gitattributes",
    ".github/workflows/qmsg-public-sources.yml",
)
STANDARD_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
PINNED_ARCHIVES = {
    "QMSG-2": ("10.5281/zenodo.24768146", 36, 18,
               "c2dcf3507e4c3fa0df5882e2db8dba3e3bdb5dc4117e2a6378bb3ac4b20cad22",
               "b72eea6bf77c5ee7d13083bddd6ffc19b8e46cd843cc3907ff45a96e5a0b9bec"),
    "QMSG-3": ("10.5281/zenodo.24770024", 43, 78,
               "a37aa979807668467cb10a78f9700ddb0e4e1a67b31f43bba2c07e4eb731265a",
               "f2a8fa2258fd7eb2e88ed57efe548ba15b24bde5d9b22c7bb45d2808ccb90b41"),
}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe_relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and "\\" not in name
            and ":" not in name, f"unsafe relative path: {name}")
    return path


def selected_paths(root):
    result = set(OWNED_FILES)
    manifest_path = MANIFEST.relative_to(ROOT).as_posix()
    for name in OWNED_ROOTS:
        for directory, directories, files in os.walk(root / name):
            directories[:] = [d for d in directories if d not in {".lake", "__pycache__"}]
            for filename in files:
                path = Path(directory) / filename
                relative = path.relative_to(root).as_posix()
                if relative != manifest_path:
                    require(not path.is_symlink(), f"linked source input: {relative}")
                    result.add(relative)
    return sorted(result)


def verify_inventory(root, manifest):
    expected = manifest["sha256"]
    actual = selected_paths(root)
    require(set(expected) == set(actual), "public input file-set drift")
    for name in actual:
        safe_relative(name)
        require(digest((root / name).read_bytes()) == expected[name], f"public input digest drift: {name}")


def verify_archives(root):
    index = json.loads((root / ARCHIVE_INDEX).read_text(encoding="utf-8"))
    records = index["records"]
    require(len(records) == 2 and {r["work"] for r in records} == set(PINNED_ARCHIVES),
            "archive index identity drift")
    for record in records:
        label = record["work"]
        doi, count, declarations, zip_hash, manifest_hash = PINNED_ARCHIVES[label]
        require((record["doi"], record["bound_inputs"], record["audited_declarations"],
                 record["zip_sha256"], record["manifest_sha256"]) ==
                (doi, count, declarations, zip_hash, manifest_hash), f"archive pin drift: {label}")
        require(record["resource_type"] == "software" and record["paper_doi"] is None,
                "software archive promoted to a paper deposit")
        directory = root / safe_relative(record["source_directory"])
        manifest_name = record["manifest"]
        safe_relative(manifest_name)
        raw = (directory / manifest_name).read_bytes()
        require(digest(raw) == manifest_hash, f"deposited manifest drift: {label}")
        frozen = json.loads(raw)
        hashes = frozen["inputs"]["sha256"]
        require(len(hashes) == count, f"deposited input inventory drift: {label}")
        for name in hashes:
            safe_relative(name)
        if label == "QMSG-2":
            projection = {name: directory / name for name in hashes}
            repository_files = set(hashes) | {manifest_name, "README.md"}
        else:
            projection = {name: directory / name for name in hashes
                          if name.startswith("lean/") or name == "LICENSE"}
            paper_root = OWNED_ROOTS[-1]
            shared = {"paper/MANUSCRIPT.md": paper_root + "/MANUSCRIPT.md",
                      "paper/references.bib": paper_root + "/references.bib"}
            require(record["shared_manuscript"] == shared["paper/MANUSCRIPT.md"] and
                    record["shared_bibliography"] == shared["paper/references.bib"],
                    "shared manuscript path drift")
            projection.update({name: root / path for name, path in shared.items()})
            omitted = {"README.md", "FORMALIZATION_MAP.md", "replay_qmsg3.py",
                       "test_replay.py", "paper/LICENSE"}
            require(set(record["archive_only_inputs"]) == omitted and
                    set(hashes) - set(projection) == omitted, "archive-only inventory drift")
            repository_files = {name for name in projection if not name.startswith("paper/")}
            repository_files |= {manifest_name, "README.md", "FORMALIZATION_MAP.md"}
        actual = set()
        for current, directories, files in os.walk(directory):
            directories[:] = [d for d in directories if d not in {".lake", "__pycache__"}]
            actual.update((Path(current) / f).relative_to(directory).as_posix() for f in files)
        require(actual == repository_files, f"repository source-view file-set drift: {label}")
        for name, path in projection.items():
            require(digest(path.read_bytes()) == hashes[name], f"frozen source projection drift: {label}/{name}")
        inventories = [frozen["axioms"]] if label == "QMSG-2" else list(frozen["audits"].values())
        rows = [name for inventory in inventories for name in inventory]
        require(len(rows) == declarations and len(set(rows)) == declarations,
                f"frozen declaration inventory drift: {label}")
        require(all(set(axioms) <= STANDARD_AXIOMS for inventory in inventories
                    for axioms in inventory.values()), f"nonstandard frozen axiom: {label}")


def verify_report_sources(root):
    controls = root / "experiments/quotient_metric_spectral_geometry/controls"
    generators = {"arithmetic-v1.json": "arithmetic.py", "marked-fourier-counts-v1.json": "marked_fourier_counts.py"}
    reports = sorted((controls / "results").glob("*.json"))
    require(len(reports) == 5, "retained report inventory drift")
    for path in reports:
        record = json.loads(path.read_text(encoding="utf-8"))
        hashes = record.get("source_sha256")
        if not isinstance(hashes, dict):
            require(path.name in generators, f"missing source inventory: {path.name}")
            hashes = {generators[path.name]: record.get("generator_source_sha256", hashes)}
        require(bool(hashes), f"empty source inventory: {path.name}")
        for name, expected in hashes.items():
            safe_relative(name)
            require(digest((controls / name).read_bytes()) == expected,
                    f"retained report source drift: {path.name}/{name}")


def run(command, cwd):
    subprocess.run(command, cwd=cwd, check=True)


def lean_replay(root, lake, label, qmsg1_expected):
    lean = root / f"experiments/quotient_metric_spectral_geometry/companions/{label}/lean"
    command = [lake, "--no-cache"]
    lock = json.loads((lean / "lake-manifest.json").read_text(encoding="utf-8"))
    version = subprocess.check_output([*command, "env", "lean", "--version"], cwd=lean, encoding="utf-8")
    require("version 4.33.0," in version, f"unexpected {label} Lean toolchain")
    def check_dependencies():
        for dep in lock["packages"]:
            path = lean / lock["packagesDir"] / dep["name"]
            git = ["git", "-C", str(path)]
            rev = subprocess.check_output([*git, "rev-parse", "HEAD"], encoding="utf-8").strip()
            dirty = subprocess.check_output([*git, "status", "--porcelain", "--untracked-files=all"], encoding="utf-8").strip()
            require(rev == dep["rev"] and not dirty, f"{label} dependency drift: {dep['name']}")
    if label == "qmsg1":
        expected = {"QMSG.QMSG1Audit": {name: None for name in qmsg1_expected}}
    else:
        frozen = json.loads((lean.parent / "qmsg3-proof-freeze.v1.json").read_text(encoding="utf-8"))
        expected = frozen["audits"]
    check_dependencies()
    run([*command, "build", *expected], lean)
    check_dependencies()
    total = 0
    for target, recorded in expected.items():
        path = Path(*target.split(".")).with_suffix(".lean")
        source = (lean / path).read_text(encoding="utf-8")
        names = re.findall(r"^#print axioms (\S+)\s*$", source, re.M)
        require(names == list(recorded), f"selected declaration drift: {target}")
        output = subprocess.check_output([*command, "env", "lean", path.as_posix()], cwd=lean, encoding="utf-8")
        rows = re.findall(r"^'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)\s*$", output, re.M)
        require([name for name, _ in rows] == names, f"audit output inventory drift: {target}")
        for name, axioms in rows:
            actual = {a.strip() for a in axioms.split(",") if a.strip()}
            require(actual <= STANDARD_AXIOMS, f"nonstandard axiom: {name}")
            if recorded[name] is not None:
                require(actual == set(recorded[name]), f"archived axiom-set drift: {name}")
        total += len(rows)
    require(total == (41 if label == "qmsg1" else 78), "audit count drift")
    print(f"PASS {label}: {total} selected declarations; pinned dependencies and axiom sets.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--finite", action="store_true")
    parser.add_argument("--lean-qmsg1", action="store_true")
    parser.add_argument("--lean-qmsg3", action="store_true")
    parser.add_argument("--lake", default="lake")
    args = parser.parse_args()
    manifest = json.loads(MANIFEST.read_text(encoding="utf-8"))
    verify_inventory(ROOT, manifest)
    verify_archives(ROOT)
    verify_report_sources(ROOT)
    if args.finite:
        run([sys.executable, "-O", "-B", "-m", "unittest", "discover", "-s", str(BASE),
             "-p", "test_public_sources.py", "-v"], ROOT)
        for path in (BASE / "controls", BASE / "controls/sl2_tower"):
            run([sys.executable, "-B", "-m", "unittest", "discover", "-s", str(path), "-p", "test_*.py"], ROOT)
    if args.lean_qmsg1:
        lean_replay(ROOT, args.lake, "qmsg1", manifest["qmsg1_audit"])
    if args.lean_qmsg3:
        lean_replay(ROOT, args.lake, "qmsg3", manifest["qmsg1_audit"])
    verify_inventory(ROOT, manifest)
    print(f"PASS QMSG public sources: {len(manifest['sha256'])} input files; two pinned archive source views.")


if __name__ == "__main__":
    try:
        main()
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"FAIL QMSG public sources: {error}", file=sys.stderr)
        sys.exit(1)
