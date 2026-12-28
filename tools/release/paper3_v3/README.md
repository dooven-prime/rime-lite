# Paper III v3.0: Published Paper and Lean Companion

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 3.0 | [10.5281/zenodo.25516456](https://doi.org/10.5281/zenodo.25516456) |
| Lean/software companion | 3.0 | [10.5281/zenodo.25703249](https://doi.org/10.5281/zenodo.25703249) |

The annotated content tag
[`paper3-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0)
fixes accepted commit `15529e0cd8e848d13dde339bd7bfd032eba37e4d`.
The [paired publication anchor](../../../docs/release-anchors/paper3-v3.0-publication.json)
binds that source to both downloaded deposits and their reciprocal
supplement relations. The paper record contains only
`paper3_v3_arxiv.pdf`; the software record contains the separate source ZIP
and its checksum sidecar. The earlier
[PDF-only anchor](../../../docs/release-anchors/paper3-v3.0.json), paper
deposit, content tag, and frozen candidate remain unchanged in scope.

The deposited PDF has 283,957 bytes and SHA-256
`02bc83bf0b44b0d726cf70c6a5140bf64a4ab524320801f22482b435b3e8e726`.
The [proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0/experiments/paper3)
remain independently accessible at the fixed Git tag. This page and the
anchor are downstream publication metadata, outside the frozen candidate.

## Accepted Evidence

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/51011325732)
passed the 60-file candidate check, the package regression tests, the two
isolated numerical controls, the strict four-library Lean build, and all 63
declared axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. Detailed runner logs and replay receipts remain
in the Actions artifact; none is a member of the PDF deposit.

The tagged Lean closure keeps the published Paper I and Paper II v3
dependencies and the four Paper III modules. Exact composition obstructions
and the disjoint-support distance census have the scope stated in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper3-v3.0/experiments/paper3/FORMALIZATION_MAP.v3.md).
The retained composition observation remains a computational certificate,
not a Lean declaration. Pinned external dependency caches were reused; no
network-cold Mathlib rebuild or Linux PDF rebuild is claimed.

## Reproduction

Use a Git checkout containing the content tag and its historical source
objects. Install the declared Lean toolchain and locked dependencies as
described in the tagged companion README, then run from the repository root:

```sh
python -O -B experiments/paper3/validation/release_v3.py verify
python -B -m unittest discover -s experiments/paper3/tests -v
python -m pip install -r experiments/paper3/requirements-ci.v3.txt
python -O -B experiments/paper3/validation/replay_v3_numerics.py
python -O -B experiments/paper3/validation/replay_v3_lean.py --serial --lake lake
```

Fresh results go under `output/`, separate from retained evidence. Verify
the published PDF and tagged evidence with the existing anchor tool:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper3-v3.0.json --check-remote
```

## Separate Lean Archive

The [archive README](ARCHIVE_README.md) describes the software-only package.
The [published software record](https://zenodo.org/records/25703249)
provides the immutable ZIP and checksum sidecar.
The packager materializes `LICENSE` from the fixed content tag using the
deposited CRLF bytes and verifies their SHA-256, independently of worktree
line endings and `core.autocrlf`.
It contains 29 unchanged Lean files and three locked configuration files,
with the formalization map, MIT license, replay entry and versioned
provenance. It excludes paper files, numerical controls, compiled proof
outputs, external dependency caches and hosted CI receipts.

The source ZIP has 39 members, with a manifest binding 38 inputs. Its
SHA-256 is
`24bb51f77477da05f888a6c41762ba59ae30a6d2fe1a892c9a560aef31d2f85c`.
Independent local extraction rebuilt all 29 Lean files without a prior
project build cache and passed the four-library strict build and 63-target
audit with zero warnings. The archive checks pass 16 regression tests,
including complete Paper II/III ZIP reproduction for LF, CRLF, modified,
and absent worktree license files.
Matching locked external dependency caches were reused; this was not a
network-cold Mathlib rebuild. Fresh receipts and logs remain outside the ZIP.

Generate the deterministic archive and verify its extracted inputs:

```sh
python -O -B tools/release/paper3_v3/package_companion.py
python -O -B -m unittest discover -s tools/release/paper3_v3/tests -v
```

To rebuild the extracted sources as part of packaging, add `--lake lake`.
The archive and replay scripts require Python 3.12 or later.
An existing matching external packages directory can be passed with
`--dependency-cache /path/to/.lake/packages`; all its locked revisions and
source cleanliness are checked before and after replay. Otherwise install
the locked dependencies in the extracted archive as described in its
README. The replay builds all local modules serially and checks all 63
declared axiom reports with warnings as errors.

The output ZIP, checksum, extraction receipt and fresh replay logs are
written under `output/releases/`. The companion's generated manifests
exist inside the ZIP, not as new files in the frozen `experiments/paper3/`
candidate. Runtime receipts never become manifest-bound source inputs.
Upload fields and related identifiers are in
[ZENODO_COMPANION_METADATA.md](ZENODO_COMPANION_METADATA.md). Frozen
pre-publication wording in the ZIP, including its then-unassigned software
DOI, describes packaging time. Its later publication identity is recorded
here and in the paired anchor, without changing the ZIP.

Check the published pair and downloaded source closure independently:

```sh
python -O -B tools/release/paper3_v3/publication.py --check-remote
```

Candidate and intake status text at the content tag records the state at
freeze; it is not rewritten after publication. Earlier paper versions and
consumers retain their own inputs and claim boundaries. The
[independent Paper III v2.0 record](https://doi.org/10.5281/zenodo.21583070)
and [first combined Papers I--III record](https://doi.org/10.5281/zenodo.21108197)
remain separately identified.
