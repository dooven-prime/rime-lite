# Paper II v3.0: Published Archive Navigation

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper | 3.0 | [10.5281/zenodo.25483122](https://doi.org/10.5281/zenodo.25483122) |
| Lean/software companion | 3.0 | [10.5281/zenodo.25548781](https://doi.org/10.5281/zenodo.25548781) |

The annotated content tag
[`paper2-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper2-v3.0)
fixes accepted commit `c09b83d97ac8f21b0ab7e681f99cad98e2fcfede`.
The [paired publication anchor](../../../docs/release-anchors/paper2-v3.0-publication.json)
binds that source to the downloaded deposit bytes and reciprocal supplement
relations. This navigation and anchor are downstream metadata, outside the
frozen candidate closure.

The paper record contains only `paper2_v3_arxiv.pdf`. The software record
contains `Paper_II_v3.0_Lean_Companion.zip` and its checksum sidecar, without
paper files, compiled project outputs or external dependency caches.
The packager materializes `LICENSE` from the fixed content tag using the
deposited CRLF bytes and verifies their SHA-256. It does not read the
worktree license or depend on `core.autocrlf`.
The ZIP has 37 members, including 24 Lean files and a manifest binding 36
inputs. Its SHA-256 is
`906905d63c874d641acda2d2405a634723487c97f34d32344a79ee5338fc215a`.
The deposited PDF has 241,977 bytes and SHA-256
`c7aa4dee569d45f2d40adb6b2552353761fbf3d2642414fa55d965130ba1dad9`.

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/50778124010)
passed the 67-file candidate check, 24 regression tests, the exact rational
EP calculation, the strict three-library Lean build, and all 81 declared
axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. That hosted run verified the tagged Git checkout;
it did not package the later Lean ZIP. Independent local extraction of the
deposited ZIP rebuilt the same 24 Lean files and passed the 81 audits with
zero warnings. Pinned external dependency caches were reused; no
network-cold Mathlib rebuild or Linux PDF rebuild is claimed. Hosted
receipts are not ZIP members.

The 24 Lean files comprise eight Paper II files and 16 byte-identical Paper I
v3.0 dependencies. Exact projectors, direct support and the two support
censuses have the scope stated in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper2-v3.0/experiments/paper2/FORMALIZATION_MAP.v3.md).
The separate EP decomposition check uses exact rational arithmetic, not a
Lean declaration. Reported floating-point norms remain numerical controls.

## Reproduction

From the extracted software archive root, install the declared toolchain and
fetch the pinned external dependencies as described in its `README.md`.
Then run:

```sh
python -O -B experiments/paper2/validation/replay_companion_v3.py --verify-only
python -O -B experiments/paper2/validation/replay_companion_v3.py --lake lake
python -O -B experiments/paper2/validation/replay_companion_v3.py --verify-only
```

In a Git checkout containing the tag, verify the candidate and publication
independently:

```sh
python -O -B experiments/paper2/validation/release_v3.py verify
python -m pip install -r experiments/paper2/requirements-controls.v3.txt
python -O -B experiments/paper2/validation/check_ep_algebra_v3.py
python -O -B experiments/paper2/validation/replay_v3_lean.py --lake lake
python -O -B experiments/paper2/validation/release_v3.py verify
python -O -B tools/release/paper2_v3/publication.py --check-remote
```

Fresh receipts go under `output/`, outside retained evidence. Frozen
preparation and candidate wording remains the historical state at content
freeze; it is not rewritten to imply that publication preceded CI. The
existing paper and experiment READMEs at the tag are source records; this
page is the current publication entry.

The [PDF publication anchor](../../../docs/release-anchors/paper2-v3.0.json)
continues to bind the original paper deposit. Earlier paper versions and
consumers retain their own inputs and claim boundaries. The
[independent Paper II v2.0 record](https://doi.org/10.5281/zenodo.21581072)
and [first combined Papers I--III record](https://doi.org/10.5281/zenodo.21108197)
remain separately identified.
