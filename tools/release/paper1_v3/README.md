# Paper I v3.0: Published Archive Navigation

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper | 3.0 | [10.5281/zenodo.25369020](https://doi.org/10.5281/zenodo.25369020) |
| Lean/software companion | 3.0 | [10.5281/zenodo.25369364](https://doi.org/10.5281/zenodo.25369364) |

The annotated content tag
[`paper1-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper1-v3.0)
fixes accepted commit `e12eabe6f1bd44ce534cd6d93b5cf4ba156a5c13`.
The [paired publication anchor](../../../docs/release-anchors/paper1-v3.0-publication.json)
binds that source to the downloaded deposit bytes and reciprocal supplement
relations. This navigation and anchor are downstream metadata, outside the
frozen candidate closure.

The paper record contains only `paper1_v3_arxiv.pdf`. The software record
contains `Paper_I_v3.0_Lean_Companion.zip` and its checksum sidecar, without
paper files, compiled project outputs or external dependency caches.
The ZIP has 37 members, including 17 Lean files and a manifest binding 36
inputs. Its SHA-256 is
`8554d4c3bb1065ba077409978c4f576f1ec23960cafc5eb6e99c599a3523ee82`.

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/50231044066)
passed 25 rejection/isolation tests, six inherited numerical controls, and
48 declared axiom audits with zero warnings. The Lean sources were rebuilt
from an independent ZIP extraction; the runner ZIP matches the deposited
ZIP byte for byte. Pinned external dependency caches were reused, not a
network-cold Mathlib rebuild. Hosted receipts are not ZIP members.

## Reproduction

From the extracted software archive root, install the declared toolchain and
fetch the pinned external dependencies as described in its `README.md`.
Then run:

```sh
python -O -B experiments/paper1/validation/release_v3.py verify-source
python -O -B experiments/paper1/validation/replay_v3_lean.py --lake lake
python -O -B experiments/paper1/validation/release_v3.py verify-source
```

Fresh receipts go under `output/`, outside retained evidence. The exact
scope is recorded in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper1-v3.0/experiments/paper1/FORMALIZATION_MAP.v3.md).
The conditional arithmetic criteria retain their paper proofs; numerical
projector residuals and broken-face field recognition remain numerical.
No matching full-group upper bound is claimed.

In a Git checkout containing the tag, verify the publication independently:

```sh
python -O -B tools/release/paper1_v3/publication.py --check-remote
```

Frozen preparation and candidate wording remains the historical state at
content freeze; it is not rewritten to imply that publication preceded CI.
The existing paper and experiment READMEs at the tag are source records;
this page is the current publication entry.

## Earlier Versions

The [first combined Papers I--III and CCS record](https://doi.org/10.5281/zenodo.21108197)
and [independent Paper I v2.0](https://doi.org/10.5281/zenodo.21571403)
retain their separate identities. The byte-preserved earlier reading copies
are also retained at the content tag. Earlier consumer papers do not
silently inherit the v3.0 proof scope or a later numerical implementation.
