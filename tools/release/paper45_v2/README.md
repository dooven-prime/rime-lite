# Paper XLV v2.0: Published Archive Navigation

| Record | Fixed version | DOI |
| --- | --- | --- |
| Reader paper | 2.0 | [10.5281/zenodo.25091749](https://doi.org/10.5281/zenodo.25091749) |
| Lean/software companion | 2.0 | [10.5281/zenodo.25092527](https://doi.org/10.5281/zenodo.25092527) |

The paper record deposits `paper45_v2_arxiv.pdf` only. The software record
deposits `Paper_XLV_v2.0_Companion.zip` and its SHA-256 sidecar, without
`papers/`, the PDF or compiled project outputs. Both records publish
reciprocal supplement relations. The [publication record](../../../docs/release-anchors/paper45-v2.0-publication.json)
binds their downloaded bytes to the accepted source commit
[`87861777a9fab135b2b9a8a8e2f5cceed2aa899d`](https://github.com/dooven-prime/rime-lite/tree/87861777a9fab135b2b9a8a8e2f5cceed2aa899d).
No `paper45-v2.0` release tag has been created yet.

The ZIP has 181 members, including 158 Lean files and a manifest binding 180
inputs. Its SHA-256 is
`0a4796e875e832361fa5691bf1893e5b1b90d0e5c0b9a8169acf18ff8b57c06d`.
The version-specific proof entry point is
[FORMALIZATION_MAP.v2.md](../../../experiments/paper45/FORMALIZATION_MAP.v2.md).
Corollaries 10.1 and 10.2 are paper deductions, not dedicated exported Lean
declarations.

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/48789948968)
rebuilt this source commit on Linux and passed all 484 declared axiom audits
with zero warnings. Its independently assembled ZIP matches the deposited
ZIP. The hosted receipts remain GitHub Actions evidence, not members of the
software archive. Pinned external dependency caches were reused; this is not
a network-cold Mathlib rebuild.

## Reproduction

From the extracted ZIP root, follow its `README.md` for dependency setup,
then run:

```sh
python -O -B experiments/paper45/validation/verify_v2_companion.py
python -O -B experiments/paper45/validation/replay_v2_controls.py
python -O -B experiments/paper45/validation/replay_v2_lean.py --lake lake
python -O -B experiments/paper45/validation/verify_v2_companion.py
```

Fresh receipts go under `output/paper45-v2/`, outside the retained evidence.
The [frozen package README](../../../experiments/paper45/README.md) supplies
the additional Git-checkout validation and tests. Its pre-publication text
and null publication fields record the state at content freeze; this later
navigation does not rewrite them or require rebuilding the PDF or ZIP.

## Earlier Versions

The [v1.0 paper](https://doi.org/10.5281/zenodo.24187197) remains fixed at
[`paper45-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper45-v1.0).
The software v2.0 continues the [M5 v1.0](https://doi.org/10.5281/zenodo.24123627)
version series, with concept DOI `10.5281/zenodo.24123626`. It cites
[M4-B v1.0](https://doi.org/10.5281/zenodo.23976349) through `isDerivedFrom`;
that earlier record retains its separate identity and scope. The historical
`FORMALIZATION_MAP.md` is not the v2 proof entry point.
