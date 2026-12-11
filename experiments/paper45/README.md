# Paper XLV v2 Companion

This is the local, unpublished v2 review candidate for
[History-Preserving Quadratic Normal Forms for Circular Coalescence](../../papers/paper45/Paper%20XLV.md).
It retains the arbitrary-start realization and counting results, and adds
singleton-start exact rank radii, unique maximizing joint objects,
endpoint-word uniqueness and near-extremal classification and counting.

The v2 entry point is [FORMALIZATION_MAP.v2.md](FORMALIZATION_MAP.v2.md). It and the
[machine-readable claim map](claim-map.v2.json) distinguish dedicated Lean
results from the paper consequences in Corollaries 10.1 and 10.2.

The [v2 release notes](RELEASE_NOTES.v2.md) describe the five mathematical
additions. The reader PDF and source companion are prepared for separate
Zenodo records; a source archive does not serve as a publication of the PDF.

## Proof Workspace

`lean/` contains all required project libraries in one workspace. It has
no local path dependency on an exploratory directory or another checkout.
The M4/M5 and registered-chain mirrors come from `paper48-v1.0`; the All-R
mirror comes from `paper45-v1.0`. New `FusionLogEn` sources are selected
research inputs, with no invented Git commit. The
[source provenance](source-provenance.v2.json) binds original and adapted
bytes separately. Warning cleanup retains earlier instance hypotheses
through explicit compatibility binders; original owner files are not edited.

Lean is pinned to 4.33.0 and Mathlib to
`db584cd6d46c92f209a44c0f1c829460d327499d`. The nine external dependencies
are Git-locked. Their compiled caches may be reused; local project sources
are built here. This does not claim a network-cold rebuild of Mathlib.

## Reproduction

Run from the repository root:

```sh
python -O -B experiments/paper45/validation/validate_v2_candidate.py
python -O -B experiments/paper45/validation/replay_v2_controls.py
python -O -B experiments/paper45/validation/replay_v2_lean.py --lake lake
python -O -B -m unittest discover -s experiments/paper45/tests -p 'test_v2*.py' -v
python -B experiments/paper45/validation/build_v2_reader.py
```

The source-only archive is prepared as a separate deliverable:

```sh
python -O -B experiments/paper45/validation/package_v2_companion.py
```

Its extraction entry point is `verify_v2_companion.py`, not the repository's
full candidate gate. The archive's root README gives the standalone commands.
The v2 manifest explicitly declares `FORMALIZATION_MAP.v2.md` as the new
entry point; `FORMALIZATION_MAP.md` remains a v1 historical file.

For a fresh dependency installation, run `lake exe cache get` from
`experiments/paper45/lean/` first. A supplied matching dependency cache is
also supported by Lake's normal `.lake/packages` layout. No project `.olean`
files are shipped as proof inputs.

The Lean replay treats warnings as errors and checks all 484 declared axiom
targets under the source-declared linter configuration. The allowed axiom
set is `propext`, `Classical.choice`, and `Quot.sound`.

Fresh receipts and logs default to `output/paper45-v2/`, outside the owned
source and retained-evidence inventories. A `--receipt` override inside the
repository must remain under `output/`. Retained `results/*.v2.json` records
are never overwritten by reproduction commands.

## Finite Controls

The raw-letter BFS covers all joint objects for `n=3..6`, with independent
atom-by-atom transition checks. It verifies total counts, every rank radius
and its unique maximizing object, endpoint distance and shortest-word count,
the first three distance layers, the weighted and geometric bounds, and
the minimum-log quotient radius. These are bounded checks, not replacements
for the all-parameter proofs.

The v1 controls are mirrored byte-identically into `controls/`, with retained
results in `results/`. Their original paths, tag, commit and hashes are fixed
by [control-provenance.v2.json](control-provenance.v2.json). The v2 replay and
source archive need no neighboring project directory. They reproduce the
65,992 arbitrary-start objects and earlier mathematical checks. Their
subprocesses explicitly disable optimization so inherited assertions remain
active, even when the outer v2 gate is invoked with `python -O`.

The source archive excludes `papers/`, the PDF and the reader-build receipt.
It retains manuscript, bibliography and PDF hashes in the companion manifest
to identify the separate paper without making it a proof-replay dependency.

## Candidate and CI

`candidate-manifest.v2.json` binds the complete owned file set, both workflow
entry points, the reader, statement map and all substantive control sources.
Only the declared Lake cache and Python/test caches are exempt. Refreshing
an unpublished candidate is an explicit maintenance operation, not part of
any verification command.

The [v2 workflow](../../.github/workflows/paper45-v2-candidate.yml) checks
candidate bytes and rejection controls, recomputes the finite graphs, builds
the local proof closure and records fresh runner-bound evidence. It uploads
only receipts from a successful runner, never committed PASS records.
Adding this workflow is not a claim that remote CI has already run.

## Version 1.0

The [published v1.0](https://doi.org/10.5281/zenodo.24187197), its
[`paper45-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper45-v1.0)
content tag, and its [release anchor](../../docs/release-anchors/paper45-v1.0.json)
remain separate. The v1 manifest and validators retained in this directory
describe that historical version and are replayed from its tag by the
historical CI. The public v1 proof owners under `fusion_log_compression/`
are unchanged. The v2 source snapshot, reader and local evidence have no
v2 DOI or public release identity yet.
