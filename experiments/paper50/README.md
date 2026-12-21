# Paper L Companion: Composable Witness Geometry

This is the paper-owned preparation entry for Paper L, *Composable Witness
Geometry*. The manuscript is maintained separately in `papers/paper50/`
of the [repository](https://github.com/dooven-prime/rime-lite).
This package separates the current
manuscript, independent finite control, and Lean sources from the exploratory
directory. No source in that directory or any published upstream package is
changed. This entry is not a frozen publication or proof-acceptance record.

## Mathematical Scope

The paper keeps two contracts separate:

- Deterministic left-action factors separating two fixed terminal outputs
  have factorially many attained terminal states. The associated one-hot
  dimension bound is not a bound for arbitrary Euclidean representations.
- Exact multiplication on code points with metric slack has attained
  unit-ball dimension minima. The draft gives finite bounds, the uniform
  logarithmic slack scale, polynomial/subexponential thresholds, and
  stability and retention results under their stated gap assumptions.

The [formalization map](FORMALIZATION_MAP.md) preserves the correspondence
and restrictions from the current draft. It does not replace a fresh
kernel build. The unrestricted exact joint growth, matching first-drop
scale and superexponentially small slack regime retain their stated scope.

The reader's zero-slack improvement (4a), doubled exponential constant in
Section 5, and critical-gap equality (8) are supplied by three additional
modules: `ZeroSlackComparisonRank`, `CriticalOrthoplex`, and
`ActualGrid/ActualRefinements`. They extend the original estimates without
changing their mathematical statements.

## Layout

```text
controls/check_factorial_contexts.py  unchanged independent raw-letter executor
results/factorial-contexts.v1.json   bounded n=4,5,6 result
lean/ComposableWitnessGeometry/     reusable geometry and comparison-grid tools
lean/ActualGrid/                    circular-history adapters
lean/upstream/paper48/              v1 owner with recorded lint-only backports
lean/upstream/paper49/              selected exact paper49-v1.0 source bytes
source-manifest.v1.json             extraction and upstream provenance
validation/                        source and bounded-control checks
```

Earlier manuscript versions, exploratory proof notes and internal audit
documents stay at their research origin. Their omitted-file hashes are
recorded rather than copied into the paper directory. The reading copy uses
a paper-owned `references-v1.bib` and the shared numbered-paper build path.

## Lean

The two original library targets remain `ComposableWitnessGeometry` and
`ActualGrid`. The frozen XLIX `ActualComparisonGrid` adapter is exposed
from its vendored source directory. Lean 4.33.0 and the nine external Git
dependency revisions remain pinned to the original Mathlib lock.

The mathematical upstream owners remain `paper48-v1.0` and `paper49-v1.0`.
The duplicate XLVIII tree inside XLIX is omitted. The manifest records
both original XLVIII Git hashes and the lint-only backport for 24 shared
files from XLV v2.0 commit `87861777a9fab135b2b9a8a8e2f5cceed2aa899d`.
Those repairs remove 99 inherited warnings without importing XLV v2's
rank-radius or near-extremal results. No linter is disabled, and no
historical tag or original package is changed. Other inherited sources
retain their exact published bytes. The two local aggregation modules add
imports for the three new files; original Paper L theorem sources remain
unchanged.

After obtaining the declared toolchain and pinned external dependencies,
build from `experiments/paper50/lean/` with:

```sh
lake --no-cache --wfail build
```

The original warning-as-error flags apply to the two Paper L libraries.
The complete replay also builds every retained XLVIII source module and all
five XLIX adapters with Lake's `--wfail` gate, then checks every declared
Paper L axiom target in a fresh invocation. Its default runtime receipt
is outside retained evidence:

```sh
python -B experiments/paper50/validation/replay_lean.py --lake lake --threads 2
```

Build logs and the passing receipt, if produced, are under
`output/paper50-v1/lean/`. A failed replay does not leave a stale PASS
receipt. Matching external Mathlib caches may be reused; this is not a
network-cold rebuild of Mathlib. The runtime thread limit avoids excessive
parallel memory use on Windows and is not a change to the proofs.

The local replay on 21 December 2026 passed with zero warnings across all
retained author-source targets, 120 Paper L declaration audits, and the
51-declaration XLIX audit. Only `propext`, `Classical.choice`, and
`Quot.sound` occurred in these axiom sets. The runtime receipt is
`output/paper50-v1/lean/lean-replay.run.json`; this local verification does
not assign a publication identity or freeze the package.

## Source and Finite Checks

From the repository root:

```sh
python -O -B experiments/paper50/validation/validate_sources.py --replay-controls
python -O -B -m unittest discover -s experiments/paper50/tests -v
```

The validator checks source bytes, tagged dependency identities, local
import closure and the bounded result. It never refreshes expected hashes
or retained results. The raw control uses only the Python standard library
and raises explicit exceptions; optimized Python does not disable its gates.
Its three finite cases are consistency checks, not all-parameter proofs.

The [source manifest](source-manifest.v1.json) distinguishes uncommitted
research inputs from exact upstream Git objects. The research checkout's
observed HEAD is context only, not an invented source commit. This manifest
is extraction provenance rather than a publication manifest.
Its `manuscript_origin` preserves the original draft hash and the first
extraction identity; it does not freeze the editable numbered manuscript.
Current reader inputs and PDF bytes are recorded separately by
`validation/build_reader.py` under `output/paper50-v1/`.
The manifest's `extraction_build` and `extraction_axiom_audit` fields record
the initial extraction state, not the result of a later kernel replay.

## Candidate and Archives

The separate `candidate-manifest.v1.json` closes the owned manuscript,
proof and control sources, retained build evidence, fixed reader-builder
snapshot, and CI workflow. Validation does not refresh hashes. Root
`.gitattributes` and floating shared build scripts are not frozen inputs;
package-local attributes preserve the bound source bytes on checkout.

```sh
python -O -B experiments/paper50/validation/validate_candidate.py --check-git
python -O -B experiments/paper50/validation/package_companion.py
```

The Lean companion ZIP contains proof and control sources, retained proof
evidence, the declaration map, and replay instructions. It excludes the
entire `papers/` tree and all reader-only build scripts, templates,
bibliography, profiles, tests, and receipts. Those remain in GitHub, not
the Lean archive. Compiled author outputs and external dependency caches
are also excluded. From the root of its independent extraction:

```sh
python -O -B experiments/paper50/validation/validate_candidate.py --source-archive
python -O -B experiments/paper50/validation/validate_sources.py --source-archive --replay-controls
python -O -B -m unittest discover -s experiments/paper50/tests -v
python -O -B experiments/paper50/validation/replay_lean.py --source-archive --lake lake --threads 2
```

All fresh receipts stay under `output/`; none overwrite retained evidence
under `results/`. The source-archive mode omits Git-object and paper/reader
checks, not proof source hashes or external dependency revision checks.
The candidate manifest explicitly lists the reader exclusions and retains
the separate PDF's SHA-256. CI checks the complete manuscript and proof
candidate using the full Git history.

The proposed content tag is `paper50-v1.0`. Remote CI acceptance, tag
creation and the paper/companion Zenodo identities remain separate release
steps; none is inferred from the passing local receipts.
