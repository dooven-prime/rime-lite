# Paper XLIX: Dynamical Dimension Inflation

[Manuscript](../../papers/paper49/Paper%20XLIX.md) |
[Reader PDF](../../papers/paper49/paper49_arxiv.pdf) |
[Formalization map](FORMALIZATION_MAP.md)

## Scope

Local numbered candidate, version 1.0, 10 December 2026; not yet published.
The package separates reusable finite Euclidean geometry from its actual
circular-model adapters. It does not change the proof ownership of
[Paper XLVIII v1.0](https://doi.org/10.5281/zenodo.24826632) or the routing
and enumeration inputs of
[Paper XLV v1.0](https://doi.org/10.5281/zenodo.24187197).

The formalized contract consists of unit-ball code points and exact
nonexpansive marked right updates. The continuous-ball extensions, explicit
local construction and matching hybrid affine-margin construction are
proved in the manuscript, not claimed as Lean results. In particular,
the sharp affine upper bound is formalized; its matching lower construction
is not.

## Fixed Inputs

| Input | Identity |
| --- | --- |
| Actual model | XLVIII v1.0, commit `47894d37dd082e809287d72300c4bf79c53a456f` |
| Mirrored XLVIII sources | 90 Lean files and three package/toolchain files in `lean/upstream/paper48/` |
| XLIX sources | Ten generic modules, the root library and audit, and five actual-model adapters |
| Lean | `leanprover/lean4:v4.33.0`, compiler commit `d8b18978322de05a8f3dba51ef03cf5461676c17` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| External dependencies | Nine Git revisions in both Lake manifests; no sibling-worktree path dependency |
| Reader builder | Three unchanged helpers from commit `a4b693e8dce849a873d377987dd48032a104b4d5`, mirrored in `build_support/numbered_reader/` |
| Python | CPython 3.13; standard-library controls, test version in `requirements-tests.txt` |

[source-provenance.v1.json](source-provenance.v1.json) identifies 117
selected research/upstream inputs by path and SHA-256. The original
manuscript is an editorial baseline, not an unchanged-byte claim about the
numbered manuscript. Uncommitted research inputs have no invented Git
identity. Proof sources and copied controls remain byte-identical.
The package-local `.gitattributes` preserves their original line endings.

## Reproduction

Run from the repository root or the root of the extracted source ZIP.
Lean requires the declared compiler and the external dependencies in the
committed locks. Matching external dependency caches may be reused; their
use is not a network-cold rebuild of Mathlib. The replay builds this
package's sources and all five adapters, using temporary adapter outputs.

```sh
python -m pip install -r experiments/paper49/requirements-tests.txt
python -O -B experiments/paper49/validation/replay_controls.py
python -B experiments/paper49/validation/replay_lean.py --lake lake
python -B experiments/paper49/validation/build_reader.py
python -O -B experiments/paper49/validation/validate_candidate.py
python -B -m pytest -q -p no:cacheprovider experiments/paper49/tests
```

On Windows, `--lake` may be an absolute path; `RIME_LAKE_EXE` is also
supported. The reader requires Pandoc, XeLaTeX and BibTeX. It uses the
mirrored helpers, not the current shared build files. Cross-distribution
byte-identical TeX output is not asserted. Rebuilding may change the PDF
bytes; the retained reader is the one identified by its build receipt.

`validation/materialize_sources.py` records the initial extraction. It is
not needed for reproduction and refuses to overwrite an edited numbered
manuscript. Ordinary verification never refreshes expected hashes.

## Evidence and Packaging

- [Strict Lean replay](results/lean-replay.v1.json): 51 generic and 24
  actual-model axiom audits. Warnings fail the XLIX library and adapters;
  the unchanged upstream XLVIII build retains its original warning policy.
  Allowed transitive axioms are `propext`, `Classical.choice`, `Quot.sound`.
- [Finite controls](results/local-controls.v1.json): all 27, 220 and 2,025
  quotient states for `n=3,4,5`, local reconstruction and letter updates,
  swapped-fusion witnesses, and signed off-code fixtures through length
  seven. These are finite consistency checks, not all-parameter proofs.
- [Reader build](results/reader-build.v1.json): four named statements and
  four proof environments, fixed builder/source hashes, no overfull boxes,
  missing glyphs or unresolved references.
- [Candidate manifest](candidate-manifest.v1.json): the exact file set in
  `papers/paper49/` and `experiments/paper49/`, plus this paper's CI workflow.
  Shared checkout policies are not frozen as paper proof inputs; the
  workflow and every materialized paper-owned file remain byte-checked.
  Only the manifest itself,
  the fresh validation receipt, two declared Lake caches and Python/test
  cache directories are exempted. Other extra files fail validation.

Validation uses explicit exceptions, including under `python -O`, and
removes the previous run receipt before starting. A failed run cannot
leave a newly generated PASS receipt. After an intentional candidate edit,
refresh only the affected evidence, then run:

```sh
python -O -B experiments/paper49/validation/validate_candidate.py --write-manifest
python -B experiments/paper49/validation/package_candidate.py
```

The deterministic source ZIP contains the reader, bibliography, original
proof bytes, mirrored upstream inputs, fixed builder and reproduction
scripts. It excludes build caches and transient receipts. Packaging checks
every extracted member against the manifest, then runs the validator,
finite controls and regression tests from the independent extraction.
It does not claim a second Lean build unless that command is run there.
For strict Lean acceptance from the independent extraction, use
`package_candidate.py --lake lake`. An optional `--dependency-cache` selects
an existing external `.lake/packages` directory; every dependency revision
is checked, and no compiled output from the paper's own libraries is reused
in the extraction. The resulting extraction receipt records whether this
additional build was run.

## Candidate CI

[paper49-candidate.yml](../../.github/workflows/paper49-candidate.yml)
checks the retained reader bytes, recomputes finite controls, runs regression
tests and strictly builds the generic library plus all five actual adapters.
It shares only pinned external dependency caches between the two packages,
not compiled outputs of their own libraries. Mathlib downloads have bounded
retries. The unchanged XLVIII inputs retain their original warning policy.

Fresh proof and acceptance receipts are written under `RUNNER_TEMP` and
uploaded only after success. Acceptance compares all proof-input hashes,
75 audited declarations, strictness flags and dependency revisions with the
retained evidence, then binds the result to the checked-out candidate SHA
and GitHub run identity. No checked-in PASS receipt is uploaded as runner
evidence. CI verifies the retained PDF; it does not claim a new TeX build.

## Separate Publication Records

The paper PDF and code/Lean companion will have separate Zenodo records,
version identities and archive hashes, linked by related identifiers.
The companion archive will not duplicate the paper PDF. The combined
`candidate_source.zip` is an internal integration/reproduction package,
not the intended Zenodo upload. Neither a successful CI run nor a source
tag is itself a publication identity.
