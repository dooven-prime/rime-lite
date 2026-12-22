# Paper III computational support

## Version 3 Reader and Source Package

The v3 manuscript directly replaces `papers/paper3/Paper III.md`. This
preparation uses the latest local research manuscript and four Paper III
modules, including the linear-map interface and complete disjoint-pair
census added after the original archive. The current reading copy is
[`paper3_v3_arxiv.pdf`](../../papers/paper3/paper3_v3_arxiv.pdf);
[`paper3_v2_arxiv.pdf`](../../papers/paper3/paper3_v2_arxiv.pdf) retains the
inherited reader bytes.

The Lean source closure is local to `lean/`. Its dependency direction is
Paper I v3 -> Paper II v3 (`Paper2.Interface`) -> Paper III. The 23 upstream
modules retain the published content from `paper1-v3.0` and `paper2-v3.0`.
The former Paper IV development bridge is not used, and no sibling checkout
is needed. Compiler and Mathlib revisions remain locked.

Reader construction and Lean acceptance are separate. An earlier local
attempt stopped in `Paper3.RubikObstructions` after kernel reduction of
`Paper2.anyBlockEdge` exhausted memory, including a single-thread retry.
The census proofs now rewrite that predicate to Paper II's certified
canonical edge table before `decide +kernel`. The official local serial
replay then completed on this machine: strict build and 63 axiom audits,
with runtime receipt `output/paper3-v3/lean-replay.run.json`. That receipt
is local runtime evidence. It is not runner acceptance, and it does not
change the candidate status. No release acceptance is claimed for this
preparation.

- [Source manifest](source-manifest.v3.json): original archive, newer local
  inputs, published owners, adaptations, and unchanged legacy evidence.
- [Formalization map](FORMALIZATION_MAP.v3.md): four Paper III modules and
  the 63 requested declaration audits.
- [Version notes](RELEASE_NOTES.v3.md): mathematical scope and intake boundary.

Run from the repository root with Python 3.12 or newer:

```sh
python -O -B experiments/paper3/validation/validate_sources_v3.py
python -B -m unittest discover -s experiments/paper3/tests -p test_source_intake_v3.py
python -B experiments/paper3/validation/replay_v3_lean.py --serial --lake lake
```

The source check does not require a private archive or research directory.
Optional `--check-archive FILE` and `--check-research DIRECTORY` accept original
author inputs supplied at invocation; `--check-editorial-baseline` checks the
editable prose baseline. No private input directory is embedded in the manifest.
The replay requires the pinned external dependencies to be installed first;
matching compiled dependency caches may be reused. It builds the package's
own source closure with warnings as errors and audits all 63 declarations.
Runtime logs and receipts go under `output/paper3-v3/`, separate from retained
evidence. Serial mode builds local modules in import order; the package also
limits single-file elaboration to one thread. This does not claim a
network-cold rebuild of Mathlib or release acceptance. CI and publication
identity remain separate from this local reading copy.

## Reading Copy

```sh
python -B experiments/paper3/validation/build_v3_reader.py
```

The paper-local profile uses the same shared `papers/tex` builder,
postprocessor, 22 mm margins, and numbered `plainurl` bibliography as
Papers I and II v3. The reader build checks all fourteen named statements,
six explicit proof blocks, references, and overflow, and writes its receipt
under `output/paper3-v3/reader-build.run.json`. It does not assess Lean acceptance.

The reader pass condenses revision and scope commentary, retains the
numbered results, and adds a direct neighbor-layer argument for the finite
distance census and an explicit proof of Proposition 5.1. Computational
enumeration confirms classes of sizes 5, 4, 2, and 2 and six unoriented
distance-two routes. The body distinguishes singular-value data from the
subspace directions needed by the image--kernel criterion.

## Candidate CI

The [candidate manifest](candidate-manifest.v3.json) binds the paper-owned
source set, PDF, retained reader receipt, and workflow. Shared TeX inputs
and numerical runtime sources have fixed historical Git owners rather than
current hashes of mutable global files. There is no retained local Lean
PASS record: a local runtime replay receipt and fresh runner acceptance
have different identities.

```sh
python -O -B experiments/paper3/validation/release_v3.py verify
python -O -B -m unittest discover -s experiments/paper3/tests -v
python -m pip install -r experiments/paper3/requirements-ci.v3.txt
python -O -B experiments/paper3/validation/replay_v3_numerics.py
```

The workflow installs the pinned numerical dependencies, runs the two
controls in an isolated source snapshot with assertions enabled, and builds
all four Lean libraries serially with warnings as errors. A fresh 63-target
axiom audit, source and log bindings, and the runner's exact checkout SHA
are required before writing `output/paper3-ci/acceptance.run.json`. CI does
not rebuild the reader PDF or produce a Lean ZIP. Failed runs may upload
diagnostic logs, but not a PASS receipt.

## Retained v2 Certificate

Run from the repository root:

```text
python experiments/paper3/validation/composition_obstruction.py --result output/paper3-v3/composition-obstruction.run.json
python experiments/paper3/validation/transport_regression_v3.py
```

A successful run writes a new runtime observation, separate from the retained
v2 file `results/composition_obstruction.observation.json`. Check the new
observation against its explicitly declared source files with:

```text
python experiments/paper3/validation/composition_obstruction.py --result output/paper3-v3/composition-obstruction.run.json --check-result
```

The check returns nonzero when the artifact is malformed, missing, or stale.
The retained v2 observation belongs to its historical source fingerprints;
checking it against current runtime sources reports stale inputs. It is not
rebound or overwritten. A fresh current-code run reproduces the reported
registration residuals, sector census, and five composition comparisons.
Use `--no-write-result` for a full audit that does not update the observation.
The JSON artifact is a cached human/AI observation layer with runtime, Git,
parameter, and source-hash provenance. It is not an independent proof and
does not replace a clean full rerun for release validation.

The certificate first audits the QH sector registration: pairwise operator
commutation, projector validity, completeness, joint invariance,
physical-block diagonality, and the nine-sector dimension census over declared
clustering tolerances. It then distinguishes two-step paths in the direct
support graph from nonzero projected products

```text
Q_i rho(g2) Q_k rho(g1) Q_j.
```

For the five canonical graph-only triples, both adjacent factors are nonzero
and every projected product over the 18 x 18 ordered generator pairs is
machine-zero.

The v3 package owns `validation/transport_regression_v3.py`, copied from the
shared `tests/test_transport.py` at the recorded Git commit. It adjusts the
repository-root lookup and uses explicit failures rather than optimizable
assertions. The original shared file, numerical control, and saved v2
observation remain unchanged. CI binds and executes the package-owned copy.

## Retired v1 Sources

The withdrawn T7 scripts and their generator-family test have been removed
from the current tree. They remain available in the
[historical Git snapshot](https://github.com/dooven-prime/rime-lite/tree/ef2dedd33be762f8def49a4bee187c1a4424a927/experiments/paper3/archive).
`retired_legacy_inputs` records their original hashes and commit. Historical
CCS mentions of these paths refer to that snapshot, not current v3 inputs.

`figures/paper3/render.py` consumes that frozen observation through its
declared release-byte closure. Rendering does not replace the full audit or
change the observation's evidence status.

The v2 numerical control and saved results are retained; historical releases
keep their own source snapshots.
