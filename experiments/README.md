# Experiments

This directory contains deterministic validation, computational certificates,
bounded observations, and portability diagnostics for the RIME program.
Script-level roles, parameters, expected outputs, and claim boundaries belong
in the owning `experiments/paperN/README.md`.

This top-level page is only a routing and maintenance index.

## Directory Contract

New or version-reopened paper directories use:

```text
experiments/paperN/
|-- README.md       paper-local artifact and claim map
|-- validation/     current citable validation
|-- results/        generated records, observations, and run summaries
`-- archive/        retired experiments and historical provenance
```

Directories need not contain every subdirectory. Immutable releases may retain
older fixed paths until a versioned reopening.

Paper-facing computations write generated records under the owning
`results/` directory. They do not write public artifacts to repository-level
`data/`. Presentation renderers and manuscript images belong under
`figures/paperN/`.

## Paper Routing

| Paper | Owning entry | Topic |
|---|---|---|
| I | [paper1/README.md](paper1/README.md) | Exact canonical spectrum and full-walk lower bound |
| II | [paper2/README.md](paper2/README.md) | Exact joint sectors and direct transport |
| III | [paper3/README.md](paper3/README.md) | Support-graph and matrix-composition obstructions |
| IV | [paper4/README.md](paper4/README.md) | Collision geometry of joint spectra |
| V | [paper5/README.md](paper5/README.md) | Routed saturation, words, commutators and Lie depth |
| VI | [paper6/README.md](paper6/README.md) | Linearized spectral admissibility |
| VII | [paper7/README.md](paper7/README.md) | Incidence, rank protection and fixed-frame 2/9 law |
| VIII | [paper8/README.md](paper8/README.md) | Static sectorized observable objects |
| IX | [paper9/README.md](paper9/README.md) | Observable deformations |
| X | [paper10/README.md](paper10/README.md) | Capability-aware compilation and Registry evidence |
| XI | [paper11/README.md](paper11/README.md) | Typed wall morphology |
| XII | [paper12/README.md](paper12/README.md) | Realization-relative report protocol |
| XIII | [paper13/README.md](paper13/README.md) | Aligned sparse audit comparisons |
| XIV | [paper14/README.md](paper14/README.md) | Context and policy-relative candidate dispositions |
| XV | [paper15/README.md](paper15/README.md) | Evidence-bound revision and revalidation |
| XVI | [paper16/README.md](paper16/README.md) | MaleCNS structural and dynamic descent |
| XVII | [paper17/00_START_HERE.md](paper17/00_START_HERE.md) | Post-transient coarse factorization |
| XVIII | [paper18/README.md](paper18/README.md) | One-step predictive refinement |
| XIX | [paper19/](paper19/) | Transport coarse-graining and intertwining Gram defect |
| XX | [paper20/README.md](paper20/README.md) | All-depth carrier accessibility |
| XXI | [paper21/README.md](paper21/README.md) | Sharp finite-field stability and generic route counting |
| XXII | [paper22/README.md](paper22/README.md) | Farey classification, Catalan-Fibonacci envelopes and stabilization |
| XXIII | [paper23/README.md](paper23/README.md) | Pair hitting, corridors and Schreier waiting |
| XXIV | [paper24/README.md](paper24/README.md) | Finite typed-context descent |
| XXV | [paper25/README.md](paper25/README.md) | Aligned diagnostics and carrier-local perturbation |
| XXVI | [v2 companion](paper26/README.v2.md) | Sharp random absorption and Perron envelopes |
| XXVII | [paper27/README.md](paper27/README.md) | Entry sections, exact shortest fibers and faithful typed bridge |
| XXVIII | [paper28/README.md](paper28/README.md) | Finite mechanisms and recursive return |
| XXIX | [paper29/README.md](paper29/README.md) | Raw rank-five first-exit frontiers |
| XXX | [paper30/README.md](paper30/README.md) | General-defect return groups and orbit reduction |
| XXXI | [paper31/README.md](paper31/README.md) | Branch-normalized partial returns |
| XXXII | [paper32/README.md](paper32/README.md) | Lane geometry and one-lane dichotomy |
| XXXIII | [paper33/README.md](paper33/README.md) | Source-addressed stabilizer incidence |
| XXXIV | [paper34/README.md](paper34/README.md) | Terminal orientation and survivor incidence |
| XXXV | [paper35/README.md](paper35/README.md) | Order-phase survivor frontiers |
| XXXVI | [paper36/README.md](paper36/README.md) | Signed lane exits |
| XXXVII | [paper37/README.md](paper37/README.md) | Guarded lineage permutation groups |
| XXXVIII | [paper38/README.md](paper38/README.md) | Budgeted return layers |
| XXXIX | [paper39/README.md](paper39/README.md) | Event-anchored fusion ancestry |
| XL | [paper40/README.md](paper40/README.md) | Consumer-relative state sufficiency |
| XLI | [paper41/](paper41/) | Registered absorption chains |
| XLII | [paper42/](paper42/) | Proper-arc summaries |
| XLIII | [paper43/](paper43/) | Future-event minimal quotients |
| XLIV | [paper44/](paper44/) | Prefix-memory observers |
| XLV | [published archive navigation](../tools/release/paper45_v2/README.md) | Joint log-endpoint realizability and exact rank radii |
| XLVI | [paper46/](paper46/) | Guarded two-ring fusion and endpoint costs |
| XLVII | [paper47/](paper47/) | Global total history-cost premium |
| XLVIII | [paper48/README.md](paper48/README.md) | Complete-log quotient and distinguishing depth |
| XLIX | [published archive navigation](../tools/release/paper49_lean/README.md) | Euclidean dimension and affine margin |
| L | [paper50/](paper50/) | Factorial left factors and metric slack scales |

The owning README, formalization map and declared source closure govern
each computation. For published archive navigation and historical
candidate-state wording, see the [release anchors](../docs/release-anchors/README.md).
The topic column is not a claim that all results are formally verified.

## Unnumbered Preprint Companions

See the [unnumbered manuscript index](../papers/unnumbered/README.md)
for the reading copies, source snapshots and publication status.

| Research package | Replay entry |
|---|---|
| Registered absorption chains | [registered_absorption_chains/](registered_absorption_chains/) |
| Proper-arc summaries | [proper_arc_registered_summaries/](proper_arc_registered_summaries/) |
| Future-event quotients | [future_event_minimal_quotient/](future_event_minimal_quotient/) |
| Fusion-log compression | [fusion_log_compression/](fusion_log_compression/) |
| QMSG-1--3 | [quotient_metric_spectral_geometry/README.md](quotient_metric_spectral_geometry/README.md) |
| Farey bad-prime depth | [farey_bad_prime_depth/README.md](farey_bad_prime_depth/README.md) |
| Fusion-log representation | [fusion_log_representation/README.md](fusion_log_representation/README.md) |
| Endogenous incidence profiles | [exact replay](exploratory/structural_functionals/incidence_profiles/README.md) |
| Bounded RGT history controls | [rgt_bounded_history_certificates/](rgt_bounded_history_certificates/) |

Historical controls and separate software archives retain their own
scope. Paper evidence is never inferred from directory placement.

## Shared Diagnostics

| Directory | Role |
|-----------|------|
| [quantum/](quantum/) | quantum-gate and trajectory portability diagnostics |
| [cross_ref/](cross_ref/) | related-work positioning diagnostics |

These directories provide bounded comparisons and controls. They are not
standalone theorem sources.

## Exploratory Research

Public research-program packages are indexed separately at
[exploratory/README.md](exploratory/README.md). They are not part of the paper
evidence map above, do not enter the public SOF Registry by directory
placement, and may be cited by a paper only through an explicit
source-addressed promotion record.

## Cached Observations

Long deterministic computations may store a versioned
`*.observation.json` under the owning paper's `results/` directory through
`experiments.observation`. An observation records parameters, runtime
provenance, Git state, claim scope, limitations, and declared source hashes.

Check a cached record from the repository root with:

```bash
python -m experiments.observation path/to/result.observation.json --root .
```

A current hash check can avoid unnecessary recomputation during drafting. It
does not replace the executable certificate or the final release run.

## Maintenance Rules

- Run commands from the repository root unless the paper-local README states
  otherwise.
- Keep randomness deterministic and record the seed.
- Treat absolute support tolerances and observable scaling as part of the
  declared realization.
- Keep `validation/`, `results/`, and `archive/` roles separate.
- Do not cite archived scripts as current claim support.
- Do not infer theorem status from a cached result, figure, or passing
  numerical residual.
- Keep operator, routed-product, full-word, commutator, and Lie-depth outputs
  typed separately.

Repository-wide regression tests use:

```bash
python tests/run_all_tests.py
```

The owning paper README remains the source for any additional slow,
environment-specific, or release-validation command.
