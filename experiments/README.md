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

| Paper | Experiment entry point | Scope |
|-------|------------------------|-------|
| I | [paper1/README.md](paper1/README.md) | block spectral census and arithmetic controls |
| II | [paper2/README.md](paper2/README.md) | registered sectors and direct transport |
| III | [paper3/README.md](paper3/README.md) | support graph versus projected composition |
| IV | [paper4/README.md](paper4/README.md) | fixed collision geometry and numerical registration |
| V | [paper5/README.md](paper5/README.md) | support, products, words, commutators, and Lie depth |
| VI | [paper6/README.md](paper6/README.md) | linearized commutativity/normality and point registrations |
| VII | [paper7/README.md](paper7/README.md) | incidence geometry, rank protection, and finite Lie atlas |
| VIII | [paper8/README.md](paper8/README.md) | static theorem layer; illustrative realizations only, with no computational claim dependency |
| IX | [paper9/README.md](paper9/README.md) | observable-deformation diagnostics |
| X | [paper10/README.md](paper10/README.md) | capability-aware admission and Registry evidence |
| XI | [paper11/README.md](paper11/README.md) | wall records, taxonomy, and boundary audits |
| XII | [paper12/README.md](paper12/README.md) | SOFRS v2 assembly, validation receipts, and diagnostic probes |
| XIII | [paper13/README.md](paper13/README.md) | Audit Profiles, aligned comparison, 28-record SOFAUDIT migration, and a separate native-v2 GridWorld factual audit |
| XIV | [paper14/README.md](paper14/README.md) | 29-object SOFAction workbench, closed predicate replay, bounded candidate dispositions, and validation receipts |
| XV | [paper15/README.md](paper15/README.md) | artifact and claim map for the five revision-interface propositions; no computational evidence claim |
| XVI | [paper16/README.md](paper16/README.md) | source-addressed MaleCNS route audits, signed dynamics, observation visibility, and deterministic coarse-state closure tests |
| XVII | [paper17/00_START_HERE.md](paper17/00_START_HERE.md) | finite post-transient factorization, exact cohort audits, and effective-drive boundary |
| XVIII | [paper18/README.md](paper18/README.md) | published research-report evidence index for exact unit-source profile refinement and the MaleCNS census; downstream [DOI anchor](../docs/release-anchors/paper18-v1.0.json) |
| XX | [paper20/README.md](paper20/README.md) | carrier census, all-depth theorem controls, image--kernel audit, and local closure receipt |
| XXI | [paper21/README.md](paper21/README.md) | arbitrary-depth route semantics, fixed-field transfer automata, finite-field profiles, Lean closure, and replay receipts |
| XXII | [paper22/README.md](paper22/README.md) | rational fixed-deficit closure, anchored Farey certificates, Catalan-Fibonacci controls, and a separate [Lean follow-up](paper22/lean/README.md) |
| XXIII | [paper23/README.md](paper23/README.md) | pair-hitting and packing-area replay, marked-kernel corridor audits, binary clean exhaustion, and limited Lean closure |
| XXIV | [paper24/README.md](paper24/README.md) | free-signature Lean core plus exact unseen-scope and cyclic-relation hostile fixtures |
| XXV | [paper25/README.md](paper25/README.md) | exact transport and perturbation controls, bounded numerical diagnostics, hostile information-refinement witnesses, and supplementary semantic-lift evidence |
| XXVI | [paper26/README.md](paper26/README.md) | pair-chain replay, Cerny and rare-run family records, float64 spectral observations, sharp waiting-envelope controls, and limited Lean closure |
| XXVII | [paper27/README.md](paper27/README.md) | fixed-scope entry-section classification, source-addressed completion relations, symbolic elimination, and local release-closure verification |
| XXVIII | [paper28/README.md](paper28/README.md) | finite mechanism quotient audits, exact credit composition, five fixed-scope return surfaces, reduced-cover certificates, and canonical alignment |
| XXIX | [paper29/README.md](paper29/README.md) | canonical raw rank-five first-exit replay, partial Lean implication spine, and paper-owned release-closure validation |
| XXX | [paper30/README.md](paper30/README.md) | general-defect return-group replay, partial Lean implication spine, and paper-owned release-closure validation |
| XXXI | [paper31/README.md](paper31/README.md) | branch-normalized partial-return replay, normalizer hostile controls, partial Lean spine, and paper-owned release-closure validation |
| XXXII | [paper32/README.md](paper32/README.md) | affine and arbitrary-permutation five-token replay, multi-lane hostile controls, and paper-owned release-closure validation |
| XXXIII | [paper33/README.md](paper33/README.md) | source-addressed incidence replay, full-stabilizer hostile controls, capacity-obstruction Lean spine, and paper-owned release-closure validation |
| XXXIV | [paper34/README.md](paper34/README.md) | survivor-incidence replay, one-lane dihedral controls, partial Lean implication spine, and paper-owned release-closure validation |
| XXXV | [paper35/README.md](paper35/README.md) | six-point order-phase replay, partial Lean theorem spine, versioned inheritance gate, and paper-owned release-closure validation |
| XXXVI | [paper36/README.md](paper36/README.md) | signed lane-exit control for two finite domains and paper-owned release-closure validation |
| XXXVII | [paper37/README.md](paper37/README.md) | bounded ordinary-lane permutation controls, partial Lean spine, and paper-owned release-closure validation |
| XXXVIII | [paper38/README.md](paper38/README.md) | bounded return-layer controls, partial Lean spine, and paper-owned release-closure validation |
| XXXIX | [paper39/README.md](paper39/README.md) | bounded three-model consumer replay, partial Lean spine, and paper-owned release-closure validation |
| XL | [paper40/README.md](paper40/README.md) | finite generated-domain checks, exact source snapshot, rejection-witness replay, and paper-owned release-closure validation |
| XLV v2.0 | [published archive navigation](../tools/release/paper45_v2/README.md) | unified Lean proof closure, exact rank radii and near-extremal controls; separate PDF and code deposits bound by the [publication record](../docs/release-anchors/paper45-v2.0-publication.json) |
| XLVIII | [paper48/README.md](paper48/README.md) | complete-log composition, contextual quotient, exact count and distinguishing depth; fixed Lean import closure and finite controls; PDF publication bound by the [post-release anchor](../docs/release-anchors/paper48-v1.0.json) |
| XLIX | [published archive navigation](../tools/release/paper49_lean/README.md) | generic Euclidean geometry, actual-model dimension bounds and finite controls; separate paper and code records bound by the [publication anchor](../docs/release-anchors/paper49-v1.0-publication.json) |

Paper XLV v2.0's [fixed candidate package](paper45/README.md) retains its
pre-publication status text. Its published archive navigation records the
later paper and software DOIs without changing the manifest, proof inputs,
retained receipts or standalone ZIP. `FORMALIZATION_MAP.v2.md` remains the
version-specific proof entry point; the older map describes v1.0.

Paper XLIX's [fixed candidate package](paper49/README.md) retains its
pre-publication status text. The downstream navigation identifies the
separate published PDF and code/Lean ZIP without changing those frozen
inputs or substituting the combined integration ZIP for the code deposit.
Use the [current reproduction commands](../tools/release/paper49_lean/README.md#reproduction),
which keep fresh Lean receipts outside the frozen evidence inventory.

Paper XLVIII's tagged package retains its accurate pre-publication candidate
status. Publication is recorded by the downstream anchor, without changing
its frozen source, validator or replay receipts. The paper DOI deposits only
the reader PDF; the Lean and finite controls remain tagged Git evidence.

## Unnumbered Preprint Companions

| Preprint | Replay entry | Scope |
|----------|--------------|-------|
| [hal-05837829v1](https://hal.science/hal-05837829v1) | [registered_absorption_chains/README.md](registered_absorption_chains/README.md) | independent raw-action BFS for `n=2..7`; bounded consistency only, separate from the HAL manuscript file set |

Where a paper-local README is not yet present, the owning manuscript and
script docstrings define the release-local scope. A future versioned reopening
should add the standard local README before changing artifact semantics.

Papers VIII--XIV retain their published or release-local terminology. Paper
XVI--XVII are independent computational studies, and Papers XX--XL form
separate mathematical lines; neither extends the protocol stack. Bare `R1`/`R2`/`D`,
ladder, repair, and wall labels in those artifacts must not be read as a
completed migration to the separate operator, routed-composition, full-word,
commutator, and Lie-depth branches. The frozen Paper X Registry v1 snapshot is
not backfilled during later migration.

## Unnumbered Mathematical Companions

| Companion | Entry | Role |
| --- | --- | --- |
| Fusion-log representation theory | [Reading draft](../papers/unnumbered/fusion_log_representation/README.md) / [finite controls](fusion_log_representation/README.md) | actual log/endpoint modules, prefix-observation towers, and Fourier multiplicities |

## Shared Diagnostics

| Directory | Role |
|-----------|------|
| [quantum/](quantum/) | quantum-gate and trajectory portability diagnostics |
| [cross_ref/](cross_ref/) | related-work positioning diagnostics |

These directories provide bounded comparisons and controls. They are not
standalone theorem sources.

## Unnumbered Mathematical Manuscripts

[Quotient Metric and Spectral Geometry](quotient_metric_spectral_geometry/README.md)
contains the selected public sources for QMSG-1, QMSG-2 and QMSG-3.
The two archived Lean companion DOIs identify software, not journal
publications or paper DOIs. The three manuscripts remain unnumbered;
their finite controls, independent proof snapshots and paper-only arguments
have separate scopes. The original exploratory research directories are
not imported into this public selection.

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
