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
|-- lean/           proof sources and audit entry points, where provided
`-- archive/        retired experiments and historical provenance
```

Directories need not contain every subdirectory. Immutable releases may retain
older fixed paths until a versioned reopening.

Paper-facing computations write generated records under the owning
`results/` directory. They do not write public artifacts to repository-level
`data/`. Presentation renderers and manuscript images belong under
`figures/paperN/`.

## Paper Routing

| Papers | Owning reproduction entries |
|---|---|
| I–VII | [I](paper1/README.md) · [II](paper2/README.md) · [III](paper3/README.md) · [IV](paper4/README.md) · [V](paper5/README.md) · [VI](paper6/README.md) · [VII](paper7/README.md) |
| VIII–XV | [VIII](paper8/README.md) · [IX](paper9/README.md) · [X](paper10/README.md) · [XI](paper11/README.md) · [XII](paper12/README.md) · [XIII](paper13/README.md) · [XIV](paper14/README.md) · [XV](paper15/README.md) |
| XVI–XIX | [XVI](paper16/README.md) · [XVII](paper17/00_START_HERE.md) · [XVIII](paper18/README.md) · [XIX](../tools/release/paper19_v1/README.md) |
| XX–XXV | [XX](paper20/README.md) · [XXI](paper21/README.md) · [XXII](paper22/README.md) · [XXIII](paper23/README.md) · [XXIV](paper24/README.md) · [XXV](paper25/README.md) |
| XXVI–XXIX | [XXVI](paper26/README.v2.md) · [XXVII](paper27/README.v2.md) · [XXVIII](paper28/README.md) · [XXIX](paper29/README.md) |
| XXX–XXXVIII | [XXX](paper30/README.md) · [XXXI](paper31/README.md) · [XXXII](paper32/README.md) · [XXXIII](paper33/README.md) · [XXXIV](paper34/README.md) · [XXXV](paper35/README.md) · [XXXVI](paper36/README.md) · [XXXVII](paper37/README.md) · [XXXVIII](paper38/README.md) |
| XXXIX–XLIV | [XXXIX](paper39/README.md) · [XL](paper40/README.md) · [XLI](paper41/README.md) · [XLII](paper42/README.md) · [XLIII](paper43/README.md) · [XLIV](paper44/README.md) |
| XLV–L | [XLV](../tools/release/paper45_v2/README.md) · [XLVI](paper46/README.md) · [XLVII](paper47/README.md) · [XLVIII](paper48/README.md) · [XLIX](../tools/release/paper49_lean/README.md) · [L](paper50/README.md) |

The paper-local formalization map identifies which statements have Lean
declarations; the owning closure specifies what is replayed. The paper,
finite controls and any separate software deposit may have different
coverage. Use [release anchors](../docs/release-anchors/README.md) for
publication byte identity, not to infer proof coverage.

The [Paper XVI v1.0 reproduction guide](../REPRODUCE.md) is specific to
that release's historical materialization audit.

<a name="unnumbered-mathematical-companions"></a>
<a name="unnumbered-mathematical-manuscripts"></a>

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

Use the [repository verification commands](../README.md#reproducibility)
for shared checks. The owning paper README lists any additional slow,
environment-specific, or release-validation command.
