# RIME Public Documentation

This directory contains the public explanatory and reference documents for the
RIME program. It complements the paper manuscripts but does not replace their
theorems, hypotheses, claim status, or computational artifacts.

Current publication identities are maintained in the root
[Public Release table](../README.md#public-release); earlier editions in
[History](../HISTORY.md#historical-publication-identities), and deposited-byte
bindings in [Release anchors](release-anchors/README.md).

## Start Here

| Reader goal | Document |
|-------------|----------|
| Read a concise research overview | [overview.md](overview.md) |
| Browse independent notes and historical preprints | [Unnumbered manuscripts](../papers/unnumbered/README.md) |
| Understand the full paper architecture and typed interfaces | [PROGRAM_MAP.md](PROGRAM_MAP.md) |
| Compare circular-action observation, cost and consumer-sufficiency interfaces | [Observation, History, and Cost Interfaces](LAYER_INTERFACES_AND_NON_IMPLICATIONS.md) |
| Trace Papers I--VII interfaces and promotion limits | [PRE_SOF_INTERFACE_MAP.md](PRE_SOF_INTERFACE_MAP.md) |
| Check controlled cross-paper terminology | [PROGRAM_VOCABULARY.md](PROGRAM_VOCABULARY.md) |
| See which paper owns each object and claim | [PAPER_SCOPE.md](PAPER_SCOPE.md) |
| Understand why Rubik is used as a finite laboratory | [PROGRAM_PHILOSOPHY.md](PROGRAM_PHILOSOPHY.md) |
| Audit a proposed cross-type claim strengthening | [PROMOTION_AUDIT.md](PROMOTION_AUDIT.md) |

## Foundational References

| Document | Role |
|----------|------|
| [CORE_INVARIANTS.md](CORE_INVARIANTS.md) | stable Rubik calibration data and numerical boundaries |
| [conventions.md](conventions.md) | coordinates, move encoding, composition conventions, and tolerances |

## SOF Companions

| Document | Role |
|----------|------|
| [SOF_OBJECTS.md](SOF_OBJECTS.md) | static Sectorized Observable Framework object layer |
| [SOF_DEFORMATIONS.md](SOF_DEFORMATIONS.md) | deformation geometry, trajectories, and wall diagnostics |
| [SOF_REGISTRY.md](SOF_REGISTRY.md) | Registry evidence architecture and cross-species routing |
| [SOF_APPLICATIONS.md](SOF_APPLICATIONS.md) | application admission, sparse capability declaration, and adapter routing |
| [SOF_PROTOCOL_STACK.md](SOF_PROTOCOL_STACK.md) | compiler-to-report-to-audit-to-interpretation contracts and authority boundaries |

The companion documents explain the public SOF arc. They do not silently
promote release-local `R1`/`R2`/`D` terminology into a universal ladder.
Operator support, routed composition, full-word support, commutator support,
and Lie depth remain typed separately.

## Reproducibility and Contracts

| Resource | Role |
|----------|------|
| [experiments/README.md](../experiments/README.md) | paper-owned scripts, result artifacts, and claim boundaries |
| [figures/README.md](../figures/README.md) | presentation renderers and manuscript image assets |
| [schemas/README.md](../schemas/README.md) | published compiler, SOFRS, SOFAUDIT, SOFAction, and Registry contracts |
| [registry/](../registry/) | immutable Registry releases and the separately versioned v2.1 candidate |
| [release-snapshots/](../release-snapshots/) | exact-byte historical inputs used by version-aware validators |
| [tools/README.md](../tools/README.md) | read-only snapshot, evidence-graph, release-manifest, and external-anchor checks |
| [CCS v2.1](../ccs/canonical_specification.md) | optional computational companion archive |

Presentation renderers are not scientific certificates. Cached observations
are not proofs. CCS v2.1 is optional archive material rather than a premise,
definition source, or claim authority for the independent papers.

## Source Authority

| Information | Maintained in |
|---|---|
| Research lines and interfaces | [Program map](PROGRAM_MAP.md) |
| Individual claim ownership and limits | [Paper scope](PAPER_SCOPE.md), with definitions and theorems in the owning manuscript |
| Current paper and software deposit identifiers | [Public Release](../README.md#public-release) |
| Superseded editions and corrections | [History](../HISTORY.md) |
| Deposited files and immutable source identities | The JSON records in [Release anchors](release-anchors/README.md) or the owning archive |
| Reproduction commands, numerical evidence and Lean statement coverage | The owning package and formalization map, reached through [Experiments](../experiments/README.md) |
| Exploratory or optional archive material | [Exploratory packages](../experiments/exploratory/README.md) and [CCS](../ccs/README.md), each under its stated scope |

A public DOI identifies the deposit; the tag or pinned commit identifies
the source. A Lean companion records its covered statements and does not
silently formalize the rest of the manuscript.

A manuscript/evidence disagreement blocks release; prose precedence does not
resolve a numerical mismatch.

Cross-paper citations identify compatible objects; they do not import
hypotheses or promote support to composition, words, commutators, Lie depth,
moving fields, or represented genericity.

## Repository Boundary

The [program map](PROGRAM_MAP.md#3-public-paper-arc) defines the public
research range, including independent unnumbered notes. Author-side plans,
unregistered exploration and historical working notes do not extend that
range. Post-release anchors are downstream metadata, not members of
frozen paper evidence closures.
