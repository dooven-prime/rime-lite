# RIME Program Overview

RIME (Representation-Induced Mechanics and Evolution) studies how spectral,
transport, accessibility, and deformation structures arise in
finite-dimensional represented systems. The Rubik cube provides a concrete,
reproducible, and highly noncommutative laboratory. It is used as a
representation-theoretic testbed, not as a puzzle-solving problem.

The public program includes Papers I--L and independent unnumbered manuscripts. Public release identities,
current versions, and DOIs are maintained
only in the root [Public Release table](../README.md#public-release). This
overview describes semantic ownership rather than repository migration status.

## Central Architecture

RIME asks what information survives each passage from a represented system to
observable behavior:

```text
represented system
  -> compatible sectorization
  -> registered observable family
  -> distinct typed carriers and closures
  -> declared deformation charts and trajectories
  -> capability-sound claim compilation
  -> wall morphology and realization-relative reports
  -> aligned sparse comparisons
  -> context- and policy-relative interpretation
```

When the sectors vary with parameters, the spectral carrier must first pass
the admissibility gates

```text
Sigma_comm -> Sigma_normal -> Sigma_spec -> {Q_i(w)}.
```

Commutativity alone does not supply orthogonal sectors, and pointwise
diagonalization alone does not supply coherent projector fields.

After sectorization, the operator and Lie constructions form separate
branches:

```text
operator branch:
  R_1[Y] -> routed products Route_d[Y] -> full words W_d[Y]
         -> D_route[Y], D_word[Y]

Lie branch:
  R_1^Lie -> R_2^Lie -> D_Lie
```

These arrows indicate construction order, not automatic promotion. Boolean
paths, projected products, word sums, commutators, and Lie depth are distinct
objects. Each promotion requires its own nondegeneracy, cancellation,
saturation, or comparison certificate.

## Program Arc

The [program map](PROGRAM_MAP.md#3-public-paper-arc) gives the thematic
architecture, and [Paper Scope](PAPER_SCOPE.md) identifies each owning
paper. Papers I--VII develop represented spectra, transport and promotion
limits; VIII--XV develop the SOF object and evidence-bound protocol stack.
The protocol authority chain closes at XV.

Papers XVI--XVIII are independent MaleCNS studies. Papers XIX--L cover
transport coarse-graining, routed and finite-field dynamics, Farey
geometry, synchronizing automata, raw and typed return interfaces,
consumer-relative state sufficiency, history observers and metric
representation. Their mathematical and evidence ownership remains
paper-local. The [unnumbered manuscripts](../papers/unnumbered/README.md)
are independently scoped.

## Claim Discipline

RIME keeps four reader-facing claim levels separate:

| Level | Meaning |
|-------|---------|
| Theorem | exact statement proved from declared hypotheses |
| Computational Certificate | reproducible finite computation tied to declared inputs |
| Computational Observation | bounded numerical pattern without theorem promotion |
| Research Program | proposed extension, conjectural bridge, or open problem |

Numerical residuals do not prove exact arithmetic identities. A finite atlas
does not prove a generic completion theorem. A proxy trajectory does not prove
a binary support or depth transition without an explicit proxy-to-shadow
bridge.

## Specification and Runtime

`rime-lite` owns the normative language: papers, mathematical definitions,
claim boundaries, schemas, accepted evidence, and release identities. The
separate [`sof-runtime`](https://github.com/dooven-prime/sof-runtime) implements
domain adapters, execution protocols, validators, compiler operation, and
application-facing artifacts.

The runtime protocol is intentionally reusable outside full-theory adoption.
A domain may use versioned schemas, digests, provenance, plugin boundaries, and
degradation rules without importing every SOF carrier or theorem. Domain
experts retain responsibility for domain conclusions. New stable semantics
enter the normative repository only through an explicit source-addressed
promotion and versioned contract update.

The public [application admission guide](SOF_APPLICATIONS.md) separates stable
adapter and capability rules from changing experiment inventories. Concrete
application code and quantitative evidence remain in their owning experiment
packages or in `sof-runtime`.

Release verification is a separate, non-intervening layer. Public tools check
historical snapshot bytes, acyclic receipt binding, declared release
manifests, and exact deposited files without rewriting tracked artifacts. Such
checks establish their stated integrity properties only: receipt closure is
not validator trust, and a Git or DOI anchor covers only the bytes actually
committed or deposited. See the [release verification tools](../tools/README.md).

A paper release binds only the semantic and build subclosure actually consumed
by that paper. Selecting entries from a shared bibliography, Registry, or
other aggregate source does not make every unrelated entry a permanent release
dependency. Prefer a paper-owned slice that binds the selected entries and the
selection basis. Historical verification must then resolve
`receipt -> release identity -> exact path bytes` at the declared tag or
content commit; it must never substitute the same path from current HEAD.
Paper-local dependency slices and release-aware historical resolution are
complementary controls. Any historical byte-materialization exception must be
explicitly limited by release identity and artifact path and otherwise fail
closed.

## Rubik and General Theory

Rubik-specific represented operators, registered averaging layers, compatible
sectors, support records, and collision data provide a finite calibration
laboratory. Their numerical payloads remain with the owning manuscripts and
source-addressed result records.

The general objects are averaging operators, compatible sectorizations,
collision arrangements, projected compositions, word and commutator support,
incidence varieties, normal spectral charts, observable deformations, and
aligned report comparisons. A Rubik computation becomes a general theorem only
when the abstract hypotheses and the promotion step are stated and proved.

## Reading Further

- [Public documentation index](README.md)
- [Detailed program map](PROGRAM_MAP.md)
- [Papers I--VII interface map](PRE_SOF_INTERFACE_MAP.md)
- [Controlled program vocabulary](PROGRAM_VOCABULARY.md)
- [Paper ownership and scope](PAPER_SCOPE.md)
- [Rubik-as-laboratory philosophy](PROGRAM_PHILOSOPHY.md)
- [Experiment and reproducibility map](../experiments/README.md)
