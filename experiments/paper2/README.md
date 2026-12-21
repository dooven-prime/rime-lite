# Paper II: Version 3.0 Companion Preparation

This directory provides the proof sources and controls for the
[v3 manuscript](../../papers/paper2/Paper%20II.md) and
[reading copy](../../papers/paper2/paper2_v3_arxiv.pdf). All reproduction
commands below use files in this repository and the locked external Lean
dependencies; no private research archive is required.

## Candidate and Publication

The [candidate manifest](candidate-manifest.v3.json) binds the reader PDF,
manuscript, bibliography, proof sources, rational control, retained local
evidence, and candidate workflow. Shared reader-build inputs are bound to
their historical Git objects, not to later mutable files on `master`.

```sh
python -O -B experiments/paper2/validation/release_v3.py verify
```

Zenodo publication for this version is **PDF only**. Lean sources and
reproduction instructions stay in this repository; no separate Lean ZIP is
created. The candidate is not itself a DOI or publication assignment.

The workflow recomputes the exact EP result and runs the strict three-library
Lean build and 81-target audit. It writes fresh receipts under
`output/paper2-ci/`, distinct from retained local results in `results/`, and
uploads them only after success. CI validates the retained PDF and build
bindings; it does not claim a new Linux PDF build.

## Conventions Shared with Paper I v3

| Term | Meaning in both papers |
| --- | --- |
| CP, EP, CO, EO | Corner permutation, edge permutation, corner orientation, edge orientation |
| Full cubie blocks | The four group-invariant blocks, of dimensions 64, 144, 8, 12 |
| CP/EP position cores | Dimensions 8/12; full blocks tensor with `I_8`/`I_12` |
| Generator convention | Paper I axes and move order; source column `i` has its permutation entry in row `sigma(i)` |
| Canonical average | Paper II's `A_18` is Paper I's `A`, the uniform average of 18 face turns |
| QT/HT averages | Uniform averages of the 12 quarter turns / six half turns |
| Block projectors | Paper II's `Pi_b` corresponds to Paper I's block projector `P_i` |
| Canonical spectral projectors | Paper II's `P_lambda^A` is Paper I's `P_lambda`; neither is a block projector |
| Spectral layer | An eigenspace of the canonical average; not an assumed group-invariant subrepresentation |
| QH sector | A joint QT/HT eigenspace, refining the six spectral layers into nine sectors |

Paper I's commuting-pair interface is conditional in its general form;
Paper II verifies its hypotheses for this declared instance. The nine-sector
dimensions sum over equal `A_18` eigenvalues to Paper I's multiplicities
`20, 2, 39, 26, 106, 35`. The two papers' algebraic roles also remain distinct:
the EP averaging algebra is not the full-group commutant.

## Lean Source Intake

- `lean/` contains 24 Lean files: eight Paper II files and 16 byte-identical
  Paper I dependencies, verified at the annotated `paper1-v3.0` content commit.
- `lean/Paper2/Interface.lean` is the supplied downstream interface. No
  `Paper4` import or external path dependency is required.
- Lean 4.33.0 and the supplied Mathlib revision and dependency lock are
  retained without modification.
- [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md) gives the declaration
  correspondence; [RELEASE_NOTES.v3.md](RELEASE_NOTES.v3.md) summarizes the
  candidate without assuming a duplicate draft directory.
- `Paper2AxiomAudit.lean` lists 81 declaration requests. Static validation
  checks the inventory; the separate replay executes the kernel audit.

Replays require clean dependency checkouts at the locked revisions and keep
their own runtime receipts; historical logs are not new proof evidence.

The [source manifest](source-manifest.v3.json) records source and archive
hashes, the fixed Paper I owner, omitted members and unchanged legacy files.
It is intake provenance, not a candidate manifest or publication record.
It is also the single source-hash inventory: the redundant vendor text
inventory is omitted, with its original archive identity retained.
Manuscript, bibliography and companion prose may be edited
without rebinding the imported Lean proof sources.

```sh
python -O -B experiments/paper2/validation/validate_sources_v3.py
python -m pip install -r experiments/paper2/requirements-controls.v3.txt
python -O -B -m unittest discover -s experiments/paper2/tests -v
```

Source validation protects Lean, configuration, upstream identities and
existing numerical-control bytes, while allowing reader prose to be edited.
The v2 PDF relocation preserves the inherited digest, and the user-supplied
v1 PDF has a separate historical-reader record. There is no release freeze or
publication identity yet. The intake's `NOT_RUN` fields describe intake time;
later builds and checks have separate receipts.

## Lean Replay

Install the locked external dependencies and run `lake exe cache get` from
`experiments/paper2/lean/` if their compiled caches are absent. Then run from
the repository root:

```sh
python -O -B experiments/paper2/validation/replay_v3_lean.py --lake lake
```

The replay verifies dependency revisions and clean source checkouts, builds
all three local library targets (`RubikSpectralCert`, `Paper2`, and
`Paper2AxiomAudit`) with warnings as errors, and executes all 81 axiom requests.
To discard only local project build outputs first, run `lake clean` from
`experiments/paper2/lean/`. Matching external caches may be reused; this is
not a network-cold rebuild of Mathlib. Runtime logs and the receipt are
written under `output/paper2-v3/lean-replay.run.*`, never over retained inputs.

## Reading Copy

```sh
python -B experiments/paper2/validation/build_v3_reader.py
```

The shared numbered-paper pipeline and [reader profile](reader-profile.v3.json)
produce [the v3 PDF](../../papers/paper2/paper2_v3_arxiv.pdf). The builder checks
the six named statements, four proof boundaries, one retained figure,
numbered references, and unresolved-reference and overflow diagnostics.
Current build inputs and the output digest are recorded in
`output/paper2-v3/reader-build.run.json`, separately from intake provenance.
This does not execute Lean or reclassify historical build logs as fresh proof
acceptance.

## EP Algebra Check

```sh
python -m pip install -r experiments/paper2/requirements-controls.v3.txt
python -O -B experiments/paper2/validation/check_ep_algebra_v3.py
```

This control uses rational matrices extracted from the vendored Lean move
table. On the 12-dimensional core it checks dimension 20, center dimension 8,
eight orthogonal central projectors, and the full matrix algebra on every
projector range. Tensoring with the declared `I_12` gives four `M_2(C)`
components of dimension 24 and four scalar components of dimension 12, each
with multiplicity 12. The result includes exact projector entries and basis
words under `output/paper2-v3/ep-algebra.run.json`.

All three commutator pairs are checked. On the four noncommutative components
their EP squared Frobenius norms are `(3/2, 0, 3/2)`, `(0, 3/2, 3/2)`,
`(3/2, 3/2, 0)`, and `(9/2, 9/2, 9/2)`. The historical `ep_algebra.py` prints
only the first pair on each component; its zero cannot be read as family-wide
commutativity. The historical file and its source digest remain unchanged.
The new check uses exact rational arithmetic, but is not a Lean declaration
or part of the 81-target audit.

The historical numerical closure diagnostics report identity, product, and
adjoint residuals `6.989e-15`, `2.681e-15`, and `1.416e-14`, respectively,
with zero generator-Hermiticity residual. These are distinct from the new
exact rational calculation.

## Existing Numerical Controls

- `validation/symmetry_and_transport_audit.py`: separates the sector-preserving subgroup
  from the full transport action and audits spectral-layer leakage.
- `validation/primitive_sectors.py`: numerical QH joint-sector construction.
- `validation/transport_graph.py`: direct generator-support graph.
- `validation/supp_nc.py`: registered family-level block noncommutativity localizer, using
  the maximum over all three per-axis QT commutator pairs. Its support
  intersection is not a sufficient direct-edge criterion: the canonical
  census has 15 overlap candidates, 9 Type I labelled edges, and 6 nonedges.
- `validation/ep_algebra.py`: registered EP algebra audit.
- `validation/joint_spectral_geometry.py`: numerical QT/HT commutation and
  registered nine-point joint-spectrum audit.
- `validation/collision_geometry.py`: exact affine collision arithmetic for
  the declared registered coordinates.
- `validation/generator_universality.py`: finite generator-family comparison;
  despite its historical filename, it is not a universality theorem.

The collision, joint-spectrum, and generator-family controls retain their
explicitly finite or conditional computational scope.

`figures/paper2/render.py` reads the frozen registered transport census and
resolves its declared sources through the registered release-byte snapshot.
It performs presentation work only and does not rerun the audit.

The full-precision heatmap input is [results/direct_transport.json](results/direct_transport.json).
Formal declaration names and the 0-based Lean / 1-based article sector
correspondence are listed in [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md).

## Archive

`archive/` contains calculations whose object definitions depend on the
withdrawn assumption that nontrivial `A`-spectral layers are full
`G`-subrepresentations.

The former top-level Paper II figure atlas is retained here as a historical
renderer. Its commutant, isotypic, and mechanism diagrams are not active
Paper II evidence.
