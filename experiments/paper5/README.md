# Paper V: Version 3.0 Companion Preparation

This directory provides the proof sources, retained computation, and controls
for the [v3 manuscript](../../papers/paper5/Paper%20V.md) and
[reading copy](../../papers/paper5/paper5_v3_arxiv.pdf). All reproduction
commands below use files in this repository and the locked external Lean
dependencies.

This remains a review candidate, not a frozen release or publication
assignment. The published v2.0 reader bytes remain unchanged.

## Candidate Acceptance

The v3 publication package is PDF-only. Lean sources, exact rank checks, and
finite controls remain in this versioned repository companion; no separate
Lean ZIP or software DOI is assigned. The fixed input set is recorded in
`candidate-manifest.v3.json`.

```sh
python -O -B experiments/paper5/validation/release_v3.py verify
python -m pip install -r experiments/paper5/requirements-ci.v3.txt
python -O -B -m unittest discover -s experiments/paper5/tests -v
python -O -B experiments/paper5/validation/replay_controls.py
python -O -B experiments/paper5/validation/replay_lean.py --lake lake
```

The candidate CI verifies the retained 14-page PDF and source bindings,
replays the characteristic-zero calculation and seven finite controls,
then builds Lean with warnings treated as errors and audits 227 declarations.
The concrete Rubik ranks remain exact-computation results, separate from
the general Lean theorems. Runner receipts are written only under
`output/paper5-ci/`; failed runs retain diagnostic logs, not old PASS receipts.
The numerical controls use the fixed historical `rime` sources with Python
assertions enabled. Shared reader-build inputs are bound to their historical
Git objects, so unrelated future template changes do not rebind this reader.

## Reading Copy

```sh
python -B experiments/paper5/validation/build_v3_reader.py
```

The build uses the shared numbered-paper pipeline in `papers/tex/`, with
the paper-local [reader profile](reader-profile.v3.json): 22 mm margins,
numbered `plainurl` references, and the three manuscript figures.
It checks the named statements, proof blocks, three figures, reference
resolution, glyphs and box overflow before writing `paper5_v3_arxiv.pdf`.
Generated TeX and logs stay under `output/paper5-v3/reader/`.
A successful reader build does not constitute Lean acceptance.

## Lean Sources

`lean/` is pinned to Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. The v3 modules prove the
version 2.0 exact statements that were formalized, the three-layer depth
bounds, and Witnesses A, B and C.

[FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md) gives the
statement-to-source correspondence.

```sh
cd experiments/paper5/lean
lake build Paper5
lake env lean Paper5AxiomAudit.lean
```

The audit covers 227 declarations and reports only subsets of `propext`,
`Classical.choice`, and `Quot.sound`. The retained transcript is
`results/axiom-audit.v3.log`. Matching external caches may be
reused; this is not a network-cold Mathlib rebuild.

## Characteristic-Zero Rubik Ranks

```sh
python -m pip install -r experiments/paper5/requirements-exact.txt
python -O -B experiments/paper5/exact/characteristic_zero_replay.py
```

The replay uses the embedded core data and spectral bases in
`exact/rubik_depth_separation_audit.py`. Modular minors select independent
rows, while rational nullspaces and exact integer pairings certify upper
bounds on the complete candidate families over `Q(omega)`. Rank is unchanged
on extension to `C`. The retained result is
[characteristic_zero_certificate.v3.json](results/characteristic_zero_certificate.v3.json).
The new replay uses explicit exception checks, including under `python -O`.

| Manuscript result | Exact computation and closure argument |
| --- | --- |
| Theorem 9.1 | All 81 routed corners through depth 3, with totals 9, 123, 378, 379; exact carrier bounds and the common trivial scalar give saturation and image-algebra dimension 379. |
| Proposition 9.2 | `S4 <- S4` has ranks 1, 3, 7, 8. The explicit `ep`/`co` functional vanishes on the depth-two family and is nonzero on a depth-three basis vector. |
| Theorem 9.3 | Global Lie dimensions 6, 18, 53, 95, 117, 122, 122 and all 81 corner profiles; nesting and equality at depths 6 and 7 establish closure. |

The hyperplane uses columns 8 and 9 of the recorded `ep` spectral basis and
columns 4 and 5 of the `co` basis (one-based indices); `sqrt(-3) = 1 + 2 omega`.
It is basis-dependent, not a coordinate-free equation for arbitrary core bases.
The global Lie algebra has dimension 122, while the projected corner
dimensions sum to 186; these projections do not give independent corner control.

An optional comparison with Paper I's exact generator tables is available:

```sh
python -O -B experiments/paper5/exact/characteristic_zero_replay.py --repo-data experiments/paper1/lean/RubikSpectralCert/RepoData.lean
```

Both commands write `output/paper5-v3/characteristic-zero.run.json` and leave
retained results unchanged. The JSON binds the verifier, embedded-data source,
and modular regression result by SHA-256; the optional command also binds
the compared `RepoData.lean`. These are exact-computation results, separate
from the Lean proofs of the general statements and finite witnesses.

## Three-Prime Regression

```sh
python -B experiments/paper5/exact/rubik_depth_separation_audit.py --out output/paper5-v3/rubik-depth-separation.run.json
```

The retained certificate JSON SHA-256 is
`f72cb0700f97613e7b96ad3e01ce219101bee1449eecb1f929360e5ec346e6db`.
It records finite exact computations after specializing the Rubik core data
to a selected cube root in each of three prime fields. It is retained as
independent regression evidence, not used to infer characteristic-zero upper
bounds. The command above writes
a separate runtime result without overwriting the retained JSON.

For the specialized models, the certificate checks 43 active pairs, the activation and span-saturation
distributions, the unique `d_sat = 3` pair `S4 <- S4`, the core carrier
bounds, the group-algebra corners, and the adjoint Lie filtration.

## Version 2.0 Computational Controls

These scripts support the retained Boolean and `S_4` object separation:

```text
direct support != projected composition != word support
               != commutator support != full Lie depth
```

| Script | Claim boundary |
|--------|----------------|
| `validation/exact_support_commutator_counterexample.py` | Exact integer-matrix certificate that identical generator-indexed direct support need not determine commutator support or exact Lie depth. |
| `validation/low_order_channel_audit.py` | Numerical S4 census computed first on aggregate-`R1`-zero ordered pairs, with `C_2^X`, `W_2^X`, and `R_2^Lie` audited separately. |
| `validation/s4_r1_r2_depth.py` | Ten-sector projector registration, cutoff-depth census, and augmented Lie-span closure certificate for the declared S4 logarithmic realization. |
| `validation/path_commutator_cancellation.py` | Numerical signed cancellation of two projected product orders in two S4 channels. |
| `validation/complement_explosion.py` | Exact-support scalar model for the centered bracket-emergence proposition. |
| `validation/noncomplement_obstruction_enumeration.py` | Finite support-set enumeration; it does not establish matrix-product survival. |
| `validation/matrix_nondegeneracy.py` | Direct-channel two-step product audit. Its 48 targets already satisfy aggregate `R1=1`, and all 48 are left- and right-rank-protected; it is not an `R1`-zero emergence certificate. |

The serialized value `999` means unreached within the tested cutoff. It must
not be interpreted as exact infinite depth without a separate closure
certificate. The S4 generators use a declared numerical matrix-logarithm
branch and therefore support computational, not exact representation-theoretic,
claims.

The ten S4 sectors come from an explicitly order-dependent Hermitian
compression procedure. The registration operators are not mutually
commuting, so these sectors are not described as joint spectral sectors.
The maximum Frobenius residuals for projector idempotence, Hermiticity,
pairwise orthogonality, and completeness are respectively `3.127e-15`,
`1.335e-16`, `2.105e-15`, and `8.697e-15`. At the numerical Lie closure,
the smallest retained singular value is `1.000` and the largest discarded
singular value is `1.400e-13`; the maximum adjoint-span distance is
`1.344e-13`. The article retains the branch, order, tolerances, ranks, and
closure criterion; these residual details accompany the controls.

## Presentation

`results/figure_data.json` records the exact same-support example and the
finite S4 low-order census used for display. `figures/paper5/render.py`
verifies the owning validation-script hashes and the retained exact Rubik
inputs, then renders three manuscript figures. It does not execute the
S4 audit or promote its finite census.
