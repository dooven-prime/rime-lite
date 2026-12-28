# Paper VII: Version 3.0 Companion

This directory provides the proof sources, exact certificate, retained
computation, and controls for the
[v3 manuscript](../../papers/paper7/Paper%20VII.md) and
[reading copy](../../papers/paper7/paper7_v3_arxiv.pdf). The reading
manuscript focuses on rank protection, carrier incidence geometry, and the
exact fixed-frame $2/9$ theorem. Historical numerical controls, the complete
finite family census, and the certificate summaries are recorded here.

The reader PDF is published at
[10.5281/zenodo.25708565](https://doi.org/10.5281/zenodo.25708565).
This repository companion is a source candidate; that DOI does not archive
its Lean or control files. No separate Lean archive or release tag is
assigned yet. The published v2.1 reader bytes remain unchanged.

## Candidate and CI

```sh
python -O -B experiments/paper7/validation/release_v3.py verify
python -m pip install -r experiments/paper7/requirements-ci.v3.txt
python -O -B -m unittest discover -s experiments/paper7/tests -v
python -O -B experiments/paper7/validation/replay_v3_exact.py
python -O -B experiments/paper7/validation/replay_v3_lean.py --serial --lake lake
python -O -B experiments/paper7/validation/release_v3.py check-replays
```

Run these from the repository root. Both replays write separate runtime
receipts under `output/paper7-ci/`, not over retained evidence. The exact
replay launches its arithmetic child without `-O` and materializes the
complete recorded runtime from fixed Git objects in a temporary directory.
The wrapper's byte and acceptance checks use explicit exceptions and remain
active under `python -O`.

The candidate manifest binds paper-owned files, the reader receipt, all
34 local Lean modules and their locks, 28 published upstream modules, and
the exact control's historical runtime implementation. The shared reader
pipeline is recorded at its source commit rather than treated as immutable
live repository content. No root `.gitattributes` hash is part of this gate.

The paper-local workflow repeats these checks and issues a CI acceptance
receipt only after both fresh replays succeed. Failure artifacts contain
diagnostic logs, never the checked-in reader receipt presented as runner
acceptance. CI verifies retained PDF bytes; it does not rebuild the PDF or
claim a network-cold Mathlib build.

See [RELEASE_NOTES.v3.md](RELEASE_NOTES.v3.md).

## Reading Copy

```sh
python -B experiments/paper7/validation/build_v3_reader.py
```

The build uses the shared numbered-paper pipeline in `papers/tex/`, with
the paper-local [reader profile](reader-profile.v3.json): 22 mm margins,
numbered `plainurl` references and the three retained figures. The reader
embeds the vector PDF figures when those files are present.
Generated TeX and logs stay under `output/paper7-v3/reader/`.
A successful reader build does not constitute Lean acceptance.

## Lean Sources

`lean/` is pinned to Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d`. It vendors the published Paper I
v3.0, Paper II v3.0, and Paper III v3.0 Lean inputs. The v3 modules prove the
abstract incidence statements and the exact fixed-frame Rubik census.

[FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md) gives the
statement-to-source correspondence. Geometric dimension formulae remain paper
proofs. Lean checks the corresponding dimension and codimension arithmetic,
the image--kernel and rank-protection criteria, and the exact Rubik
classification.

The weighted Lean identity uses natural-number weights. The manuscript's
extension to arbitrary nonnegative real weights follows from the same
finite-sum distributivity argument and is kept distinct in the map.

```sh
cd experiments/paper7/lean
lake --no-cache --wfail build RubikSpectralCert Paper2 Paper3 Paper7 Paper7AxiomAudit
```

The audit covers 53 declarations and reports only `propext`,
`Classical.choice`, and `Quot.sound`. Matching external caches may be
reused; this is not a network-cold Mathlib rebuild.

## Exact Certificate

```sh
python -B experiments/paper7/exact/exact_rubik_two_ninths.py
```

The retained certificate JSON SHA-256 is
`60b9a82cfd0f18b340c7da017bcb56b725821e7a101e90fe8f6671e1dff8b609`.
It is a finite exact certificate, not a Lean theorem. Fresh results are
written under `output/paper7-v3/exact/`, leaving the retained certificate
unchanged. Use `--output-dir` to select a different runtime directory.
Run without `-O`: the exact-arithmetic bounds require the enabled assertion
guards. Recomputed provenance and timings describe the current run, not the
historical retained result.

The certificate checks the nine canonical projector identities, the six
half-turn zeros, every supported 18-full route, exact `protected = 0` on the
nonzero factor slots, and the `axes02_qt` seven-sector spectrum.

## Complete Finite Census

Against the canonical nine-sector frame, the 63 nonempty labelled
axis-balanced families split into 56 active families and 7 pure half-turn
families with no supported routes. The 19 orientation-preserving rotation
orbits split into 16 active orbits and 3 empty orbits. Every active family
and orbit has exact zero-route rate $2/9$. For the full 18-generator family
the supported routes split as $2{,}592=576+2{,}016$.

## Retained Numerical Controls

The earlier incidence tables, routed-product audit, random and
rank-deficient controls, perturbation checks, endogenous-frame rates, and
finite Lie atlas remain under `validation/` and `results/`. They are bounded
numerical companions. Endogenous-frame routing rates remain Computational
Observations.

```sh
python experiments/paper7/validation/incidence_variety_codim.py
python experiments/paper7/validation/structured_incidence_geometry.py
python experiments/paper7/validation/register_fixed_frame_profiles.py
python experiments/paper7/validation/rank_protected_bridge_audit.py
python experiments/paper7/validation/atlas_r2_boundary.py
```

The two v2.1 structured producers are read-only by default: they recompute
and compare exact JSON/text output with the retained candidate artifacts.
Use `--write-results` only while intentionally refreshing those records.

The retained records used by the figures are
`results/incidence_geometry.json`,
`results/projected_composition_audit.json`, and
`results/structured_incidence_geometry_v2_1.json`.
`figures/paper7/render.py` reads those three files and checks their SHA-256
digests before drawing.

The remaining file under `archive/` is the Paper X v1 relocation target
`markov_graph_sof.py`. It is historical provenance, not current Paper VII
claim authority.
