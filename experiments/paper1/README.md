# Paper I v3 Companion

This directory is the companion entry for the unpublished
[v3 working manuscript](../../papers/paper1/Paper%20I.md). The working source
replaces the earlier canonical Markdown; earlier paper versions remain in
Git and their existing archives. The local reading copy is not a new public
release; publication identities remain in the root DOI index.
The [candidate manifest](candidate-manifest.v3.json) binds the reading copy,
bibliography, proof sources, controls and workflow. The separate
[Lean companion manifest](companion-manifest.v3.json) excludes paper files.

## Version 3 Scope

Version 3 gives exact certificates for both orientation blocks and the full
six-layer census, and makes the geometric generator conventions explicit.
The nonzero EO eigenvector is transferred to the finite cubie-group right
walk, yielding the one-sided bound `lambda_2 >= 8/9`. The abstract block and
conditional rationality arguments retain their paper proofs.

The CP/EP operators in the characteristic-polynomial declarations are the
8- and 12-dimensional position cores; the corresponding full blocks tensor
with identity operators of dimensions 8 and 12. CO and EO are full blocks.
The exact bridge is generator-table agreement plus block construction, not
an entrywise comparison of every full NumPy matrix. The `*_annihilator`
statements are annihilating identities, not separate minimal-polynomial
equalities. The earlier consumer papers retain their own versioned inputs.

## Exact Proof Sources

`lean/` is a self-contained project-library workspace, copied from the
selected `rubik_spectral_cert` research inputs without changing proof bytes.
It includes the finite block certificates, generator-table agreement,
228-dimensional census, and the finite-group right-walk lower bound.
Lean 4.33.0 and Mathlib commit
`db584cd6d46c92f209a44c0f1c829460d327499d` are pinned; the other external
dependencies are fixed by `lean/lake-manifest.json`.

The entry points are `RubikSpectralCert.Paper1Interface` for the represented
spectrum and `RubikSpectralCert.EOGroupWalk` for the full-group inequality
`lambda_2 >= 8/9`. The [v3 formalization map](FORMALIZATION_MAP.v3.md)
keeps those results distinct from the paper-only conditional trace criteria
and the existing numerical controls. The imported audit lists 48 distinct
declarations; that inventory is not itself a fresh kernel-build receipt.

The full-group SOS workbench, word-ball searches, SDP diagnostics, pair-module
controls and old build logs are not included. In particular, this package
does not establish the reverse inequality `lambda_2 <= 8/9`.

## Source Checks and Replay

Run from the repository root:

```sh
python -O -B experiments/paper1/validation/validate_v3_inputs.py
python -O -B experiments/paper1/validation/release_v3.py verify
python -O -B -m unittest discover -s experiments/paper1/tests -p 'test_v3*.py' -v
```

For a fresh dependency installation, run `lake exe cache get` from
`experiments/paper1/lean/` first. Matching pinned external dependency caches
may instead be reused. Then, from the repository root:

```sh
python -O -B experiments/paper1/validation/replay_v3_lean.py --lake lake
```

The replay rebuilds this project's local sources with warnings as errors,
checks the 48-declaration axiom output, and writes fresh receipts and logs
under `output/paper1-v3/`. It does not overwrite retained inputs or claim a
network-cold build of Mathlib. Unlike the complete source-migration check,
the Lean replay does not require the manuscript or the earlier PDF; paper
editing and proof-input verification remain separate.

[source-manifest.v3.json](source-manifest.v3.json) records the selected
research paths, source and destination digests, and the manuscript's initial
path-only substitutions. These were uncommitted research files; the
research checkout's HEAD is context, not an invented proof-source commit.
Proof-source identities and current reader inputs are recorded separately.
This import record is not the candidate or source-archive manifest. Its
preparation status is retained as provenance. The original scope and revision
notes have been consolidated here; their source paths and hashes remain
in the provenance record rather than in a separate `review/` directory.

## Reader Build

```sh
python -B experiments/paper1/validation/build_v3_reader.py
```

The local profile calls the shared numbered-paper builder without changing
it. It uses the paper-owned `references-v3.bib`, keeps explicit proof ends
and statement names, and writes intermediate TeX, logs and a build receipt
under `output/paper1-v3/`. The reading copy is `papers/paper1/paper1_v3_arxiv.pdf`;
the unchanged earlier PDF is `paper1_v2_arxiv.pdf`, and the author's original
Zenodo download is retained separately as `paper1_v1_arxiv.pdf`.

The exact-status version of Figure 1 is regenerated with
`python -B figures/paper1/render.py --exact-census-v3`. This reads the unchanged
display data and writes separate `_v3` vector and raster assets; it does not
overwrite the earlier figures. The renderer, display data and v3 assets are
reader inputs, not substitutes for the exact Lean certificates.

After an intentional, unpublished reader-source edit, update only its input
record with `python -B experiments/paper1/validation/capture_v3_reader.py`.
This maintenance command checks the retained proof digests and cannot
silently refresh changed Lean sources. Verification commands never refresh
their own expected inputs.

## Candidate CI and Separate Archive

The `Paper I v3 Candidate` workflow verifies the complete paper-owned file
set, reader-source bindings, historical identities and rejection tests.
It replays the six inherited numerical controls in a temporary directory,
using the hash-bound `rime/` sources at the declared historical commit.
These child processes use ordinary Python with assertions enabled, even
when the outer validator is invoked with `-O`. Their temporary plots do not
overwrite manuscript assets. To run this check locally:

```sh
python -m pip install -r experiments/paper1/requirements-ci.v3.txt
python -O -B experiments/paper1/validation/replay_v3_numerics.py
```

Shared reader-build inputs resolve at the candidate's declared Git base,
not at floating repository metadata. The current PDF is hash-bound to the
retained successful reader build; hosted CI does not recompile LaTeX.

The source archive can be built without the manuscript or bibliography in
its payload:

```sh
python -O -B experiments/paper1/validation/release_v3.py package
```

Add `--lake lake --dependency-cache <absolute-locked-.lake/packages>` to
strictly rebuild and audit the independent extraction. Hosted CI does this
with the pinned external Mathlib cache and no compiled local project cache.
The ZIP, checksum and extraction receipt go under `output/releases/`.
The [archive README](archive-v3/README.md) gives standalone reproduction
commands. Numerical controls requiring the historical repository remain
separate from this Lean-only archive.

Candidate capture is an explicit maintenance step after an intentional
unpublished edit, never a validation operation. It requires fresh matching
local reader and strict Lean receipts. Runtime receipts remain under
`output/`, separate from retained `results/` evidence. CI uploads only
successful evidence generated by the current runner.

## Earlier Numerical Controls

The existing `validation/` scripts and `results/figure_data.json` are retained
unchanged. Their roles are:

| Entry | Role |
| --- | --- |
| `validation/spectral_ladder.py` | Numerical six-layer census |
| `validation/k_absence.py` | Registered absence of the `k=5` layer |
| `validation/block_composition.py` | Blockwise spectral support |
| `validation/projector_algebra.py` | Numerical projector identities and residuals |
| `validation/co_eo_analytic_spectrum.py` | Qualified orientation-block control |
| `validation/symmetry_breaking.py` | Broken-face arithmetic comparison |
| `results/figure_data.json` | Fixed display data for the manuscript figures |

Exact Lean certificates
do not promote the numerical field recognition to a theorem or prove the
partition-integrality hypothesis of the conditional rationality criterion.

`provenance/generators/` preserves the five original certificate-generation
scripts as source history. They are not proof-replay dependencies and have
not been ported or re-executed here.
The files under `archive/` retain their earlier withdrawn or unresolved
interpretations.
