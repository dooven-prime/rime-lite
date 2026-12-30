# Paper XXVI v2.0 Companion

This directory keeps the published v1.0 evidence files unchanged. Version
2.0 adds an extended Lean companion and exact finite review controls.

The v2.0 [Zenodo DOI](https://doi.org/10.5281/zenodo.25775588) archives the
reader PDF only. This companion is fixed at the
[paper26-v2.0 content tag](https://github.com/dooven-prime/rime-lite/tree/paper26-v2.0/experiments/paper26).

| Role | Path |
| --- | --- |
| v2 Lean entry | `lean/Paper26V2.lean` |
| v2 axiom audit | `lean/Paper26AxiomAudit.lean` |
| v2 Lean notes | `lean/README.v2.md` |
| statement map | `FORMALIZATION_MAP.v2.md` |
| exact review controls | `review_controls.py` |
| distance-layer replay | `distance_envelope_replay.py` |
| reader build | `validation/build_v2_reader.py` |
| candidate input and reader digests | `results/candidate.v2.json` |
| published v1 companion | `README.md` |

The v1.0 Lean entry `lean/Formalization.lean` still imports only
`Formalization.TAIII`. The v2.0 entry imports that unchanged module together
with `PFSandwich`, `CernyAlgebra`, `RareRun`, `TAIIICompletion`,
`DistanceEnvelope`, `PairDistance`, `SpectralEnvelope`, and
`EnvelopeEquality`. The finer Černý selection-rule sums are retained in
`cerny_selection_rule_companion.md`.

Verify the retained reader and run both exact replays from the repository root:

```text
python -O -B experiments/paper26/validation/validate_v2_candidate.py --replay
```

The default controls use exact rational arithmetic. The binary census
contains 561 synchronizing automata on two or three labelled states.
Among these, 164 attain the reset-word mean envelope at both the pair and
global levels. Optional numerical spectral diagnostics are available with
`review_controls.py --spectral`.

To regenerate Figure 1, run `python -B experiments/paper26/validation/render_v2_figure.py`
with Matplotlib installed. The v2 figure is separate from the original v1 assets.

Build the reading PDF from the repository root:

```text
python -O -B experiments/paper26/validation/build_v2_reader.py
```

The build writes a run receipt under `output/paper26-v2/`. To accept a new
local reader candidate after checking the PDF, run:

```text
python -O -B experiments/paper26/validation/validate_v2_candidate.py --record-reader-build output/paper26-v2/reader-build.run.json
```

CI uses the saved candidate digests and the [v2 Lean profile](lean/README.v2.md).
It compares a fresh axiom audit with the retained audit and does not rebuild
the reader PDF or rewrite any candidate evidence.
