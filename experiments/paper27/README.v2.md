# Paper XXVII v2.0 Companion

This companion contains the Lean proofs and the shortest-exit fiber replay.
The [mathematical supplement](../../papers/paper27/paper27_v2_five_cell_supplement.pdf)
contains the finite five-cell calculations.

| Role | Path |
| --- | --- |
| v2 Lean entry | `lean/Paper27.lean` |
| v2 axiom audit | `lean/Paper27AxiomAudit.lean` |
| statement map | `FORMALIZATION_MAP.v2.md` |
| XXVIII / XXIX transfer contract | [`BRIDGE_CONTRACT.v2.md`](BRIDGE_CONTRACT.v2.md) |
| shortest-exit fiber replay | `shortest_exit_fiber_replay.py` |
| v2 reader builder | `validation/build_v2_reader.py` |
| published v1 companion | `README.md` |

Build from `experiments/paper27/lean/`:

```sh
lake --no-cache --wfail build Paper27
lake env lean -j1 -DwarningAsError=true Paper27AxiomAudit.lean
```

On memory-constrained machines, set `LEAN_NUM_THREADS=1` before the build.

The project pins Lean 4.33.0. The four Paper XXVIII modules under
`lean/vendor/paper28/` match `experiments/paper28/lean/` at the
[paper28-v1.0 tag](https://github.com/dooven-prime/rime-lite/tree/paper28-v1.0/experiments/paper28/lean).
The portable `Paper27.TypedTransfer` and `Paper27.RawToTypedBridge`
interfaces do not depend on these vendored modules.

Replay the designated shortest-exit fiber certificate from the repository root:

```sh
python -O -B experiments/paper27/shortest_exit_fiber_replay.py
```

The replay compares its result to the retained JSON without overwriting it.
This checks Corollary 4.4 computationally. Lean checks the two-witness
existence form of Theorem 4.3.

The typed bridge on the 35 selected contexts lifts a raw first-exit witness
while preserving its actual source and target. See the statement map for the
precise scope.

The root-level `analyze_*.py` scripts belong to the v1.0 reproduction
package. The manifest binds their paths and bytes; `reproduce.py` and the
v1 validators use them in place. For a v1 closure check, use the
[v1 evidence instructions at the release tag](https://github.com/dooven-prime/rime-lite/blob/paper27-v1.0/experiments/paper27/README.md).
Use the v2 commands on this page for the reader and shortest-exit replay.

Build the v2 reader and supplement from the repository root:

```sh
python -O -B experiments/paper27/validation/build_v2_reader.py
```

The build writes the two PDFs under `papers/paper27/` and records their source
and output hashes in `output/paper27-v2/reader-build.run.json`. To redraw the
reader's vector figure, run `python -B figures/paper27/render_v2.py`.

Validate the retained PDF pair and replay the shortest-exit and inherited
five-cell controls without writing the frozen files:

```sh
python -O -B experiments/paper27/validation/validate_v2_candidate.py --replay
```

CI checks [the v2 candidate inventory](results/candidate.v2.json) and compares
a fresh Lean audit against it. The reader and supplement have the same version
and point to each other at the content tag `paper27-v2.0`.
