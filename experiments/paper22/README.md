# Paper XXII: Rational Defect Dynamics

- [Version 2.0 reader](../../papers/paper22/paper22_v2_arxiv.pdf)
- [Published v2.0 reader (Zenodo)](https://doi.org/10.5281/zenodo.25751367)
- [Frozen v2.0 companion sources](https://github.com/dooven-prime/rime-lite/tree/paper22-v2.0/experiments/paper22)
- [Formalization map](FORMALIZATION_MAP.v2.md)
- [Lean build and audit](lean/README.md)

Version 2.0 gives the internal-determinant criterion for finite-field
stabilization. Its mean-deficit calculation uses the generic count of
[Paper XXI v2.0](https://doi.org/10.5281/zenodo.25741798).

## Exact finite replay

Run from the repository root:

```sh
python -O -B experiments/paper22/validation/validate_sharp_stability.py
```

The replay compares the positive-coordinate spectra and bad primes through
cutoff 12 against the retained result. It also checks the complete
transition closures through cutoff 10, their immediate outgoing
frontiers, and labelled finite-field graphs through cutoff 8. The
characteristic-23 fold and the stable reductions at 37 and 53 are checked
separately. The archived geometric enumerator also reproduces the full
transition registry through deficit 10. The replay does not write to the
retained results.

The [candidate workflow](../../.github/workflows/paper22-v2-candidate.yml)
checks the reader and inherited inputs, runs the finite replay, and builds
and audits the v2 Lean sources. Its runtime logs are separate from the
retained [local reader build](results/reader-build.v2.json). That receipt
records the shared TeX inputs at build time; later shared edits do not
alter the released reader.

For a new scratch result, run:

```sh
python -B experiments/paper22/sharp_stability.py --out output/paper22-v2/sharp_stability.run.json
```

## Historical evidence

The [v1.0 release package](https://github.com/dooven-prime/rime-lite/tree/paper22-v1.0/experiments/paper22)
and [published v1.0 reader](https://doi.org/10.5281/zenodo.22109140) retain the
original evidence identity. The v1 validators bind the original manuscript,
PDF path, bibliography and build environment; run them at that tag.
Their anchored-boundary and transition enumerators use separate membership
constructions and agree through deficit 10.

The inherited Lean arithmetic sources were added after the paper release,
in [the arithmetic follow-up commit](https://github.com/dooven-prime/rime-lite/tree/e765776b96917ff1387ec232c46ba2ff51a75021/experiments/paper22/lean).
They are separate from the v1 archive and unchanged in this package.
