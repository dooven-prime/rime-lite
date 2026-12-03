# QMSG-2 companion source view

The full standalone archive is
[doi:10.5281/zenodo.24768146](https://doi.org/10.5281/zenodo.24768146).
This GitHub view retains all 36 original manifest-bound inputs and the
unchanged `qmsg2-proof-freeze.v1.json`; this navigation file is additional
repository metadata. The ZIP itself is not duplicated in Git.

[Manuscript and reader PDF](../../../../papers/unnumbered/finite_heisenberg_geodesic_multiplicities/README.md) |
[Original proof scope and replay](QMSG2_FREEZE.md)

After acquiring the locked dependencies in `lean/`, run from this directory:

```sh
python -B replay_qmsg2.py --verify-inputs-only
python -B replay_qmsg2.py
```

The original source-freeze wording in `QMSG2_FREEZE.md` is historical;
the DOI above supplies the public software identity. It does not identify
a separate paper deposit or a journal publication.
