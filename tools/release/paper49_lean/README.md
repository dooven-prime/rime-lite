# Paper XLIX: Published Archive Navigation

| Record | Fixed version | DOI |
| --- | --- | --- |
| Reader paper | 1.0 | [10.5281/zenodo.25043370](https://doi.org/10.5281/zenodo.25043370) |
| Code/Lean companion | 1.0 | [10.5281/zenodo.25045661](https://doi.org/10.5281/zenodo.25045661) |

The paper record deposits the PDF only. The companion record deposits the
separate PDF-free ZIP and its SHA-256 sidecar. Their byte identities and
the original accepted source commit are recorded in the
[publication anchor](../../../docs/release-anchors/paper49-v1.0-publication.json).

The annotated content tag
[`paper49-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper49-v1.0)
fixes proof-source commit `d95f414e2a8b2996481e3a1c1ed1f17b324ad938`.
Reciprocal supplement relations connect the paper and companion records.
The published ZIP SHA-256 is
`14f1e79de1d61ad064c82c0080c7c22c84cda22d72221c5d4d83109e3a0d4c4d`.
Its 132 members include 107 Lean files and a source manifest binding 131
inputs. The independent extraction passed eight wrapper tests, bounded
controls and a fresh strict XLIX build with 75 declaration audits, reusing
only pinned external dependency caches.

`ARCHIVE_README.md`, `replay.py` and `companion_checks.py` preserve the
archive support inputs. `package.py` mechanically assembles those inputs
with the immutable proof snapshot and original CI evidence. This navigation
page is later publication metadata, not a member of the frozen ZIP.

The archived receipts' pre-publication metadata remains unchanged. The
code-point bounds and affine upper bound are formalized; continuous-ball
extensions, local/hybrid constructions and the matching affine-margin lower
bound retain their paper-proof scope.

## Reproduction

The frozen package README's low-level Lean command omits `--receipt`.
Without that option, `replay_lean.py` deletes and rewrites the retained
`experiments/paper49/results/lean-replay.v1.json`, invalidating the frozen
inventory even when the proof replay succeeds. Use the commands below;
the historical README, manifest and published ZIP remain unchanged.

### Git Checkout

Run from the repository root with the pinned Lean toolchain and dependencies:

```sh
python -m pip install -r experiments/paper49/requirements-tests.txt
python -O -B experiments/paper49/validation/replay_controls.py
python -O -B experiments/paper49/validation/replay_lean.py --lake lake --receipt output/paper49-lean-replay.run.json
python -O -B experiments/paper49/validation/validate_candidate.py
python -B -m pytest -q -p no:cacheprovider experiments/paper49/tests
```

The fresh receipt belongs under `output/`, outside the frozen evidence
inventory. Always pass `--receipt` when invoking the low-level Lean replay.

### Standalone Lean Archive

From the extracted published ZIP's root, use its top-level wrapper:

```sh
python -O -B replay.py --verify-inputs-only
python -O -B replay.py --lake lake
```

The wrapper already passes a separate `--receipt` path and writes fresh
receipts under `replay-output/`; it does not replace the retained evidence.
Follow the archive README for dependency setup or matching-cache reuse.

## Publication Verification

From the repository root:

```sh
python -O -B tools/release/verify_paper49_publication.py --check-remote
```

An offline archive check can use `--archive /path/to/companion.zip` instead.
These commands check publication bytes, frozen source identity and the
archive's bounded checks, not a new Lean kernel build. To rebuild Lean,
extract the published ZIP and follow its own README.
