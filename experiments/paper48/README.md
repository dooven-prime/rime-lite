# Paper XLVIII: Complete-Log Composition and Minimal Summaries

[Manuscript](../../papers/paper48/Paper%20XLVIII.md) |
[Reader PDF](../../papers/paper48/paper48_arxiv.pdf) |
[Formalization map](FORMALIZATION_MAP.md)

## Identity and Scope

Numbered content candidate, version 1.0, 4 December 2026. The content-freeze
tag is `paper48-v1.0`, assigned after the candidate CI passes. A source tag
or CI receipt is not a publication DOI or a separately deposited archive.
This package does not change any earlier paper or accepted certificate.

The model is the labelled singleton seed on `ZMod n`, `n >= 3`, with the
chronological raw alphabet `p,d`. Observation includes the entire ordered
effective fusion log, including its old part. Both independently generated
word fragments use the same summary type and product.

This completes the history-observation algebra interface for this contract:
actual log/endpoint realizability supplies the counted objects; contextual
minimality determines which distinctions may be forgotten; distinguishing
depth measures additional observation cost. Class count, seed realization
cost and separating-context cost remain different quantities.

## Fixed Inputs

| Input | Fixed identity |
| --- | --- |
| Imported enumeration and routing | [Paper XLV v1.0](https://doi.org/10.5281/zenodo.24187197) |
| Mirrored upstream Lean sources | `fusion-log-m5-source-v1.0`, commit `364d088753a736b0bee7fa59492eb7cd7b031326` |
| Lean | `leanprover/lean4:v4.33.0`, compiler commit `d8b18978322de05a8f3dba51ef03cf5461676c17` |
| Mathlib | `db584cd6d46c92f209a44c0f1c829460d327499d` |
| Lean dependency lock | Nine Git revisions in [lake-manifest.json](lean/lake-manifest.json); no sibling-worktree path dependency |
| Shared reader builder | commit `b8096220218b06798b75a1b09decb4a9dc263bf3`, helper digests in [reader-profile.json](reader-profile.json) |
| Python controls | Standard library; tested with CPython 3.13.0 |
| Test runner | [requirements-tests.txt](requirements-tests.txt) |

[source-provenance.v1.json](source-provenance.v1.json) records the selected
research inputs and every mirrored upstream path and digest. The 17 local
Lean files (14 proof modules and three audit modules) are byte-identical
copies, not new formalization work. Only their 72-module upstream import
closure is included. The original untracked research inputs are identified
by path and hash, not falsely attributed to an existing Git commit.
The package-local `.gitattributes` preserves extracted source bytes across
Git checkouts, including original CRLF, without changing shared attributes.

`validation/materialize_sources.py` documents the initial mechanical
extraction. It is not a routine replay command and refuses to overwrite
edited candidate files. Replay needs only this package and the external
dependencies, not the original exploratory directory.

## Reproduction

Run from the Git repository root. For Lean, install the declared toolchain;
Lake obtains the revisions in the committed lock. Mathlib's cache is optional
and does not replace compilation of this package's proof sources.

```sh
python -m pip install -r experiments/paper48/requirements-tests.txt
python -B -m pytest -q -p no:cacheprovider experiments/paper48/controls/tests
python -O -B experiments/paper48/validation/replay_controls.py
python -B experiments/paper48/validation/replay_lean.py --lake lake
python -B experiments/paper48/validation/build_reader.py
python -O -B experiments/paper48/validation/validate_candidate.py
python -B -m pytest -q -p no:cacheprovider experiments/paper48/tests
```

On Windows an absolute `--lake` path or `RIME_LAKE_EXE` can select the
compiler without relying on an Elan alias. The reader also requires Pandoc,
XeLaTeX and BibTeX. The builder reads three fixed Git objects into ignored
build scratch space: later edits to shared TeX helpers or `.gitattributes`
do not silently change this paper's build inputs. It does not claim
byte-identical PDFs across different TeX distributions.

## Retained Evidence

- [Finite controls](results/finite-controls.v1.json): all joint states for
  `n=3..5`, complete-log refinement depth for `n=3..7`, two-packet depth for
  `n=3..30`, and all 24,309 unordered placement pairs for `n=3..12`.
- [Lean replay](results/lean-replay.v1.json): all mirrored and local proof
  sources built in this package, followed by 30 exact declaration audits.
  The permitted transitive axioms are `propext`, `Classical.choice`,
  `Quot.sound`. The local run reused matching external dependency caches;
  it was not a network-cold rebuild of Mathlib.
- [Reader build](results/reader-build.v1.json): source and bibliography
  hashes, fixed helper revisions, seven named statements and seven proof
  environments, with no overfull boxes or unresolved references.
- [Candidate manifest](candidate-manifest.v1.json): exact paper-owned file
  inventory. Only Lake's local cache, Python/test caches, the manifest
  itself and a newly generated validation receipt are exempted.

The validator uses explicit exceptions, including under `python -O`.
Before validation it removes the prior run receipt; a failed run cannot
leave that receipt looking like a newly generated PASS. Negative tests
exercise changed, missing and extra source files and optimized execution.
Only an intentional candidate revision should use `--write-manifest`;
ordinary verification never refreshes expected hashes.

## Remote Acceptance

[Paper XLVIII Candidate](../../.github/workflows/paper48-candidate.yml)
verifies the same manifest, runs the finite controls and rejection tests,
and builds the pinned Lean closure on an Ubuntu runner. The workflow and
its paper-specific checkout attributes are also manifest-bound. It retries
Mathlib-cache downloads at most three times; no project build cache is
restored from another worktree.

Fresh Lean and acceptance receipts are written under `RUNNER_TEMP`, with
the actual checkout commit and GitHub run identity. They are uploaded only
after all checks succeed, not copied from the retained local PASS record.
CI checks the retained reader PDF's exact bytes; it does not claim a new
Linux TeX build or publication on Zenodo.

The growth estimate, the comparison with XLV realization costs and the
right Karnofsky--Rhodes discussion remain mathematical proofs in the paper.
The Lean audit does not certify literature novelty or arbitrary consumer
contracts. Revision-transport applications and their fixtures remain in
the original exploratory directory and are not part of this release scope.

## License

The repository license applies to this selection. The retained
[MIT notice](controls/LICENSE.aigc-lite) also accompanies the earlier
control-script contributions from which part of this selection derives.
