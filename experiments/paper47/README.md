# Paper XLVII v1.1: reader and Lean companion

This package accompanies **Fusion Elimination and Exact History-Cost
Extrema on Stacked Rings**. It contains only the reader-owned
proof closure and reproducible entry points, not the exploratory programme.

- [Manuscript](../../papers/paper47/Paper%20XLVII.md) and [reader PDF](../../papers/paper47/paper47_arxiv.pdf)
- [Theorem-to-source map](THEOREM_MAP.md)
- [Scope and evidence boundary](SCOPE.md)
- [Selected-input manifest](release-manifest.v1.1.json)
- [Source copy provenance](lean/extraction-provenance.json)
- Local full replay receipt: `results/replay-v1.1.json`.

## Mathematical closure

For `n >= 3`, the entire actual one-block fibre has amplitude
`5*choose(n,2)+K_n-n+2`, where `K_n` is the attained maximum auxiliary
singleton-extraction cost. Lower fusion elimination and a shared upper
cursor cover all packet masses and legal interleavings. The extremal
structure theorem gives necessary conditions on the original actual log.

Section 8 proves the attained maximum over all all-upper observations equals
the same delayed benchmark. Whole-packet transfers, lower prefusions,
arbitrary ordered root forests and event interleavings are allowed. The
maximum is over the union of terminal ranks, not an equality at every
fixed rank or for every individual partition.

For singleton transfers and fused rank `2 <= r < n`, one actual witness pays
`length+(K_n-kappa_n(z(H)))+structuralDefect+choose(r-1,2)` within the
minimum cost of the same partition plus the delayed benchmark. The defect
combines within-root debt, cross-root debt and the cyclic gap moment.
The terminal route retains its actual moment saving and physical phase.
The whole-packet extension uses an independently attained packed lower
minimum and lower fusion elimination, not a fictitious singleton extraction
order for packets.

Section 9 closes the global comparison. The new upper finish leaves every
literal lower coordinate fixed, and both terminal routes are charged to the
same partition-relative budget. Every lower-surviving observation is at
least one letter below the delayed premium. Thus the global maximum equals
the delayed value, and the minimum signed partition slack is the integer
budget minus that value. The value still uses the independent maximum
\(K_n\).

## Reproduce

Required: Python 3.11+ and Git; for Lean, the exact toolchain and locked
dependencies; for PDF rebuilding, Pandoc, XeLaTeX and BibTeX with the fonts
and packages used by the numbered-paper TeX pipeline, including the
DOI-aware `plainurl` bibliography style from `urlbst`.

```sh
python -B experiments/paper47/validation/replay.py --verify-inputs-only
python -B -m unittest discover -s experiments/paper47/validation -p 'test_*.py'
cd experiments/paper47/lean
lake exe cache get
lake --no-cache build Paper47
cd ../../..
python -B experiments/paper47/validation/replay.py --lean --report /new/path/replay.json
```

`lake exe cache get` fetches the official compiled dependency cache for the
locked Mathlib sources. Do not run `lake update` or edit the lock. All
project-local libraries are mirrored inside this Lake root. No build reads
the source checkout, exploratory directories or another worktree.
`--lake /path/to/lake` chooses the pinned executable when it is not on PATH.
The report path must not already exist.

Lean is `leanprover/lean4:v4.33.0`; Mathlib is
`db584cd6d46c92f209a44c0f1c829460d327499d`. The validator binds the
[v1.0 manifest](provenance/paper47-v1.0-manifest.json) to its digest and
checks the 195 inherited Lean files byte-for-byte. Nine new Lean files
add the mixed-layer proof and audit; the combined import root is extended.

Paper-local `.gitattributes` preserve the exact mirror, bibliography and
ancestor bytes during Git materialization. The included `LICENSE` is an
unchanged copy of the repository license. These are packaging inputs,
not changes to the proof sources.

The audit menus remain separate: 25 one-block, 57 moment-route,
34 joint-forest, 25 all-upper and nine global
occurrences. Their union is counted separately in the manifest and replay
receipt; occurrences are not claimed to be distinct declarations. The
validator requires exact menu resolution and permits only `propext`,
`Classical.choice`, `Quot.sound`. Complete printed types are in the replay
receipt, grouped by the owning signature menu.

## Reader and archive

```sh
python -B experiments/paper47/validation/build_reader.py
python -B experiments/paper47/validation/package_candidate.py --output /new/path/paper47-candidate.zip
```

The archive preserves repository-relative paths and includes only manifest
inputs, the manifest and the local replay receipt. It excludes caches,
generated TeX/logs, exploratory notes and unrelated repository content.
`validation/stage_sources.py` records the mechanical extraction process;
it is not needed to reproduce the extracted package.

The [candidate CI workflow](../../.github/workflows/paper47-candidate.yml)
checks the selected bytes and tests, builds the locked Lean companion, and
uploads only a fresh successful runner receipt. It does not use the retained
local receipt as CI evidence.

The v1.1 worktree is based on remote commit
`c178d4f14175d2d3f06a70cccf786c8c32eb6b5e`, which contains the
[frozen v1.0 tag](https://github.com/dooven-prime/rime-lite/tree/paper47-v1.0).
The local receipt uses the pinned dependency cache and inherited build
artifacts rechecked by Lake. It is not a cold replay,
GitHub-hosted acceptance, deposit or submission for v1.1.
