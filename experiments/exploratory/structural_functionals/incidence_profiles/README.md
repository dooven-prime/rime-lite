# Exact Endogenous Incidence Replay — Reader v0.1

[Unnumbered reader](../../../../papers/unnumbered/endogenous_incidence_profiles/README.md)
| [Exact certificate](incidence_endogenous_exact_certificate.json)

This package classifies the eight-quarter-turn family `axes02_qt` in its
endogenous seven-sector frame. The replay checks the four core carriers,
all 16 ordered face pairs, and the overlap with the canonical frame.
The inverse-turn sign rule extends those checks to all 64 quarter-turn
pairs. The two legs are off-diagonal; the endpoints may coincide.
The exact fixed-frame two-ninths law is Theorem 7.4 of
[Paper VII v3.0](https://doi.org/10.5281/zenodo.25708565).

## Reproduce

With Python and NumPy installed (tested with Python 3.13 and NumPy
2.1.3), run from this directory:

```sh
python -B validate_reader.py
```

The validator verifies the three pinned payload hashes and compares the
entire recomputed JSON, normalizing platform line endings. It runs in a
temporary directory and does not overwrite the retained certificate.
To write a separate scratch output:

```sh
python -B incidence_endogenous_exact_replay.py RepoData.lean --out replay.json
```

The computation uses Python integers in NumPy object arrays, fraction-free
elimination, and exact rational arithmetic. Generator and restricted-sector
indices are zero-based; overlap rows follow Paper VII's one-based canonical
order. `protected` denotes full-middle-rank protection; `rank_sum_protected`
and `carrier_rank_sum_protected` are separate sufficient conditions.

## Provenance

The producer, certificate, and `RepoData.lean` are unchanged from
`incidence_profiles_reader_candidate_v0.1.zip` (SHA-256
`37d1c149fb2f5071d760427cf946e8ddec19fcb723ec2fe5c832e4ed672dec5f`).
`RepoData.lean` matches the generator data at Paper VII tag `paper7-v3.0`
(commit `be455ee1453593c63ce8b08cffeaacbb6edb3f1f`, Git blob
`951c669f777b12243aea2bc202c682a6a5959338`). It is used here as a data table,
not as a Lean proof of the endogenous classification.

## Historical census and retained inputs

The complete [historical exploratory package at `paper7-v3.0`](https://github.com/dooven-prime/rime-lite/tree/be455ee1453593c63ce8b08cffeaacbb6edb3f1f/experiments/exploratory/structural_functionals/incidence_profiles)
contains the fixed and endogenous censuses, with 19 rotation orbits in
each. Their numerical profiles are exploratory observations. Use a
checkout of that tag to reproduce the historical census. Provenance
paths inside the retained JSON files refer to that snapshot.

Paper VII replays use the following seven files at their original paths:

- The v2.1 registration reads the family index, fixed-frame summary,
  canonical carrier-zero certificate, and axis-rotation control under
  `results/`.
- The v3.0 exact control uses `incidence_profiles.py`,
  `exact_canonical_carriers.py`, and `exact_n8_spectrum.py` as helpers.

These are unchanged Paper VII inputs. The reader v0.1 replay does not
use any of them.
