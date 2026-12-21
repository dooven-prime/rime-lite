# Paper II v3.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 3.0 | [10.5281/zenodo.25483122](https://doi.org/10.5281/zenodo.25483122) |

The annotated content tag
[`paper2-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper2-v3.0)
fixes accepted commit `c09b83d97ac8f21b0ab7e681f99cad98e2fcfede`.
The [publication anchor](../../../docs/release-anchors/paper2-v3.0.json)
binds that source to the downloaded deposit bytes. The record contains only
`paper2_v3_arxiv.pdf`; there is no separate Lean/software DOI or ZIP.

The deposited PDF has 241,977 bytes and SHA-256
`c7aa4dee569d45f2d40adb6b2552353761fbf3d2642414fa55d965130ba1dad9`.
The [proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper2-v3.0/experiments/paper2)
remain independently accessible at the fixed Git tag. This page and the
anchor are downstream publication metadata, outside the frozen candidate.

## Accepted Evidence

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/50778124010)
passed the 67-file candidate check, 24 regression tests, the exact rational
EP calculation, the strict three-library Lean build, and all 81 declared
axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. Detailed runner logs and replay receipts remain
in the Actions artifact; none is a member of the PDF deposit.

The 24 Lean files comprise eight Paper II files and 16 byte-identical Paper I
v3.0 dependencies. Exact projectors, direct support and the two support
censuses have the scope stated in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper2-v3.0/experiments/paper2/FORMALIZATION_MAP.v3.md).
The separate EP decomposition check uses exact rational arithmetic, not a
Lean declaration. Reported floating-point norms remain numerical controls.
Pinned external dependency caches were reused; no network-cold Mathlib
rebuild or Linux PDF rebuild is claimed.

## Reproduction

Use a Git checkout containing the content tag and its historical source
objects. Install the declared Lean toolchain and locked dependencies as
described in the tagged companion README, then run from the repository root:

```sh
python -O -B experiments/paper2/validation/release_v3.py verify
python -m pip install -r experiments/paper2/requirements-controls.v3.txt
python -O -B experiments/paper2/validation/check_ep_algebra_v3.py
python -O -B experiments/paper2/validation/replay_v3_lean.py --lake lake
python -O -B experiments/paper2/validation/release_v3.py verify
```

Fresh results go under `output/`, separate from retained evidence. Verify
the published PDF and tagged evidence with the existing anchor tool:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper2-v3.0.json --check-remote
```

Candidate and intake status text at the content tag records the state at
freeze; it is not rewritten after publication. Earlier paper versions and
consumers retain their own inputs and claim boundaries. The
[independent Paper II v2.0 record](https://doi.org/10.5281/zenodo.21581072)
and [first combined Papers I--III record](https://doi.org/10.5281/zenodo.21108197)
remain separately identified.
