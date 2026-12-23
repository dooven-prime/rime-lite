# Paper XIX v1.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 1.0 | [10.5281/zenodo.25551533](https://doi.org/10.5281/zenodo.25551533) |

The annotated content tag
[`paper19-v1.0`](https://github.com/dooven-prime/rime-lite/tree/paper19-v1.0)
fixes accepted commit `ad313d1461416eeb9c6a987c60eca4fc85a28772`.
The [publication anchor](../../../docs/release-anchors/paper19-v1.0.json)
binds that source to the downloaded deposit bytes. The record contains only
`paper19_arxiv.pdf`; there is no separate Lean/software DOI or ZIP.

The deposited PDF has 193,383 bytes and SHA-256
`8a59ccd3d02ced2244370acafd8199a19367b716ace0d312773d3d3a54d3d0d0`.
The [proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper19-v1.0/experiments/paper19)
remain independently accessible at the fixed Git tag. This page and the
anchor are downstream publication metadata, outside the frozen candidate.

## Accepted Evidence

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/51246168282)
passed the 57-file candidate check, the package regression tests, the exact
rational control, the strict four-library Lean build, and all 116 declared
axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. Detailed runner logs and replay receipts remain
in the Actions artifact; none is a member of the PDF deposit.

The tagged Lean closure vendors the published Paper I and Paper II v3 modules
needed for the exact direct transport graph, together with the Paper XIX
transport and Markov modules. Exact Rubik weights, collision and energy values,
the two-step Gram defect, and the maximal-rank conclusion have the scope stated
in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper19-v1.0/experiments/paper19/FORMALIZATION_MAP.md).
The retained rational control remains a computational certificate, not a Lean
declaration. Pinned external dependency caches were reused; no network-cold
Mathlib rebuild or Linux PDF rebuild is claimed.

## Reproduction

Use a Git checkout containing the content tag and its historical source
objects. Install the declared Lean toolchain and locked dependencies as
described in the tagged companion README, then run from the repository root:

```sh
python -O -B experiments/paper19/validation/release_v1.py verify
python -O -B -m unittest discover -s experiments/paper19/tests -v
python -O -B experiments/paper19/validation/replay_controls.py
python -O -B experiments/paper19/validation/replay_lean.py --lake lake
```

Fresh results go under `output/`, separate from retained evidence. Verify
the published PDF and tagged evidence with the existing anchor tool:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper19-v1.0.json --check-remote
```

Candidate and intake status text at the content tag records the state at
freeze; it is not rewritten after publication. Earlier paper versions and
consumers retain their own inputs and claim boundaries.