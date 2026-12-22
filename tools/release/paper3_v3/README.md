# Paper III v3.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 3.0 | [10.5281/zenodo.25516456](https://doi.org/10.5281/zenodo.25516456) |

The annotated content tag
[`paper3-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0)
fixes accepted commit `15529e0cd8e848d13dde339bd7bfd032eba37e4d`.
The [publication anchor](../../../docs/release-anchors/paper3-v3.0.json)
binds that source to the downloaded deposit bytes. The record contains only
`paper3_v3_arxiv.pdf`; there is no separate Lean/software DOI or ZIP.

The deposited PDF has 283,957 bytes and SHA-256
`02bc83bf0b44b0d726cf70c6a5140bf64a4ab524320801f22482b435b3e8e726`.
The [proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper3-v3.0/experiments/paper3)
remain independently accessible at the fixed Git tag. This page and the
anchor are downstream publication metadata, outside the frozen candidate.

## Accepted Evidence

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/51011325732)
passed the 60-file candidate check, the package regression tests, the two
isolated numerical controls, the strict four-library Lean build, and all 63
declared axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. Detailed runner logs and replay receipts remain
in the Actions artifact; none is a member of the PDF deposit.

The tagged Lean closure keeps the published Paper I and Paper II v3
dependencies and the four Paper III modules. Exact composition obstructions
and the disjoint-support distance census have the scope stated in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper3-v3.0/experiments/paper3/FORMALIZATION_MAP.v3.md).
The retained composition observation remains a computational certificate,
not a Lean declaration. Pinned external dependency caches were reused; no
network-cold Mathlib rebuild or Linux PDF rebuild is claimed.

## Reproduction

Use a Git checkout containing the content tag and its historical source
objects. Install the declared Lean toolchain and locked dependencies as
described in the tagged companion README, then run from the repository root:

```sh
python -O -B experiments/paper3/validation/release_v3.py verify
python -B -m unittest discover -s experiments/paper3/tests -v
python -m pip install -r experiments/paper3/requirements-ci.v3.txt
python -O -B experiments/paper3/validation/replay_v3_numerics.py
python -O -B experiments/paper3/validation/replay_v3_lean.py --serial --lake lake
```

Fresh results go under `output/`, separate from retained evidence. Verify
the published PDF and tagged evidence with the existing anchor tool:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper3-v3.0.json --check-remote
```

Candidate and intake status text at the content tag records the state at
freeze; it is not rewritten after publication. Earlier paper versions and
consumers retain their own inputs and claim boundaries. The
[independent Paper III v2.0 record](https://doi.org/10.5281/zenodo.21583070)
and [first combined Papers I--III record](https://doi.org/10.5281/zenodo.21108197)
remain separately identified.
