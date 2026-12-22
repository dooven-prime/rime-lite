# Paper IV v3.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 3.0 | [10.5281/zenodo.25520674](https://doi.org/10.5281/zenodo.25520674) |

The annotated content tag
[`paper4-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper4-v3.0)
fixes accepted commit `d9edf4fa05a735a2075c0911688578d34a6c332a`.
The [publication anchor](../../../docs/release-anchors/paper4-v3.0.json)
binds that source to the downloaded deposit bytes. The record contains only
`paper4_v3_arxiv.pdf`; there is no separate Lean/software DOI or ZIP.

The deposited PDF has 557,504 bytes and SHA-256
`c8e54a25faf3e2271646f4fb25f92be09b5461894dff38d577dd21c7ca7d622d`.
The [proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper4-v3.0/experiments/paper4)
remain independently accessible at the fixed Git tag. This page and the
anchor are downstream publication metadata, outside the frozen candidate.

## Accepted Evidence

[GitHub-hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/51025417320)
passed the 67-file candidate check, the package regression tests, the three
isolated numerical controls, the strict four-library Lean build, and all 34
declared axiom audits with zero warnings. Its
[acceptance receipt](ci-acceptance.json) is retained here verbatim as a
post-release supplement. Detailed runner logs and replay receipts remain
in the Actions artifact; none is a member of the PDF deposit.

The tagged Lean closure keeps the published Paper I and Paper II v3
dependencies and the Paper IV modules. Exact collision-quotient statements
have the scope stated in the tagged
[formalization map](https://github.com/dooven-prime/rime-lite/blob/paper4-v3.0/experiments/paper4/FORMALIZATION_MAP.v3.md).
The retained registration observation remains a computational certificate,
not a Lean declaration. Pinned external dependency caches were reused; no
network-cold Mathlib rebuild or Linux PDF rebuild is claimed.

## Reproduction

Use a Git checkout containing the content tag and its historical source
objects. Install the declared Lean toolchain and locked dependencies as
described in the tagged companion README, then run from the repository root:

```sh
python -O -B experiments/paper4/validation/release_v3.py verify
python -B -m unittest discover -s experiments/paper4/tests -v
python -m pip install -r experiments/paper4/requirements-ci.v3.txt
python -O -B experiments/paper4/validation/replay_v3_numerics.py
python -O -B experiments/paper4/validation/replay_v3_lean.py --serial --lake lake
```

Fresh results go under `output/`, separate from retained evidence. Verify
the published PDF and tagged evidence with the existing anchor tool:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper4-v3.0.json --check-remote
```

Candidate and intake status text at the content tag records the state at
freeze; it is not rewritten after publication. Earlier paper versions and
consumers retain their own inputs and claim boundaries. The
[independent Paper IV v2.1 record](https://doi.org/10.5281/zenodo.21972335)
remains separately identified.
