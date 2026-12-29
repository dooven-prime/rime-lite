# Paper V v3.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 3.0 | [10.5281/zenodo.25735015](https://doi.org/10.5281/zenodo.25735015) |

The annotated content tag
[`paper5-v3.0`](https://github.com/dooven-prime/rime-lite/tree/paper5-v3.0)
fixes accepted commit `46b0cadbded55c1044594509e1f630f9db5179e9`.
The [publication anchor](../../../docs/release-anchors/paper5-v3.0.json)
binds it to the single deposited file, `paper5_v3_arxiv.pdf`.
The PDF has 187,293 bytes and SHA-256
`28d6fa8169d8d9857bbacd1e49c9f99b6c8d6779d4db52d06dab072e282f9d0c`;
the downloaded deposit matches the accepted 14-page reader byte for byte.

There is no separate software DOI or Lean ZIP. The
[proof sources and exact controls](https://github.com/dooven-prime/rime-lite/tree/paper5-v3.0/experiments/paper5)
remain available at the fixed tag. This page and the anchor are downstream
metadata, outside the frozen candidate.

## Accepted Evidence

[Hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/52424206975)
passed the 52-file candidate verification, fourteen regression and rejection
tests, the characteristic-zero replay, seven isolated finite controls, and
all 227 declared Lean axiom audits with warnings treated as errors.
The [runner receipt](ci-acceptance.json) is retained verbatim as a
post-release supplement, not as a PDF member or part of the content tag.

The [formalization map](https://github.com/dooven-prime/rime-lite/blob/paper5-v3.0/experiments/paper5/FORMALIZATION_MAP.v3.md)
distinguishes the general Lean results and finite witnesses from Section 9's
exact computations. Theorems 9.1 and 9.3 and Proposition 9.2 use modular
minor lower bounds and rational nullspace upper bounds over `Q(omega)`;
their concrete Rubik ranks are not represented as new Lean theorems.
The original three-prime regression and the numerical S4 study remain
separate evidence.

## Reproduction

From a checkout containing the tag and its historical source objects, with
the declared compiler and locked dependencies installed:

```sh
python -O -B tools/release/post_release_anchor.py validate docs/release-anchors/paper5-v3.0.json
python -O -B experiments/paper5/validation/release_v3.py verify
python -m pip install -r experiments/paper5/requirements-ci.v3.txt
python -O -B -m unittest discover -s experiments/paper5/tests -v
python -O -B experiments/paper5/validation/replay_controls.py
python -O -B experiments/paper5/validation/replay_lean.py --lake lake
```

Runtime receipts stay under `output/`, separate from retained inputs.
Matching external caches may be reused; no network-cold Mathlib rebuild or
new Linux PDF build is claimed. Candidate and preparation wording at the
tag describes the pre-publication snapshot and is not rewritten by this
anchor. The historical v2.0 reader retains its own publication identity.
