# Paper XX v2.0: Published Paper and GitHub Sources

| Record | Version | DOI |
| --- | --- | --- |
| Reader paper, PDF only | 2.0 | [10.5281/zenodo.25716506](https://doi.org/10.5281/zenodo.25716506) |

The annotated content tag
[`paper20-v2.0`](https://github.com/dooven-prime/rime-lite/tree/paper20-v2.0)
fixes accepted commit `4de87446cc568791e867ceba381040d742ccd95b`.
The [publication anchor](../../../docs/release-anchors/paper20-v2.0.json)
binds it to the single deposited file, `paper20_v2_arxiv.pdf`.
The PDF has 166,663 bytes and SHA-256
`0bccdf4cfe229ea4b6a4474836cb05296a0cca746ce282c64aad7642650cbc7b`;
the downloaded deposit matches the accepted reader byte for byte.

There is no separate software DOI or Lean ZIP. The
[proof sources and controls](https://github.com/dooven-prime/rime-lite/tree/paper20-v2.0/experiments/paper20)
remain accessible at the fixed tag. This page and the anchor are downstream
metadata, outside the frozen candidate.

## Accepted Evidence

[Hosted acceptance](https://github.com/dooven-prime/rime-lite/actions/runs/52294185955)
passed the 86-file candidate verification, twelve regression tests,
retained computational controls, historical v1 receipt checks, strict
five-library Lean build, and all 51 declared axiom audits with zero warnings.
The [runner receipt](ci-acceptance.json) is retained verbatim as a
post-release supplement. It is not part of the PDF deposit or the content tag.

The [formalization map](https://github.com/dooven-prime/rime-lite/blob/paper20-v2.0/experiments/paper20/FORMALIZATION_MAP.v2.md)
states the scope of the sector-return criterion and exact Rubik endpoint
and depth-profile results. General carrier factorization, image--kernel
containment, and survivor recursion have their manuscript proofs; retained
floating-point controls are separate finite numerical evidence.

## Reproduction

Run from a checkout containing the tag and its historical source objects,
with the declared compiler and locked dependencies installed:

```sh
python -O -B experiments/paper20/validation/release_v2.py verify
python -O -B -m unittest discover -s experiments/paper20/tests -v
python -O -B experiments/paper20/validation/replay_controls.py
python -B experiments/paper20/validation/replay_lean.py --lake lake
```

Runtime results are written under `output/`, separately from retained
evidence. Pinned external caches may be reused; no network-cold Mathlib
rebuild or new Linux PDF build is claimed. Candidate and preparation status
text at the tag describes the pre-publication snapshot and is not rewritten.
The earlier v1 paper and receipt retain their own immutable identities.
