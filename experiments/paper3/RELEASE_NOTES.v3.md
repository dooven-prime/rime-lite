# Paper III v3.0

## Mathematical Changes

The v3 article separates support-graph reachability from nonzero
projected composition through exact image--kernel and block-support criteria.
The general linear-map interface is a separate reusable module; the matrix
instances delegate to it.

The Rubik statements use the exact joint projectors and ten-edge graph from
the published Paper I and Paper II v3 sources. They include the physical-block
obstruction at arbitrary finite length, five distance-two disjoint-support
endpoint pairs with six unoriented routes, and the complete disjoint-support
distance census: five pairs at distance two, four at distance three, two at
distance four, and two disconnected pairs. The census is restricted to
disjoint-support endpoints, not all possible image--kernel obstructions.

## Source Preparation

The canonical manuscript and Paper III modules come from the latest local
research inputs, including the additions made after the original archive.
The source manifest records both those inputs and their older archive
baseline. No published Git identity is assigned to uncommitted research.

The dependency direction is Paper I v3 -> `Paper2.Interface` (Paper II v3)
-> Paper III. Published upstream files are copied at their fixed content
commits. The older `Paper4` bridge and pre-release Paper II variants are not
used. The general Paper III transport--non-invariance identity is retained:
the published Paper II API does not expose a reusable declaration of that
identity.

The inherited reader is version-named `paper3_v2_arxiv.pdf` without changing
its bytes. Withdrawn v1 scripts and their dedicated generator-family test
remain in Git history, with hashes and the source commit in the manifest;
they are not part of the current package. The v2 numerical evidence remains
unchanged. Private archive and research directory paths are not embedded in
the published-facing metadata or required by default source checks.

## Reading Copy

The v3 reader uses the common Paper I/II `papers/tex` pipeline, a package-local
profile, and nine cited bibliography entries. The edit shortens the abstract
and repeated revision and scope commentary, makes the unitary and positive
length hypotheses explicit, and adds the neighbor-layer census check and
the proof of Proposition 5.1. Formulas, result numbering, and the distinction
between exact statements and numerical comparisons are retained.

The reader build has its own receipt. It does not promote the memory-limited
local Lean attempt to a complete proof replay, freeze a release candidate,
or assign a new publication identity.
