# Paper IV v3.0

## Mathematical Changes

Version 3.0 supplies an exact Rubik interpretation of the affine collision
quotient. The earlier interpretation of Corollary 7.1 was conditional on
R1--R3; the supplied companion now provides statements for those obligations:

- R1: Hermiticity and commutation of the exact QT/HT averages.
- R2: the nine labelled joint eigenspaces form an orthogonal internal direct
  sum of the 228-dimensional space, with the stated dimensions and no other
  joint spectral pairs.
- R3: the canonical average is `A(2/3) = A_18`. For arbitrary interpolation
  parameters, eigenspaces are sums of sectors with equal affine branch value.

The v3 reader includes Corollary 7.5 (the former Corollary 7.1), exact interpolation
spectra at the tabulated critical parameters, and the exact rational `P_9`
census. Numerical registration and the retained transport-comparison script
remain controls. Proposition 8.2 now identifies the collision triangle and
the direct-support chain exactly, using the published Paper II graph;
this generator-level result does not decide the two-step blocks through S6.
The general arrangement theorems and rectangular
control family remain manuscript proofs; the companion's precise scope is
listed in [FORMALIZATION_MAP.v3.md](FORMALIZATION_MAP.v3.md).

## Source Preparation

The v3 manuscript directly replaces the canonical Markdown. Its bibliography
is separated as `references-v3.bib`; the inherited reader PDF and legacy
controls are unchanged. Paper IV now imports the published `Paper2.Interface`
instead of retaining duplicate Hermiticity and joint-decomposition proofs.
The Paper I and Paper II sources are exact copies from their fixed
`paper1-v3.0` and `paper2-v3.0` content commits. The source manifest records
the included source hashes and the explicit downstream adaptations.

[source-manifest.v3.json](source-manifest.v3.json) records the intake, not a
release freeze. The supplied historical logs are not fresh proof evidence.
Proof replay, reader construction and publication identity have separate
records.

## Reading Copy

The reader uses the shared numbered-paper build and a paper-local profile.
The abstract and repeated evidence-status explanations are shortened;
related work moves to the Introduction, while declaration lists remain in
the companion map. The census tables and mathematical proof arguments are
retained. The weighted-quotient proof and polynomial construction of the
primitive joint projectors are made explicit.

Section 7 now has the continuous statement sequence 7.1--7.6, with the old
Lean identifiers preserved. References are limited to the 12 cited works,
using numbered linked entries. The v3 PDF has an explicit versioned filename;
the v1, v2 and v2.1 readers remain distinct historical files.
Computational Artifacts is a short main-text section before the Conclusion;
the appendices retain only the pair census and registration-stability data.
