# QMSG-1 finite Lean interfaces

This is the dedicated local proof closure for the unnumbered manuscript
*Kernel Systoles, Spectral Moments, and Lift Costs in Marked Cayley
Quotients*. It is a GitHub source snapshot, not a Zenodo deposit.

[Theorem map](FORMALIZATION_MAP.md) |
[Audit source](lean/QMSG/QMSG1Audit.lean) |
[Manuscript](../../../../papers/unnumbered/quotient_metric_spectral_geometry/MANUSCRIPT.md)

The 41 audit declarations are exactly the finite interfaces named in the
manuscript-to-source map. Only their transitive local module closure is
included; this snapshot does not inherit the full exploratory audit of
Heisenberg enumeration or the independently archived QMSG-2/3 audits.

The spectral bound conditional on a supplied new-mode estimate is formal.
The Dirichlet-GRH character estimate and the final asymptotic argument are
paper proofs and are not formalized here.

The 41-declaration build and direct axiom audit passed locally on
3 December 2026 using pinned dependency caches. This is a local proof replay,
not a claim that the lightweight GitHub source workflow rebuilds Lean.

Install the toolchain in `lean/lean-toolchain`, acquire the dependencies
with `lake exe cache get` from `lean/`, then use the package-level
`validate_public_sources.py --lean-qmsg1` entry point from the repository
root. This checks the source inventory, builds `QMSG.QMSG1Audit`, checks
the dependency revisions, and audits all 41 statements. Use `--lake PATH`
if the correct Lake executable is not on `PATH`.
