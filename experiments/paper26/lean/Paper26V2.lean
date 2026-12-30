import Formalization.TAIII
import Formalization.PFSandwich
import Formalization.CernyAlgebra
import Formalization.RareRun
import Formalization.TAIIICompletion
import Formalization.DistanceEnvelope
import Formalization.PairDistance
import Formalization.SpectralEnvelope
import Formalization.EnvelopeEquality

/-!
# Paper XXVI Lean v2.0

Entry point for the Paper XXVI v2.0 Lean companion.  It imports the unchanged
v1.0 module `Formalization.TAIII` together with the following v2.0 modules:

* `Formalization.PFSandwich`: Proposition 2.3 and Proposition 2.4.
* `Formalization.CernyAlgebra`: Lemma 4.1, Theorem 4.2 and Lemma 4.4.
* `Formalization.RareRun`: Theorem 5.1 and Theorem 5.2.
* `Formalization.TAIIICompletion`: Proposition 6.8 and Proposition 6.9.
* `Formalization.DistanceEnvelope`: distance-reset mean and Perron algebra
  for Theorems 6.2 and 6.3, and the survival word-count recurrence.
* `Formalization.PairDistance`: a shortest merging word supplies a
  distance-decreasing letter.
* `Formalization.SpectralEnvelope`: positive comparison weights and the
  Collatz--Wielandt eigenvalue bound.
* `Formalization.EnvelopeEquality`: tight successors and the separator
  concatenation that preserves avoidance of a constant factor.
-/
