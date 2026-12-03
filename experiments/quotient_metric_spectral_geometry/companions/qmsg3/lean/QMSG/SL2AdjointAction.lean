import QMSG.CongruenceDepthAction

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups

def adjoint (p : ℕ) (s : SL(2, ZMod p)) (A : traceZero p) : traceZero p :=
  ⟨s.val * A.val * s⁻¹.val, by
    have h : s⁻¹.val * s.val = 1 := congrArg Subtype.val (inv_mul_cancel s)
    have hA : A.val.trace = 0 := A.property
    change (s.val * A.val * s⁻¹.val).trace = 0
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, one_mul, hA]⟩

variable (d p : ℕ) [NeZero d] [NeZero p]

/-- This is the adjoint action on the actual kernel coordinates;
the right-hand side sees the conjugator only modulo p. -/
theorem adjacentChart_conjugate (hpd : p ∣ d) (s : SL(2, ZMod (d * p))) (A : traceZero p) :
    s * adjacentChart d p hpd A * s⁻¹ =
      adjacentChart d p hpd (adjoint p (baseReduction d p s) A) := by
  apply Subtype.ext
  exact depth_conjugate_matrix d p (adjacentChart d p hpd A) s rfl

end QMSG.SL2Tower
