import Mathlib

/-!
# Paper V v3.0 — Proposition 5.1: Centered Scalar Bracket Emergence

All sectors are one-dimensional, so the declared generators are matrices indexed by the
sector set, and the projected block `Q_a M Q_b` is the matrix entry `M a b`.

Proposition 5.1. Fix generators `g, h`, a source sector `j`, a target sector `i` and an
intermediate sector `k`. Suppose
1. `R₁(i,j) = 0` (every generator has vanishing `(i,j)` entry);
2. `Q_i X_g Q_k ≠ 0` and `Q_k X_h Q_j ≠ 0`;
3. `Q_i X_h Q_k = 0`;
4. for every `ℓ ≠ k`, both `Q_i X_g Q_ℓ X_h Q_j` and `Q_i X_h Q_ℓ X_g Q_j` vanish.
Then `Q_i [X_g, X_h] Q_j ≠ 0`, so `(i,j)` is bracket-emergent: `R₁(i,j) = 0` and `R₂(i,j) = 1`.

The manuscript states "distinct generators `g, h`"; distinctness is not used in the proof.
Skew-symmetry of the generators is likewise not used.
-/

namespace Paper5
namespace CenteredBracket

open Matrix Finset

variable {K : Type*} [Field K] {I : Type*} [Fintype I]

/-- Matrix commutator. -/
def comm (A B : Matrix I I K) : Matrix I I K := A * B - B * A

/-- The projected commutator block expands over intermediate sectors. -/
theorem comm_entry_expansion (A B : Matrix I I K) (i j : I) :
    comm A B i j = ∑ ℓ, (A i ℓ * B ℓ j - B i ℓ * A ℓ j) := by
  simp [comm, Matrix.mul_apply, Finset.sum_sub_distrib]

/-- Under hypotheses 3 and 4, only the routed term through `k` survives in the commutator. -/
theorem comm_entry_eq_single_term (A B : Matrix I I K) (i j k : I)
    (h3 : B i k = 0)
    (h4 : ∀ ℓ, ℓ ≠ k → A i ℓ * B ℓ j = 0 ∧ B i ℓ * A ℓ j = 0) :
    comm A B i j = A i k * B k j := by
  rw [comm_entry_expansion]
  rw [Finset.sum_eq_single k]
  · rw [h3]; ring
  · intro ℓ _ hℓ
    obtain ⟨h1, h2⟩ := h4 ℓ hℓ
    rw [h1, h2, sub_zero]
  · intro hk
    exact absurd (Finset.mem_univ k) hk

/-- Proposition 5.1 (Centered scalar bracket-emergence). -/
theorem proposition_5_1 {G : Type*} (X : G → Matrix I I K) (g h : G) (i j k : I)
    (h1 : ∀ g', X g' i j = 0)
    (h2g : X g i k ≠ 0) (h2h : X h k j ≠ 0)
    (h3 : X h i k = 0)
    (h4 : ∀ ℓ, ℓ ≠ k → X g i ℓ * X h ℓ j = 0 ∧ X h i ℓ * X g ℓ j = 0) :
    comm (X g) (X h) i j ≠ 0 ∧
      (∀ g', X g' i j = 0) ∧
      (∃ g' h', comm (X g') (X h') i j ≠ 0) := by
  have hval : comm (X g) (X h) i j = X g i k * X h k j :=
    comm_entry_eq_single_term (X g) (X h) i j k h3 h4
  have hne : comm (X g) (X h) i j ≠ 0 := by
    rw [hval]
    exact mul_ne_zero h2g h2h
  exact ⟨hne, h1, ⟨g, h, hne⟩⟩

/-- Proposition 5.1 with the manuscript's distinctness hypothesis recorded explicitly. -/
theorem proposition_5_1_distinct {G : Type*} (X : G → Matrix I I K) (g h : G) (i j k : I)
    (_hgh : g ≠ h)
    (h1 : ∀ g', X g' i j = 0)
    (h2g : X g i k ≠ 0) (h2h : X h k j ≠ 0)
    (h3 : X h i k = 0)
    (h4 : ∀ ℓ, ℓ ≠ k → X g i ℓ * X h ℓ j = 0 ∧ X h i ℓ * X g ℓ j = 0) :
    comm (X g) (X h) i j ≠ 0 :=
  (proposition_5_1 X g h i j k h1 h2g h2h h3 h4).1

end CenteredBracket
end Paper5
