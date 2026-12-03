import QMSG.MarkedAreaPolynomial
import QMSG.GeodesicDefectDichotomy
import Mathlib.Logic.Equiv.List

namespace QMSG.Heisenberg

open Letter

def IntegerCountStratum (a b u v : ℕ) (A : ℤ) :=
  {w : List Letter // HasCounts a b u v w ∧ area w = A}

private def MonotoneSpec (e n s : ℕ) (A : ℤ) (w : List Letter) : Prop :=
  w.count xp = e ∧ w.count xm = 0 ∧ w.count yp = n ∧ w.count ym = s ∧ area w = A

private instance (e n s : ℕ) (A : ℤ) (w : List Letter) : Decidable (MonotoneSpec e n s A w) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _))

/-- Monotone area coefficients, evaluated at a fixed length. The
last letter determines the last additive term in each cell. -/
def monotoneCoefficient : ℕ → ℕ → ℕ → ℕ → ℤ → ℕ
  | 0, e, n, s, A => if 0 = e ∧ 0 = n ∧ 0 = s ∧ 0 = A then 1 else 0
  | L + 1, e, n, s, A =>
      (if e = 0 then 0 else monotoneCoefficient L (e - 1) n s A) +
      (if n = 0 then 0 else monotoneCoefficient L e (n - 1) s (A - e)) +
      (if s = 0 then 0 else monotoneCoefficient L e n (s - 1) (A + e))

theorem card_words_of_length (L : ℕ) (P : List Letter → Prop) [DecidablePred P] :
    Nat.card {w : List Letter // w.length = L ∧ P w} =
      (markedWords L).countP (fun w => decide (P w)) := by
  let l := (markedWords L).filter (fun w => decide (P w))
  have h : l.Nodup := (markedWords_nodup L).filter _
  have E : {w : List Letter // w.length = L ∧ P w} ≃ (↑l.toFinset : Type) :=
    Equiv.subtypeEquivRight (fun w => by simp [l, mem_markedWords])
  rw [Nat.card_congr E, Nat.card_eq_fintype_card, Fintype.card_coe, List.toFinset_card_of_nodup h]
  simp [l, List.countP_eq_length_filter]

private theorem monotone_append (e n s : ℕ) (A : ℤ) (w : List Letter) (c : Letter) :
    MonotoneSpec e n s A (w ++ [c]) ↔
      match c with
      | xp => e ≠ 0 ∧ MonotoneSpec (e - 1) n s A w
      | xm => False
      | yp => n ≠ 0 ∧ MonotoneSpec e (n - 1) s (A - e) w
      | ym => s ≠ 0 ∧ MonotoneSpec e n (s - 1) (A + e) w := by
  cases c <;>
    simp [MonotoneSpec, List.count_append, area_append, dx, dy, x_counts] <;> omega

private theorem countP_mono_of_length (L : ℕ) (e n s : ℕ) (A : ℤ) :
    (markedWords L).countP (fun w => decide (MonotoneSpec e n s A w)) =
      monotoneCoefficient L e n s A := by
  induction L generalizing e n s A with
  | zero => simp [markedWords, MonotoneSpec, monotoneCoefficient]
  | succ L ih =>
    simp only [markedWords, List.countP_append, List.countP_map, Function.comp_def, monotoneCoefficient]
    by_cases he : e = 0 <;> by_cases hn : n = 0 <;> by_cases hs : s = 0 <;>
      simp [monotone_append, he, hn, hs, ih]

theorem card_horizontalMonotone (a b v : ℕ) (A : ℤ) :
    Nat.card (IntegerCountStratum a b 0 v A) =
      monotoneCoefficient (a + b + 2 * v) a (b + v) v A := by
  have E : IntegerCountStratum a b 0 v A ≃
      {w : List Letter // w.length = a + b + 2 * v ∧ MonotoneSpec a (b + v) v A w} :=
    Equiv.subtypeEquivRight (fun w => by
      constructor
      · intro h
        exact ⟨by simpa using fixed_counts_length h.1, by simpa [HasCounts, MonotoneSpec, and_assoc] using h⟩
      · intro h
        simpa [HasCounts, MonotoneSpec, and_assoc] using h.2)
  rw [Nat.card_congr E, card_words_of_length]
  exact countP_mono_of_length _ _ _ _ _

def swapAxes : Letter ≃ Letter where
  toFun := exchange
  invFun := exchange
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

theorem card_verticalMonotone (a b u : ℕ) (A : ℤ) :
    Nat.card (IntegerCountStratum a b u 0 A) =
      monotoneCoefficient (b + a + 2 * u) b (a + u) u ((a : ℤ) * b - A) := by
  have E : IntegerCountStratum a b u 0 A ≃ IntegerCountStratum b a 0 u ((a : ℤ) * b - A) := by
    refine Equiv.subtypeEquiv (Equiv.listEquivOfEquiv swapAxes) ?_
    intro w
    change (HasCounts a b u 0 w ∧ area w = A) ↔
      HasCounts b a 0 u (w.map swapAxes) ∧ area (w.map swapAxes) = (a : ℤ) * b - A
    have hcount (c : Letter) : (w.map swapAxes).count c = w.count (swapAxes.symm c) := by
      simpa using List.count_map_of_injective w swapAxes swapAxes.injective (swapAxes.symm c)
    have hc : HasCounts b a 0 u (w.map swapAxes) ↔ HasCounts a b u 0 w := by
      simp only [HasCounts, hcount]
      simp only [swapAxes, Equiv.coe_fn_symm_mk, exchange, Nat.add_zero]
      tauto
    rw [hc]
    apply and_congr_right
    intro h
    obtain ⟨hx, hy⟩ := counts_xy h
    change area w = A ↔ area (w.map exchange) = _
    rw [(exchange_coordinates w).2.2, hx, hy]
    omega
  exact (Nat.card_congr E).trans (card_horizontalMonotone b a u _)

end QMSG.Heisenberg
