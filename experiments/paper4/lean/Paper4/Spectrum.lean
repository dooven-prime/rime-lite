import Paper4.Cor71

set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Paper IV v3.0 bridge, part 6: exact α-interpolation spectrum

For `α ∈ {0, 1, 2/7, 2/5, 1/2, 4/5}` (the endpoints and the interior critical parameters of
Theorem 5.1 other than `2/3`, which is Corollary 7.1), the eigenspaces of
`A(α) = α QT_all + (1 - α) HT_all` are the collision classes of `P₉` under `L_α`.
Sector indices are 0-based (`0 = S1`, …, `8 = S9`).
-/

namespace Paper4
open Matrix Module RubikSpectralCert Paper2
open scoped InnerProductSpace

/-- **Exact α-interpolation spectrum at `α = 0`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_zero :
    collisionSet 0 1 = {0, 1, 3, 4, 7} ∧
    eigA 0 1 = ⨆ i ∈ ({0, 1, 3, 4, 7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 0 1) = 57 ∧
    collisionSet 0 (2/3) = {2, 5} ∧
    eigA 0 (2/3) = ⨆ i ∈ ({2, 5} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 0 (2/3)) = 78 ∧
    collisionSet 0 (1/3) = {6, 8} ∧
    eigA 0 (1/3) = ⨆ i ∈ ({6, 8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 0 (1/3)) = 93 ∧
    (∀ lam : ℂ, eigA 0 lam ≠ ⊥ → lam = 1 ∨ lam = (2/3) ∨ lam = (1/3)) := by
  have c_1_1 : collisionSet 0 1 = {0, 1, 3, 4, 7} := by
    have := qset 0 1 {0, 1, 3, 4, 7} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA 0 1 = ⨆ i ∈ ({0, 1, 3, 4, 7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_2_3 : collisionSet 0 (2/3) = {2, 5} := by
    have := qset 0 (2/3) {2, 5} (by decide +kernel)
    norm_num at this; exact this
  have e_2_3 : eigA 0 (2/3) = ⨆ i ∈ ({2, 5} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_2_3]
  have c_1_3 : collisionSet 0 (1/3) = {6, 8} := by
    have := qset 0 (1/3) {6, 8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA 0 (1/3) = ⨆ i ∈ ({6, 8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  refine ⟨c_1_1, e_1_1, ?_,
    c_2_3, e_2_3, ?_,
    c_1_3, e_1_3, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_2_3]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet 0 lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval 0 i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval 0 i = 1 ∨ Lval 0 i = (2/3) ∨ Lval 0 i = (1/3) := by
        intro i
        have := Lval_cast 0 i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2 hi'.symm
    rw [hempty]
    simp

/-- **Exact α-interpolation spectrum at `α = 1`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_one :
    collisionSet 1 1 = {0} ∧
    eigA 1 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 1) = 20 ∧
    collisionSet 1 (5/6) = {1, 2} ∧
    eigA 1 (5/6) = ⨆ i ∈ ({1, 2} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 (5/6)) = 41 ∧
    collisionSet 1 (2/3) = {6} ∧
    eigA 1 (2/3) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 (2/3)) = 66 ∧
    collisionSet 1 (1/2) = {3, 5} ∧
    eigA 1 (1/2) = ⨆ i ∈ ({3, 5} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 (1/2)) = 65 ∧
    collisionSet 1 (1/3) = {4, 8} ∧
    eigA 1 (1/3) = ⨆ i ∈ ({4, 8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 (1/3)) = 28 ∧
    collisionSet 1 0 = {7} ∧
    eigA 1 0 = ⨆ i ∈ ({7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA 1 0) = 8 ∧
    (∀ lam : ℂ, eigA 1 lam ≠ ⊥ → lam = 1 ∨ lam = (5/6) ∨ lam = (2/3) ∨ lam = (1/2) ∨ lam = (1/3) ∨ lam = 0) := by
  have c_1_1 : collisionSet 1 1 = {0} := by
    have := qset 1 1 {0} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA 1 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_5_6 : collisionSet 1 (5/6) = {1, 2} := by
    have := qset 1 (5/6) {1, 2} (by decide +kernel)
    norm_num at this; exact this
  have e_5_6 : eigA 1 (5/6) = ⨆ i ∈ ({1, 2} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_5_6]
  have c_2_3 : collisionSet 1 (2/3) = {6} := by
    have := qset 1 (2/3) {6} (by decide +kernel)
    norm_num at this; exact this
  have e_2_3 : eigA 1 (2/3) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_2_3]
  have c_1_2 : collisionSet 1 (1/2) = {3, 5} := by
    have := qset 1 (1/2) {3, 5} (by decide +kernel)
    norm_num at this; exact this
  have e_1_2 : eigA 1 (1/2) = ⨆ i ∈ ({3, 5} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_2]
  have c_1_3 : collisionSet 1 (1/3) = {4, 8} := by
    have := qset 1 (1/3) {4, 8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA 1 (1/3) = ⨆ i ∈ ({4, 8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  have c_0_1 : collisionSet 1 0 = {7} := by
    have := qset 1 0 {7} (by decide +kernel)
    norm_num at this; exact this
  have e_0_1 : eigA 1 0 = ⨆ i ∈ ({7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_0_1]
  refine ⟨c_1_1, e_1_1, ?_,
    c_5_6, e_5_6, ?_,
    c_2_3, e_2_3, ?_,
    c_1_2, e_1_2, ?_,
    c_1_3, e_1_3, ?_,
    c_0_1, e_0_1, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_5_6]
    decide +kernel
  · rw [finrank_eigA, c_2_3]
    decide +kernel
  · rw [finrank_eigA, c_1_2]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · rw [finrank_eigA, c_0_1]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet 1 lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval 1 i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval 1 i = 1 ∨ Lval 1 i = (5/6) ∨ Lval 1 i = (2/3) ∨ Lval 1 i = (1/2) ∨ Lval 1 i = (1/3) ∨ Lval 1 i = 0 := by
        intro i
        have := Lval_cast 1 i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

/-- **Exact α-interpolation spectrum at `α = 2/7`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_two_sevenths :
    collisionSet (2/7) 1 = {0} ∧
    eigA (2/7) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) 1) = 20 ∧
    collisionSet (2/7) (20/21) = {1} ∧
    eigA (2/7) (20/21) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (20/21)) = 2 ∧
    collisionSet (2/7) (6/7) = {3} ∧
    eigA (2/7) (6/7) = ⨆ i ∈ ({3} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (6/7)) = 26 ∧
    collisionSet (2/7) (17/21) = {4} ∧
    eigA (2/7) (17/21) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (17/21)) = 1 ∧
    collisionSet (2/7) (5/7) = {2, 7} ∧
    eigA (2/7) (5/7) = ⨆ i ∈ ({2, 7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (5/7)) = 47 ∧
    collisionSet (2/7) (13/21) = {5} ∧
    eigA (2/7) (13/21) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (13/21)) = 39 ∧
    collisionSet (2/7) (3/7) = {6} ∧
    eigA (2/7) (3/7) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (3/7)) = 66 ∧
    collisionSet (2/7) (1/3) = {8} ∧
    eigA (2/7) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/7) (1/3)) = 27 ∧
    (∀ lam : ℂ, eigA (2/7) lam ≠ ⊥ → lam = 1 ∨ lam = (20/21) ∨ lam = (6/7) ∨ lam = (17/21) ∨ lam = (5/7) ∨ lam = (13/21) ∨ lam = (3/7) ∨ lam = (1/3)) := by
  have c_1_1 : collisionSet (2/7) 1 = {0} := by
    have := qset (2/7) 1 {0} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA (2/7) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_20_21 : collisionSet (2/7) (20/21) = {1} := by
    have := qset (2/7) (20/21) {1} (by decide +kernel)
    norm_num at this; exact this
  have e_20_21 : eigA (2/7) (20/21) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_20_21]
  have c_6_7 : collisionSet (2/7) (6/7) = {3} := by
    have := qset (2/7) (6/7) {3} (by decide +kernel)
    norm_num at this; exact this
  have e_6_7 : eigA (2/7) (6/7) = ⨆ i ∈ ({3} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_6_7]
  have c_17_21 : collisionSet (2/7) (17/21) = {4} := by
    have := qset (2/7) (17/21) {4} (by decide +kernel)
    norm_num at this; exact this
  have e_17_21 : eigA (2/7) (17/21) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_17_21]
  have c_5_7 : collisionSet (2/7) (5/7) = {2, 7} := by
    have := qset (2/7) (5/7) {2, 7} (by decide +kernel)
    norm_num at this; exact this
  have e_5_7 : eigA (2/7) (5/7) = ⨆ i ∈ ({2, 7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_5_7]
  have c_13_21 : collisionSet (2/7) (13/21) = {5} := by
    have := qset (2/7) (13/21) {5} (by decide +kernel)
    norm_num at this; exact this
  have e_13_21 : eigA (2/7) (13/21) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_13_21]
  have c_3_7 : collisionSet (2/7) (3/7) = {6} := by
    have := qset (2/7) (3/7) {6} (by decide +kernel)
    norm_num at this; exact this
  have e_3_7 : eigA (2/7) (3/7) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_3_7]
  have c_1_3 : collisionSet (2/7) (1/3) = {8} := by
    have := qset (2/7) (1/3) {8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA (2/7) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  refine ⟨c_1_1, e_1_1, ?_,
    c_20_21, e_20_21, ?_,
    c_6_7, e_6_7, ?_,
    c_17_21, e_17_21, ?_,
    c_5_7, e_5_7, ?_,
    c_13_21, e_13_21, ?_,
    c_3_7, e_3_7, ?_,
    c_1_3, e_1_3, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_20_21]
    decide +kernel
  · rw [finrank_eigA, c_6_7]
    decide +kernel
  · rw [finrank_eigA, c_17_21]
    decide +kernel
  · rw [finrank_eigA, c_5_7]
    decide +kernel
  · rw [finrank_eigA, c_13_21]
    decide +kernel
  · rw [finrank_eigA, c_3_7]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet (2/7) lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval (2/7) i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval (2/7) i = 1 ∨ Lval (2/7) i = (20/21) ∨ Lval (2/7) i = (6/7) ∨ Lval (2/7) i = (17/21) ∨ Lval (2/7) i = (5/7) ∨ Lval (2/7) i = (13/21) ∨ Lval (2/7) i = (3/7) ∨ Lval (2/7) i = (1/3) := by
        intro i
        have := Lval_cast (2/7) i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

/-- **Exact α-interpolation spectrum at `α = 2/5`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_two_fifths :
    collisionSet (2/5) 1 = {0} ∧
    eigA (2/5) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) 1) = 20 ∧
    collisionSet (2/5) (14/15) = {1} ∧
    eigA (2/5) (14/15) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (14/15)) = 2 ∧
    collisionSet (2/5) (4/5) = {3} ∧
    eigA (2/5) (4/5) = ⨆ i ∈ ({3} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (4/5)) = 26 ∧
    collisionSet (2/5) (11/15) = {2, 4} ∧
    eigA (2/5) (11/15) = ⨆ i ∈ ({2, 4} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (11/15)) = 40 ∧
    collisionSet (2/5) (3/5) = {5, 7} ∧
    eigA (2/5) (3/5) = ⨆ i ∈ ({5, 7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (3/5)) = 47 ∧
    collisionSet (2/5) (7/15) = {6} ∧
    eigA (2/5) (7/15) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (7/15)) = 66 ∧
    collisionSet (2/5) (1/3) = {8} ∧
    eigA (2/5) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (2/5) (1/3)) = 27 ∧
    (∀ lam : ℂ, eigA (2/5) lam ≠ ⊥ → lam = 1 ∨ lam = (14/15) ∨ lam = (4/5) ∨ lam = (11/15) ∨ lam = (3/5) ∨ lam = (7/15) ∨ lam = (1/3)) := by
  have c_1_1 : collisionSet (2/5) 1 = {0} := by
    have := qset (2/5) 1 {0} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA (2/5) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_14_15 : collisionSet (2/5) (14/15) = {1} := by
    have := qset (2/5) (14/15) {1} (by decide +kernel)
    norm_num at this; exact this
  have e_14_15 : eigA (2/5) (14/15) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_14_15]
  have c_4_5 : collisionSet (2/5) (4/5) = {3} := by
    have := qset (2/5) (4/5) {3} (by decide +kernel)
    norm_num at this; exact this
  have e_4_5 : eigA (2/5) (4/5) = ⨆ i ∈ ({3} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_4_5]
  have c_11_15 : collisionSet (2/5) (11/15) = {2, 4} := by
    have := qset (2/5) (11/15) {2, 4} (by decide +kernel)
    norm_num at this; exact this
  have e_11_15 : eigA (2/5) (11/15) = ⨆ i ∈ ({2, 4} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_11_15]
  have c_3_5 : collisionSet (2/5) (3/5) = {5, 7} := by
    have := qset (2/5) (3/5) {5, 7} (by decide +kernel)
    norm_num at this; exact this
  have e_3_5 : eigA (2/5) (3/5) = ⨆ i ∈ ({5, 7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_3_5]
  have c_7_15 : collisionSet (2/5) (7/15) = {6} := by
    have := qset (2/5) (7/15) {6} (by decide +kernel)
    norm_num at this; exact this
  have e_7_15 : eigA (2/5) (7/15) = ⨆ i ∈ ({6} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_7_15]
  have c_1_3 : collisionSet (2/5) (1/3) = {8} := by
    have := qset (2/5) (1/3) {8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA (2/5) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  refine ⟨c_1_1, e_1_1, ?_,
    c_14_15, e_14_15, ?_,
    c_4_5, e_4_5, ?_,
    c_11_15, e_11_15, ?_,
    c_3_5, e_3_5, ?_,
    c_7_15, e_7_15, ?_,
    c_1_3, e_1_3, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_14_15]
    decide +kernel
  · rw [finrank_eigA, c_4_5]
    decide +kernel
  · rw [finrank_eigA, c_11_15]
    decide +kernel
  · rw [finrank_eigA, c_3_5]
    decide +kernel
  · rw [finrank_eigA, c_7_15]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet (2/5) lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval (2/5) i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval (2/5) i = 1 ∨ Lval (2/5) i = (14/15) ∨ Lval (2/5) i = (4/5) ∨ Lval (2/5) i = (11/15) ∨ Lval (2/5) i = (3/5) ∨ Lval (2/5) i = (7/15) ∨ Lval (2/5) i = (1/3) := by
        intro i
        have := Lval_cast (2/5) i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

/-- **Exact α-interpolation spectrum at `α = 1/2`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_one_half :
    collisionSet (1/2) 1 = {0} ∧
    eigA (1/2) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) 1) = 20 ∧
    collisionSet (1/2) (11/12) = {1} ∧
    eigA (1/2) (11/12) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (11/12)) = 2 ∧
    collisionSet (1/2) (3/4) = {2, 3} ∧
    eigA (1/2) (3/4) = ⨆ i ∈ ({2, 3} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (3/4)) = 65 ∧
    collisionSet (1/2) (2/3) = {4} ∧
    eigA (1/2) (2/3) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (2/3)) = 1 ∧
    collisionSet (1/2) (7/12) = {5} ∧
    eigA (1/2) (7/12) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (7/12)) = 39 ∧
    collisionSet (1/2) (1/2) = {6, 7} ∧
    eigA (1/2) (1/2) = ⨆ i ∈ ({6, 7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (1/2)) = 74 ∧
    collisionSet (1/2) (1/3) = {8} ∧
    eigA (1/2) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (1/2) (1/3)) = 27 ∧
    (∀ lam : ℂ, eigA (1/2) lam ≠ ⊥ → lam = 1 ∨ lam = (11/12) ∨ lam = (3/4) ∨ lam = (2/3) ∨ lam = (7/12) ∨ lam = (1/2) ∨ lam = (1/3)) := by
  have c_1_1 : collisionSet (1/2) 1 = {0} := by
    have := qset (1/2) 1 {0} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA (1/2) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_11_12 : collisionSet (1/2) (11/12) = {1} := by
    have := qset (1/2) (11/12) {1} (by decide +kernel)
    norm_num at this; exact this
  have e_11_12 : eigA (1/2) (11/12) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_11_12]
  have c_3_4 : collisionSet (1/2) (3/4) = {2, 3} := by
    have := qset (1/2) (3/4) {2, 3} (by decide +kernel)
    norm_num at this; exact this
  have e_3_4 : eigA (1/2) (3/4) = ⨆ i ∈ ({2, 3} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_3_4]
  have c_2_3 : collisionSet (1/2) (2/3) = {4} := by
    have := qset (1/2) (2/3) {4} (by decide +kernel)
    norm_num at this; exact this
  have e_2_3 : eigA (1/2) (2/3) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_2_3]
  have c_7_12 : collisionSet (1/2) (7/12) = {5} := by
    have := qset (1/2) (7/12) {5} (by decide +kernel)
    norm_num at this; exact this
  have e_7_12 : eigA (1/2) (7/12) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_7_12]
  have c_1_2 : collisionSet (1/2) (1/2) = {6, 7} := by
    have := qset (1/2) (1/2) {6, 7} (by decide +kernel)
    norm_num at this; exact this
  have e_1_2 : eigA (1/2) (1/2) = ⨆ i ∈ ({6, 7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_2]
  have c_1_3 : collisionSet (1/2) (1/3) = {8} := by
    have := qset (1/2) (1/3) {8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA (1/2) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  refine ⟨c_1_1, e_1_1, ?_,
    c_11_12, e_11_12, ?_,
    c_3_4, e_3_4, ?_,
    c_2_3, e_2_3, ?_,
    c_7_12, e_7_12, ?_,
    c_1_2, e_1_2, ?_,
    c_1_3, e_1_3, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_11_12]
    decide +kernel
  · rw [finrank_eigA, c_3_4]
    decide +kernel
  · rw [finrank_eigA, c_2_3]
    decide +kernel
  · rw [finrank_eigA, c_7_12]
    decide +kernel
  · rw [finrank_eigA, c_1_2]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet (1/2) lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval (1/2) i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval (1/2) i = 1 ∨ Lval (1/2) i = (11/12) ∨ Lval (1/2) i = (3/4) ∨ Lval (1/2) i = (2/3) ∨ Lval (1/2) i = (7/12) ∨ Lval (1/2) i = (1/2) ∨ Lval (1/2) i = (1/3) := by
        intro i
        have := Lval_cast (1/2) i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

/-- **Exact α-interpolation spectrum at `α = 4/5`.** Layer spaces are the `L_α` collision classes of `P₉`. -/
theorem alpha_spectrum_four_fifths :
    collisionSet (4/5) 1 = {0} ∧
    eigA (4/5) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) 1) = 20 ∧
    collisionSet (4/5) (13/15) = {1} ∧
    eigA (4/5) (13/15) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (13/15)) = 2 ∧
    collisionSet (4/5) (4/5) = {2} ∧
    eigA (4/5) (4/5) = ⨆ i ∈ ({2} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (4/5)) = 39 ∧
    collisionSet (4/5) (3/5) = {3, 6} ∧
    eigA (4/5) (3/5) = ⨆ i ∈ ({3, 6} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (3/5)) = 92 ∧
    collisionSet (4/5) (8/15) = {5} ∧
    eigA (4/5) (8/15) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (8/15)) = 39 ∧
    collisionSet (4/5) (7/15) = {4} ∧
    eigA (4/5) (7/15) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (7/15)) = 1 ∧
    collisionSet (4/5) (1/3) = {8} ∧
    eigA (4/5) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (1/3)) = 27 ∧
    collisionSet (4/5) (1/5) = {7} ∧
    eigA (4/5) (1/5) = ⨆ i ∈ ({7} : Finset (Fin 9)), E i ∧
    finrank ℂ (eigA (4/5) (1/5)) = 8 ∧
    (∀ lam : ℂ, eigA (4/5) lam ≠ ⊥ → lam = 1 ∨ lam = (13/15) ∨ lam = (4/5) ∨ lam = (3/5) ∨ lam = (8/15) ∨ lam = (7/15) ∨ lam = (1/3) ∨ lam = (1/5)) := by
  have c_1_1 : collisionSet (4/5) 1 = {0} := by
    have := qset (4/5) 1 {0} (by decide +kernel)
    norm_num at this; exact this
  have e_1_1 : eigA (4/5) 1 = ⨆ i ∈ ({0} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_1]
  have c_13_15 : collisionSet (4/5) (13/15) = {1} := by
    have := qset (4/5) (13/15) {1} (by decide +kernel)
    norm_num at this; exact this
  have e_13_15 : eigA (4/5) (13/15) = ⨆ i ∈ ({1} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_13_15]
  have c_4_5 : collisionSet (4/5) (4/5) = {2} := by
    have := qset (4/5) (4/5) {2} (by decide +kernel)
    norm_num at this; exact this
  have e_4_5 : eigA (4/5) (4/5) = ⨆ i ∈ ({2} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_4_5]
  have c_3_5 : collisionSet (4/5) (3/5) = {3, 6} := by
    have := qset (4/5) (3/5) {3, 6} (by decide +kernel)
    norm_num at this; exact this
  have e_3_5 : eigA (4/5) (3/5) = ⨆ i ∈ ({3, 6} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_3_5]
  have c_8_15 : collisionSet (4/5) (8/15) = {5} := by
    have := qset (4/5) (8/15) {5} (by decide +kernel)
    norm_num at this; exact this
  have e_8_15 : eigA (4/5) (8/15) = ⨆ i ∈ ({5} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_8_15]
  have c_7_15 : collisionSet (4/5) (7/15) = {4} := by
    have := qset (4/5) (7/15) {4} (by decide +kernel)
    norm_num at this; exact this
  have e_7_15 : eigA (4/5) (7/15) = ⨆ i ∈ ({4} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_7_15]
  have c_1_3 : collisionSet (4/5) (1/3) = {8} := by
    have := qset (4/5) (1/3) {8} (by decide +kernel)
    norm_num at this; exact this
  have e_1_3 : eigA (4/5) (1/3) = ⨆ i ∈ ({8} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_3]
  have c_1_5 : collisionSet (4/5) (1/5) = {7} := by
    have := qset (4/5) (1/5) {7} (by decide +kernel)
    norm_num at this; exact this
  have e_1_5 : eigA (4/5) (1/5) = ⨆ i ∈ ({7} : Finset (Fin 9)), E i := by
    rw [eigA_eq_biSup, c_1_5]
  refine ⟨c_1_1, e_1_1, ?_,
    c_13_15, e_13_15, ?_,
    c_4_5, e_4_5, ?_,
    c_3_5, e_3_5, ?_,
    c_8_15, e_8_15, ?_,
    c_7_15, e_7_15, ?_,
    c_1_3, e_1_3, ?_,
    c_1_5, e_1_5, ?_, ?_⟩
  · rw [finrank_eigA, c_1_1]
    decide +kernel
  · rw [finrank_eigA, c_13_15]
    decide +kernel
  · rw [finrank_eigA, c_4_5]
    decide +kernel
  · rw [finrank_eigA, c_3_5]
    decide +kernel
  · rw [finrank_eigA, c_8_15]
    decide +kernel
  · rw [finrank_eigA, c_7_15]
    decide +kernel
  · rw [finrank_eigA, c_1_3]
    decide +kernel
  · rw [finrank_eigA, c_1_5]
    decide +kernel
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    rw [eigA_eq_biSup]
    have hempty : collisionSet (4/5) lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval (4/5) i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval (4/5) i = 1 ∨ Lval (4/5) i = (13/15) ∨ Lval (4/5) i = (4/5) ∨ Lval (4/5) i = (3/5) ∨ Lval (4/5) i = (8/15) ∨ Lval (4/5) i = (7/15) ∨ Lval (4/5) i = (1/3) ∨ Lval (4/5) i = (1/5) := by
        intro i
        have := Lval_cast (4/5) i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h | h | h
      · rw [h] at hi'
        exact hcon.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2.1 hi'.symm
      · rw [h] at hi'
        exact hcon.2.2.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

end Paper4
