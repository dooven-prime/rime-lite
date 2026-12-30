import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

/-!
# Paper XXVI v2.0: fundamental matrix and the PF hitting-time sandwich

This module formalizes the linear-algebra content of Proposition 2.3 and
Proposition 2.4 of Paper XXVI v2.0.

* Proposition 2.3: the absorption equation `h = 1 + Q h`, equivalently
  `(I - Q) h = 1`, and its uniqueness.
* Proposition 2.4: if `Q` is nonnegative, `v > 0`, `0 ≤ ρ < 1` and
  `Q v = ρ v`, then every solution `h` of the absorption equation satisfies
  the two-sided sandwich
  `v i / ((1 - ρ) v_max) ≤ h i ≤ v i / ((1 - ρ) v_min)`.
  Consequently
  `1 / (1 - ρ) ≤ max h ≤ (v_max / v_min) / (1 - ρ)`,
  which is the displayed statement of Proposition 2.4 with `H₂ = max h`,
  and `max h / min h ≤ (v_max / v_min)²`.

The proof compares `h` with multiples of `v` through the ratios `h i / v i`.
It uses neither nonnegativity of `h`, nor irreducibility, nor a Neumann series.
Uniqueness of the solution is a consequence of the same comparison.

The identification of the solution `h` with the vector of expected absorption
times of a probability space is an external modelling input, as in the
manuscript's first-step decomposition; it is not constructed here.
-/

namespace Rime.Paper26

open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι]

/-- Largest coordinate of a real vector on a nonempty finite index type. -/
noncomputable def vecMax [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty v

/-- Smallest coordinate of a real vector on a nonempty finite index type. -/
noncomputable def vecMin [Nonempty ι] (v : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty v

theorem le_vecMax [Nonempty ι] (v : ι → ℝ) (i : ι) : v i ≤ vecMax v :=
  Finset.le_sup' v (Finset.mem_univ i)

theorem vecMin_le [Nonempty ι] (v : ι → ℝ) (i : ι) : vecMin v ≤ v i :=
  Finset.inf'_le v (Finset.mem_univ i)

theorem exists_eq_vecMax [Nonempty ι] (v : ι → ℝ) : ∃ i, v i = vecMax v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty) v
  exact ⟨i, hi.symm⟩

theorem exists_eq_vecMin [Nonempty ι] (v : ι → ℝ) : ∃ i, v i = vecMin v := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty) v
  exact ⟨i, hi.symm⟩

theorem vecMin_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) : 0 < vecMin v := by
  obtain ⟨i, hi⟩ := exists_eq_vecMin v
  rw [← hi]
  exact hv i

theorem vecMax_pos [Nonempty ι] {v : ι → ℝ} (hv : ∀ i, 0 < v i) : 0 < vecMax v := by
  obtain ⟨i, hi⟩ := exists_eq_vecMax v
  rw [← hi]
  exact hv i

/-! ### Proposition 2.3: the absorption equation -/

/-- The absorption (first-step) equation `h = 1 + Q h`. -/
def AbsorptionEquation (Q : Matrix ι ι ℝ) (h : ι → ℝ) : Prop :=
  h = 1 + Q.mulVec h

/-- **Proposition 2.3 (fundamental matrix), equation form.**
The first-step equation `h = 1 + Q h` is equivalent to `h - Q h = 1`,
the coordinate form of `(I - Q) h = 1`. -/
theorem absorptionEquation_iff_fundamental (Q : Matrix ι ι ℝ) (h : ι → ℝ) :
    AbsorptionEquation Q h ↔ (fun i => h i - Q.mulVec h i) = 1 := by
  unfold AbsorptionEquation
  constructor
  · intro hh
    funext i
    have hi := congrFun hh i
    simp only [Pi.add_apply, Pi.one_apply] at hi ⊢
    linarith
  · intro hh
    funext i
    have hi := congrFun hh i
    simp only [Pi.add_apply, Pi.one_apply] at hi ⊢
    linarith

/-! ### The ratio comparison -/

section Comparison

variable {Q : Matrix ι ι ℝ} {v h : ι → ℝ} {ρ : ℝ}

/-- Upper comparison: if `m` is the maximal ratio `h i₀ / v i₀`, then
`m ≤ 1 / ((1 - ρ) * v i₀)`. -/
theorem ratio_max_bound [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h)
    {i₀ : ι} (hmax : ∀ i, h i / v i ≤ h i₀ / v i₀) :
    h i₀ / v i₀ ≤ 1 / ((1 - ρ) * v i₀) := by
  set m := h i₀ / v i₀ with hm
  have hle : ∀ j, h j ≤ m * v j := by
    intro j
    have := hmax j
    rwa [div_le_iff₀ (hv j)] at this
  have hrow : (Q.mulVec h) i₀ ≤ m * (ρ * v i₀) := by
    have h1 : (Q.mulVec h) i₀ = ∑ j, Q i₀ j * h j := rfl
    have h2 : (Q.mulVec v) i₀ = ∑ j, Q i₀ j * v j := rfl
    have h3 : (Q.mulVec v) i₀ = ρ * v i₀ := by
      rw [heig]; rfl
    rw [h1]
    calc ∑ j, Q i₀ j * h j ≤ ∑ j, Q i₀ j * (m * v j) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hle j) (hQ i₀ j)
      _ = m * ∑ j, Q i₀ j * v j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = m * (ρ * v i₀) := by rw [← h2, h3]
  have heq : h i₀ = 1 + (Q.mulVec h) i₀ := by
    conv_lhs => rw [hh]
    rfl
  have hmi : m * v i₀ = h i₀ := by
    rw [hm]
    exact div_mul_cancel₀ _ (ne_of_gt (hv i₀))
  have hkey : m * v i₀ * (1 - ρ) ≤ 1 := by
    nlinarith [hrow, heq, hmi]
  rw [le_div_iff₀ (mul_pos (by linarith) (hv i₀))]
  nlinarith [hkey]

/-- Lower comparison: if `m` is the minimal ratio `h i₁ / v i₁`, then
`1 / ((1 - ρ) * v i₁) ≤ m`. -/
theorem ratio_min_bound [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h)
    {i₁ : ι} (hmin : ∀ i, h i₁ / v i₁ ≤ h i / v i) :
    1 / ((1 - ρ) * v i₁) ≤ h i₁ / v i₁ := by
  set m := h i₁ / v i₁ with hm
  have hle : ∀ j, m * v j ≤ h j := by
    intro j
    have := hmin j
    rwa [le_div_iff₀ (hv j)] at this
  have hrow : m * (ρ * v i₁) ≤ (Q.mulVec h) i₁ := by
    have h1 : (Q.mulVec h) i₁ = ∑ j, Q i₁ j * h j := rfl
    have h2 : (Q.mulVec v) i₁ = ∑ j, Q i₁ j * v j := rfl
    have h3 : (Q.mulVec v) i₁ = ρ * v i₁ := by
      rw [heig]; rfl
    rw [h1]
    calc m * (ρ * v i₁) = m * ∑ j, Q i₁ j * v j := by rw [← h2, h3]
      _ = ∑ j, Q i₁ j * (m * v j) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ ∑ j, Q i₁ j * h j := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hle j) (hQ i₁ j)
  have heq : h i₁ = 1 + (Q.mulVec h) i₁ := by
    conv_lhs => rw [hh]
    rfl
  have hmi : m * v i₁ = h i₁ := by
    rw [hm]
    exact div_mul_cancel₀ _ (ne_of_gt (hv i₁))
  have hkey : 1 ≤ m * v i₁ * (1 - ρ) := by
    nlinarith [hrow, heq, hmi]
  rw [div_le_iff₀ (mul_pos (by linarith) (hv i₁))]
  nlinarith [hkey]

/-- Every ratio `h i / v i` is at most `1 / ((1 - ρ) * v_min)`. -/
theorem ratio_le_of_solution [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    h i / v i ≤ 1 / ((1 - ρ) * vecMin v) := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (fun i => h i / v i)
  have hmax : ∀ i, h i / v i ≤ h i₀ / v i₀ := by
    intro i
    rw [← hi₀]
    exact Finset.le_sup' (fun i => h i / v i) (Finset.mem_univ i)
  have hb := ratio_max_bound hQ hv hρ1 heig hh hmax
  have hpos : 0 < 1 - ρ := by linarith
  have hcmp : 1 / ((1 - ρ) * v i₀) ≤ 1 / ((1 - ρ) * vecMin v) := by
    apply one_div_le_one_div_of_le (mul_pos hpos (vecMin_pos hv))
    exact mul_le_mul_of_nonneg_left (vecMin_le v i₀) hpos.le
  exact (hmax i).trans (hb.trans hcmp)

/-- Every ratio `h i / v i` is at least `1 / ((1 - ρ) * v_max)`. -/
theorem le_ratio_of_solution [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    1 / ((1 - ρ) * vecMax v) ≤ h i / v i := by
  obtain ⟨i₁, _, hi₁⟩ :=
    Finset.exists_mem_eq_inf' (Finset.univ_nonempty) (fun i => h i / v i)
  have hmin : ∀ i, h i₁ / v i₁ ≤ h i / v i := by
    intro i
    rw [← hi₁]
    exact Finset.inf'_le (fun i => h i / v i) (Finset.mem_univ i)
  have hb := ratio_min_bound hQ hv hρ1 heig hh hmin
  have hpos : 0 < 1 - ρ := by linarith
  have hcmp : 1 / ((1 - ρ) * vecMax v) ≤ 1 / ((1 - ρ) * v i₁) := by
    apply one_div_le_one_div_of_le (mul_pos hpos (hv i₁))
    exact mul_le_mul_of_nonneg_left (le_vecMax v i₁) hpos.le
  exact (hcmp.trans hb).trans (hmin i)

/-! ### Uniqueness -/

/-- If `e = Q e`, then every ratio `e i / v i` is nonpositive. -/
theorem homogeneous_ratio_nonpos [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) {e : ι → ℝ} (he : e = Q.mulVec e) (i : ι) :
    e i / v i ≤ 0 := by
  obtain ⟨i₀, _, hi₀⟩ :=
    Finset.exists_mem_eq_sup' (Finset.univ_nonempty) (fun i => e i / v i)
  have hmax : ∀ i, e i / v i ≤ e i₀ / v i₀ := by
    intro i
    rw [← hi₀]
    exact Finset.le_sup' (fun i => e i / v i) (Finset.mem_univ i)
  set m := e i₀ / v i₀ with hm
  have hle : ∀ j, e j ≤ m * v j := by
    intro j
    have := hmax j
    rwa [div_le_iff₀ (hv j)] at this
  have hrow : (Q.mulVec e) i₀ ≤ m * (ρ * v i₀) := by
    have h1 : (Q.mulVec e) i₀ = ∑ j, Q i₀ j * e j := rfl
    have h2 : (Q.mulVec v) i₀ = ∑ j, Q i₀ j * v j := rfl
    have h3 : (Q.mulVec v) i₀ = ρ * v i₀ := by rw [heig]; rfl
    rw [h1]
    calc ∑ j, Q i₀ j * e j ≤ ∑ j, Q i₀ j * (m * v j) := by
          apply Finset.sum_le_sum
          intro j _
          exact mul_le_mul_of_nonneg_left (hle j) (hQ i₀ j)
      _ = m * ∑ j, Q i₀ j * v j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ = m * (ρ * v i₀) := by rw [← h2, h3]
  have heq : e i₀ = (Q.mulVec e) i₀ := by rw [← he]
  have hmi : m * v i₀ = e i₀ := by
    rw [hm]; exact div_mul_cancel₀ _ (ne_of_gt (hv i₀))
  have hkey : m * v i₀ * (1 - ρ) ≤ 0 := by nlinarith [hrow, heq, hmi]
  have hm0 : m ≤ 0 := by
    by_contra hcon
    push Not at hcon
    have hpos : 0 < m * v i₀ * (1 - ρ) :=
      mul_pos (mul_pos hcon (hv i₀)) (by linarith)
    linarith
  exact (hmax i).trans hm0

/-- The homogeneous equation `d = Q d` has only the zero solution when
`Q ≥ 0`, `v > 0`, `Q v = ρ v` and `ρ < 1`. -/
theorem homogeneous_eq_zero [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) {d : ι → ℝ} (hd : d = Q.mulVec d) :
    d = 0 := by
  funext i
  have a1 := homogeneous_ratio_nonpos hQ hv hρ1 heig hd i
  have hd' : -d = Q.mulVec (-d) := by rw [Matrix.mulVec_neg, ← hd]
  have a2 := homogeneous_ratio_nonpos hQ hv hρ1 heig hd' i
  simp only [Pi.neg_apply, neg_div] at a2
  have e1 : d i / v i = 0 := le_antisymm a1 (by linarith)
  rcases (div_eq_zero_iff).mp e1 with h0 | h0
  · simpa using h0
  · exact absurd h0 (ne_of_gt (hv i))

/-- **Proposition 2.3, uniqueness.** Under the hypotheses of Proposition 2.4
(`Q ≥ 0`, `v > 0`, `Q v = ρ v`, `ρ < 1`) the absorption equation has at most
one solution. -/
theorem absorptionEquation_unique [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) {h h' : ι → ℝ}
    (hh : AbsorptionEquation Q h) (hh' : AbsorptionEquation Q h') :
    h = h' := by
  have hd : h - h' = Q.mulVec (h - h') := by
    rw [Matrix.mulVec_sub]
    unfold AbsorptionEquation at hh hh'
    conv_lhs => rw [hh, hh']
    abel
  exact sub_eq_zero.mp (homogeneous_eq_zero hQ hv hρ1 heig hd)

/-! ### Proposition 2.4 -/

/-- **Proposition 2.4, pointwise upper bound.**
`h i ≤ v i / ((1 - ρ) * v_min)`. -/
theorem pf_sandwich_upper [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    h i ≤ v i / ((1 - ρ) * vecMin v) := by
  have hr := ratio_le_of_solution hQ hv hρ1 heig hh i
  have h2 := (div_le_iff₀ (hv i)).mp hr
  calc h i ≤ 1 / ((1 - ρ) * vecMin v) * v i := h2
    _ = v i / ((1 - ρ) * vecMin v) := by ring

/-- **Proposition 2.4, pointwise lower bound.**
`v i / ((1 - ρ) * v_max) ≤ h i`. In particular `h > 0`. -/
theorem pf_sandwich_lower [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    v i / ((1 - ρ) * vecMax v) ≤ h i := by
  have hr := le_ratio_of_solution hQ hv hρ1 heig hh i
  have h2 := (le_div_iff₀ (hv i)).mp hr
  calc v i / ((1 - ρ) * vecMax v) = 1 / ((1 - ρ) * vecMax v) * v i := by ring
    _ ≤ h i := h2

/-- **Proposition 2.4, two-sided pointwise sandwich.** -/
theorem pf_sandwich_pointwise [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    v i / ((1 - ρ) * vecMax v) ≤ h i ∧
      h i ≤ v i / ((1 - ρ) * vecMin v) :=
  ⟨pf_sandwich_lower hQ hv hρ1 heig hh i, pf_sandwich_upper hQ hv hρ1 heig hh i⟩

/-- The lower endpoint of the pointwise sandwich is at least
`(v_min / v_max) / (1 - ρ)`. -/
theorem pf_sandwich_lower_uniform [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    (vecMin v / vecMax v) / (1 - ρ) ≤ h i := by
  have hpos : 0 < 1 - ρ := by linarith
  have h1 := pf_sandwich_lower hQ hv hρ1 heig hh i
  have h2 : (vecMin v / vecMax v) / (1 - ρ) ≤ v i / ((1 - ρ) * vecMax v) := by
    rw [div_div, mul_comm (1 - ρ) (vecMax v)]
    apply div_le_div_of_nonneg_right _ (mul_pos (vecMax_pos hv) hpos).le
    exact vecMin_le v i
  exact h2.trans h1

/-- The upper endpoint of the pointwise sandwich is at most
`(v_max / v_min) / (1 - ρ)`. -/
theorem pf_sandwich_upper_uniform [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    h i ≤ (vecMax v / vecMin v) / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by linarith
  have h1 := pf_sandwich_upper hQ hv hρ1 heig hh i
  have h2 : v i / ((1 - ρ) * vecMin v) ≤ (vecMax v / vecMin v) / (1 - ρ) := by
    rw [div_div, mul_comm (1 - ρ) (vecMin v)]
    apply div_le_div_of_nonneg_right _ (mul_pos (vecMin_pos hv) hpos).le
    exact le_vecMax v i
  exact h1.trans h2

/-- **Proposition 2.4, uniform two-sided sandwich.** For every `i`,
`(v_min / v_max) / (1 - ρ) ≤ h i ≤ (v_max / v_min) / (1 - ρ)`. -/
theorem pf_sandwich_uniform [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) (i : ι) :
    (vecMin v / vecMax v) / (1 - ρ) ≤ h i ∧
      h i ≤ (vecMax v / vecMin v) / (1 - ρ) :=
  ⟨pf_sandwich_lower_uniform hQ hv hρ1 heig hh i,
    pf_sandwich_upper_uniform hQ hv hρ1 heig hh i⟩

/-- **Proposition 2.4, displayed form.** With `H₂ = max h`,
`1 / (1 - ρ) ≤ max h ≤ (v_max / v_min) / (1 - ρ)`. -/
theorem proposition_2_4 [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) :
    1 / (1 - ρ) ≤ vecMax h ∧
      vecMax h ≤ (vecMax v / vecMin v) / (1 - ρ) := by
  have hpos : 0 < 1 - ρ := by linarith
  constructor
  · obtain ⟨i, hi⟩ := exists_eq_vecMax v
    have hlow := pf_sandwich_lower hQ hv hρ1 heig hh i
    have hvi : v i / ((1 - ρ) * vecMax v) = 1 / (1 - ρ) := by
      rw [hi]
      have hvne := ne_of_gt (vecMax_pos hv)
      have hρne : (1 - ρ) ≠ 0 := ne_of_gt hpos
      field_simp
    rw [hvi] at hlow
    exact hlow.trans (le_vecMax h i)
  · obtain ⟨i, hi⟩ := exists_eq_vecMax h
    rw [← hi]
    exact pf_sandwich_upper_uniform hQ hv hρ1 heig hh i

/-- The minimum of `h` is at least `(v_min / v_max) / (1 - ρ)`. -/
theorem pf_min_lower [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) :
    (vecMin v / vecMax v) / (1 - ρ) ≤ vecMin h := by
  obtain ⟨i, hi⟩ := exists_eq_vecMin h
  rw [← hi]
  exact pf_sandwich_lower_uniform hQ hv hρ1 heig hh i

/-- The minimum of `h` is positive. -/
theorem pf_min_pos [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) :
    0 < vecMin h := by
  have hpos : 0 < 1 - ρ := by linarith
  have h1 := pf_min_lower hQ hv hρ1 heig hh
  have h2 : 0 < (vecMin v / vecMax v) / (1 - ρ) :=
    div_pos (div_pos (vecMin_pos hv) (vecMax_pos hv)) hpos
  linarith

/-- **Ratio bound.** `max h / min h ≤ (v_max / v_min)²`. -/
theorem pf_max_min_ratio [Nonempty ι]
    (hQ : ∀ i j, 0 ≤ Q i j) (hv : ∀ i, 0 < v i) (hρ1 : ρ < 1)
    (heig : Q.mulVec v = ρ • v) (hh : AbsorptionEquation Q h) :
    vecMax h / vecMin h ≤ (vecMax v / vecMin v) ^ 2 := by
  have hpos : 0 < 1 - ρ := by linarith
  have hminpos := pf_min_pos hQ hv hρ1 heig hh
  have hupper : vecMax h ≤ (vecMax v / vecMin v) / (1 - ρ) :=
    (proposition_2_4 hQ hv hρ1 heig hh).2
  have hlower := pf_min_lower hQ hv hρ1 heig hh
  rw [div_le_iff₀ hminpos]
  have hratio : 0 ≤ (vecMax v / vecMin v) ^ 2 := sq_nonneg _
  calc vecMax h ≤ (vecMax v / vecMin v) / (1 - ρ) := hupper
    _ = (vecMax v / vecMin v) ^ 2 * ((vecMin v / vecMax v) / (1 - ρ)) := by
        have hvmax := ne_of_gt (vecMax_pos hv)
        have hvmin := ne_of_gt (vecMin_pos hv)
        field_simp
    _ ≤ (vecMax v / vecMin v) ^ 2 * vecMin h :=
        mul_le_mul_of_nonneg_left hlower hratio

end Comparison

end Rime.Paper26
