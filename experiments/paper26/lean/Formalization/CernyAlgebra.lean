import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity

/-!
# Paper XXVI v2.0: algebraic skeleton of the diffusive Černý pair chain

Section 4 of Paper XXVI v2.0.  States of `C_n` are `0, …, n - 1`, and a pair
is written `{i, j}` with `0 ≤ i < j ≤ n - 1`.  All mean vectors are rational.

* **Lemma 4.1 (phase reduction).**  The mean vector `H` of the Černý pair
  chain is defined by its first-step equations.  If `g` solves the reduced
  boundary system for `g d = H(0, d)`, then `H(i, j) = g (j - i) - 2 i`
  solves every first-step equation, and the solution is unique.  Hence
  `H(i, j) ≤ g (j - i)`, so a worst pair can be chosen with left endpoint `0`.
* **Theorem 4.2.**  The quadratic `g d = 2 d (2 n (n - 1) - (2 n - 1) d)`
  solves the reduced system; it is unique; and for `n ≥ 3` its maximum over
  `1 ≤ d ≤ n - 1` is `n³ - (3/2) n² + (n mod 2) / 2`, Gusev's uniform-input
  worst-pair mean.
* **Lemma 4.4 (exact base spectrum).**  For the base operator `R₀` of
  Lemma 4.3 and `θ = π / (2 n - 1)`, the vectors `u_k(d) = sin (2 k d θ)`
  satisfy `(R₀ u_k)(d) = 2 (-1)^(k+1) cos (k θ) u_k(d)`, i.e. they are
  eigenvectors of `R₀ / 2` with eigenvalues `(-1)^(k+1) cos (k θ)`.  The
  Perron vector `u₁(d) = sin (2 d θ)` is positive and its eigenvalue
  `cos θ` is positive.

The finite sine orthogonality identity of Lemma 4.4 is not formalized here;
the eigenbasis and full-spectrum conclusion that uses it stays in the
manuscript.
-/

namespace Rime.Paper26

/-! ### The Černý pair chain -/

/-- Letter `a`: `x ↦ x + 1 mod n`. -/
def cernyA (n x : ℕ) : ℕ := (x + 1) % n

/-- Letter `b`: `n - 1 ↦ 0`, and every other state is fixed. -/
def cernyB (n x : ℕ) : ℕ := if x = n - 1 then 0 else x

/-- First-step equation of the uniform-input pair chain at the pair `{i, j}`,
`i < j`.  The value of a merged image is `0`; `H` is read on ordered
representatives through `min` and `max`. -/
def CernyPairEquation (n : ℕ) (H : ℕ → ℕ → ℚ) (i j : ℕ) : Prop :=
  H i j = 1
    + (if cernyA n i = cernyA n j then 0
        else H (min (cernyA n i) (cernyA n j)) (max (cernyA n i) (cernyA n j))) / 2
    + (if cernyB n i = cernyB n j then 0
        else H (min (cernyB n i) (cernyB n j)) (max (cernyB n i) (cernyB n j))) / 2

/-- `H` solves the pair-chain system on all distinct pairs. -/
def CernyPairSolution (n : ℕ) (H : ℕ → ℕ → ℚ) : Prop :=
  ∀ i j, i < j → j < n → CernyPairEquation n H i j

/-- The reduced boundary system for `g d = H(0, d)`, `1 ≤ d ≤ n - 1`. -/
def CernyReducedSystem (n : ℕ) (g : ℕ → ℚ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 2 →
      g d = 2 * ((n : ℚ) - 1 - d) + 1 + (g (n - d) + g (n - 1 - d)) / 2) ∧
    g (n - 1) = 1 + g 1 / 2

/-- Phase extension of a reduced vector: `H(i, j) = g (j - i) - 2 i`. -/
def phaseExtend (g : ℕ → ℚ) (i j : ℕ) : ℚ := g (j - i) - 2 * i

/-! #### Elementary transition computations -/

theorem cernyA_of_lt {n x : ℕ} (h : x + 1 < n) : cernyA n x = x + 1 :=
  Nat.mod_eq_of_lt h

theorem cernyA_last {n : ℕ} (hn : 1 ≤ n) : cernyA n (n - 1) = 0 := by
  unfold cernyA
  rw [Nat.sub_add_cancel hn, Nat.mod_self]

theorem cernyB_of_ne {n x : ℕ} (h : x ≠ n - 1) : cernyB n x = x := by
  simp [cernyB, h]

theorem cernyB_last (n : ℕ) : cernyB n (n - 1) = 0 := by
  simp [cernyB]

/-! #### Interior and boundary forms of the pair equations -/

/-- Interior equation, `j < n - 1`: `H(i, j) = 2 + H(i + 1, j + 1)`. -/
theorem cernyPairEquation_interior {n : ℕ} {H : ℕ → ℕ → ℚ} {i j : ℕ}
    (hij : i < j) (hj : j + 1 < n) :
    CernyPairEquation n H i j ↔ H i j = 2 + H (i + 1) (j + 1) := by
  unfold CernyPairEquation
  have hai : cernyA n i = i + 1 := cernyA_of_lt (by omega)
  have haj : cernyA n j = j + 1 := cernyA_of_lt hj
  have hbi : cernyB n i = i := cernyB_of_ne (by omega)
  have hbj : cernyB n j = j := cernyB_of_ne (by omega)
  rw [hai, haj, hbi, hbj]
  simp only [show i + 1 ≠ j + 1 by omega, show i ≠ j by omega, if_false]
  rw [min_eq_left (by omega : i + 1 ≤ j + 1), max_eq_right (by omega : i + 1 ≤ j + 1),
    min_eq_left hij.le, max_eq_right hij.le]
  constructor <;> intro h <;> linarith

/-- Boundary equation, `j = n - 1` and `1 ≤ i`:
`H(i, n - 1) = 1 + (H(0, i + 1) + H(0, i)) / 2`. -/
theorem cernyPairEquation_boundary {n : ℕ} {H : ℕ → ℕ → ℚ} {i : ℕ}
    (hn : 3 ≤ n) (hi : 1 ≤ i) (hi' : i + 1 < n) :
    CernyPairEquation n H i (n - 1) ↔
      H i (n - 1) = 1 + (H 0 (i + 1) + H 0 i) / 2 := by
  unfold CernyPairEquation
  have hai : cernyA n i = i + 1 := cernyA_of_lt hi'
  have haj : cernyA n (n - 1) = 0 := cernyA_last (by omega)
  have hbi : cernyB n i = i := cernyB_of_ne (by omega)
  have hbj : cernyB n (n - 1) = 0 := cernyB_last n
  rw [hai, haj, hbi, hbj]
  simp only [show i + 1 ≠ 0 by omega, show i ≠ 0 by omega, if_false]
  rw [min_eq_right (by omega : 0 ≤ i + 1), max_eq_left (by omega : 0 ≤ i + 1),
    min_eq_right (by omega : 0 ≤ i), max_eq_left (by omega : 0 ≤ i)]
  constructor <;> intro h <;> linarith

/-- Last boundary equation, `{0, n - 1}`: the letter `b` merges the pair. -/
theorem cernyPairEquation_last {n : ℕ} {H : ℕ → ℕ → ℚ} (hn : 3 ≤ n) :
    CernyPairEquation n H 0 (n - 1) ↔ H 0 (n - 1) = 1 + H 0 1 / 2 := by
  unfold CernyPairEquation
  have hai : cernyA n 0 = 1 := cernyA_of_lt (by omega)
  have haj : cernyA n (n - 1) = 0 := cernyA_last (by omega)
  have hbi : cernyB n 0 = 0 := cernyB_of_ne (by omega)
  have hbj : cernyB n (n - 1) = 0 := cernyB_last n
  rw [hai, haj, hbi, hbj]
  simp only [show (1 : ℕ) ≠ 0 by omega, if_false, if_true]
  rw [min_eq_right (by omega : 0 ≤ 1), max_eq_left (by omega : 0 ≤ 1)]
  constructor <;> intro h <;> linarith

/-! ### Lemma 4.1 -/

/-- **Lemma 4.1, interior recurrence.**  Every solution of the pair-chain
system satisfies `H(i, j) = 2 + H(i + 1, j + 1)` while `j < n - 1`. -/
theorem lemma_4_1_interior {n : ℕ} {H : ℕ → ℕ → ℚ} (hH : CernyPairSolution n H)
    {i j : ℕ} (hij : i < j) (hj : j + 1 < n) :
    H i j = 2 + H (i + 1) (j + 1) :=
  (cernyPairEquation_interior hij hj).mp (hH i j hij (by omega))

/-- **Lemma 4.1, existence.**  If `g` solves the reduced boundary system,
then `H(i, j) = g (j - i) - 2 i` solves the pair-chain system. -/
theorem lemma_4_1_phase_solution {n : ℕ} (hn : 3 ≤ n) {g : ℕ → ℚ}
    (hg : CernyReducedSystem n g) :
    CernyPairSolution n (phaseExtend g) := by
  obtain ⟨hint, hlast⟩ := hg
  intro i j hij hjn
  by_cases hj : j + 1 < n
  · rw [cernyPairEquation_interior hij hj]
    unfold phaseExtend
    have : j + 1 - (i + 1) = j - i := by omega
    rw [this]
    push_cast
    ring
  · have hj' : j = n - 1 := by omega
    subst hj'
    by_cases hi : i = 0
    · subst hi
      rw [cernyPairEquation_last hn]
      simpa [phaseExtend] using hlast
    · rw [cernyPairEquation_boundary hn (by omega) (by omega)]
      have hd := hint (n - 1 - i) (by omega) (by omega)
      simp only [phaseExtend, Nat.sub_zero, Nat.cast_zero, mul_zero, sub_zero]
      rw [show n - (n - 1 - i) = i + 1 by omega,
        show n - 1 - (n - 1 - i) = i by omega] at hd
      have hcast : ((n - 1 - i : ℕ) : ℚ) = (n : ℚ) - 1 - i := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [hcast] at hd
      linarith

/-- Interior propagation toward the boundary: while the right endpoint stays
below n - 1, H(i, j) = 2 t + H(i + t, j + t). -/
theorem cerny_interior_iterate {n : ℕ} {H : ℕ → ℕ → ℚ} (hH : CernyPairSolution n H) :
    ∀ t i j, i < j → j + t < n → H i j = 2 * t + H (i + t) (j + t) := by
  intro t
  induction t with
  | zero => intro i j _ _; simp
  | succ t ih =>
      intro i j hij hjt
      have h1 := ih i j hij (by omega)
      have h2 := lemma_4_1_interior hH (i := i + t) (j := j + t) (by omega) (by omega)
      rw [show i + t + 1 = i + (t + 1) by omega, show j + t + 1 = j + (t + 1) by omega] at h2
      push_cast
      linarith

/-- The gap vector of a pair-chain solution satisfies the reduced system. -/
theorem cerny_gap_reduced {n : ℕ} (hn : 3 ≤ n) {H : ℕ → ℕ → ℚ}
    (hH : CernyPairSolution n H) :
    CernyReducedSystem n (fun d => H 0 d) := by
  constructor
  · intro d hd1 hd2
    -- advance {0, d} until the right endpoint reaches n - 1
    have hit := cerny_interior_iterate hH (n - 1 - d) 0 d (by omega) (by omega)
    rw [show d + (n - 1 - d) = n - 1 by omega, Nat.zero_add] at hit
    set i := n - 1 - d with hi
    have hb := (cernyPairEquation_boundary hn (i := i) (by omega) (by omega)).mp
      (hH i (n - 1) (by omega) (by omega))
    rw [show i + 1 = n - d by omega, show i = n - 1 - d by omega] at hb
    have hcast : ((n - 1 - d : ℕ) : ℚ) = (n : ℚ) - 1 - d := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    simp only at hit hb ⊢
    rw [← hcast]
    linarith
  · have hb := (cernyPairEquation_last (H := H) hn).mp (hH 0 (n - 1) (by omega) (by omega))
    simpa using hb

/-- Boundary phase formula for a solution of the pair-chain system:
H(i, n - 1) = H(0, n - 1 - i) - 2 i. -/
theorem cerny_boundary_phase {n : ℕ} {H : ℕ → ℕ → ℚ}
    (hH : CernyPairSolution n H) {i : ℕ} (hi : i < n - 1) :
    H i (n - 1) = H 0 (n - 1 - i) - 2 * i := by
  have hit := cerny_interior_iterate hH i 0 (n - 1 - i) (by omega) (by omega)
  rw [show n - 1 - i + i = n - 1 by omega, Nat.zero_add] at hit
  linarith

/-- **Lemma 4.1, phase formula.**  Every solution of the pair-chain system
satisfies H(i, j) = H(0, j - i) - 2 i. -/
theorem lemma_4_1_phase_formula {n : ℕ} {H : ℕ → ℕ → ℚ}
    (hH : CernyPairSolution n H) {i j : ℕ} (hij : i < j) (hjn : j < n) :
    H i j = H 0 (j - i) - 2 * i := by
  have hit := cerny_interior_iterate hH (n - 1 - j) i j hij (by omega)
  rw [show j + (n - 1 - j) = n - 1 by omega] at hit
  have hb := cerny_boundary_phase hH (i := i + (n - 1 - j)) (by omega)
  rw [show n - 1 - (i + (n - 1 - j)) = j - i by omega] at hb
  have hc : ((i + (n - 1 - j) : ℕ) : ℚ) = i + ((n - 1 - j : ℕ) : ℚ) := by push_cast; ring
  rw [hc] at hb
  linarith

/-- **Lemma 4.1, consequence.**  H(i, j) ≤ H(0, j - i), so a worst pair
can always be chosen with left endpoint 0. -/
theorem lemma_4_1_le_gap {n : ℕ} {H : ℕ → ℕ → ℚ}
    (hH : CernyPairSolution n H) {i j : ℕ} (hij : i < j) (hjn : j < n) :
    H i j ≤ H 0 (j - i) := by
  have := lemma_4_1_phase_formula hH hij hjn
  have hi : (0 : ℚ) ≤ i := Nat.cast_nonneg i
  linarith

/-- **Lemma 4.1, uniqueness.**  The pair-chain system has at most one
solution: two solutions have the same gap vector by the reduced system
(proved unique in `cernyReduced_unique`), hence agree by the phase formula. -/
theorem cernyPairSolution_unique_of_reduced {n : ℕ} (hn : 3 ≤ n)
    (huniq : ∀ g g' : ℕ → ℚ, CernyReducedSystem n g → CernyReducedSystem n g' →
      ∀ d, 1 ≤ d → d ≤ n - 1 → g d = g' d)
    {H H' : ℕ → ℕ → ℚ} (hH : CernyPairSolution n H) (hH' : CernyPairSolution n H')
    {i j : ℕ} (hij : i < j) (hjn : j < n) :
    H i j = H' i j := by
  have h1 := lemma_4_1_phase_formula hH hij hjn
  have h2 := lemma_4_1_phase_formula hH' hij hjn
  have h3 := huniq _ _ (cerny_gap_reduced hn hH) (cerny_gap_reduced hn hH')
    (j - i) (by omega) (by omega)
  linarith

/-! ### Uniqueness of the reduced system -/

/-- A directed step of the boundary dependency graph: from d one reaches
n - d, and, for d ≤ n - 2, also n - 1 - d. -/
def ReducedStep (n d d' : ℕ) : Prop :=
  (d' = n - d) ∨ (d ≤ n - 2 ∧ d' = n - 1 - d)

/-- Reachability in the boundary dependency graph. -/
inductive ReducedReach (n : ℕ) : ℕ → ℕ → Prop
  | refl (d : ℕ) : ReducedReach n d d
  | tail {d d' d'' : ℕ} : ReducedReach n d d' → ReducedStep n d' d'' → ReducedReach n d d''

theorem ReducedReach.trans {n : ℕ} {d d' d'' : ℕ}
    (h1 : ReducedReach n d d') (h2 : ReducedReach n d' d'') : ReducedReach n d d'' := by
  induction h2 with
  | refl => exact h1
  | tail _ hs ih => exact ReducedReach.tail ih hs

/-- Every distance 1 ≤ d ≤ n - 1 reaches the last distance n - 1. -/
theorem reducedReach_last {n : ℕ} (hn : 3 ≤ n) :
    ∀ e d, n - 1 - d = e → 1 ≤ d → d ≤ n - 1 → ReducedReach n d (n - 1) := by
  intro e
  induction e with
  | zero =>
      intro d he hd1 hd2
      have hd : d = n - 1 := by omega
      subst hd
      exact ReducedReach.refl _
  | succ e ih =>
      intro d he hd1 hd2
      have hdle : d ≤ n - 2 := by omega
      -- d → n - 1 - d → d + 1
      have h1 : ReducedStep n d (n - 1 - d) := Or.inr ⟨hdle, rfl⟩
      have h2 : ReducedStep n (n - 1 - d) (d + 1) := Or.inl (by omega)
      have h3 : ReducedReach n (d + 1) (n - 1) := ih (d + 1) (by omega) (by omega) (by omega)
      exact (ReducedReach.tail (ReducedReach.tail (ReducedReach.refl d) h1) h2).trans h3

/-- Steps stay inside the distance range 1, …, n - 1. -/
theorem reducedStep_range {n : ℕ} (hn : 3 ≤ n) {d d' : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hs : ReducedStep n d d') : 1 ≤ d' ∧ d' ≤ n - 1 := by
  rcases hs with h | ⟨_, h⟩ <;> omega

theorem reducedReach_range {n : ℕ} (hn : 3 ≤ n) {d d' : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1)
    (hr : ReducedReach n d d') : 1 ≤ d' ∧ d' ≤ n - 1 := by
  induction hr with
  | refl => exact ⟨hd1, hd2⟩
  | tail _ hs ih => exact reducedStep_range hn ih.1 ih.2 hs

/-- Homogeneous reduced system: satisfied by the difference of two solutions. -/
def CernyReducedHomogeneous (n : ℕ) (δ : ℕ → ℚ) : Prop :=
  (∀ d, 1 ≤ d → d ≤ n - 2 → δ d = (δ (n - d) + δ (n - 1 - d)) / 2) ∧
    δ (n - 1) = δ 1 / 2

/-- If |δ| ≤ M on the range and δ d = c with |c| = M, then every successor
step keeps the value c. -/
theorem homogeneous_step_const {n : ℕ} (hn : 3 ≤ n) {δ : ℕ → ℚ}
    (hδ : CernyReducedHomogeneous n δ) {M c : ℚ}
    (hbound : ∀ e, 1 ≤ e → e ≤ n - 1 → |δ e| ≤ M) (hcM : |c| = M)
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) (hdc : δ d = c) :
    ∀ d', ReducedStep n d d' → δ d' = c := by
  intro d' hs
  have hM0 : 0 ≤ M := by rw [← hcM]; exact abs_nonneg c
  -- averaging step for d ≤ n - 2
  have havg : ∀ d, 1 ≤ d → d ≤ n - 2 → δ d = c →
      δ (n - d) = c ∧ δ (n - 1 - d) = c := by
    intro d hd1 hdle hdc
    have heq := hδ.1 d hd1 hdle
    rw [hdc] at heq
    have hb1 := hbound (n - d) (by omega) (by omega)
    have hb2 := hbound (n - 1 - d) (by omega) (by omega)
    rw [← hcM] at hb1 hb2
    have hx1 : δ (n - d) = c ∧ δ (n - 1 - d) = c := by
      rcases le_or_gt 0 c with hc | hc
      · have u1 := le_abs_self (δ (n - d))
        have u2 := le_abs_self (δ (n - 1 - d))
        rw [abs_of_nonneg hc] at hb1 hb2
        constructor <;> linarith
      · have u1 := neg_abs_le (δ (n - d))
        have u2 := neg_abs_le (δ (n - 1 - d))
        rw [abs_of_neg hc] at hb1 hb2
        constructor <;> linarith
    exact hx1
  rcases hs with h | ⟨hdle, h⟩
  · subst h
    by_cases hdl : d = n - 1
    · subst hdl
      rw [show n - (n - 1) = 1 by omega]
      have hlast := hδ.2
      rw [hdc] at hlast
      have hb := hbound 1 (by omega) (by omega)
      have habs : |δ 1| = 2 * |c| := by
        have e : δ 1 = 2 * c := by linarith
        rw [e, abs_mul]
        norm_num
      have hc0 : c = 0 := by
        have : |c| = 0 := by linarith [abs_nonneg c]
        exact abs_eq_zero.mp this
      linarith
    · have hdle : d ≤ n - 2 := by omega
      exact (havg d hd1 hdle hdc).1
  · subst h
    exact (havg d hd1 hdle hdc).2

/-- The constant value propagates along reachability. -/
theorem homogeneous_reach_const {n : ℕ} (hn : 3 ≤ n) {δ : ℕ → ℚ}
    (hδ : CernyReducedHomogeneous n δ) {M c : ℚ}
    (hbound : ∀ e, 1 ≤ e → e ≤ n - 1 → |δ e| ≤ M) (hcM : |c| = M)
    {d d' : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) (hdc : δ d = c)
    (hr : ReducedReach n d d') : δ d' = c := by
  induction hr with
  | refl => exact hdc
  | tail hr hs ih =>
      rename_i x y
      have hx := reducedReach_range hn hd1 hd2 hr
      exact homogeneous_step_const hn hδ hbound hcM hx.1 hx.2 ih y hs

/-- A homogeneous reduced solution vanishes on 1, …, n - 1. -/
theorem cernyReducedHomogeneous_eq_zero {n : ℕ} (hn : 3 ≤ n) {δ : ℕ → ℚ}
    (hδ : CernyReducedHomogeneous n δ) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    δ d = 0 := by
  -- maximum of |δ| on the range
  let S : Finset ℕ := Finset.Icc 1 (n - 1)
  have hS : S.Nonempty := ⟨1, by simp [S]; omega⟩
  obtain ⟨d₀, hd₀, hmax⟩ := S.exists_max_image (fun e => |δ e|) hS
  set M := |δ d₀| with hM
  have hbound : ∀ e, 1 ≤ e → e ≤ n - 1 → |δ e| ≤ M := by
    intro e he1 he2
    exact hmax e (by simp [S]; omega)
  have hd₀1 : 1 ≤ d₀ := (Finset.mem_Icc.mp hd₀).1
  have hd₀2 : d₀ ≤ n - 1 := (Finset.mem_Icc.mp hd₀).2
  have hreach := reducedReach_last hn (n - 1 - d₀) d₀ rfl hd₀1 hd₀2
  have hlast : δ (n - 1) = δ d₀ :=
    homogeneous_reach_const hn hδ hbound (c := δ d₀) rfl hd₀1 hd₀2 rfl hreach
  -- at n - 1, δ 1 = 2 δ (n - 1)
  have h1 := hδ.2
  have hb1 := hbound 1 (by omega) (by omega)
  have habs : |δ 1| = 2 * M := by
    have e : δ 1 = 2 * δ d₀ := by linarith
    rw [e, abs_mul, hM]
    norm_num
  have hM0 : M = 0 := by linarith [abs_nonneg (δ d₀)]
  have hd := hbound d hd1 hd2
  rw [hM0] at hd
  exact abs_eq_zero.mp (le_antisymm hd (abs_nonneg _))

/-- **Uniqueness of the reduced boundary system.** Two solutions agree on
1, …, n - 1. -/
theorem cernyReduced_unique {n : ℕ} (hn : 3 ≤ n) {g g' : ℕ → ℚ}
    (hg : CernyReducedSystem n g) (hg' : CernyReducedSystem n g')
    {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) : g d = g' d := by
  have hδ : CernyReducedHomogeneous n (fun e => g e - g' e) := by
    constructor
    · intro e he1 he2
      have a := hg.1 e he1 he2
      have b := hg'.1 e he1 he2
      linarith
    · have a := hg.2
      have b := hg'.2
      linarith
  have := cernyReducedHomogeneous_eq_zero hn hδ hd1 hd2
  linarith

/-- **Lemma 4.1, uniqueness.** The Černý pair-chain system has at most one
solution on distinct pairs. -/
theorem lemma_4_1_unique {n : ℕ} (hn : 3 ≤ n) {H H' : ℕ → ℕ → ℚ}
    (hH : CernyPairSolution n H) (hH' : CernyPairSolution n H')
    {i j : ℕ} (hij : i < j) (hjn : j < n) : H i j = H' i j :=
  cernyPairSolution_unique_of_reduced hn
    (fun _ _ hg hg' _ hd1 hd2 => cernyReduced_unique hn hg hg' hd1 hd2)
    hH hH' hij hjn

/-! ### Theorem 4.2 -/

/-- The explicit quadratic `g d = 2 d (2 n (n - 1) - (2 n - 1) d)`. -/
def cernyG (n d : ℕ) : ℚ :=
  2 * d * (2 * n * ((n : ℚ) - 1) - (2 * n - 1) * d)

/-- **Theorem 4.2, substitution.**  The quadratic solves the reduced system. -/
theorem cernyG_reduced {n : ℕ} (hn : 3 ≤ n) : CernyReducedSystem n (cernyG n) := by
  constructor
  · intro d hd1 hd2
    unfold cernyG
    have e1 : ((n - d : ℕ) : ℚ) = (n : ℚ) - d := by
      rw [Nat.cast_sub (by omega)]
    have e2 : ((n - 1 - d : ℕ) : ℚ) = (n : ℚ) - 1 - d := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e1, e2]
    ring
  · unfold cernyG
    have e : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [e]
    push_cast
    ring

/-- **Theorem 4.2, pair-chain solution.**  The phase extension of the
quadratic solves every first-step equation of the Černý pair chain. -/
theorem theorem_4_2_pair_solution {n : ℕ} (hn : 3 ≤ n) :
    CernyPairSolution n (phaseExtend (cernyG n)) :=
  lemma_4_1_phase_solution hn (cernyG_reduced hn)

/-- Gusev's uniform-input worst-pair value `n³ - (3/2) n² + (n mod 2) / 2`. -/
def gusevMean (n : ℕ) : ℚ := (n : ℚ) ^ 3 - 3 / 2 * (n : ℚ) ^ 2 + (n % 2 : ℕ) / 2

/-- Central integer distance. -/
def centralDistance (n : ℕ) : ℕ := n / 2

theorem centralDistance_even {m : ℕ} : centralDistance (2 * m) = m := by
  unfold centralDistance; omega

theorem centralDistance_odd {m : ℕ} : centralDistance (2 * m + 1) = m := by
  unfold centralDistance; omega

/-- Difference of quadratic values. -/
theorem cernyG_sub (n a b : ℕ) :
    cernyG n a - cernyG n b =
      2 * ((a : ℚ) - b) * (2 * n * ((n : ℚ) - 1) - (2 * n - 1) * ((a : ℚ) + b)) := by
  unfold cernyG
  ring

/-- **Theorem 4.2, maximality.**  The quadratic is maximal at the central
integer distance. -/
theorem cernyG_le_central {n : ℕ} (hn : 3 ≤ n) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    cernyG n d ≤ cernyG n (centralDistance n) := by
  have hc : centralDistance n = n / 2 := rfl
  set c := centralDistance n with hc'
  have hdiff := cernyG_sub n c d
  have hdm0 := Nat.div_add_mod n 2
  have hmlt := Nat.mod_lt n (show 0 < 2 by omega)
  have hlow : n ≤ 2 * (n / 2) + 1 := by omega
  have hhigh : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hcn : n = 2 * c ∨ n = 2 * c + 1 := by
    rw [hc]; omega
  have hc1 : 1 ≤ c := by
    rw [hc]; omega
  have hsumA : ∀ e, e < c → c + e ≤ n - 1 := by
    intro e he; rw [hc] at he ⊢; omega
  have hsumB : ∀ e, c < e → e ≤ n - 1 → n ≤ c + e := by
    intro e he he2; rw [hc] at he ⊢; omega
  have key : 0 ≤ ((c : ℚ) - d) *
      (2 * n * ((n : ℚ) - 1) - (2 * n - 1) * ((c : ℚ) + d)) := by
    rcases lt_trichotomy d c with hdm | hdm | hdm
    · -- d < c, so c + d ≤ n - 1
      have hsum : c + d ≤ n - 1 := hsumA d hdm
      have hsum' : (c : ℚ) + d ≤ (n : ℚ) - 1 := by
        have : ((c + d : ℕ) : ℚ) ≤ ((n - 1 : ℕ) : ℚ) := by exact_mod_cast hsum
        rwa [Nat.cast_add, Nat.cast_sub (by omega), Nat.cast_one] at this
      have hbr : (0 : ℚ) ≤ 2 * n * ((n : ℚ) - 1) - (2 * n - 1) * ((c : ℚ) + d) := by
        have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have hpos : (0 : ℚ) ≤ (c : ℚ) - d := by
        have : (d : ℚ) ≤ c := by exact_mod_cast hdm.le
        linarith
      exact mul_nonneg hpos hbr
    · -- d = c
      subst hdm
      simp
    · -- c < d, so c + d ≥ n + 1
      have hsum : n ≤ c + d := hsumB d hdm hd2
      have hsum' : (n : ℚ) ≤ (c : ℚ) + d := by exact_mod_cast hsum
      have hbr : 2 * n * ((n : ℚ) - 1) - (2 * n - 1) * ((c : ℚ) + d) ≤ 0 := by
        have hn1 : (1 : ℚ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        nlinarith
      have hneg : (c : ℚ) - d ≤ 0 := by
        have : (c : ℚ) < d := by exact_mod_cast hdm
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hneg hbr
  linarith

/-- **Theorem 4.2, central value.**  The value at the central distance is
Gusev's formula. -/
theorem cernyG_central_eq_gusev {n : ℕ} (hn : 3 ≤ n) :
    cernyG n (centralDistance n) = gusevMean n := by
  unfold cernyG gusevMean
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · have hn2 : n = 2 * m := by omega
    subst hn2
    rw [centralDistance_even, Nat.mul_mod_right]
    push_cast
    ring
  · have hn2 : n = 2 * m + 1 := by omega
    subst hn2
    rw [centralDistance_odd, Nat.mul_add_mod]
    push_cast
    ring

/-- **Theorem 4.2 (Gusev's uniform-input worst-pair mean, recovered).**
For `n ≥ 3`, the quadratic solves the reduced boundary system, its phase
extension solves the Černý pair-chain system, and the maximum of the
quadratic over `1 ≤ d ≤ n - 1` equals `n³ - (3/2) n² + (n mod 2) / 2`.
By Lemma 4.1 this maximum is the worst-pair mean `H₂(C_n)`. -/
theorem theorem_4_2 {n : ℕ} (hn : 3 ≤ n) :
    CernyReducedSystem n (cernyG n) ∧
      CernyPairSolution n (phaseExtend (cernyG n)) ∧
      (∀ d, 1 ≤ d → d ≤ n - 1 → cernyG n d ≤ gusevMean n) ∧
      cernyG n (centralDistance n) = gusevMean n ∧
      1 ≤ centralDistance n ∧ centralDistance n ≤ n - 1 := by
  refine ⟨cernyG_reduced hn, theorem_4_2_pair_solution hn, ?_,
    cernyG_central_eq_gusev hn, ?_, ?_⟩
  · intro d hd1 hd2
    rw [← cernyG_central_eq_gusev hn]
    exact cernyG_le_central hn hd1 hd2
  · unfold centralDistance; omega
  · unfold centralDistance; omega

/-! ### Lemma 4.4: exact base spectrum -/

open Real

/-- `θ = π / (2 n - 1)`. -/
noncomputable def cernyTheta (n : ℕ) : ℝ := π / (2 * n - 1)

/-- The discrete sine vector `u_k(d) = sin (2 k d θ)`. -/
noncomputable def cernySine (n k d : ℕ) : ℝ :=
  Real.sin (2 * k * d * cernyTheta n)

/-- The eigenvalue `λ_k = (-1)^(k+1) cos (k θ)` of `R₀ / 2`. -/
noncomputable def cernyEigenvalue (n k : ℕ) : ℝ :=
  (-1) ^ (k + 1) * Real.cos (k * cernyTheta n)

/-- The base operator `R₀` of Lemma 4.3, applied to a vector indexed by
distances `1, …, n - 1`:
`(R₀ u)(d) = u(n - d) + u(n - 1 - d)` for `d ≤ n - 2`, and
`(R₀ u)(n - 1) = u(1)`. -/
noncomputable def baseOp (n : ℕ) (u : ℕ → ℝ) (d : ℕ) : ℝ :=
  if d = n - 1 then u 1 else u (n - d) + u (n - 1 - d)

theorem cernyTheta_mul (n : ℕ) (hn : 1 ≤ n) :
    ((2 * n - 1 : ℕ) : ℝ) * cernyTheta n = π := by
  unfold cernyTheta
  have hcast : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [hcast]
  have hne : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ 2 * n := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    intro h; linarith
  rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hne, mul_one]

theorem two_n_theta {n : ℕ} (hn : 1 ≤ n) :
    2 * n * cernyTheta n = π + cernyTheta n := by
  have h := cernyTheta_mul n hn
  have e : ((2 * n - 1 : ℕ) : ℝ) = 2 * n - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e] at h
  linarith

/-- `2 (n - 1) θ = π - θ`. -/
theorem two_n_sub_one_theta {n : ℕ} (hn : 1 ≤ n) :
    2 * ((n : ℝ) - 1) * cernyTheta n = π - cernyTheta n := by
  have h := two_n_theta hn
  linarith

theorem cernySine_reflect_left {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) (hd : d ≤ n) :
    cernySine n k (n - d) =
      (-1) ^ (k + 1) * Real.sin (2 * k * d * cernyTheta n - k * cernyTheta n) := by
  unfold cernySine
  have e : ((n - d : ℕ) : ℝ) = (n : ℝ) - d := by rw [Nat.cast_sub hd]
  rw [e]
  have arg : 2 * (k : ℝ) * ((n : ℝ) - d) * cernyTheta n =
      (k : ℝ) * π + ((k : ℝ) * cernyTheta n - 2 * k * d * cernyTheta n) := by
    have h := two_n_theta hn
    linear_combination (k : ℝ) * h
  rw [arg, add_comm ((k : ℝ) * π), Real.sin_add_nat_mul_pi]
  have hneg : (k : ℝ) * cernyTheta n - 2 * k * d * cernyTheta n =
      -(2 * k * d * cernyTheta n - k * cernyTheta n) := by ring
  rw [hneg, Real.sin_neg]
  ring

theorem cernySine_reflect_right {n : ℕ} (hn : 1 ≤ n) (k d : ℕ) (hd : d ≤ n - 1) :
    cernySine n k (n - 1 - d) =
      (-1) ^ (k + 1) * Real.sin (2 * k * d * cernyTheta n + k * cernyTheta n) := by
  unfold cernySine
  have e : ((n - 1 - d : ℕ) : ℝ) = (n : ℝ) - 1 - d := by
    rw [Nat.cast_sub hd, Nat.cast_sub (by omega)]
    push_cast
    ring
  rw [e]
  have arg : 2 * (k : ℝ) * ((n : ℝ) - 1 - d) * cernyTheta n =
      (k : ℝ) * π + (-((k : ℝ) * cernyTheta n + 2 * k * d * cernyTheta n)) := by
    have h := two_n_sub_one_theta hn
    linear_combination (k : ℝ) * h
  rw [arg, add_comm ((k : ℝ) * π), Real.sin_add_nat_mul_pi, Real.sin_neg]
  have hneg : (k : ℝ) * cernyTheta n + 2 * k * d * cernyTheta n =
      2 * k * d * cernyTheta n + k * cernyTheta n := by ring
  rw [hneg]
  ring

/-- **Lemma 4.4, eigenvalue equation.**  For `1 ≤ k` and `1 ≤ d ≤ n - 1`,
`(R₀ u_k)(d) = 2 λ_k u_k(d)`, so `u_k` is an eigenvector of `R₀ / 2` with
eigenvalue `λ_k = (-1)^(k+1) cos (k θ)`. -/
theorem lemma_4_4_eigen {n : ℕ} (hn : 2 ≤ n) (k d : ℕ) (hd1 : 1 ≤ d) (hd2 : d ≤ n - 1) :
    baseOp n (cernySine n k) d = 2 * cernyEigenvalue n k * cernySine n k d := by
  unfold baseOp cernyEigenvalue cernySine
  by_cases hlast : d = n - 1
  · subst hlast
    simp only [if_true]
    -- u(1) = 2 λ u(n-1)
    have h1 : Real.sin (2 * (k : ℝ) * ((1 : ℕ) : ℝ) * cernyTheta n) =
        2 * Real.sin (k * cernyTheta n) * Real.cos (k * cernyTheta n) := by
      rw [show 2 * (k : ℝ) * ((1 : ℕ) : ℝ) * cernyTheta n = 2 * (k * cernyTheta n) by
        push_cast; ring, Real.sin_two_mul]
    have h2 := cernySine_reflect_right (n := n) (by omega) k 0 (by omega)
    unfold cernySine at h2
    rw [show n - 1 - 0 = n - 1 by omega] at h2
    have hsq : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]
      simp
    have hgoal : Real.sin (2 * (k : ℝ) * ((1 : ℕ) : ℝ) * cernyTheta n) =
        2 * (((-1 : ℝ) ^ (k + 1)) * Real.cos (k * cernyTheta n)) *
          Real.sin (2 * (k : ℝ) * ((n - 1 : ℕ) : ℝ) * cernyTheta n) := by
      rw [h1, h2]
      simp only [Nat.cast_zero, mul_zero, zero_mul, zero_add, pow_succ]
      linear_combination (-2 * Real.sin ((k : ℝ) * cernyTheta n) *
        Real.cos ((k : ℝ) * cernyTheta n)) * hsq
    exact hgoal
  · simp only [hlast, if_false]
    have hl := cernySine_reflect_left (n := n) (by omega) k d (by omega)
    have hr := cernySine_reflect_right (n := n) (by omega) k d (by omega)
    unfold cernySine at hl hr
    rw [hl, hr]
    have hsum : Real.sin (2 * (k : ℝ) * d * cernyTheta n - k * cernyTheta n) +
        Real.sin (2 * (k : ℝ) * d * cernyTheta n + k * cernyTheta n) =
        2 * Real.sin (2 * k * d * cernyTheta n) * Real.cos (k * cernyTheta n) := by
      rw [Real.sin_sub, Real.sin_add]
      ring
    linear_combination ((-1 : ℝ) ^ (k + 1)) * hsum

/-- **Lemma 4.4, positive Perron vector.**  For `1 ≤ d ≤ n - 1`,
`u₁(d) = sin (2 d θ) > 0`. -/
theorem lemma_4_4_perron_vector_pos {n : ℕ} (hn : 2 ≤ n) (d : ℕ) (hd1 : 1 ≤ d)
    (hd2 : d ≤ n - 1) : 0 < cernySine n 1 d := by
  unfold cernySine cernyTheta
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < π / (2 * n - 1) := by
      apply div_pos Real.pi_pos
      have : (1 : ℝ) ≤ 2 * n - 1 := by
        have : (2 : ℝ) ≤ 2 * n := by
          have : (2 : ℝ) ≤ n := by exact_mod_cast hn
          linarith
        linarith
      linarith
    push_cast
    positivity
  · have hN : (0 : ℝ) < 2 * n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hd : (d : ℝ) ≤ n - 1 := by
      have : (d : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hd2
      rwa [Nat.cast_sub (by omega), Nat.cast_one] at this
    push_cast
    rw [show 2 * (1 : ℝ) * d * (π / (2 * n - 1)) = (2 * d) * π / (2 * n - 1) by ring]
    rw [div_lt_iff₀ hN]
    have : (2 * (d : ℝ)) < 2 * n - 1 := by linarith
    nlinarith [Real.pi_pos]

/-- **Lemma 4.4, Perron eigenvalue.**  `λ₁ = cos θ > 0`. -/
theorem lemma_4_4_perron_eigenvalue_pos {n : ℕ} (hn : 2 ≤ n) :
    0 < cernyEigenvalue n 1 := by
  unfold cernyEigenvalue cernyTheta
  simp only [pow_succ, pow_zero, mul_one, neg_mul_neg, one_mul, Nat.cast_one]
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have : (0 : ℝ) < π / (2 * n - 1) := by
      apply div_pos Real.pi_pos
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    have hpi := Real.pi_pos
    linarith
  · have hN : (2 : ℝ) < 2 * n - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [Real.pi_pos]

end Rime.Paper26
