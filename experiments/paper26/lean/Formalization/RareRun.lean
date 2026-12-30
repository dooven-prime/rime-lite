import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Paper XXVI v2.0: the rare-run family R_n

Section 5 of Paper XXVI v2.0.  R_n has states 0, …, n - 1 and sink z = n - 1:

  a(i) = i + 1 for i < z, a(z) = z;    b(i) = 0 for i < z, b(z) = z.

Letters are encoded by Bool: true is a, false is b.

* **Theorem 5.1 (linear reset).**  a^(n-1) sends every state to z, and every
  word sending the pair {0, z} to one state has length at least n - 1.  Hence
  rt(R_n) = n - 1.  Moreover a word sends 0 to z if and only if it contains
  n - 1 consecutive letters a, and such a word sends every state to z; so the
  pair {0, z} and the full state set synchronize at exactly the same time,
  the first occurrence of a^(n-1).
* **Theorem 5.1 (exponential absorption, equation form).**  The run-progress
  absorption equations have the unique solution e_j = 2^(r+1) - 2^(j+1), so
  the mean waiting time from progress 0 is 2^(r+1) - 2, and 2^n - 2 for
  r = n - 1.  The identification of this linear system with the expectation
  of the waiting time is the standard first-step decomposition and is not
  constructed as a probability space here.
* **Theorem 5.2 (rare-run PF gap).**  The division-free polynomial
  P_n(x) = x^(n-1) - Σ_{j<n-1} x^j.  For n = 2 the positive root is 1.  For
  n ≥ 3 there is a unique positive root x_n, and 1 < x_n < 2.  With
  ρ = x / 2, the identity 2 (1 - ρ) (2 ρ)^(n-1) = 1 holds at the root for
  n ≥ 3, and the root window 2^(-n) < 1 - ρ_n < 2^(1-n) is proved through
  the manuscript's function f_n(e) = 2 e [2 (1 - e)]^(n-1).

The asymptotic expansion 1 - ρ_n = 2^(-n) (1 + O(n 2^(-n))) and the block
triangular spectral-radius identification are not formalized; the latter is
the manuscript's justification that ρ_n = x_n / 2.
-/

namespace Rime.Paper26

open scoped BigOperators

/-! ### The automaton R_n -/

/-- A letter of R_n: true is a (advance), false is b (reset). -/
abbrev Letter := Bool

/-- Letter a. -/
def rareA (n x : ℕ) : ℕ := if x < n - 1 then x + 1 else x

/-- Letter b. -/
def rareB (n x : ℕ) : ℕ := if x < n - 1 then 0 else x

/-- Action of one letter. -/
def rareStep (n : ℕ) (c : Letter) (x : ℕ) : ℕ := if c then rareA n x else rareB n x

/-- Action of a word, read left to right. -/
def rareRun (n : ℕ) (w : List Letter) (x : ℕ) : ℕ := w.foldl (fun y c => rareStep n c y) x

/-- The sink z = n - 1. -/
def sink (n : ℕ) : ℕ := n - 1

theorem rareStep_sink {n : ℕ} (_hn : 1 ≤ n) (c : Letter) : rareStep n c (sink n) = sink n := by
  unfold rareStep rareA rareB sink
  split <;> simp

theorem rareRun_sink {n : ℕ} (_hn : 1 ≤ n) (w : List Letter) : rareRun n w (sink n) = sink n := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
      unfold rareRun at *
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, rareStep_sink _hn]

theorem rareRun_append (n : ℕ) (u v : List Letter) (x : ℕ) :
    rareRun n (u ++ v) x = rareRun n v (rareRun n u x) := by
  unfold rareRun
  rw [List.foldl_append]

theorem rareStep_le_sink {n : ℕ} (_hn : 1 ≤ n) (c : Letter) {x : ℕ} (hx : x ≤ sink n) :
    rareStep n c x ≤ sink n := by
  unfold rareStep rareA rareB sink at *
  split <;> split_ifs <;> omega

theorem rareRun_le_sink {n : ℕ} (hn : 1 ≤ n) (w : List Letter) {x : ℕ} (hx : x ≤ sink n) :
    rareRun n w x ≤ sink n := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact hx
  | append_singleton w c ih =>
      unfold rareRun at *
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact rareStep_le_sink hn c (ih hx)

/-- The advance word a^t. -/
def advanceWord (t : ℕ) : List Letter := List.replicate t true

theorem advanceWord_length (t : ℕ) : (advanceWord t).length = t := by
  simp [advanceWord]

/-- From a state x ≤ z, the word a^t moves to min (x + t) z. -/
theorem rareRun_advance {n : ℕ} (_hn : 1 ≤ n) :
    ∀ t x, x ≤ sink n → rareRun n (advanceWord t) x = min (x + t) (sink n) := by
  intro t
  induction t with
  | zero =>
      intro x hx
      simp [advanceWord, rareRun, min_eq_left hx]
  | succ t ih =>
      intro x hx
      have hsplit : advanceWord (t + 1) = advanceWord t ++ [true] := by
        simp [advanceWord, List.replicate_succ']
      rw [hsplit, rareRun_append, ih x hx]
      show rareStep n true (min (x + t) (sink n)) = min (x + (t + 1)) (sink n)
      unfold rareStep rareA sink at *
      by_cases h : min (x + t) (n - 1) < n - 1
      · simp only [if_pos h, if_true]
        omega
      · simp only [if_neg h, if_true]
        omega

/-- **Theorem 5.1, upper bound.** a^(n-1) sends every state to z. -/
theorem rare_advance_resets {n : ℕ} (hn : 1 ≤ n) {x : ℕ} (hx : x ≤ sink n) :
    rareRun n (advanceWord (n - 1)) x = sink n := by
  rw [rareRun_advance hn _ x hx]
  unfold sink at *
  omega

/-! ### Runs of the letter a -/

/-- A word contains r consecutive letters a. -/
def HasRun (r : ℕ) (w : List Letter) : Prop :=
  ∃ u v, w = u ++ advanceWord r ++ v

/-- Length of the trailing run of letters a. -/
def trailA (w : List Letter) : ℕ := (w.reverse.takeWhile id).length

theorem trailA_nil : trailA [] = 0 := rfl

theorem trailA_append_singleton (w : List Letter) (c : Letter) :
    trailA (w ++ [c]) = if c then trailA w + 1 else 0 := by
  unfold trailA
  rw [List.reverse_append]
  cases c <;> simp

-- trailA defined above

/-- The trailing run is a suffix of letters a. -/
theorem trailA_suffix (w : List Letter) : ∃ u, w = u ++ advanceWord (trailA w) := by
  have hsplit := List.takeWhile_append_dropWhile (l := w.reverse) (p := id)
  have hall : ∀ l ∈ w.reverse.takeWhile id, l = true := by
    intro l hl
    have := List.mem_takeWhile_imp hl
    simpa using this
  have hrep : w.reverse.takeWhile id = advanceWord (trailA w) := by
    unfold trailA advanceWord
    exact List.eq_replicate_length.mpr hall
  refine ⟨(w.reverse.dropWhile id).reverse, ?_⟩
  calc w = w.reverse.reverse := (List.reverse_reverse w).symm
    _ = (w.reverse.takeWhile id ++ w.reverse.dropWhile id).reverse := by rw [hsplit]
    _ = (w.reverse.dropWhile id).reverse ++ (w.reverse.takeWhile id).reverse := by
        rw [List.reverse_append]
    _ = (w.reverse.dropWhile id).reverse ++ advanceWord (trailA w) := by
        rw [hrep]
        congr 1
        unfold advanceWord
        rw [List.reverse_replicate]

/-- If a word has no run of r letters a, its trailing run is shorter than r. -/
theorem trailA_lt_of_not_hasRun {r : ℕ} {w : List Letter} (h : ¬ HasRun r w) :
    trailA w < r := by
  by_contra hge
  push Not at hge
  obtain ⟨u, hu⟩ := trailA_suffix w
  have hsplit : advanceWord (trailA w) = advanceWord r ++ advanceWord (trailA w - r) := by
    unfold advanceWord
    rw [← List.replicate_add]
    congr 1
    omega
  apply h
  refine ⟨u, advanceWord (trailA w - r), ?_⟩
  calc w = u ++ advanceWord (trailA w) := hu
    _ = u ++ (advanceWord r ++ advanceWord (trailA w - r)) := by rw [hsplit]
    _ = u ++ advanceWord r ++ advanceWord (trailA w - r) := by rw [List.append_assoc]

/-- A prefix of a word with no run of r letters a has no such run. -/
theorem not_hasRun_prefix {r : ℕ} {w : List Letter} {c : Letter}
    (h : ¬ HasRun r (w ++ [c])) : ¬ HasRun r w := by
  rintro ⟨u, v, huv⟩
  exact h ⟨u, v ++ [c], by rw [huv]; simp [List.append_assoc]⟩

/-- Before the first run of n - 1 letters a, the state reached from 0 is the
length of the trailing run of a's. -/
theorem rare_state_eq_trail {n : ℕ} (_hn : 2 ≤ n) :
    ∀ w : List Letter, ¬ HasRun (n - 1) w → rareRun n w 0 = trailA w := by
  intro w
  induction w using List.reverseRecOn with
  | nil =>
      intro _
      rfl
  | append_singleton w c ih =>
      intro hno
      have hno' := not_hasRun_prefix hno
      have hprev := ih hno'
      have hprevlt : trailA w < n - 1 := trailA_lt_of_not_hasRun hno'
      have hnewlt : trailA (w ++ [c]) < n - 1 := trailA_lt_of_not_hasRun hno
      rw [rareRun_append]
      show rareStep n c (rareRun n w 0) = trailA (w ++ [c])
      rw [hprev, trailA_append_singleton]
      unfold rareStep rareA rareB
      cases c
      · simp only [Bool.false_eq_true, if_false]
        rw [if_pos hprevlt]
      · simp only [if_true]
        rw [if_pos (by omega)]

/-- **Theorem 5.1.** A word sends state 0 to the sink z if and only if it
contains n - 1 consecutive letters a. -/
theorem rare_zero_to_sink_iff {n : ℕ} (hn : 2 ≤ n) (w : List Letter) :
    rareRun n w 0 = sink n ↔ HasRun (n - 1) w := by
  constructor
  · intro h
    by_contra hno
    have ht := rare_state_eq_trail hn w hno
    have hlt := trailA_lt_of_not_hasRun hno
    rw [h] at ht
    unfold sink at ht
    omega
  · rintro ⟨u, v, rfl⟩
    rw [rareRun_append, rareRun_append]
    have h0 : rareRun n u 0 ≤ sink n := rareRun_le_sink (by omega) u (by unfold sink; omega)
    rw [rare_advance_resets (by omega) h0, rareRun_sink (by omega)]

/-- A word containing n - 1 consecutive letters a sends every state to z. -/
theorem rare_run_resets_all {n : ℕ} (hn : 2 ≤ n) {w : List Letter}
    (hw : HasRun (n - 1) w) {x : ℕ} (hx : x ≤ sink n) :
    rareRun n w x = sink n := by
  obtain ⟨u, v, rfl⟩ := hw
  rw [rareRun_append, rareRun_append]
  have h0 : rareRun n u x ≤ sink n := rareRun_le_sink (by omega) u hx
  rw [rare_advance_resets (by omega) h0, rareRun_sink (by omega)]

/-- A word resets the pair {0, z} exactly when it contains n - 1 consecutive
letters a, and then it resets every state. -/
theorem theorem_5_1_reset_characterization {n : ℕ} (hn : 2 ≤ n) (w : List Letter) :
    (rareRun n w 0 = rareRun n w (sink n) ↔ HasRun (n - 1) w) ∧
      (HasRun (n - 1) w → ∀ x, x ≤ sink n → rareRun n w x = sink n) := by
  constructor
  · rw [rareRun_sink (by omega)]
    exact rare_zero_to_sink_iff hn w
  · intro hw x hx
    exact rare_run_resets_all hn hw hx

/-- **Theorem 5.1, lower bound.** Every word sending the pair {0, z} to one
state has length at least n - 1. -/
theorem rare_reset_pair_length {n : ℕ} (hn : 2 ≤ n) {w : List Letter}
    (hw : rareRun n w 0 = rareRun n w (sink n)) : n - 1 ≤ w.length := by
  have hrun := ((theorem_5_1_reset_characterization hn w).1).mp hw
  obtain ⟨u, v, rfl⟩ := hrun
  simp [advanceWord]
  omega

/-- **Theorem 5.1, reset threshold.** rt(R_n) = n - 1: a^(n-1) resets every
state, and no shorter word merges the pair {0, z}. -/
theorem theorem_5_1_reset_threshold {n : ℕ} (hn : 2 ≤ n) :
    (∀ x, x ≤ sink n → rareRun n (advanceWord (n - 1)) x = sink n) ∧
      (advanceWord (n - 1)).length = n - 1 ∧
      (∀ w : List Letter, rareRun n w 0 = rareRun n w (sink n) → n - 1 ≤ w.length) :=
  ⟨fun _ hx => rare_advance_resets (by omega) hx, advanceWord_length _,
    fun _ hw => rare_reset_pair_length hn hw⟩

/-! ### Theorem 5.1: run-waiting equations -/

/-- Run-progress absorption equations for a run of r letters a, with success
probability 1/2.  e_j is the mean remaining waiting time when the current
suffix already has j letters a. -/
def RunEquations (r : ℕ) (e : ℕ → ℚ) : Prop :=
  e r = 0 ∧ ∀ j, j < r → e j = 1 + (e (j + 1) + e 0) / 2

/-- Closed form e_j = 2^(r+1) - 2^(j+1). -/
def runMean (r j : ℕ) : ℚ := 2 ^ (r + 1) - 2 ^ (j + 1)

theorem runMean_equations {r : ℕ} (_hr : 1 ≤ r) : RunEquations r (runMean r) := by
  constructor
  · unfold runMean
    ring
  · intro j hj
    unfold runMean
    rw [pow_succ (2 : ℚ) (j + 1)]
    ring

/-- The closed form at progress 0 is 2^(r+1) - 2. -/
theorem runMean_zero (r : ℕ) : runMean r 0 = 2 ^ (r + 1) - 2 := by
  unfold runMean
  norm_num

/-- Downward solution of the run equations:
e_(r-k) = (2 + e_0) (1 - 2^(-k)). -/
theorem runEquations_down {r : ℕ} {e : ℕ → ℚ} (he : RunEquations r e) :
    ∀ k, k ≤ r → e (r - k) = (2 + e 0) * (1 - (1 / 2) ^ k) := by
  intro k
  induction k with
  | zero =>
      intro _
      simp [he.1]
  | succ k ih =>
      intro hk
      have hkr : k ≤ r := by omega
      have hj : r - (k + 1) < r := by omega
      have hstep := he.2 (r - (k + 1)) hj
      rw [show r - (k + 1) + 1 = r - k by omega, ih hkr] at hstep
      rw [hstep, pow_succ]
      ring

/-- **Theorem 5.1, uniqueness of the run equations.** -/
theorem runEquations_unique {r : ℕ} {e : ℕ → ℚ} (he : RunEquations r e) :
    ∀ j, j ≤ r → e j = runMean r j := by
  have h0 := runEquations_down he r le_rfl
  rw [Nat.sub_self] at h0
  have hpow : ∀ k, (2 : ℚ) ^ k * (1 / 2) ^ k = 1 := by
    intro k
    rw [← mul_pow]
    norm_num
  have he0 : e 0 = 2 ^ (r + 1) - 2 := by
    have h1 : (2 + e 0) * (1 / 2) ^ r = 2 := by linarith
    have h2 : 2 + e 0 = 2 * 2 ^ r := by
      have := congrArg (fun t => t * 2 ^ r) h1
      rw [mul_assoc, mul_comm ((1 / 2 : ℚ) ^ r), hpow r, mul_one] at this
      linarith
    rw [pow_succ]
    linarith
  intro j hj
  have hk := runEquations_down he (r - j) (by omega)
  rw [show r - (r - j) = j by omega] at hk
  rw [hk, he0, runMean]
  have hsplit : (2 : ℚ) ^ (r + 1) = 2 ^ (j + 1) * 2 ^ (r - j) := by
    rw [← pow_add]
    congr 1
    omega
  have : (2 + (2 ^ (r + 1) - 2) : ℚ) = 2 ^ (r + 1) := by ring
  rw [this]
  have h3 : (2 : ℚ) ^ (r + 1) * (1 / 2) ^ (r - j) = 2 ^ (j + 1) := by
    rw [hsplit, mul_assoc, hpow, mul_one]
  linarith [h3]

/-- **Theorem 5.1, exponential absorption.** For r = n - 1, the mean waiting
time for n - 1 consecutive letters a, starting from progress 0, is 2^n - 2.
Since the pair {0, z} and the full state set both synchronize exactly at the
first such run, H₂(R_n) = E[τ_sync] = 2^n - 2. -/
theorem theorem_5_1_mean {n : ℕ} (hn : 2 ≤ n) {e : ℕ → ℚ}
    (he : RunEquations (n - 1) e) :
    e 0 = 2 ^ n - 2 := by
  rw [runEquations_unique he 0 (by omega), runMean_zero, Nat.sub_add_cancel (by omega)]

/-! ### Theorem 5.2: division-free Perron polynomial and root window -/

/-- The division-free polynomial P_n(x) = x^(n-1) - Σ_{j<n-1} x^j. -/
def perronPoly (n : ℕ) (x : ℝ) : ℝ := x ^ (n - 1) - ∑ j ∈ Finset.range (n - 1), x ^ j

/-- The reciprocal sum Σ_{j=1}^{n-1} x^(-j). -/
noncomputable def recipSum (n : ℕ) (x : ℝ) : ℝ := ∑ j ∈ Finset.range (n - 1), (x⁻¹) ^ (j + 1)

/-- For x > 0, P_n(x) = x^(n-1) (1 - Σ_{j=1}^{n-1} x^(-j)). -/
theorem perronPoly_eq_recip {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    perronPoly n x = x ^ (n - 1) * (1 - recipSum n x) := by
  unfold perronPoly recipSum
  have hx0 : x ≠ 0 := ne_of_gt hx
  have hsum : ∑ j ∈ Finset.range (n - 1), x ^ j =
      x ^ (n - 1) * ∑ j ∈ Finset.range (n - 1), (x⁻¹) ^ (j + 1) := by
    rw [Finset.mul_sum, ← Finset.sum_range_reflect]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' : j < n - 1 := Finset.mem_range.mp hj
    rw [inv_pow, ← div_eq_mul_inv, eq_comm, div_eq_iff (pow_ne_zero _ hx0), ← pow_add]
    congr 1
    omega
  rw [hsum]
  ring

/-- The reciprocal sum is strictly decreasing on (0, ∞). -/
theorem recipSum_strictAnti {n : ℕ} (hn : 2 ≤ n) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    recipSum n y < recipSum n x := by
  unfold recipSum
  apply Finset.sum_lt_sum
  · intro j _
    apply pow_le_pow_left₀ (inv_nonneg.mpr (hx.trans hxy).le)
    exact inv_anti₀ hx hxy.le
  · refine ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    apply pow_lt_pow_left₀ (inv_strictAnti₀ hx hxy) (inv_nonneg.mpr (hx.trans hxy).le)
    omega

theorem recipSum_two (n : ℕ) : recipSum n 2 = 1 - (1 / 2) ^ (n - 1) := by
  unfold recipSum
  have : ∀ j, ((2 : ℝ)⁻¹) ^ (j + 1) = (1 / 2) ^ (j + 1) := by
    intro j; norm_num
  simp_rw [this]
  have h := geom_sum_mul (1 / 2 : ℝ) (n - 1)
  -- Σ_{j<m} (1/2)^(j+1) = (1/2) Σ_{j<m} (1/2)^j
  have hs : ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ (j + 1) =
      (1 / 2) * ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ]
    ring
  rw [hs]
  have hg : ∑ j ∈ Finset.range (n - 1), (1 / 2 : ℝ) ^ j = (1 - (1 / 2) ^ (n - 1)) / (1 - 1 / 2) := by
    rw [geom_sum_eq (by norm_num)]
    rw [div_eq_div_iff (by norm_num) (by norm_num)]
    ring
  rw [hg]
  ring

theorem recipSum_one {n : ℕ} : recipSum n 1 = (n - 1 : ℕ) := by
  unfold recipSum
  simp

/-- **Theorem 5.2, n = 2 endpoint.** P_2(x) = x - 1, whose positive root is 1,
so ρ_2 = 1/2. -/
theorem theorem_5_2_n2 (x : ℝ) : perronPoly 2 x = x - 1 ∧ perronPoly 2 1 = 0 := by
  constructor
  · simp [perronPoly]
  · simp [perronPoly]

/-- **Theorem 5.2, existence and uniqueness.** For n ≥ 3, P_n has a unique
positive root x_n, and 1 < x_n < 2. -/
theorem theorem_5_2_root {n : ℕ} (hn : 3 ≤ n) :
    ∃ x, 1 < x ∧ x < 2 ∧ perronPoly n x = 0 ∧
      ∀ y, 0 < y → perronPoly n y = 0 → y = x := by
  -- sign at 1 and 2 via reciprocal sums
  have h1 : recipSum n 1 = ((n - 1 : ℕ) : ℝ) := recipSum_one
  have hn1 : (2 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    have : 2 ≤ n - 1 := by omega
    exact_mod_cast this
  have hP1 : perronPoly n 1 < 0 := by
    rw [perronPoly_eq_recip (by omega) one_pos, h1]
    have : (1 : ℝ) ^ (n - 1) = 1 := one_pow _
    rw [this]
    nlinarith
  have hP2 : 0 < perronPoly n 2 := by
    rw [perronPoly_eq_recip (by omega) two_pos, recipSum_two]
    have hp : (0 : ℝ) < 2 ^ (n - 1) := by positivity
    have hhalf : (0 : ℝ) < (1 / 2) ^ (n - 1) := by positivity
    nlinarith
  -- continuity and IVT
  have hcont : Continuous (perronPoly n) := by
    unfold perronPoly
    fun_prop
  obtain ⟨x, hx, hxz⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2)
    hcont.continuousOn ⟨hP1.le, hP2.le⟩
  have hx1 : 1 < x := by
    rcases lt_or_eq_of_le hx.1 with h | h
    · exact h
    · exfalso; rw [← h] at hxz; linarith
  have hx2 : x < 2 := by
    rcases lt_or_eq_of_le hx.2 with h | h
    · exact h
    · exfalso; rw [h] at hxz; linarith
  refine ⟨x, hx1, hx2, hxz, ?_⟩
  intro y hy hyp
  -- roots of P are roots of recipSum = 1
  have hrx : recipSum n x = 1 := by
    rw [perronPoly_eq_recip (by omega) (by linarith)] at hxz
    have hpow : x ^ (n - 1) ≠ 0 := pow_ne_zero _ (by linarith)
    have := (mul_eq_zero.mp hxz).resolve_left hpow
    linarith
  have hry : recipSum n y = 1 := by
    rw [perronPoly_eq_recip (by omega) hy] at hyp
    have hpow : y ^ (n - 1) ≠ 0 := pow_ne_zero _ (ne_of_gt hy)
    have := (mul_eq_zero.mp hyp).resolve_left hpow
    linarith
  rcases lt_trichotomy y x with h | h | h
  · have := recipSum_strictAnti (n := n) (by omega) hy h
    linarith
  · exact h
  · have := recipSum_strictAnti (n := n) (by omega) (by linarith) h
    linarith

/-- Multiplying by x - 1: (x - 1) P_n(x) = (x - 2) x^(n-1) + 1. -/
theorem perronPoly_mul_sub_one (n : ℕ) (_hn : 1 ≤ n) (x : ℝ) :
    (x - 1) * perronPoly n x = (x - 2) * x ^ (n - 1) + 1 := by
  unfold perronPoly
  have h' : (∑ j ∈ Finset.range (n - 1), x ^ j) * (x - 1) = x ^ (n - 1) - 1 :=
    geom_sum_mul x (n - 1)
  linear_combination -h'

/-- **Theorem 5.2, spectral identity.** If x > 0 is a root of P_n and ρ = x/2,
then 2 (1 - ρ) (2 ρ)^(n-1) = 1. -/
theorem theorem_5_2_identity {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hroot : perronPoly n x = 0) :
    2 * (1 - x / 2) * (2 * (x / 2)) ^ (n - 1) = 1 := by
  have h := perronPoly_mul_sub_one n hn x
  rw [hroot, mul_zero] at h
  rw [show 2 * (x / 2) = x by ring]
  nlinarith [h]

/-- The manuscript's window function f_n(e) = 2 e [2 (1 - e)]^(n-1). -/
def windowFun (n : ℕ) (e : ℝ) : ℝ := 2 * e * (2 * (1 - e)) ^ (n - 1)

/-- At e = 1 - x/2, f_n(e) = 2 (1 - x/2) x^(n-1). -/
theorem windowFun_eq {n : ℕ} (x : ℝ) :
    windowFun n (1 - x / 2) = 2 * (1 - x / 2) * x ^ (n - 1) := by
  unfold windowFun
  rw [show 2 * (1 - (1 - x / 2)) = x by ring]

/-- 2 * 2^(-n) = 2^(-(n-1)). -/
theorem two_mul_half_pow {n : ℕ} (hn : 1 ≤ n) : (2 : ℝ) * (1 / 2) ^ n = (1 / 2) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Nat.succ_sub_one, pow_succ]
  ring

/-- 2^(-k) * 2^k = 1. -/
theorem half_pow_mul_two_pow (k : ℕ) : (1 / 2 : ℝ) ^ k * 2 ^ k = 1 := by
  rw [← mul_pow]; norm_num

/-- f_n(2^(-n)) = (1 - 2^(-n))^(n-1) < 1 for n ≥ 2. -/
theorem windowFun_lower {n : ℕ} (hn : 2 ≤ n) : windowFun n ((1 / 2) ^ n) < 1 := by
  unfold windowFun
  have hlt1 : (1 / 2 : ℝ) ^ n < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have hpos : (0 : ℝ) < (1 / 2) ^ n := by positivity
  have key : 2 * (1 / 2 : ℝ) ^ n * (2 * (1 - (1 / 2) ^ n)) ^ (n - 1) =
      (1 - (1 / 2) ^ n) ^ (n - 1) := by
    rw [mul_pow, ← mul_assoc, two_mul_half_pow (by omega), half_pow_mul_two_pow]
    ring
  rw [key]
  exact pow_lt_one₀ (by linarith) (by linarith) (by omega)

/-- f_n(2^(1-n)) = 2 (1 - 2^(1-n))^(n-1) > 1 for n ≥ 3. -/
theorem windowFun_upper {n : ℕ} (hn : 3 ≤ n) : 1 < windowFun n (2 * (1 / 2) ^ n) := by
  unfold windowFun
  have key : (2 : ℝ) * (2 * (1 / 2) ^ n) * (2 * (1 - 2 * (1 / 2) ^ n)) ^ (n - 1) =
      (2 : ℝ) * (1 - 2 * (1 / 2) ^ n) ^ (n - 1) := by
    have h4 : (4 : ℝ) * (1 / 2) ^ n = 2 * (1 / 2) ^ (n - 1) := by
      rw [← two_mul_half_pow (by omega)]; ring
    have h1 : (2 : ℝ) * (1 / 2) ^ (n - 1) * 2 ^ (n - 1) = 2 := by
      linear_combination 2 * half_pow_mul_two_pow (n - 1)
    rw [mul_pow]
    have e1 : 2 * (2 * (1 / 2 : ℝ) ^ n) = 2 * (1 / 2) ^ (n - 1) := by linarith [h4]
    calc (2 : ℝ) * (2 * (1 / 2 : ℝ) ^ n) * (2 ^ (n - 1) * (1 - 2 * (1 / 2) ^ n) ^ (n - 1))
        = (2 * (1 / 2 : ℝ) ^ (n - 1) * 2 ^ (n - 1)) * (1 - 2 * (1 / 2) ^ n) ^ (n - 1) := by
          rw [e1]; ring
      _ = (2 : ℝ) * (1 - 2 * (1 / 2) ^ n) ^ (n - 1) := by rw [h1]
  rw [key]
  by_cases h3 : n = 3
  · subst h3
    norm_num
  · have hn4 : 4 ≤ n := by omega
    have hb := one_add_mul_le_pow (a := -(2 * (1 / 2 : ℝ) ^ n)) (by
      have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith) (n - 1)
    have hb' : 1 - ((n - 1 : ℕ) : ℝ) * (2 * (1 / 2) ^ n) ≤ (1 - 2 * (1 / 2) ^ n) ^ (n - 1) := by
      have := hb
      ring_nf at this ⊢
      linarith
    have hsmall : ((n - 1 : ℕ) : ℝ) * (2 * (1 / 2) ^ n) < 1 / 2 := by
      have hnat : n - 1 < 2 ^ (n - 2) := by
        have aux : ∀ k, 4 ≤ k → k - 1 < 2 ^ (k - 2) := by
          intro k hk
          induction k, hk using Nat.le_induction with
          | base => norm_num
          | succ k hk ih =>
              rw [show k + 1 - 1 = (k - 1) + 1 by omega, show k + 1 - 2 = (k - 2) + 1 by omega,
                pow_succ]
              have hpos : 1 ≤ 2 ^ (k - 2) := Nat.one_le_two_pow
              omega
        exact aux n hn4
      have hcast : ((n - 1 : ℕ) : ℝ) < 2 ^ (n - 2) := by exact_mod_cast hnat
      have hrel : (2 : ℝ) ^ (n - 2) * (4 * (1 / 2) ^ n) = 1 := by
        obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn4
        rw [show 4 + m - 2 = m + 2 by omega, show 4 + m = m + 4 by omega, pow_add, pow_add]
        have hm := half_pow_mul_two_pow m
        calc (2 : ℝ) ^ m * 2 ^ 2 * (4 * ((1 / 2) ^ m * (1 / 2) ^ 4))
            = ((1 / 2 : ℝ) ^ m * 2 ^ m) * (2 ^ 2 * (4 * (1 / 2) ^ 4)) := by ring
          _ = 1 := by rw [hm]; norm_num
      have hpos : (0 : ℝ) < 4 * (1 / 2) ^ n := by positivity
      have : ((n - 1 : ℕ) : ℝ) * (4 * (1 / 2) ^ n) < 1 :=
        calc ((n - 1 : ℕ) : ℝ) * (4 * (1 / 2) ^ n) < 2 ^ (n - 2) * (4 * (1 / 2) ^ n) :=
              mul_lt_mul_of_pos_right hcast hpos
          _ = 1 := hrel
      linarith
    linarith

/-- Strict monotonicity of f_n on [0, 1/n], from the sign of its derivative. -/
theorem windowFun_strictMono {n : ℕ} (hn : 2 ≤ n) :
    StrictMonoOn (windowFun n) (Set.Icc 0 (1 / n)) := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
  · unfold windowFun
    fun_prop
  · intro e he
    rw [interior_Icc] at he
    have he0 : 0 < e := he.1
    have hen : e < 1 / n := he.2
    have he1 : e < 1 := by
      have : (1 : ℝ) / n ≤ 1 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hn'
      linarith
    -- derivative: 2 (2(1-e))^(n-2) * 2 * (1 - n e) ... compute directly
    have hd : HasDerivAt (windowFun n)
        (2 * (2 * (1 - e)) ^ (n - 1) +
          2 * e * (((n - 1 : ℕ) : ℝ) * (2 * (1 - e)) ^ (n - 2) * (-2))) e := by
      unfold windowFun
      have h1 : HasDerivAt (fun e : ℝ => 2 * (1 - e)) (-2) e := by
        simpa using ((hasDerivAt_id e).const_sub 1).const_mul 2
      have h2 := h1.pow (n - 1)
      have h3 : HasDerivAt (fun e : ℝ => 2 * e) 2 e := by
        simpa using (hasDerivAt_id e).const_mul 2
      exact h3.mul h2
    rw [hd.deriv]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    -- n = 2 + m, so n - 1 = m + 1 and n - 2 = m
    rw [show 2 + m - 1 = m + 1 by omega, show 2 + m - 2 = m by omega, pow_succ]
    have hbase : 0 < 2 * (1 - e) := by linarith
    have hpm : 0 < (2 * (1 - e)) ^ m := pow_pos hbase m
    have hlt : ((m : ℝ) + 2) * e < 1 := by
      have hne : e < 1 / ((2 + m : ℕ) : ℝ) := hen
      have hm1 : (0 : ℝ) < ((2 + m : ℕ) : ℝ) := by positivity
      have := (lt_div_iff₀ hm1).mp hne
      push_cast at this
      linarith
    push_cast
    nlinarith [hpm, hlt, he0]

/-- 2^(-n) < 1/n for n ≥ 2, and 2^(1-n) < 1/n for n ≥ 3. -/
theorem half_pow_lt_inv {n : ℕ} (hn : 2 ≤ n) : (1 / 2 : ℝ) ^ n < 1 / n := by
  have hnat : n < 2 ^ n := Nat.lt_two_pow_self
  have hcast : (n : ℝ) < 2 ^ n := by exact_mod_cast hnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hnpos, div_pow, one_pow]
  rw [div_mul_eq_mul_div, div_lt_one (by positivity)]
  linarith

theorem two_half_pow_lt_inv {n : ℕ} (hn : 3 ≤ n) : 2 * (1 / 2 : ℝ) ^ n < 1 / n := by
  have hnat : n < 2 ^ (n - 1) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    induction m with
    | zero => norm_num
    | succ m ih =>
        rw [show 3 + (m + 1) - 1 = (3 + m - 1) + 1 by omega, pow_succ]
        have := ih (by omega)
        omega
  have hcast : (n : ℝ) < 2 ^ (n - 1) := by exact_mod_cast hnat
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  rw [lt_div_iff₀ hnpos]
  have hrel : 2 * (1 / 2 : ℝ) ^ n * 2 ^ (n - 1) = 1 := by
    linear_combination 2 ^ (n - 1) * two_mul_half_pow (n := n) (by omega) +
      half_pow_mul_two_pow (n - 1)
  have hpos : (0 : ℝ) < 2 ^ (n - 1) := by positivity
  nlinarith [hrel, hcast, hpos]

/-- f_n is strictly decreasing on [1/n, 1/2]. -/
theorem windowFun_strictAnti {n : ℕ} (hn : 3 ≤ n) :
    StrictAntiOn (windowFun n) (Set.Icc (1 / n) (1 / 2)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _)
  · unfold windowFun
    fun_prop
  · intro e he
    rw [interior_Icc] at he
    have hen : 1 / (n : ℝ) < e := he.1
    have he2 : e < 1 / 2 := he.2
    have hd : HasDerivAt (windowFun n)
        (2 * (2 * (1 - e)) ^ (n - 1) +
          2 * e * (((n - 1 : ℕ) : ℝ) * (2 * (1 - e)) ^ (n - 2) * (-2))) e := by
      unfold windowFun
      have h1 : HasDerivAt (fun e : ℝ => 2 * (1 - e)) (-2) e := by
        simpa using ((hasDerivAt_id e).const_sub 1).const_mul 2
      have h2 := h1.pow (n - 1)
      have h3 : HasDerivAt (fun e : ℝ => 2 * e) 2 e := by
        simpa using (hasDerivAt_id e).const_mul 2
      exact h3.mul h2
    rw [hd.deriv]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [show 3 + m - 1 = m + 2 by omega, show 3 + m - 2 = m + 1 by omega]
    have hbase : 0 < 2 * (1 - e) := by linarith
    have hpm : 0 < (2 * (1 - e)) ^ (m + 1) := pow_pos hbase _
    have hgt : 1 < ((m : ℝ) + 3) * e := by
      have hm1 : (0 : ℝ) < ((3 + m : ℕ) : ℝ) := by positivity
      have := (div_lt_iff₀ hm1).mp hen
      push_cast at this
      linarith
    rw [pow_succ]
    push_cast
    nlinarith [hpm, hgt]

theorem windowFun_half (n : ℕ) (hn : 1 ≤ n) : windowFun n (1 / 2) = 1 := by
  unfold windowFun
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  norm_num

/-- **Theorem 5.2, root window.** For n ≥ 3, if x is the positive root of P_n
in (1, 2) and ε = 1 - x/2, then 2^(-n) < ε < 2^(1-n). -/
theorem theorem_5_2_root_window {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx1 : 1 < x) (hx2 : x < 2) (hroot : perronPoly n x = 0) :
    (1 / 2 : ℝ) ^ n < 1 - x / 2 ∧ 1 - x / 2 < 2 * (1 / 2) ^ n := by
  set ε := 1 - x / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hf : windowFun n ε = 1 := by
    have hid := theorem_5_2_identity (n := n) (by omega) hroot
    rw [show 2 * (x / 2) = x by ring] at hid
    rw [hε, windowFun_eq]
    exact hid
  have hmono := windowFun_strictMono (n := n) (by omega)
  have hlow := windowFun_lower (n := n) (by omega)
  have hupp := windowFun_upper hn
  have hlow_lt := half_pow_lt_inv (n := n) (by omega)
  have hupp_lt := two_half_pow_lt_inv hn
  constructor
  · by_contra hcon
    push Not at hcon
    have hmemε : ε ∈ Set.Icc (0 : ℝ) (1 / n) := ⟨hε0.le, le_trans hcon hlow_lt.le⟩
    have hmeml : (1 / 2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) (1 / n) := ⟨by positivity, hlow_lt.le⟩
    have hle : windowFun n ε ≤ windowFun n ((1 / 2) ^ n) := by
      rcases lt_or_eq_of_le hcon with h | h
      · exact (hmono hmemε hmeml h).le
      · rw [h]
    linarith
  · by_contra hcon
    push Not at hcon
    have hεhalf : ε < 1 / 2 := by rw [hε]; linarith
    by_cases hsmall : ε ≤ 1 / n
    · have hmemε : ε ∈ Set.Icc (0 : ℝ) (1 / n) := ⟨hε0.le, hsmall⟩
      have hmemu : 2 * (1 / 2 : ℝ) ^ n ∈ Set.Icc (0 : ℝ) (1 / n) := ⟨by positivity, hupp_lt.le⟩
      have hle : windowFun n (2 * (1 / 2) ^ n) ≤ windowFun n ε := by
        rcases lt_or_eq_of_le hcon with h | h
        · exact (hmono hmemu hmemε h).le
        · rw [h]
      linarith
    · push Not at hsmall
      have hanti := windowFun_strictAnti hn
      have hmemε : ε ∈ Set.Icc (1 / (n : ℝ)) (1 / 2) := ⟨hsmall.le, hεhalf.le⟩
      have hmemh : (1 / 2 : ℝ) ∈ Set.Icc (1 / (n : ℝ)) (1 / 2) := by
        constructor
        · have : (1 : ℝ) / n ≤ 1 / 2 :=
            div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by exact_mod_cast (by omega : 2 ≤ n))
          exact this
        · exact le_rfl
      have hlt : windowFun n (1 / 2) < windowFun n ε := hanti hmemε hmemh hεhalf
      rw [windowFun_half n (by omega)] at hlt
      linarith

end Rime.Paper26
