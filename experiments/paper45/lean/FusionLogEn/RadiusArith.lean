/-
Arithmetic core of Theorem A (notes/radius-upper-bound.md, §2–§3).

This file proves the cost accounting used by the Lean greedy/flow construction:
* the greedy fusion phase cost `Σ (leg i + k i)` is at most `(n-1) + n(j-1) + j(j+1)/2`
  under the per-stage bounds `leg 0 ≤ n-1`, `leg i ≤ n`, `k i ≤ i+1` (0-indexed);
* equality forces every per-stage bound to be tight;
* greedy bound + finishing bound `s(n-1) + (s-1)(n-s)` equals `R(n) - s(s+1)/2 + 1`;
* `M(s) ≤ R(n) - 2` for `s ≥ 2`, and `M(1) = R(n)`.
-/
import Mathlib

namespace FusionLogEn.RadiusArith

open Finset

/-- `R(n) = (3n-4)(n+1)/2`, written doubled to stay in `ℕ` without division. -/
def twoR (n : ℕ) : ℕ := (3 * n - 4) * (n + 1)

theorem sum_k_le (j : ℕ) (k : ℕ → ℕ) (hk : ∀ i < j, k i ≤ i + 1) :
    2 * (∑ i ∈ range j, k i) ≤ j * (j + 1) := by
  induction j with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ]
    have h1 := ih (fun i hi => hk i (by omega))
    have h2 := hk m (by omega)
    nlinarith

theorem sum_leg_le (n j : ℕ) (hj : 1 ≤ j) (leg : ℕ → ℕ) (h0 : leg 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < j → leg i ≤ n) :
    ∑ i ∈ range j, leg i ≤ (n - 1) + n * (j - 1) := by
  induction j with
  | zero => omega
  | succ m ih =>
    rw [sum_range_succ]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa using h0
    · have h1 := ih hm (fun i hi hi' => hl i hi (by omega))
      have h2 := hl m hm (by omega)
      have : n * (m + 1 - 1) = n * (m - 1) + n := by
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        simp [Nat.mul_succ]
      omega

/-- Greedy fusion phase bound (Prop. 2.3), doubled. -/
theorem greedy_phase_bound (n j : ℕ) (hj : 1 ≤ j) (leg k : ℕ → ℕ)
    (h0 : leg 0 ≤ n - 1) (hl : ∀ i, 1 ≤ i → i < j → leg i ≤ n)
    (hk : ∀ i < j, k i ≤ i + 1) :
    2 * (∑ i ∈ range j, (leg i + k i)) ≤ 2 * ((n - 1) + n * (j - 1)) + j * (j + 1) := by
  rw [sum_add_distrib]
  have := sum_leg_le n j hj leg h0 hl
  have := sum_k_le j k hk
  omega

/-- Equality in Prop. 2.3 forces every per-stage bound to be tight. -/
theorem greedy_phase_eq (n j : ℕ) (hj : 1 ≤ j) (leg k : ℕ → ℕ)
    (h0 : leg 0 ≤ n - 1) (hl : ∀ i, 1 ≤ i → i < j → leg i ≤ n)
    (hk : ∀ i < j, k i ≤ i + 1)
    (heq : 2 * (∑ i ∈ range j, (leg i + k i)) = 2 * ((n - 1) + n * (j - 1)) + j * (j + 1)) :
    leg 0 = n - 1 ∧ (∀ i, 1 ≤ i → i < j → leg i = n) ∧ (∀ i < j, k i = i + 1) := by
  -- compare with the pointwise maximal sequences
  set legM : ℕ → ℕ := fun i => if i = 0 then n - 1 else n
  set kM : ℕ → ℕ := fun i => i + 1
  have hpt : ∀ i ∈ range j, leg i + k i ≤ legM i + kM i := by
    intro i hi
    have hi' := mem_range.mp hi
    by_cases h : i = 0
    · subst h; simp [legM, kM]; have := hk 0 hi'; omega
    · simp [legM, kM, h]; have := hl i (by omega) hi'; have := hk i hi'; omega
  have hM : 2 * (∑ i ∈ range j, (legM i + kM i)) = 2 * ((n - 1) + n * (j - 1)) + j * (j + 1) := by
    have hle := greedy_phase_bound n j hj legM kM (by simp [legM])
      (fun i hi _ => by simp [legM, show i ≠ 0 by omega]) (fun i _ => le_refl _)
    have hge : 2 * ((n - 1) + n * (j - 1)) + j * (j + 1) ≤ 2 * (∑ i ∈ range j, (legM i + kM i)) := by
      rw [heq.symm]; exact Nat.mul_le_mul_left 2 (sum_le_sum hpt)
    omega
  have hsum : ∑ i ∈ range j, (leg i + k i) = ∑ i ∈ range j, (legM i + kM i) := by omega
  have hall := (sum_eq_sum_iff_of_le hpt).mp hsum
  refine ⟨?_, ?_, ?_⟩
  · have := hall 0 (mem_range.mpr (by omega)); have := hk 0 (by omega)
    simp [legM, kM] at *; omega
  · intro i hi hi'
    have := hall i (mem_range.mpr hi'); have := hk i hi'; have := hl i hi hi'
    simp [legM, kM, show i ≠ 0 by omega] at *; omega
  · intro i hi'
    have := hall i (mem_range.mpr hi'); have := hk i hi'
    by_cases h : i = 0
    · subst h; simp [legM, kM] at *; omega
    · have := hl i (by omega) hi'; simp [legM, kM, h] at *; omega

/-- Greedy bound + flow-finishing bound = `R(n) − s(s+1)/2 + 1` (doubled), for `1 ≤ s ≤ n−1`. -/
theorem total_identity (n s : ℕ) (hs : 1 ≤ s) (hsn : s + 1 ≤ n) :
    2 * ((n - 1) + n * ((n - s) - 1)) + (n - s) * ((n - s) + 1)
      + 2 * (s * (n - 1) + (s - 1) * (n - s)) + s * (s + 1) = twoR n + 2 := by
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 1 := ⟨s - 1, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, n = a + b + 2 := ⟨n - a - 2, by omega⟩
  have e1 : a + b + 2 - (a + 1) = b + 1 := by omega
  have e2 : a + b + 2 - 1 = a + b + 1 := by omega
  have e3 : 3 * (a + b + 2) - 4 = 3 * a + 3 * b + 2 := by omega
  simp only [twoR, e1, e2, e3, Nat.add_sub_cancel]
  ring

/-- `M(s)`, doubled: `2 M(s) = 2R(n) − s(s+1) + 2`. -/
def twoM (n s : ℕ) : ℕ := twoR n + 2 - s * (s + 1)

theorem twoM_one (n : ℕ) : twoM n 1 = twoR n := by simp [twoM]

theorem twoM_lt (n s : ℕ) (hs : 2 ≤ s) (hn : s + 1 ≤ n) : twoM n s + 4 ≤ twoR n := by
  unfold twoM twoR
  have h6 : 6 ≤ s * (s + 1) := by nlinarith
  have hR : s * (s + 1) ≤ (3 * n - 4) * (n + 1) := by
    have : 3 * n - 4 ≥ s := by omega
    nlinarith
  omega

end FusionLogEn.RadiusArith
