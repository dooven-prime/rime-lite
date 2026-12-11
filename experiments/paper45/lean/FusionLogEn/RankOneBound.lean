import FusionLogEn.Stage
import FusionLogEn.RadiusArith

/-! # Combinatorial rank-one cost bound (Prop. 2.3 + finish → ≤ R)

If a rank-one realizing word is assembled from `n-1` stages of costs `legᵢ + kᵢ`
obeying `leg₀ ≤ n-1`, `legᵢ ≤ n` (i≥1), `kᵢ ≤ i+1`, plus a final rotation
`finish ≤ n-1`, then its length is ≤ `R(n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

/-- Algebraic identity: the Prop. 2.3 maximum at `j = n-1`, doubled, equals
`2 * ((allRBody n).length + (n - 1))`. -/
theorem greedy_phase_max_double (n : ℕ) [NeZero n] (hn : 3 ≤ n) :
    2 * ((n - 1) + n * (n - 2)) + (n - 1) * n =
      2 * ((allRBody n).length + (n - 1)) := by
  -- RHS = 2 * L_R = 3n(n-1) - 2, via body+(n-1) = L_R
  have hs : (allRBody n).length + (n - 1) = (allRCanonicalWord n).length := by
    rw [allRCanonicalWord_eq_body_tail, List.length_append, pWord_length]
  have hLR := allRCanonicalWord_length hn
  have hev : 2 ∣ 3 * n * (n - 1) := by
    simpa [Nat.mul_assoc] using
      (dvd_mul_of_dvd_right (Nat.even_mul_pred_self n).two_dvd 3)
  obtain ⟨a, ha⟩ := hev
  have hdiv : (3 * n * (n - 1)) / 2 = a := by
    have h := congrArg (fun t : ℕ => t / 2) ha
    rw [Nat.mul_div_cancel_left _ (by omega : 0 < 2)] at h
    exact h
  have hRHS : 2 * ((allRBody n).length + (n - 1)) = 3 * n * (n - 1) - 2 := by
    rw [hs, hLR, hdiv, ha]
    have : 1 ≤ a := by
      have : 18 ≤ 2 * a := by
        rw [← ha]
        have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hn) (by omega : 2 ≤ n - 1)
        omega
      omega
    omega
  -- LHS = 3n(n-1) - 2 by expanding with n = m+3
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hLHS : 2 * ((m + 3 - 1) + (m + 3) * (m + 3 - 2)) + (m + 3 - 1) * (m + 3) =
      3 * (m + 3) * (m + 3 - 1) - 2 := by
    have e1 : m + 3 - 1 = m + 2 := by omega
    have e2 : m + 3 - 2 = m + 1 := by omega
    rw [e1, e2]
    -- 2*((m+2)+(m+3)*(m+1))+(m+2)*(m+3) = 3*(m+3)*(m+2)-2
    have hpos : 2 ≤ 3 * (m + 3) * (m + 2) := by nlinarith
    ring_nf
    omega
  -- assemble
  have e1 : m + 3 - 1 = m + 2 := by omega
  simpa [e1] using (hLHS.trans hRHS.symm)

theorem greedy_stages_cost_bound (n j : ℕ) (hj : 1 ≤ j) (legs ks : ℕ → ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < j → legs i ≤ n)
    (hk : ∀ i < j, ks i ≤ i + 1) :
    2 * (∑ i ∈ range j, (legs i + ks i)) ≤
      2 * ((n - 1) + n * (j - 1)) + j * (j + 1) :=
  greedy_phase_bound n j hj legs ks h0 hl hk

/-- Rank-one combinatorial upper bound toward Theorem A. -/
theorem greedy_rank_one_cost_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n) (legs ks : ℕ → ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - 1 → legs i ≤ n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (finish : ℕ) (hfin : finish ≤ n - 1) :
    (∑ i ∈ range (n - 1), (legs i + ks i)) + finish ≤
      (3 * n - 4) * (n + 1) / 2 := by
  have hj : 1 ≤ n - 1 := by omega
  have hphase := greedy_phase_bound n (n - 1) hj legs ks h0 hl hk
  have hmax := greedy_phase_max_double n hn
  replace hphase : 2 * (∑ i ∈ range (n - 1), (legs i + ks i)) ≤
      2 * ((n - 1) + n * (n - 2)) + (n - 1) * n := by
    have e1 : (n - 1) - 1 = n - 2 := by omega
    have e2 : (n - 1) + 1 = n := by omega
    rw [e1, e2] at hphase
    exact hphase
  have hsum : ∑ i ∈ range (n - 1), (legs i + ks i) ≤
      (allRBody n).length + (n - 1) := by
    have : 2 * (∑ i ∈ range (n - 1), (legs i + ks i)) ≤
        2 * ((allRBody n).length + (n - 1)) := by
      rwa [hmax] at hphase
    omega
  have hR := allRBody_two_tails_eq_R (n := n) hn
  omega

end FusionLogEn
