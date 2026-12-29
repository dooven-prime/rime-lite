import Mathlib

/-!
# Catalan convolution identities for Section 4 (Corollary 3)

This module proves:
1. The positive Farey path recurrence `P_1 = 1`, `P_k = ∑_{r=1}^{k-1} P_r P_{k-r}`
   satisfies `P_k = catalan (k - 1)` for all `k ≥ 1`.
2. The triple Catalan convolution identity for both-anchor hatted boundaries
   with `k + 1` edges (`k ≥ 2`):
   `∑_{i+j+l = k-2} catalan i * catalan j * catalan l = catalan k - catalan (k - 1)`.
3. Corollary 3: summing the two one-anchor classes (`2 * catalan (k - 1)`)
   and the both-anchor class yields `catalan k + catalan (k - 1)` for every `k ≥ 1`.
-/

namespace Rime.Paper22

/-- Positive Farey path count `P_k` defined by the Section 4 recurrence:
`P_0 = 0`, `P_1 = 1`, `P_{n+2} = ∑_{i=0}^{n} P_{i+1} * P_{n+1-i}`. -/
def posPathCount : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => ∑ i : Fin (n + 1), posPathCount (i.1 + 1) * posPathCount (n + 1 - i.1)

/-- Range-sum form of the Catalan recurrence. -/
theorem catalan_succ_range (n : Nat) :
    catalan (n + 1) = ∑ i ∈ Finset.range (n + 1), catalan i * catalan (n - i) := by
  rw [catalan_succ', Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => catalan i * catalan j)]

/-- `P_k = catalan (k - 1)` for every `k ≥ 1`. -/
theorem posPathCount_eq_catalan : ∀ k, 1 ≤ k → posPathCount k = catalan (k - 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      cases k with
      | zero => omega
      | succ m =>
          cases m with
          | zero => simp [posPathCount]
          | succ n =>
              simp only [posPathCount, Nat.add_sub_cancel]
              rw [catalan_succ_range, ← Fin.sum_univ_eq_sum_range]
              apply Finset.sum_congr rfl
              intro i _
              have hi : i.1 < n + 1 := i.2
              have h1 := ih (i.1 + 1) (by omega) (by omega)
              have h2 := ih (n + 1 - i.1) (by omega) (by omega)
              rw [h1, h2]
              have hsub : n + 1 - i.1 - 1 = n - i.1 := by omega
              simp [hsub]

/-- Triple Catalan convolution at index `m`:
`∑_{i=0}^{m} ∑_{j=0}^{m-i} catalan i * catalan j * catalan (m - i - j)`. -/
def tripleCatalanConv (m : Nat) : Nat :=
  ∑ i ∈ Finset.range (m + 1),
    ∑ j ∈ Finset.range (m - i + 1),
      catalan i * catalan j * catalan (m - i - j)

/-- Both-anchor boundary count for `k ≥ 2` (with `m = k - 2`) satisfies
`tripleCatalanConv m + catalan (m + 1) = catalan (m + 2)`. -/
theorem tripleCatalanConv_eq_sub (m : Nat) :
    tripleCatalanConv m + catalan (m + 1) = catalan (m + 2) := by
  have hinner : ∀ i ∈ Finset.range (m + 1),
      (∑ j ∈ Finset.range (m - i + 1), catalan i * catalan j * catalan (m - i - j)) =
      catalan i * catalan (m - i + 1) := by
    intro i _
    calc
      ∑ j ∈ Finset.range (m - i + 1), catalan i * catalan j * catalan (m - i - j)
          = ∑ j ∈ Finset.range (m - i + 1), catalan i * (catalan j * catalan (m - i - j)) := by
              apply Finset.sum_congr rfl
              intro j _; ring
      _ = catalan i * ∑ j ∈ Finset.range (m - i + 1), catalan j * catalan (m - i - j) := by
              rw [← Finset.mul_sum]
      _ = catalan i * catalan (m - i + 1) := by
              rw [← catalan_succ_range]
  have hsum : tripleCatalanConv m =
      ∑ i ∈ Finset.range (m + 1), catalan i * catalan (m + 1 - i) := by
    unfold tripleCatalanConv
    apply Finset.sum_congr rfl
    intro i hi
    rw [hinner i hi]
    rw [Finset.mem_range] at hi
    have hidx : m - i + 1 = m + 1 - i := by omega
    rw [hidx]
  rw [hsum]
  have hcat := catalan_succ_range (m + 1)
  rw [Finset.sum_range_succ] at hcat
  simp only [Nat.sub_self, catalan_zero, mul_one] at hcat
  exact hcat.symm

/-- Subtraction form of the triple Catalan convolution:
`[x^{k-2}] Cat(x)^3 = Cat_k - Cat_{k-1}` for `k ≥ 2`. -/
theorem both_anchor_count_eq_sub {k : Nat} (hk : 2 ≤ k) :
    tripleCatalanConv (k - 2) = catalan k - catalan (k - 1) := by
  have h := tripleCatalanConv_eq_sub (k - 2)
  have h1 : k - 2 + 1 = k - 1 := by omega
  have h2 : k - 2 + 2 = k := by omega
  rw [h1, h2] at h
  omega

/-- Combined anchor-class count for deficit `k ≥ 1`:
two one-anchor classes (`2 * P_k`) plus the both-anchor class
(`0` for `k = 1`, `tripleCatalanConv (k - 2)` for `k ≥ 2`). -/
def anchoredStateCount (k : Nat) : Nat :=
  if k = 0 then 1
  else if k = 1 then 2 * posPathCount 1
  else 2 * posPathCount k + tripleCatalanConv (k - 2)

/-- Corollary 3 (Catalan enumeration): for every `k ≥ 1`,
`|C_k| = 2 Cat_{k-1} + (Cat_k - Cat_{k-1}) = Cat_k + Cat_{k-1}`. -/
theorem corollary3_catalan_enumeration {k : Nat} (hk : 1 ≤ k) :
    anchoredStateCount k = catalan k + catalan (k - 1) := by
  by_cases hk1 : k = 1
  · subst hk1
    simp [anchoredStateCount, posPathCount]
  · have hk2 : 2 ≤ k := by omega
    have h0 : k ≠ 0 := by omega
    simp only [anchoredStateCount, h0, hk1, ↓reduceIte]
    rw [posPathCount_eq_catalan k hk]
    have h := tripleCatalanConv_eq_sub (k - 2)
    have h1 : k - 2 + 1 = k - 1 := by omega
    have h2 : k - 2 + 2 = k := by omega
    rw [h1, h2] at h
    omega

end Rime.Paper22
