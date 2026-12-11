import FusionLogEn.FlowFinish

/-! # Staged rank-one words: Prop. 2.3 stage costs → `≤ R(n)`

A rank-one word built as `stageWordFrom vᵢ kᵢ` (i < n−1) plus a final rotation
of length `finish ≤ n−1` has total length `≤ R(n)` whenever each stage obeys the
Prop. 2.3 leg/`k` bounds. Together with `stageWord_spec_of_adjacentPorts`, any
log that admits an `AdjacentPorts` layout at every greedy stage has an explicit
realizing word of length `≤ R(n)`.

**Lemma 2.2 in Lean:** `legOk_of_adjacentPorts` discharges `LegOk` from
`AdjacentPorts` + occupied port 0. Packaging: `rank_one_layout_length_le_R`.

Existence of the AdjacentPorts layout for every attainable log is the remaining
paper half of Lemma 2.1 (inductive step: `stage_preserves_strongParked`).
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-- Prop. 2.3 leg bound for a greedy stage aimed at site `v` with left length `k`. -/
def LegOk (v : ZMod n) (k : ℕ) : Prop :=
  1 ≤ k ∧ k < n ∧ rotToPort1 v + k - 1 ≤ n

theorem stageWordFrom_length_of_LegOk (v : ZMod n) {k : ℕ} (h : LegOk v k) :
    (stageWordFrom v k).length = (rotToPort1 v + k - 1) + k :=
  stageWordFrom_length_leg_k v h.1

/-- First stage from seed always has `leg ≤ n-1`. -/
theorem first_stage_LegOk (a : ZMod n) (hn : 2 ≤ n) :
    LegOk (a + 1) 1 ∧ rotToPort1 (a + 1) ≤ n - 1 := by
  refine ⟨⟨by omega, by omega, ?_⟩, first_stage_leg_le a⟩
  have := first_stage_leg_le a
  omega

/-- Carrier continuation at port geometry `V` at `k` has `leg = n`. -/
theorem carrier_LegOk {k : ℕ} (hk : 2 ≤ k) (hkn : k < n) :
    LegOk (k : ZMod n) k := by
  refine ⟨by omega, hkn, ?_⟩
  rw [carrier_continuation_leg_eq_n hk hkn]

/-- `ZMod.val` of a subtraction that wraps. -/
private theorem val_sub_of_lt {a b : ZMod n} (h : a.val < b.val) :
    (a - b).val = a.val + n - b.val := by
  have hb0 : b ≠ 0 := by
    intro hb; rw [hb, ZMod.val_zero] at h; exact Nat.not_lt_zero _ h
  have hneg : (-b).val = n - b.val := by
    simp [ZMod.neg_val, hb0]
  have hsum : a.val + (n - b.val) < n := by
    have := ZMod.val_lt b
    omega
  have hsum' : a.val + (-b).val < n := by rwa [hneg]
  rw [sub_eq_add_neg, ZMod.val_add_of_lt hsum', hneg]
  exact (Nat.add_sub_assoc (Nat.le_of_lt (ZMod.val_lt b)) _).symm

/-- Lemma 2.2 / Prop. 2.3: an `AdjacentPorts` stage with port 0 occupied satisfies
`LegOk` at the right-parent site `u+k`.

* Carrier (`u = 0`): `leg = n` for `k ≥ 2`, or `leg = 0` for `k = 1`.
* Non-carrier (`u ≠ 0`): wrap case with `(1-u).val ≥ 2` would place an interior of
  `U` on port 0, contradicting occupancy; hence `leg ≤ n`. -/
theorem legOk_of_adjacentPorts (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} {U V : Finset (ZMod n)}
    {u : ZMod n} {k : ℕ}
    (h : AdjacentPorts s U V u k) (h0occ : s 0 ≠ none) :
    LegOk (u + (k : ZMod n)) k := by
  obtain ⟨hk0, hkn, _hU, _hV, hholes⟩ := h
  refine ⟨Nat.succ_le_of_lt hk0, hkn, ?_⟩
  simp only [rotToPort1]
  by_cases hu0 : u = 0
  · subst u
    have hv : (0 : ZMod n) + (k : ZMod n) = (k : ZMod n) := by ring
    rw [hv]
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with heq | hge
    · -- k = 1
      subst k
      have h1lt : 1 < n := by omega
      have : Fact (1 < n) := ⟨h1lt⟩
      simp
    · -- k ≥ 2
      have hleg := carrier_continuation_leg_eq_n (k := k) (by omega) hkn
      simp only [rotToPort1] at hleg
      omega
  · set x : ZMod n := (1 : ZMod n) - u
    have hxk : (1 : ZMod n) - (u + (k : ZMod n)) = x - (k : ZMod n) := by
      dsimp [x]; ring
    rw [hxk]
    by_cases hle : k ≤ x.val
    · have hkval : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hkn
      have hsub : (x - (k : ZMod n)).val = x.val - k := by
        have : (k : ZMod n).val ≤ x.val := by rwa [hkval]
        rw [ZMod.val_sub this, hkval]
      rw [hsub]
      have := ZMod.val_lt x
      omega
    · have hxlt : x.val < k := Nat.lt_of_not_ge hle
      have hkval : ((k : ZMod n)).val = k := ZMod.val_natCast_of_lt hkn
      have hwrap : (x - (k : ZMod n)).val = x.val + n - k := by
        have : x.val < (k : ZMod n).val := by rwa [hkval]
        rw [val_sub_of_lt this, hkval]
      rw [hwrap]
      have hxle : x.val ≤ 1 := by
        by_contra hne
        have hxge : 2 ≤ x.val := by omega
        obtain ⟨j', hj'⟩ : ∃ j', x.val = j' + 1 := ⟨x.val - 1, by omega⟩
        have hxj : x = ((j' + 1 : ℕ) : ZMod n) := by
          rw [← hj']; exact (ZMod.natCast_zmod_val x).symm
        have hu : u = (1 : ZMod n) - ((j' + 1 : ℕ) : ZMod n) := by
          calc u = (1 : ZMod n) - x := by dsimp [x]; ring
            _ = (1 : ZMod n) - ((j' + 1 : ℕ) : ZMod n) := by rw [hxj]
        have hi0 : 1 ≤ j' := by omega
        have hik : j' < k := by omega
        have hport : u + ((j' : ℕ) : ZMod n) = 0 := by
          rw [hu]; push_cast; ring
        have hempty : s 0 = none := by
          rw [← hport]; exact hholes j' hi0 hik
        exact h0occ hempty
      omega

/-- Concatenated length of `n−1` `stageWordFrom` stages under Prop. 2.3 bounds,
plus finish `≤ n−1`, is `≤ R(n)`. -/
theorem staged_rank_one_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (vs : ℕ → ZMod n) (ks : ℕ → ℕ) (finish : ℕ)
    (hfirst : rotToPort1 (vs 0) + ks 0 - 1 ≤ n - 1)
    (hks0 : 1 ≤ ks 0) (_hks0n : ks 0 < n)
    (hleg : ∀ i, 1 ≤ i → i < n - 1 → LegOk (vs i) (ks i))
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (hfin : finish ≤ n - 1) :
    (∑ i ∈ range (n - 1), (stageWordFrom (vs i) (ks i)).length) + finish ≤
      (3 * n - 4) * (n + 1) / 2 := by
  let legs : ℕ → ℕ := fun i => rotToPort1 (vs i) + ks i - 1
  have hlen : ∀ i < n - 1, (stageWordFrom (vs i) (ks i)).length = legs i + ks i := by
    intro i hi
    have hki : 1 ≤ ks i := by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact hks0
      · exact (hleg i hi0 hi).1
    exact stageWordFrom_length_leg_k (vs i) hki
  have hsum :
      ∑ i ∈ range (n - 1), (stageWordFrom (vs i) (ks i)).length =
        ∑ i ∈ range (n - 1), (legs i + ks i) := by
    apply sum_congr rfl
    intro i hi
    exact hlen i (mem_range.mp hi)
  rw [hsum]
  refine theorem_A_rank_one_arithmetic n hn legs ks ?_ ?_ hk finish hfin
  · simpa [legs] using hfirst
  · intro i hi hi'
    have hL := hleg i hi hi'
    simpa [legs] using hL.2.2

/-- Same bound with finish identified as `e.val` (rank-one literal endpoint). -/
theorem staged_rank_one_with_endpoint_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (vs : ℕ → ZMod n) (ks : ℕ → ℕ) (e : ZMod n)
    (hfirst : rotToPort1 (vs 0) + ks 0 - 1 ≤ n - 1)
    (hks0 : 1 ≤ ks 0) (hks0n : ks 0 < n)
    (hleg : ∀ i, 1 ≤ i → i < n - 1 → LegOk (vs i) (ks i))
    (hk : ∀ i < n - 1, ks i ≤ i + 1) :
    (∑ i ∈ range (n - 1), (stageWordFrom (vs i) (ks i)).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 :=
  staged_rank_one_length_le_R n hn vs ks e.val hfirst hks0 hks0n hleg hk
    (Nat.le_pred_of_lt (ZMod.val_lt e))


/-- Rank-one staged length `≤ R` whenever each post-seed stage admits an
`AdjacentPorts` layout with port 0 occupied (Lemma 2.1 inductive geometry) and
packet sizes obey `kᵢ ≤ i+1`. `LegOk` is discharged by `legOk_of_adjacentPorts`.

Every attainable rank-1 interval-fusion log admits such a layout on paper
(Lemma 2.1); the inductive StrongParked step is Lean
(`stage_preserves_strongParked`). -/
theorem rank_one_layout_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (vs : ℕ → ZMod n) (ks : ℕ → ℕ) (e : ZMod n)
    (hfirst : rotToPort1 (vs 0) + ks 0 - 1 ≤ n - 1)
    (hks0 : 1 ≤ ks 0) (hks0n : ks 0 < n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (hlayout : ∀ i, 1 ≤ i → i < n - 1 →
      ∃ (s : Placement n (Finset (ZMod n))) (U V : Finset (ZMod n)) (u : ZMod n),
        AdjacentPorts s U V u (ks i) ∧ s 0 ≠ none ∧
          vs i = u + (ks i : ZMod n)) :
    (∑ i ∈ range (n - 1), (stageWordFrom (vs i) (ks i)).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 := by
  refine staged_rank_one_with_endpoint_le_R n hn vs ks e hfirst hks0 hks0n ?_ hk
  intro i hi hi'
  obtain ⟨s, U, V, u, hadj, h0occ, hvs⟩ := hlayout i hi hi'
  have hL := legOk_of_adjacentPorts (by omega) hadj h0occ
  rwa [← hvs] at hL


end FusionLogEn
