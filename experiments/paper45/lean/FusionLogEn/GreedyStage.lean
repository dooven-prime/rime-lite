import FusionLogEn.Stage
import FusionLogEn.RankOneBound

/-! # Greedy stage construction (Lemma 2.1 kernel)

`RideInv U V k`: right parent `V` at port 1, left parent `U` at port `1 - k`,
holes on the `k - 1` ports strictly between. Then `rideWord k` appends exactly
`(U, V)` and leaves the merge at port 0 (`rideWord_spec`).

`stageWord rot k` has length `rot + 2k - 1`. The Prop. 2.3 combinatorial bound
that turns such stage costs into `≤ R(n)` for rank one lives in `RankOneBound`.

Open (fusion-free) rides: `OpenSlideInv` / `openSlide_rideWord_spec` (Lemma 3.1 corridor).
The full-layout and multi-ride construction for arbitrary chronological logs is
assembled in `JointRadiusCompression.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Right parent at port 1, left parent at port `1 - k`, holes strictly between. -/
def RideInv (s : Placement n (Finset (ZMod n))) (U V : Finset (ZMod n)) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧
  s 1 = some V ∧
  s (1 - (k : ZMod n)) = some U ∧
  (∀ i : ℕ, 1 ≤ i → i < k → s (1 - (k : ZMod n) + (i : ZMod n)) = none)

namespace RideInv

variable {s : Placement n (Finset (ZMod n))} {U V : Finset (ZMod n)} {k : ℕ}

theorem k_pos (h : RideInv s U V k) : 0 < k := h.1
theorem k_lt (h : RideInv s U V k) : k < n := h.2.1
theorem at_one (h : RideInv s U V k) : s 1 = some V := h.2.2.1
theorem at_left (h : RideInv s U V k) : s (1 - (k : ZMod n)) = some U := h.2.2.2.1
theorem holes (h : RideInv s U V k) :
    ∀ i, 1 ≤ i → i < k → s (1 - (k : ZMod n) + (i : ZMod n)) = none := h.2.2.2.2

theorem left_at_zero (h : RideInv s U V 1) : s 0 = some U := by simpa using h.at_left

theorem one_sub_k_add (hk : 1 ≤ k) :
    (1 : ZMod n) - (k : ZMod n) + ((k - 1 : ℕ) : ZMod n) = 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  push_cast; ring

theorem port0_empty (h : RideInv s U V k) (hk : 2 ≤ k) : s 0 = none := by
  have := h.holes (k - 1) (by omega) (by omega)
  rwa [one_sub_k_add (by omega)] at this

end RideInv

theorem fusionPlacement_preserves_off_ports (s : Placement n (Finset (ZMod n)))
    (z : ZMod n) (hz0 : z ≠ 0) (hz1 : z ≠ 1) : fusionPlacement s z = s z := by
  simp [fusionPlacement, hz0, hz1]

theorem pdWord_comm_pd (k : ℕ) : pdWord k ++ [.p, .d] = [.p, .d] ++ pdWord k := by
  induction k with
  | zero => simp [pdWord]
  | succ k ih =>
      change (pdWord k ++ [.p, .d]) ++ [.p, .d] = [.p, .d] ++ (pdWord k ++ [.p, .d])
      rw [← List.append_assoc, ih, List.append_assoc]

theorem rideWord_succ_of_pos (k : ℕ) (hk : 1 ≤ k) :
    rideWord (k + 1) = [.d, .p] ++ rideWord k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  change [.d] ++ pdWord (k' + 1) = [.d, .p] ++ ([.d] ++ pdWord k')
  have hpd : pdWord (k' + 1) = pdWord k' ++ [.p, .d] := rfl
  rw [hpd, pdWord_comm_pd]
  simp [List.cons_append]

private theorem zmod_ne_zero_of_val {z : ZMod n} {t : ℕ}
    (hval : z.val = t) (ht : t ≠ 0) : z ≠ 0 := by
  intro hz; rw [hz, ZMod.val_zero] at hval; exact ht hval.symm

private theorem zmod_val_one (hn : 1 < n) : (1 : ZMod n).val = 1 := by
  simpa using (ZMod.val_natCast_of_lt hn : ((1 : ℕ) : ZMod n).val = 1)

private theorem zmod_ne_one_of_val {z : ZMod n} {t : ℕ}
    (hval : z.val = t) (ht : t ≠ 1) (hn : 1 < n) : z ≠ 1 := by
  intro hz; rw [hz, zmod_val_one hn] at hval; exact ht hval.symm

/-- Representative of `1 - k` when `1 ≤ k < n`. -/
private theorem left_site_eq (k : ℕ) (_hk0 : 1 ≤ k) (hkn : k < n) :
    (1 : ZMod n) - (k : ZMod n) = (((n - k) + 1 : ℕ) : ZMod n) := by
  have : ((n - k + 1 : ℕ) : ZMod n) = (↑(n - k) : ZMod n) + 1 := by
    rw [Nat.cast_add, Nat.cast_one]
  rw [this, Nat.cast_sub (by omega : k ≤ n), ZMod.natCast_self]
  ring

/-- For `2 ≤ k < n`, the canonical val is `n - k + 1 ∈ (1, n)`. -/
private theorem left_site_val (k : ℕ) (hk0 : 2 ≤ k) (hkn : k < n) :
    ((1 : ZMod n) - (k : ZMod n)).val = n - k + 1 := by
  have hlt : n - k + 1 < n := by omega
  rw [left_site_eq k (by omega) hkn, ZMod.val_natCast_of_lt hlt]

/-- Representative of a hole site `1 - k + i` when `1 ≤ i < k < n`.
Equals `i + 1 + n - k` when `i + 1 < k`, and `0` when `i = k - 1`. -/
private theorem hole_site_eq (i k : ℕ) (hi : 1 ≤ i) (_hik : i < k) (hkn : k < n) :
    (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) =
      (((i + 1 + n - k) % n : ℕ) : ZMod n) := by
  have hrepr : ((i + 1 + n - k : ℕ) : ZMod n) =
      (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) := by
    have hsum : i + 1 + n - k = i + 1 + (n - k) := by omega
    rw [hsum, Nat.cast_add, Nat.cast_add, Nat.cast_one,
      Nat.cast_sub (by omega : k ≤ n), ZMod.natCast_self]
    ring
  have : (((i + 1 + n - k) % n : ℕ) : ZMod n) = ((i + 1 + n - k : ℕ) : ZMod n) := by
    rw [ZMod.natCast_mod]
  rw [this, hrepr]

private theorem hole_site_val (i k : ℕ) (hi : 1 ≤ i) (hik : i < k) (hkn : k < n)
    (hik' : i + 1 < k) :
    ((1 : ZMod n) - (k : ZMod n) + (i : ZMod n)).val = i + 1 + n - k := by
  have hlt : i + 1 + n - k < n := by omega
  rw [hole_site_eq i k hi hik hkn]
  have hmod : (i + 1 + n - k) % n = i + 1 + n - k := Nat.mod_eq_of_lt hlt
  rw [hmod, ZMod.val_natCast_of_lt hlt]

theorem RideInv.slide (hn : 2 ≤ n) {s : Placement n (Finset (ZMod n))}
    {U V : Finset (ZMod n)} {k : ℕ} (h : RideInv s U V k) (hk : 2 ≤ k) :
    RideInv (rotate 1 (fusionPlacement s)) U V (k - 1) := by
  have hkn : k < n := h.k_lt
  have h0 : s 0 = none := h.port0_empty hk
  have h1 : s 1 = some V := h.at_one
  have hn1 : 1 < n := by omega
  have hd0 : fusionPlacement s 0 = some V := by simp [fusionPlacement, h0, h1]
  have hp1 : rotate 1 (fusionPlacement s) 1 = some V := by simp [rotate, hd0]
  have hpU : rotate 1 (fusionPlacement s) (1 - ((k - 1 : ℕ) : ZMod n)) = some U := by
    simp only [rotate]
    have hidx : (1 : ZMod n) - ((k - 1 : ℕ) : ZMod n) - 1 = 1 - (k : ZMod n) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      push_cast; ring
    have hval := left_site_val k hk hkn
    have hpos : n - k + 1 ≠ 0 := Nat.ne_of_gt (by omega)
    have hne1 : n - k + 1 ≠ 1 := by omega
    have hz0 : (1 : ZMod n) - (k : ZMod n) ≠ 0 :=
      zmod_ne_zero_of_val hval hpos
    have hz1 : (1 : ZMod n) - (k : ZMod n) ≠ 1 :=
      zmod_ne_one_of_val hval hne1 hn1
    rw [hidx, fusionPlacement_preserves_off_ports s _ hz0 hz1, h.at_left]
  refine ⟨by omega, by omega, hp1, hpU, ?_⟩
  intro i hi hik
  simp only [rotate]
  have hidx : (1 : ZMod n) - ((k - 1 : ℕ) : ZMod n) + (i : ZMod n) - 1 =
      1 - (k : ZMod n) + (i : ZMod n) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    push_cast; ring
  rw [hidx]
  have hik' : i + 1 < k := Nat.lt_sub_iff_add_lt.mp hik
  have hik_old : i < k := lt_trans (Nat.lt_succ_self i) hik'
  have hval := hole_site_val (n := n) i k hi hik_old hkn hik'
  have hpos : i + 1 + n - k ≠ 0 := Nat.ne_of_gt (by omega)
  have hne1 : i + 1 + n - k ≠ 1 := by omega
  have hz0 : (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) ≠ 0 :=
    zmod_ne_zero_of_val hval hpos
  have hz1 : (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) ≠ 1 :=
    zmod_ne_one_of_val hval hne1 hn1
  rw [fusionPlacement_preserves_off_ports s _ hz0 hz1]
  exact h.holes i hi hik_old

/-- Core of Lemma 2.1: `rideWord k` fuses `U` with `V` from a `RideInv` state. -/
theorem rideWord_spec (hn : 2 ≤ n) (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (U V : Finset (ZMod n)) (k : ℕ) (h : RideInv s.placed U V k) :
    completeFusionLog F s (rideWord k) = [⟨U, V, U ∪ V⟩] ∧
      (run F s (rideWord k)).placed 0 = some (U ∪ V) ∧
      (run F s (rideWord k)).placed 1 = none := by
  induction k generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ h.k_pos)
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · exact rideWord_one_fuses hn F s U V h.left_at_zero h.at_one
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        rw [hw, completeFusionLog_append, run_append]
        have hslide : RideInv (run F s [.d, .p]).placed U V k := by
          have hs := RideInv.slide (n := n) hn (s := s.placed) h (by omega)
          have hdp : (run F s [.d, .p]).placed = rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rwa [hdp]
        have ⟨hlog, hfin0, hfin1⟩ := ih (run F s [.d, .p]) hslide
        refine ⟨?_, hfin0, hfin1⟩
        have h0 : s.placed 0 = none := h.port0_empty (by omega)
        have hfree : completeFusionLog F s [.d, .p] = [] := by
          simp [completeFusionLog, h0]
        simp [hfree, hlog]

def stageWord (rot k : ℕ) : List Letter := pWord rot ++ rideWord k

theorem stageWord_length (rot k : ℕ) (hk : 1 ≤ k) :
    (stageWord rot k).length = rot + 2 * k - 1 := by
  simp [stageWord, pWord_length, rideWord_length k hk]; omega

theorem stageWord_length_leg_k (rot k : ℕ) (hk : 1 ≤ k) :
    (stageWord rot k).length = (rot + k - 1) + k := by
  rw [stageWord_length rot k hk]; omega

theorem stageWord_zero_rot_spec (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) :
    completeFusionLog F s (stageWord 0 k) = [⟨U, V, U ∪ V⟩] ∧
      (run F s (stageWord 0 k)).placed 0 = some (U ∪ V) ∧
      (run F s (stageWord 0 k)).placed 1 = none := by
  simpa [stageWord, pWord] using rideWord_spec hn F s U V k h


/-! ## Fusion-free open rides (Lemma 3.1 corridor)

Same geometry as `RideInv` with the left parent absent (`1 - k` empty).
`rideWord k` then does `k` fusion-free pulls and parks `B` at port 0.
-/

/-- Packet `B` at port 1, destination `1 - k` empty, holes between. -/
def OpenSlideInv (s : Placement n (Finset (ZMod n))) (B : Finset (ZMod n)) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧
  s 1 = some B ∧
  s (1 - (k : ZMod n)) = none ∧
  (∀ i : ℕ, 1 ≤ i → i < k → s (1 - (k : ZMod n) + (i : ZMod n)) = none)

namespace OpenSlideInv

variable {s : Placement n (Finset (ZMod n))} {B : Finset (ZMod n)} {k : ℕ}

theorem k_pos (h : OpenSlideInv s B k) : 0 < k := h.1
theorem k_lt (h : OpenSlideInv s B k) : k < n := h.2.1
theorem at_one (h : OpenSlideInv s B k) : s 1 = some B := h.2.2.1
theorem at_left_empty (h : OpenSlideInv s B k) : s (1 - (k : ZMod n)) = none := h.2.2.2.1
theorem holes (h : OpenSlideInv s B k) :
    ∀ i, 1 ≤ i → i < k → s (1 - (k : ZMod n) + (i : ZMod n)) = none := h.2.2.2.2

theorem left_is_zero (h : OpenSlideInv s B 1) : s 0 = none := by
  simpa using h.at_left_empty

theorem port0_empty (h : OpenSlideInv s B k) (hk : 2 ≤ k) : s 0 = none := by
  have := h.holes (k - 1) (by omega) (by omega)
  rwa [RideInv.one_sub_k_add (by omega)] at this

theorem slide (hn : 2 ≤ n) (h : OpenSlideInv s B k) (hk : 2 ≤ k) :
    OpenSlideInv (rotate 1 (fusionPlacement s)) B (k - 1) := by
  have hkn : k < n := h.k_lt
  have h0 : s 0 = none := h.port0_empty hk
  have h1 : s 1 = some B := h.at_one
  have hn1 : 1 < n := by omega
  have hd0 : fusionPlacement s 0 = some B := by simp [fusionPlacement, h0, h1]
  have hp1 : rotate 1 (fusionPlacement s) 1 = some B := by simp [rotate, hd0]
  have hpL : rotate 1 (fusionPlacement s) (1 - ((k - 1 : ℕ) : ZMod n)) = none := by
    simp only [rotate]
    have hidx : (1 : ZMod n) - ((k - 1 : ℕ) : ZMod n) - 1 = 1 - (k : ZMod n) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      push_cast; ring
    have hval := left_site_val k hk hkn
    have hpos : n - k + 1 ≠ 0 := Nat.ne_of_gt (by omega)
    have hne1 : n - k + 1 ≠ 1 := by omega
    have hz0 : (1 : ZMod n) - (k : ZMod n) ≠ 0 :=
      zmod_ne_zero_of_val hval hpos
    have hz1 : (1 : ZMod n) - (k : ZMod n) ≠ 1 :=
      zmod_ne_one_of_val hval hne1 hn1
    rw [hidx, fusionPlacement_preserves_off_ports s _ hz0 hz1, h.at_left_empty]
  refine ⟨by omega, by omega, hp1, hpL, ?_⟩
  intro i hi hik
  simp only [rotate]
  have hidx : (1 : ZMod n) - ((k - 1 : ℕ) : ZMod n) + (i : ZMod n) - 1 =
      1 - (k : ZMod n) + (i : ZMod n) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    push_cast; ring
  rw [hidx]
  have hik' : i + 1 < k := by omega
  have hik_old : i < k := by omega
  have hval := hole_site_val (n := n) i k hi hik_old hkn hik'
  have hpos : i + 1 + n - k ≠ 0 := Nat.ne_of_gt (by omega)
  have hne1 : i + 1 + n - k ≠ 1 := by omega
  have hz0 : (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) ≠ 0 :=
    zmod_ne_zero_of_val hval hpos
  have hz1 : (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) ≠ 1 :=
    zmod_ne_one_of_val hval hne1 hn1
  rw [fusionPlacement_preserves_off_ports s _ hz0 hz1]
  exact h.holes i hi hik_old

end OpenSlideInv

/-- Fusion-free `rideWord k` from an open corridor: empty log, `B` at port 0. -/
theorem openSlide_rideWord_spec (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (k : ℕ)
    (h : OpenSlideInv s.placed B k) :
    completeFusionLog F s (rideWord k) = [] ∧
      (run F s (rideWord k)).placed 0 = some B ∧
      (run F s (rideWord k)).placed 1 = none := by
  induction k generalizing s with
  | zero => exact False.elim (Nat.lt_irrefl _ h.k_pos)
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have h0 : s.placed 0 = none := h.left_is_zero
        have h1 : s.placed 1 = some B := h.at_one
        have hone : (1 : ZMod n) ≠ 0 := by
          intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
        refine ⟨?_, ?_, ?_⟩
        · simp [rideWord, pdWord, completeFusionLog, h0]
        · change (stepDefect F s).placed 0 = some B
          rw [stepDefect_placed]; simp [fusionPlacement, h0, h1]
        · change (stepDefect F s).placed 1 = none
          rw [stepDefect_placed]; simp [fusionPlacement, hone]
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        rw [hw, completeFusionLog_append, run_append]
        have hslide : OpenSlideInv (run F s [.d, .p]).placed B k := by
          have hs := OpenSlideInv.slide (n := n) hn (s := s.placed) h (by omega)
          have hdp : (run F s [.d, .p]).placed = rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rwa [hdp]
        have ⟨hlog, hfin0, hfin1⟩ := ih (run F s [.d, .p]) hslide
        refine ⟨?_, hfin0, hfin1⟩
        have h0 : s.placed 0 = none := h.port0_empty (by omega)
        have hfree : completeFusionLog F s [.d, .p] = [] := by
          simp [completeFusionLog, h0]
        simp [hfree, hlog]

theorem openSlide_ride_pull_count (f : ℕ) (hf : 1 ≤ f) :
    (rideWord f).count Letter.d = f := by
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hpd : ∀ m, (pdWord m).count Letter.d = m := by
    intro m
    induction m with
    | zero => simp [pdWord]
    | succ m ih =>
        change (pdWord m ++ [Letter.p, Letter.d]).count Letter.d = m + 1
        simp [List.count_append, ih]
  -- rideWord (f'+1) = [.d] ++ pdWord f'
  change ([Letter.d] ++ pdWord f').count Letter.d = f' + 1
  simp [hpd]


end FusionLogEn
