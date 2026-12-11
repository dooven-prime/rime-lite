import FusionLogEn.Parked

/-! # StrongParked + off-path rideWord (Lemma 2.1 inductive infrastructure)

* `rideWord_preserves_off` — off-corridor packets shift by `k-1`.
* `StrongParked` / `seed_strongParked` / `StrongParked.rotate` /
  `strongParked_adjacentPorts`.
* Flat (`kU=1`): `fusion_k1_strongParked`, `stage_k1_preserves_parked`,
  `stage_k1_preserves_strongParked`.
* Digon left (`kU=2`): `fusion_at_ports_01_parked`, `rideWord_two_restores_parked`,
  `stage_k2_preserves_parked`.
* **General `k` (end-to-end):** `InCorridorImage`, `two_not_inCorridor`,
  `rideWord_nat_port_empty`, `rideWord_corridor_image_empty`,
  `rideWord_placement_off`, `rideWord_placement`,
  **`rideWord_restores_parked`**, **`stage_preserves_parked`**,
  **`rideWord_restores_strongParked`**, **`stage_preserves_strongParked`**.

Induction: seed `StrongParked` → each `AdjacentPorts` stage restores
`StrongParked` at `φ(merge)` → `strongParked_adjacentPorts` for the next merge.
Cost: `legOk_of_adjacentPorts` (Lemma 2.2) discharges `LegOk` from
`AdjacentPorts` + occupied port 0; `rank_one_layout_length_le_R` packages ≤ R.

See `notes/parked-induction-gap.md`.
-/
set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

def InCorridor (k : ℕ) (q : ZMod n) : Prop :=
  ∃ i : ℕ, i ≤ k ∧ q = (1 : ZMod n) - (k : ZMod n) + (i : ZMod n)

theorem not_inCorridor_ne_zero {k : ℕ} {q : ZMod n} (hk : 1 ≤ k)
    (h : ¬ InCorridor k q) : q ≠ 0 := by
  intro hq; apply h
  refine ⟨k - 1, by omega, ?_⟩
  subst q
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  push_cast; ring

theorem not_inCorridor_ne_one {k : ℕ} {q : ZMod n}
    (h : ¬ InCorridor k q) : q ≠ 1 := by
  intro hq; apply h
  exact ⟨k, le_rfl, by subst q; ring⟩

theorem not_inCorridor_succ {k : ℕ} {q : ZMod n} (_hk : 1 ≤ k)
    (h : ¬ InCorridor (k + 1) q) : ¬ InCorridor k (q + 1) := by
  intro ⟨i, hi, heq⟩
  apply h
  refine ⟨i, by omega, ?_⟩
  calc
    q = (q + 1) - 1 := by ring
    _ = (1 - (k : ZMod n) + (i : ZMod n)) - 1 := by rw [heq]
    _ = (1 : ZMod n) - ((k + 1 : ℕ) : ZMod n) + (i : ZMod n) := by
      push_cast; ring

theorem rideInv_dp_shift (s : Placement n (Finset (ZMod n)))
    {q : ZMod n} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    rotate 1 (fusionPlacement s) (q + 1) = s q := by
  have hfp : fusionPlacement s q = s q :=
    fusionPlacement_preserves_off_ports s q hq0 hq1
  have : q + 1 - (1 : ZMod n) = q := by ring
  simp [rotate, this, hfp]

theorem rideWord_preserves_off (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) (q : ZMod n)
    (hq : ¬ InCorridor k q) :
    (run F s (rideWord k)).placed (q + ((k - 1 : ℕ) : ZMod n)) = s.placed q := by
  induction k generalizing s q with
  | zero => exact False.elim (Nat.lt_irrefl _ h.k_pos)
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hq0 := not_inCorridor_ne_zero (k := 1) (by omega) hq
        have hq1 := not_inCorridor_ne_one (k := 1) hq
        have hw : rideWord 1 = [.d] := by simp [rideWord, pdWord]
        rw [hw]
        have hidx : q + (((0 + 1) - 1 : ℕ) : ZMod n) = q := by simp
        rw [hidx]
        change (stepDefect F s).placed q = s.placed q
        rw [stepDefect_placed]
        exact fusionPlacement_preserves_off_ports s.placed q hq0 hq1
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        rw [hw, run_append]
        have hslide : RideInv (run F s [.d, .p]).placed U V k := by
          have hs := RideInv.slide (n := n) hn (s := s.placed) h (by omega)
          have hdp : (run F s [.d, .p]).placed =
              rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rwa [hdp]
        have hq0 := not_inCorridor_ne_zero (k := k + 1) (by omega) hq
        have hq1 := not_inCorridor_ne_one (k := k + 1) hq
        have hshift :
            (run F s [.d, .p]).placed (q + 1) = s.placed q := by
          have hdp : (run F s [.d, .p]).placed =
              rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rw [hdp]; exact rideInv_dp_shift s.placed hq0 hq1
        have hq' : ¬ InCorridor k (q + 1) := not_inCorridor_succ (by omega) hq
        have ihv := ih (run F s [.d, .p]) hslide (q + 1) hq'
        have hidx : (q + 1) + ((k - 1 : ℕ) : ZMod n) =
            q + ((k : ℕ) : ZMod n) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          push_cast; ring
        change (run F (run F s [.d, .p]) (rideWord k)).placed
            (q + ((k : ℕ) : ZMod n)) = s.placed q
        rw [← hidx]
        exact ihv.trans hshift

def StrongParked (s : Placement n (Finset (ZMod n))) (origin : ZMod n) : Prop :=
  Parked s origin ∧
    ∀ q B k, s q = some B → 0 < k → k ≤ n → B = cyclicInterval (origin + q) k →
      ∀ i : ℕ, 1 ≤ i → i < k → s (q + (i : ZMod n)) = none

theorem seed_strongParked : StrongParked (n := n) (singletonExecution n).placed 0 := by
  refine ⟨seed_parked, ?_⟩
  intro q B k hq hk0 hkn hB i hi hik
  have hsing := singleton_seed_at (n := n) q
  have hBq : B = {q} := Option.some.inj (hq.symm.trans hsing)
  have hB' : B = cyclicInterval q k := by simpa [zero_add] using hB
  have : k = 1 := by
    have hcard := cyclicInterval_card q hkn
    have : ({q} : Finset (ZMod n)).card = 1 := by simp
    rw [← hBq, hB', hcard] at this; exact this
  omega

theorem StrongParked.parked (h : StrongParked s origin) : Parked s origin := h.1

theorem strongParked_adjacentPorts (s : Placement n (Finset (ZMod n)))
    (origin a : ZMod n) (kU kV : ℕ)
    (hkU : 0 < kU) (hkUn : kU < n) (_hkV : 0 < kV) (_hsum : kU + kV ≤ n)
    (hS : StrongParked s origin)
    (hU : s (a - origin) = some (cyclicInterval a kU))
    (hV : s (a - origin + (kU : ZMod n)) =
      some (cyclicInterval (a + (kU : ZMod n)) kV)) :
    AdjacentPorts s (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) (a - origin) kU := by
  refine ⟨hkU, hkUn, hU, hV, ?_⟩
  intro i hi hik
  have hEq : cyclicInterval a kU = cyclicInterval (origin + (a - origin)) kU := by
    congr 1; ring
  exact hS.2 (a - origin) (cyclicInterval a kU) kU hU hkU (Nat.le_of_lt hkUn)
    hEq i hi hik

theorem StrongParked.rotate (h : StrongParked s origin) (j : ZMod n) :
    StrongParked (rotate j s) (origin - j) := by
  refine ⟨h.parked.rotate j, ?_⟩
  intro q B k hq hk0 hkn hB i hi hik
  change s (q - j) = some B at hq
  have hB' : B = cyclicInterval (origin + (q - j)) k := by
    convert hB using 1; congr 1; ring
  have := h.2 (q - j) B k hq hk0 hkn hB' i hi hik
  change s (q + (i : ZMod n) - j) = none
  convert this using 2; ring

/-- Flat (`k=1`) stage from StrongParked restores `Parked` at origin `a`. -/
theorem stage_k1_preserves_parked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin a : ZMod n) (kV : ℕ)
    (hkV : 0 < kV) (hsum : 1 + kV ≤ n)
    (hS : StrongParked s.placed origin)
    (hAdj : AdjacentPorts s.placed (cyclicInterval a 1)
      (cyclicInterval (a + 1) kV) (a - origin) 1) :
    Parked (run F s (stageWordFrom ((a - origin) + 1) 1)).placed a ∧
      (run F s (stageWordFrom ((a - origin) + 1) 1)).placed 0 =
        some (cyclicInterval a (1 + kV)) ∧
      completeFusionLog F s (stageWordFrom ((a - origin) + 1) 1) =
        [⟨cyclicInterval a 1, cyclicInterval (a + 1) kV,
          cyclicInterval a (1 + kV)⟩] := by
  have hunion :
      cyclicInterval a 1 ∪ cyclicInterval (a + 1) kV =
        cyclicInterval a (1 + kV) := by
    simpa using cyclicInterval_union a 1 kV
  have ⟨hlog0, _, _⟩ :=
    stageWord_spec_of_adjacentPorts hn F s (cyclicInterval a 1)
      (cyclicInterval (a + 1) kV) (a - origin) 1 hAdj
  have hlog : completeFusionLog F s (stageWordFrom ((a - origin) + 1) 1) =
      [⟨cyclicInterval a 1, cyclicInterval (a + 1) kV, cyclicInterval a (1 + kV)⟩] := by
    simpa [hunion] using hlog0
  set u : ZMod n := a - origin
  set j : ZMod n := 1 - (u + (1 : ZMod n))
  have hw : stageWordFrom (u + 1) 1 = pWord (rotToPort1 (u + 1)) ++ [.d] := by
    simp [stageWordFrom, stageWord, rideWord, pdWord]
  have hrun_placed :
      (run F s (stageWordFrom (u + 1) 1)).placed =
        fusionPlacement (rotate j s.placed) := by
    rw [hw, run_append]
    have hr := run_rotation F s j
    have : rotToPort1 (u + 1) = j.val := by
      simp only [rotToPort1, j]
    rw [this, hr]
    simp [run, step, stepDefect_placed]
  have hrotP : Parked (rotate j s.placed) a := by
    have h := hS.parked.rotate j
    have : origin - j = a := by
      dsimp [j, u]; ring
    rwa [this] at h
  have hrInv := hAdj.rideInv_after_rotate
  have hAt0 : rotate j s.placed 0 = some (cyclicInterval a 1) := by
    convert hrInv.left_at_zero using 1
    · dsimp [j, u]; push_cast; ring
  have hAt1 : rotate j s.placed 1 = some (cyclicInterval (a + 1) kV) := by
    convert hrInv.at_one using 1
    · dsimp [j, u]; push_cast; ring
  have hfus := fusion_k1_parked hn (rotate j s.placed) a kV hkV hsum
    hAt0 hAt1 hrotP
  refine ⟨?_, ?_, hlog⟩
  · rw [show stageWordFrom ((a - origin) + 1) 1 = stageWordFrom (u + 1) 1 from rfl,
      hrun_placed]; exact hfus.2.2
  · rw [show stageWordFrom ((a - origin) + 1) 1 = stageWordFrom (u + 1) 1 from rfl,
      hrun_placed]; exact hfus.1

/-- After a flat fusion on a StrongParked state with U at 0 and V at 1,
`StrongParked` is restored at the same origin. -/
theorem fusion_k1_strongParked (hn : 2 ≤ n) (s : Placement n (Finset (ZMod n)))
    (origin : ZMod n) (kV : ℕ) (hkV : 0 < kV) (hsum : 1 + kV ≤ n)
    (h0 : s 0 = some (cyclicInterval origin 1))
    (h1 : s 1 = some (cyclicInterval (origin + 1) kV))
    (hS : StrongParked s origin) :
    StrongParked (fusionPlacement s) origin := by
  have hfus := fusion_k1_parked hn s origin kV hkV hsum h0 h1 hS.parked
  have hone : (1 : ZMod n) ≠ 0 := by
    intro h; have := ZMod.one_eq_zero_iff.mp h; omega
  have h1lt : 1 < n := by omega
  have val_one : (1 : ZMod n).val = 1 := by
    have : Fact (1 < n) := ⟨h1lt⟩
    exact ZMod.val_one n
  refine ⟨hfus.2.2, ?_⟩
  intro q B k hq hk0 hkn hB i hi hik
  by_cases hq0 : q = 0
  · subst q
    have hfz : fusionPlacement s 0 = some (cyclicInterval origin (1 + kV)) := hfus.1
    have hBeq : B = cyclicInterval origin (1 + kV) :=
      Option.some.inj (hq.symm.trans hfz)
    have hBk : B = cyclicInterval origin k := by simpa using hB
    have hklen : k = 1 + kV := by
      have heq : cyclicInterval origin k = cyclicInterval origin (1 + kV) :=
        hBk.symm.trans hBeq
      have hcard := congrArg Finset.card heq
      rw [cyclicInterval_card origin hkn, cyclicInterval_card origin hsum] at hcard
      exact hcard
    subst hklen
    by_cases hi1 : i = 1
    · subst i
      have : (0 : ZMod n) + (1 : ZMod n) = 1 := by ring
      simpa [this] using hfus.2.1
    · have hVi : 1 ≤ i - 1 ∧ i - 1 < kV := by omega
      have hinter :
          s ((1 : ZMod n) + ((i - 1 : ℕ) : ZMod n)) = none :=
        hS.2 1 (cyclicInterval (origin + 1) kV) kV h1 hkV (by omega) rfl
          (i - 1) hVi.1 hVi.2
      have hidx : (1 : ZMod n) + ((i - 1 : ℕ) : ZMod n) = (i : ZMod n) := by
        obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        push_cast; ring
      have hinter' : s (i : ZMod n) = none := by rwa [hidx] at hinter
      have hilt : i < n := by omega
      have hne0 : (i : ZMod n) ≠ 0 := by
        intro h
        have := congrArg ZMod.val h
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hilt, ZMod.val_zero] at this
        omega
      have hne1 : (i : ZMod n) ≠ 1 := by
        intro h
        have := congrArg ZMod.val h
        simp only [ZMod.val_natCast, Nat.mod_eq_of_lt hilt, val_one] at this
        omega
      have : fusionPlacement s (i : ZMod n) = s (i : ZMod n) :=
        fusionPlacement_preserves_off_ports s (i : ZMod n) hne0 hne1
      simpa [this] using hinter'
  · by_cases hq1 : q = 1
    · subst q; simp [fusionPlacement, hone] at hq
    · have hq' : fusionPlacement s q = s q :=
        fusionPlacement_preserves_off_ports s q hq0 hq1
      rw [hq'] at hq
      have hinter := hS.2 q B k hq hk0 hkn hB i hi hik
      have hne0 : q + (i : ZMod n) ≠ 0 := by
        intro hz
        have : s 0 = none := by convert hinter using 2; exact hz.symm
        simp [h0] at this
      have hne1 : q + (i : ZMod n) ≠ 1 := by
        intro hz
        have : s 1 = none := by convert hinter using 2; exact hz.symm
        simp [h1] at this
      have : fusionPlacement s (q + (i : ZMod n)) =
          s (q + (i : ZMod n)) :=
        fusionPlacement_preserves_off_ports s _ hne0 hne1
      simpa [this] using hinter

/-- Flat stage restores `StrongParked` at origin `a`. -/
theorem stage_k1_preserves_strongParked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin a : ZMod n) (kV : ℕ)
    (hkV : 0 < kV) (hsum : 1 + kV ≤ n)
    (hS : StrongParked s.placed origin)
    (hAdj : AdjacentPorts s.placed (cyclicInterval a 1)
      (cyclicInterval (a + 1) kV) (a - origin) 1) :
    StrongParked (run F s (stageWordFrom ((a - origin) + 1) 1)).placed a ∧
      (run F s (stageWordFrom ((a - origin) + 1) 1)).placed 0 =
        some (cyclicInterval a (1 + kV)) ∧
      completeFusionLog F s (stageWordFrom ((a - origin) + 1) 1) =
        [⟨cyclicInterval a 1, cyclicInterval (a + 1) kV,
          cyclicInterval a (1 + kV)⟩] := by
  have ⟨_, h0out, hlog⟩ :=
    stage_k1_preserves_parked hn F s origin a kV hkV hsum hS hAdj
  refine ⟨?_, h0out, hlog⟩
  set u : ZMod n := a - origin
  set j : ZMod n := 1 - (u + (1 : ZMod n))
  have hw : stageWordFrom (u + 1) 1 = pWord (rotToPort1 (u + 1)) ++ [.d] := by
    simp [stageWordFrom, stageWord, rideWord, pdWord]
  have hrun_placed :
      (run F s (stageWordFrom (u + 1) 1)).placed =
        fusionPlacement (rotate j s.placed) := by
    rw [hw, run_append]
    have hr := run_rotation F s j
    have : rotToPort1 (u + 1) = j.val := by
      simp only [rotToPort1, j]
    rw [this, hr]
    simp [run, step, stepDefect_placed]
  have hrotS : StrongParked (rotate j s.placed) a := by
    have h := hS.rotate j
    have : origin - j = a := by dsimp [j, u]; ring
    rwa [this] at h
  have hrInv := hAdj.rideInv_after_rotate
  have hAt0 : rotate j s.placed 0 = some (cyclicInterval a 1) := by
    convert hrInv.left_at_zero using 1
    · dsimp [j, u]; push_cast; ring
  have hAt1 : rotate j s.placed 1 = some (cyclicInterval (a + 1) kV) := by
    convert hrInv.at_one using 1
    · dsimp [j, u]; push_cast; ring
  have hstrong := fusion_k1_strongParked hn (rotate j s.placed) a kV hkV hsum
    hAt0 hAt1 hrotS
  rw [show stageWordFrom ((a - origin) + 1) 1 = stageWordFrom (u + 1) 1 from rfl,
    hrun_placed]
  exact hstrong

/-- `rideWord 2 = [d, p, d]`. -/
theorem rideWord_two_eq : rideWord 2 = [.d, .p, .d] := by
  change [.d] ++ pdWord 1 = [.d, .p, .d]
  simp [pdWord]

/-- Fusion with parents already at ports 0 and 1 (left of any length). -/
theorem fusion_at_ports_01_parked (hn : 2 ≤ n) (s : Placement n (Finset (ZMod n)))
    (origin : ZMod n) (kU kV : ℕ)
    (hkU : 0 < kU) (hkV : 0 < kV) (hsum : kU + kV ≤ n)
    (h0 : s 0 = some (cyclicInterval origin kU))
    (h1 : s 1 = some (cyclicInterval (origin + (kU : ZMod n)) kV))
    (hP : Parked s origin) :
    fusionPlacement s 0 = some (cyclicInterval origin (kU + kV)) ∧
      fusionPlacement s 1 = none ∧
      Parked (fusionPlacement s) origin := by
  have hunion :
      cyclicInterval origin kU ∪ cyclicInterval (origin + (kU : ZMod n)) kV =
        cyclicInterval origin (kU + kV) :=
    cyclicInterval_union origin kU kV
  have hone : (1 : ZMod n) ≠ 0 := by
    intro h; have := ZMod.one_eq_zero_iff.mp h; omega
  refine ⟨by simp [fusionPlacement, h0, h1, hunion],
    by simp [fusionPlacement, hone], ?_⟩
  intro q B hq
  by_cases hq0 : q = 0
  · subst q
    have hfz : fusionPlacement s 0 = some (cyclicInterval origin (kU + kV)) := by
      simp [fusionPlacement, h0, h1, hunion]
    have hB : B = cyclicInterval origin (kU + kV) :=
      Option.some.inj (hq.symm.trans hfz)
    refine ⟨kU + kV, by omega, hsum, ?_⟩
    simpa [add_zero] using hB
  · by_cases hq1 : q = 1
    · subst q; simp [fusionPlacement, hone] at hq
    · rw [fusionPlacement_preserves_off_ports s q hq0 hq1] at hq
      exact hP q B hq


/-- After `rideWord 2` from RideInv + StrongParked at `a+1`, restore Parked at `a`.

Note: after the intermediate `[.d,.p]`, `V` sits at port 1 with `φ(V)=a+2≠a+1`,
so full `Parked` fails mid-ride; only the final placement is Parked. -/
theorem rideWord_two_restores_parked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (a : ZMod n) (kV : ℕ)
    (hkV : 0 < kV) (hsum : 2 + kV ≤ n)
    (h : RideInv s.placed (cyclicInterval a 2)
      (cyclicInterval (a + (2 : ZMod n)) kV) 2)
    (hS : StrongParked s.placed (a + 1)) :
    Parked (run F s (rideWord 2)).placed a ∧
      (run F s (rideWord 2)).placed 0 = some (cyclicInterval a (2 + kV)) ∧
      (run F s (rideWord 2)).placed 1 = none := by
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  have h0empty : s.placed 0 = none := h.port0_empty (by omega)
  have h1V : s.placed 1 = some (cyclicInterval (a + (2 : ZMod n)) kV) := h.at_one
  have hdp : (run F s [.d, .p]).placed =
      rotate 1 (fusionPlacement s.placed) := by
    simp [run, step, stepDefect_placed]
  have hfp1 : fusionPlacement s.placed 1 = none := by
    simp [fusionPlacement, hone]
  have hw : rideWord 2 = [.d, .p] ++ [.d] := by
    simpa using rideWord_two_eq
  have hrun_split : run F s (rideWord 2) = run F (run F s [.d, .p]) [.d] := by
    rw [hw, run_append]
  have hunion :
      cyclicInterval a 2 ∪ cyclicInterval (a + (2 : ZMod n)) kV =
        cyclicInterval a (2 + kV) :=
    cyclicInterval_union a 2 kV
  have ⟨_, h0raw, h1raw⟩ := rideWord_spec hn F s
    (cyclicInterval a 2) (cyclicInterval (a + (2 : ZMod n)) kV) 2 h
  have h0 : (run F s (rideWord 2)).placed 0 =
      some (cyclicInterval a (2 + kV)) := by simpa [hunion] using h0raw
  refine ⟨?_, h0, h1raw⟩
  intro q B hq
  by_cases hq0 : q = 0
  · subst q
    have hB : B = cyclicInterval a (2 + kV) :=
      Option.some.inj (hq.symm.trans h0)
    refine ⟨2 + kV, by omega, hsum, ?_⟩
    simpa using hB
  · by_cases hq1 : q = 1
    · subst q; simp [h1raw] at hq
    · have hfin : (run F s (rideWord 2)).placed q =
          (run F s [.d, .p]).placed q := by
        rw [hrun_split]
        change (stepDefect F (run F s [.d, .p])).placed q =
          (run F s [.d, .p]).placed q
        rw [stepDefect_placed,
          fusionPlacement_preserves_off_ports _ q hq0 hq1]
      rw [hfin, hdp] at hq
      change fusionPlacement s.placed (q - 1) = some B at hq
      by_cases hq2 : q = (2 : ZMod n)
      · subst q
        have : (2 : ZMod n) - 1 = 1 := by ring
        rw [this, hfp1] at hq; cases hq
      · have hne0 : q - 1 ≠ 0 := by
          intro hz; exact hq1 (sub_eq_zero.mp hz)
        have hne1 : q - 1 ≠ 1 := by
          intro hz
          apply hq2
          have h' : q = (1 : ZMod n) + 1 := by
            have := congrArg (fun z : ZMod n => z + 1) hz
            simpa [sub_add_cancel] using this
          calc q = (1 : ZMod n) + 1 := h'
            _ = 2 := by ring
        rw [fusionPlacement_preserves_off_ports s.placed (q - 1) hne0 hne1] at hq
        obtain ⟨len, hlen0, hlenn, hB⟩ := hS.parked (q - 1) B hq
        refine ⟨len, hlen0, hlenn, ?_⟩
        rw [hB]; congr 1; ring

/-- Stage with left length 2 restores `Parked` at origin `a`. -/
theorem stage_k2_preserves_parked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin a : ZMod n) (kV : ℕ)
    (hkV : 0 < kV) (hsum : 2 + kV ≤ n)
    (hS : StrongParked s.placed origin)
    (hAdj : AdjacentPorts s.placed (cyclicInterval a 2)
      (cyclicInterval (a + (2 : ZMod n)) kV) (a - origin) 2) :
    Parked (run F s (stageWordFrom ((a - origin) + (2 : ZMod n)) 2)).placed a ∧
      (run F s (stageWordFrom ((a - origin) + (2 : ZMod n)) 2)).placed 0 =
        some (cyclicInterval a (2 + kV)) ∧
      completeFusionLog F s
          (stageWordFrom ((a - origin) + (2 : ZMod n)) 2) =
        [⟨cyclicInterval a 2, cyclicInterval (a + (2 : ZMod n)) kV,
          cyclicInterval a (2 + kV)⟩] := by
  have hunion :
      cyclicInterval a 2 ∪ cyclicInterval (a + (2 : ZMod n)) kV =
        cyclicInterval a (2 + kV) :=
    cyclicInterval_union a 2 kV
  have ⟨hlog0, _, _⟩ :=
    stageWord_spec_of_adjacentPorts hn F s (cyclicInterval a 2)
      (cyclicInterval (a + (2 : ZMod n)) kV) (a - origin) 2 hAdj
  have hlog :
      completeFusionLog F s
          (stageWordFrom ((a - origin) + (2 : ZMod n)) 2) =
        [⟨cyclicInterval a 2, cyclicInterval (a + (2 : ZMod n)) kV,
          cyclicInterval a (2 + kV)⟩] := by
    simpa [hunion] using hlog0
  set v : ZMod n := (a - origin) + (2 : ZMod n)
  have hw : stageWordFrom v 2 = pWord (rotToPort1 v) ++ rideWord 2 := rfl
  have hrInv := hAdj.rideInv_after_rotate
  have hrotS : StrongParked (rotate (1 - v) s.placed) (a + 1) := by
    have h := hS.rotate (1 - v)
    have : origin - (1 - v) = a + 1 := by dsimp [v]; ring
    rwa [this] at h
  let s' : Execution n (ZMod n) := { s with placed := rotate (1 - v) s.placed }
  have hride : RideInv s'.placed (cyclicInterval a 2)
      (cyclicInterval (a + (2 : ZMod n)) kV) 2 := by
    simpa [s', v] using hrInv
  have hS' : StrongParked s'.placed (a + 1) := by simpa [s'] using hrotS
  have ⟨hP, h0out, _⟩ :=
    rideWord_two_restores_parked hn F s' a kV hkV hsum hride hS'
  have hplaced :
      (run F s (stageWordFrom v 2)).placed =
        (run F s' (rideWord 2)).placed := by
    rw [hw, run_append]
    have : rotToPort1 v = (1 - v).val := rfl
    rw [this, run_rotation F s (1 - v)]
  refine ⟨?_, ?_, hlog⟩
  · rw [show stageWordFrom ((a - origin) + (2 : ZMod n)) 2 =
        stageWordFrom v 2 from rfl, hplaced]
    exact hP
  · rw [show stageWordFrom ((a - origin) + (2 : ZMod n)) 2 =
        stageWordFrom v 2 from rfl, hplaced]
    exact h0out




/-! ## End-to-end placement after `rideWord` (general `k`)

Avoid mid-ride `Parked`. Empty the corridor image `{1,…,k}` by induction,
recover off-path ports via `rideWord_preserves_off`.
-/

/-- Ports `{0,1,…,k}` — RideInv corridor after net shift `k-1`. -/
def InCorridorImage (k : ℕ) (q : ZMod n) : Prop :=
  ∃ i : ℕ, i ≤ k ∧ q = (i : ZMod n)

theorem eq_natCast_of_lt {i j : ℕ} (hin : i < n) (hjn : j < n)
    (h : (i : ZMod n) = (j : ZMod n)) : i = j := by
  have := congrArg ZMod.val h
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt hin, Nat.mod_eq_of_lt hjn] using this

/-- Corridor ports map to `{0,…,k}` under `+(k-1)`. -/
theorem inCorridor_to_image {k : ℕ} {q : ZMod n} (hk : 1 ≤ k)
    (h : InCorridor k q) :
    InCorridorImage k (q + ((k - 1 : ℕ) : ZMod n)) := by
  obtain ⟨i, hi, rfl⟩ := h
  refine ⟨i, hi, ?_⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  push_cast; ring

/-- `↑2` is not in the RideInv corridor when `1 ≤ k` and `k+1 < n`. -/
theorem two_not_inCorridor {k : ℕ} (_hk : 1 ≤ k) (hkn : k + 1 < n) :
    ¬ InCorridor k (2 : ZMod n) := by
  intro ⟨j, hj, heq⟩
  -- From 2 = 1 - k + j: j ≡ k + 1 (mod n). With j ≤ k and k+1 < n, impossible.
  have hj_eq : (j : ZMod n) = ((k + 1 : ℕ) : ZMod n) := by
    calc (j : ZMod n) = (2 : ZMod n) - 1 + (k : ZMod n) := by
          rw [heq]; ring
      _ = ((k + 1 : ℕ) : ZMod n) := by push_cast; ring
  have hjlt : j < n := Nat.lt_of_le_of_lt hj (Nat.lt_trans (Nat.lt_succ_self k) hkn)
  have := eq_natCast_of_lt hjlt hkn hj_eq
  omega

/-- Ports `1,…,k` are empty after `rideWord k`. -/
theorem rideWord_nat_port_empty (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) (i : ℕ) (hi0 : 1 ≤ i) (hik : i ≤ k) :
    (run F s (rideWord k)).placed (i : ZMod n) = none := by
  induction k generalizing s i with
  | zero => omega
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have : i = 1 := by omega
        subst i
        simpa using (rideWord_spec hn F s U V 1 h).2.2
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        have hdp : (run F s [.d, .p]).placed =
            rotate 1 (fusionPlacement s.placed) := by
          simp [run, step, stepDefect_placed]
        have hslide : RideInv (run F s [.d, .p]).placed U V k := by
          have hs := RideInv.slide (n := n) hn (s := s.placed) h (by omega)
          rwa [← hdp] at hs
        rw [hw, run_append]
        by_cases hik' : i ≤ k
        · exact ih (run F s [.d, .p]) hslide i hi0 hik'
        · have : i = k + 1 := by omega
          subst i
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          have hnot : ¬ InCorridor (k' + 1) (2 : ZMod n) :=
            two_not_inCorridor (by omega) h.k_lt
          have hshift :=
            rideWord_preserves_off hn F (run F s [.d, .p]) U V (k' + 1) hslide
              (2 : ZMod n) hnot
          -- hshift: placed (2 + ↑k') = s'.placed 2; goal port is ↑(k'+2)
          have hport : ((k' + 2 : ℕ) : ZMod n) =
              (2 : ZMod n) + ((k' : ℕ) : ZMod n) := by
            push_cast; ring
          have hshift' :
              (run F (run F s [.d, .p]) (rideWord (k' + 1))).placed
                  ((k' + 2 : ℕ) : ZMod n) =
                (run F s [.d, .p]).placed (2 : ZMod n) := by
            rw [hport]
            convert hshift using 2
            · -- 2 + ↑(k'+1-1) = 2 + ↑k'
              simp
          rw [hshift', hdp]
          have hone : (1 : ZMod n) ≠ 0 := by
            intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
          change rotate 1 (fusionPlacement s.placed) 2 = none
          have h21 : (2 : ZMod n) - 1 = 1 := by ring
          simp only [rotate, h21]
          simp [fusionPlacement, hone]

theorem rideWord_corridor_image_empty (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) {q : ZMod n}
    (hq0 : q ≠ 0) (hImg : InCorridorImage k q) :
    (run F s (rideWord k)).placed q = none := by
  obtain ⟨i, hi, rfl⟩ := hImg
  have hi0 : 1 ≤ i := by
    by_contra hne
    have : i = 0 := by omega
    exact hq0 (by simp [this])
  exact rideWord_nat_port_empty hn F s U V k h i hi0 hi

theorem rideWord_placement_off (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) {q : ZMod n}
    (_hq0 : q ≠ 0) (hImg : ¬ InCorridorImage k q) :
    (run F s (rideWord k)).placed q =
      s.placed (q - ((k - 1 : ℕ) : ZMod n)) := by
  have hk : 1 ≤ k := Nat.succ_le_of_lt h.k_pos
  set q0 : ZMod n := q - ((k - 1 : ℕ) : ZMod n)
  have hq0_sum : q0 + ((k - 1 : ℕ) : ZMod n) = q := by dsimp [q0]; ring
  have hnot : ¬ InCorridor k q0 := fun hc =>
    hImg (by simpa [hq0_sum] using inCorridor_to_image hk hc)
  have := rideWord_preserves_off hn F s U V k h q0 hnot
  rwa [hq0_sum] at this

/-- Case-split form of the final placement (Prop version; avoids `Decidable`). -/
theorem rideWord_placement (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (k : ℕ)
    (h : RideInv s.placed U V k) (q : ZMod n) :
    (q = 0 → (run F s (rideWord k)).placed q = some (U ∪ V)) ∧
      (q ≠ 0 → InCorridorImage k q →
        (run F s (rideWord k)).placed q = none) ∧
      (q ≠ 0 → ¬ InCorridorImage k q →
        (run F s (rideWord k)).placed q =
          s.placed (q - ((k - 1 : ℕ) : ZMod n))) := by
  refine ⟨?_, ?_, ?_⟩
  · intro hq0; subst q; exact (rideWord_spec hn F s U V k h).2.1
  · intro hq0 hImg
    exact rideWord_corridor_image_empty hn F s U V k h hq0 hImg
  · intro hq0 hImg
    exact rideWord_placement_off hn F s U V k h hq0 hImg

theorem rideWord_restores_parked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (a : ZMod n) (k kV : ℕ)
    (hk0 : 0 < k) (hkn : k < n) (hkV : 0 < kV) (hsum : k + kV ≤ n)
    (h : RideInv s.placed (cyclicInterval a k)
      (cyclicInterval (a + (k : ZMod n)) kV) k)
    (hS : StrongParked s.placed (a + (k : ZMod n) - 1)) :
    Parked (run F s (rideWord k)).placed a ∧
      (run F s (rideWord k)).placed 0 =
        some (cyclicInterval a (k + kV)) ∧
      (run F s (rideWord k)).placed 1 = none := by
  have hunion :
      cyclicInterval a k ∪ cyclicInterval (a + (k : ZMod n)) kV =
        cyclicInterval a (k + kV) :=
    cyclicInterval_union a k kV
  have ⟨_, h0raw, h1raw⟩ := rideWord_spec hn F s
    (cyclicInterval a k) (cyclicInterval (a + (k : ZMod n)) kV) k h
  have h0 : (run F s (rideWord k)).placed 0 =
      some (cyclicInterval a (k + kV)) := by
    simpa [hunion] using h0raw
  refine ⟨?_, h0, h1raw⟩
  intro q B hq
  classical
  by_cases hq0 : q = 0
  · subst q
    have hB : B = cyclicInterval a (k + kV) :=
      Option.some.inj (hq.symm.trans h0)
    refine ⟨k + kV, by omega, hsum, ?_⟩
    simpa using hB
  · by_cases hImg : InCorridorImage k q
    · have := rideWord_corridor_image_empty hn F s _ _ k h hq0 hImg
      simp [this] at hq
    · have hq' := rideWord_placement_off hn F s _ _ k h hq0 hImg
      rw [hq'] at hq
      obtain ⟨len, hlen0, hlenn, hB⟩ :=
        hS.parked (q - ((k - 1 : ℕ) : ZMod n)) B hq
      refine ⟨len, hlen0, hlenn, ?_⟩
      rw [hB]; congr 1
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      push_cast; ring


/-- Restore `StrongParked` at `a` after `rideWord k` (end-to-end interiors). -/
theorem rideWord_restores_strongParked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (a : ZMod n) (k kV : ℕ)
    (hk0 : 0 < k) (hkn : k < n) (hkV : 0 < kV) (hsum : k + kV ≤ n)
    (h : RideInv s.placed (cyclicInterval a k)
      (cyclicInterval (a + (k : ZMod n)) kV) k)
    (hS : StrongParked s.placed (a + (k : ZMod n) - 1)) :
    StrongParked (run F s (rideWord k)).placed a ∧
      (run F s (rideWord k)).placed 0 =
        some (cyclicInterval a (k + kV)) := by
  have ⟨hP, h0, _h1⟩ :=
    rideWord_restores_parked hn F s a k kV hk0 hkn hkV hsum h hS
  refine ⟨⟨hP, ?_⟩, h0⟩
  intro q B len hq hlen0 hlenn hB i hi hik
  classical
  by_cases hq0 : q = 0
  · -- Merge at 0: clear ports 1..(k+kV-1)
    subst q
    have hBeq : B = cyclicInterval a (k + kV) :=
      Option.some.inj (hq.symm.trans h0)
    have hBk : B = cyclicInterval a len := by simpa using hB
    have hlen : len = k + kV := by
      have heq := hBk.symm.trans hBeq
      have hcard := congrArg Finset.card heq
      rw [cyclicInterval_card a hlenn, cyclicInterval_card a hsum] at hcard
      exact hcard
    subst hlen
    have hport : (0 : ZMod n) + (i : ZMod n) = (i : ZMod n) := by ring
    rw [hport]
    by_cases hileq : i ≤ k
    · exact rideWord_nat_port_empty hn F s _ _ k h i hi hileq
    · -- k < i < k+kV: shifted V-interior (pre-image under +(k-1))
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      have hj : 1 ≤ i - (k' + 1) ∧ i - (k' + 1) < kV := by omega
      have hilt : i < n := by omega
      have hV1 : s.placed 1 =
          some (cyclicInterval (a + ((k' + 1 : ℕ) : ZMod n)) kV) := h.at_one
      have hEq : cyclicInterval (a + ((k' + 1 : ℕ) : ZMod n)) kV =
          cyclicInterval ((a + ((k' + 1 : ℕ) : ZMod n) - 1) + 1) kV := by
        congr 1; ring
      have hinter :
          s.placed ((1 : ZMod n) + ((i - (k' + 1) : ℕ) : ZMod n)) = none :=
        hS.2 1 (cyclicInterval (a + ((k' + 1 : ℕ) : ZMod n)) kV) kV
          hV1 hkV (by omega) hEq (i - (k' + 1)) hj.1 hj.2
      have hpre_port :
          (1 : ZMod n) + ((i - (k' + 1) : ℕ) : ZMod n) =
            (i : ZMod n) - ((k' : ℕ) : ZMod n) := by
        obtain ⟨j, rfl⟩ : ∃ j, i = (k' + 1) + j := ⟨i - (k' + 1), by omega⟩
        have hsub : (k' + 1 + j) - (k' + 1) = j := Nat.add_sub_cancel_left _ _
        rw [hsub]
        push_cast; ring
      have hinter' : s.placed ((i : ZMod n) - ((k' : ℕ) : ZMod n)) = none := by
        rwa [← hpre_port]
      have hImg : ¬ InCorridorImage (k' + 1) (i : ZMod n) := by
        intro ⟨j, hj', heq⟩
        have hjn : j < n := Nat.lt_of_le_of_lt hj' (by omega)
        have : i = j := eq_natCast_of_lt hilt hjn heq
        omega
      have hne0 : (i : ZMod n) ≠ 0 := by
        intro hz
        have : i = 0 :=
          eq_natCast_of_lt hilt (by omega)
            (hz.trans (by simp : (0 : ZMod n) = ((0 : ℕ) : ZMod n)))
        omega
      have hfin :=
        rideWord_placement_off hn F s _ _ (k' + 1) h hne0 hImg
      have hidx : (i : ZMod n) - (((k' + 1) - 1 : ℕ) : ZMod n) =
          (i : ZMod n) - ((k' : ℕ) : ZMod n) := by simp
      rw [hfin, hidx, hinter']
  · -- Off-path packet
    by_cases hImg : InCorridorImage k q
    · have := rideWord_corridor_image_empty hn F s _ _ k h hq0 hImg
      simp [this] at hq
    · have hq' := rideWord_placement_off hn F s _ _ k h hq0 hImg
      rw [hq'] at hq
      set q0 : ZMod n := q - ((k - 1 : ℕ) : ZMod n)
      have hq0def : q0 = q - ((k - 1 : ℕ) : ZMod n) := rfl
      have hBpre : B = cyclicInterval
          ((a + (k : ZMod n) - 1) + q0) len := by
        convert hB using 1; congr 1
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        dsimp [q0]; push_cast; ring
      have hinter :=
        hS.2 q0 B len hq hlen0 hlenn hBpre i hi hik
      -- hinter : s (q0 + ↑i) = none
      by_cases hqi0 : q + (i : ZMod n) = 0
      · -- Would force pre-interior onto U's port 1-k; contradict RideInv.
        have hUport : q0 + (i : ZMod n) = (1 : ZMod n) - (k : ZMod n) := by
          dsimp [q0]
          calc q - ↑(k - 1) + ↑i = (q + ↑i) - ↑(k - 1) := by ring
            _ = 0 - ↑(k - 1) := by rw [hqi0]
            _ = 1 - ↑k := by
              obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
              push_cast; ring
        have hU := h.at_left
        rw [hUport] at hinter
        simp [hU] at hinter
      · by_cases hImg2 : InCorridorImage k (q + (i : ZMod n))
        · exact rideWord_corridor_image_empty hn F s _ _ k h hqi0 hImg2
        · have hfin :=
            rideWord_placement_off hn F s _ _ k h hqi0 hImg2
          have hidx :
              (q + (i : ZMod n)) - ((k - 1 : ℕ) : ZMod n) =
                q0 + (i : ZMod n) := by
            dsimp [q0]; ring
          rw [hfin, hidx, hinter]

theorem stage_preserves_parked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin a : ZMod n) (kU kV : ℕ)
    (hkU : 0 < kU) (hkUn : kU < n) (hkV : 0 < kV) (hsum : kU + kV ≤ n)
    (hS : StrongParked s.placed origin)
    (hAdj : AdjacentPorts s.placed (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) (a - origin) kU) :
    Parked (run F s
        (stageWordFrom ((a - origin) + (kU : ZMod n)) kU)).placed a ∧
      (run F s (stageWordFrom ((a - origin) + (kU : ZMod n)) kU)).placed 0 =
        some (cyclicInterval a (kU + kV)) ∧
      completeFusionLog F s
          (stageWordFrom ((a - origin) + (kU : ZMod n)) kU) =
        [⟨cyclicInterval a kU, cyclicInterval (a + (kU : ZMod n)) kV,
          cyclicInterval a (kU + kV)⟩] := by
  have hunion :
      cyclicInterval a kU ∪ cyclicInterval (a + (kU : ZMod n)) kV =
        cyclicInterval a (kU + kV) :=
    cyclicInterval_union a kU kV
  have ⟨hlog0, _, _⟩ :=
    stageWord_spec_of_adjacentPorts hn F s (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) (a - origin) kU hAdj
  have hlog :
      completeFusionLog F s
          (stageWordFrom ((a - origin) + (kU : ZMod n)) kU) =
        [⟨cyclicInterval a kU, cyclicInterval (a + (kU : ZMod n)) kV,
          cyclicInterval a (kU + kV)⟩] := by
    simpa [hunion] using hlog0
  set v : ZMod n := (a - origin) + (kU : ZMod n)
  have hw : stageWordFrom v kU = pWord (rotToPort1 v) ++ rideWord kU := rfl
  have hrInv := hAdj.rideInv_after_rotate
  have hrotS :
      StrongParked (rotate (1 - v) s.placed)
        (a + (kU : ZMod n) - 1) := by
    have h := hS.rotate (1 - v)
    have : origin - (1 - v) = a + (kU : ZMod n) - 1 := by dsimp [v]; ring
    rwa [this] at h
  let s' : Execution n (ZMod n) := { s with placed := rotate (1 - v) s.placed }
  have hride : RideInv s'.placed (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) kU := by
    simpa [s', v] using hrInv
  have hS' : StrongParked s'.placed (a + (kU : ZMod n) - 1) := by
    simpa [s'] using hrotS
  have ⟨hP, h0out, _⟩ :=
    rideWord_restores_parked hn F s' a kU kV hkU hkUn hkV hsum hride hS'
  have hplaced :
      (run F s (stageWordFrom v kU)).placed =
        (run F s' (rideWord kU)).placed := by
    rw [hw, run_append]
    have : rotToPort1 v = (1 - v).val := rfl
    rw [this, run_rotation F s (1 - v)]
  refine ⟨?_, ?_, hlog⟩
  · rw [show stageWordFrom ((a - origin) + (kU : ZMod n)) kU =
        stageWordFrom v kU from rfl, hplaced]
    exact hP
  · rw [show stageWordFrom ((a - origin) + (kU : ZMod n)) kU =
        stageWordFrom v kU from rfl, hplaced]
    exact h0out

/-- General stage restores `StrongParked` at origin `a`. -/
theorem stage_preserves_strongParked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin a : ZMod n) (kU kV : ℕ)
    (hkU : 0 < kU) (hkUn : kU < n) (hkV : 0 < kV) (hsum : kU + kV ≤ n)
    (hS : StrongParked s.placed origin)
    (hAdj : AdjacentPorts s.placed (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) (a - origin) kU) :
    StrongParked (run F s
        (stageWordFrom ((a - origin) + (kU : ZMod n)) kU)).placed a ∧
      (run F s (stageWordFrom ((a - origin) + (kU : ZMod n)) kU)).placed 0 =
        some (cyclicInterval a (kU + kV)) ∧
      completeFusionLog F s
          (stageWordFrom ((a - origin) + (kU : ZMod n)) kU) =
        [⟨cyclicInterval a kU, cyclicInterval (a + (kU : ZMod n)) kV,
          cyclicInterval a (kU + kV)⟩] := by
  have ⟨_, h0out, hlog⟩ :=
    stage_preserves_parked hn F s origin a kU kV hkU hkUn hkV hsum hS hAdj
  refine ⟨?_, h0out, hlog⟩
  set v : ZMod n := (a - origin) + (kU : ZMod n)
  have hw : stageWordFrom v kU = pWord (rotToPort1 v) ++ rideWord kU := rfl
  have hrInv := hAdj.rideInv_after_rotate
  have hrotS :
      StrongParked (rotate (1 - v) s.placed)
        (a + (kU : ZMod n) - 1) := by
    have h := hS.rotate (1 - v)
    have : origin - (1 - v) = a + (kU : ZMod n) - 1 := by dsimp [v]; ring
    rwa [this] at h
  let s' : Execution n (ZMod n) := { s with placed := rotate (1 - v) s.placed }
  have hride : RideInv s'.placed (cyclicInterval a kU)
      (cyclicInterval (a + (kU : ZMod n)) kV) kU := by
    simpa [s', v] using hrInv
  have hS' : StrongParked s'.placed (a + (kU : ZMod n) - 1) := by
    simpa [s'] using hrotS
  have ⟨hstrong, _⟩ :=
    rideWord_restores_strongParked hn F s' a kU kV hkU hkUn hkV hsum hride hS'
  have hplaced :
      (run F s (stageWordFrom v kU)).placed =
        (run F s' (rideWord kU)).placed := by
    rw [hw, run_append]
    have : rotToPort1 v = (1 - v).val := rfl
    rw [this, run_rotation F s (1 - v)]
  rw [show stageWordFrom ((a - origin) + (kU : ZMod n)) kU =
      stageWordFrom v kU from rfl, hplaced]
  exact hstrong


end FusionLogEn
