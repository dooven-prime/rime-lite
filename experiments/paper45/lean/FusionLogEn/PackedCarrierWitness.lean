import FusionLogEn.CarrierPrefixFinalDisplacements

/-! # Reachability of the packed carrier-prefix target -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogCompression FusionLogReplay

variable {n : ℕ} [NeZero n]

/-- The first `j` fusions of the far word. -/
def farPrefixWord (n j : ℕ) : List Letter :=
  pWord (n - 1) ++ ([.d] ++ allRStages n (j - 1))

theorem farPrefixWord_spec (hn : 3 ≤ n) (j : ℕ) (hj : 1 ≤ j)
    (hjn : j < n) :
    completeFusionLog (allRSelectedPair n) (singletonExecution n) (farPrefixWord n j) =
      (farLog n).take j ∧
    (run (allRSelectedPair n) (singletonExecution n) (farPrefixWord n j)).placed =
      mapPlaced (shift n) (allRBoundaryPlaced j) := by
  let F := allRSelectedPair n
  let seed := singletonExecution n
  let body := [.d] ++ allRStages n (j - 1)
  have hphase : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hrot := rotated_seed_eq_map F (n - 1) hphase
  have reg : run F seed [.d] = allRRegistered := rfl
  have hbody : (run F seed body).placed = allRBoundaryPlaced j := by
    dsimp only [body]
    rw [run_append, reg, allRStages_placed hn (by omega)]
    rw [show j - 1 + 1 = j by omega]
  have hlength : (completeFusionLog F seed body).length = j := by
    have hstages (k : ℕ) (hk : k ≤ n - 2) :
        (completeFusionLog F allRRegistered (allRStages n k)).length = k := by
      induction k with
      | zero => rfl
      | succ k ih =>
          have happ : allRStages n (k + 1) =
              allRStages n k ++ allRStage n (k + 1) := by
            simp [allRStages, List.range_succ, List.flatMap_append]
          have hplaced := allRStages_placed hn (by omega : k ≤ n - 2) F
          have hstep := allRStage_execution hn (by omega) (by omega) F
            (run F allRRegistered (allRStages n k)) hplaced
          rw [happ, completeFusionLog_append, hstep.2, List.length_append,
            ih (by omega)]
          rfl
    dsimp only [body]
    rw [completeFusionLog_append, reg]
    have hreg : completeFusionLog F seed [.d] = [allRRegistration n] := rfl
    rw [List.length_append, hstages _ (by omega), hreg, List.length_singleton]
    omega
  have hpre : allRStages n (j - 1) <+: allRStages n (n - 2) := by
    have hr : List.range (j - 1) <+: List.range (n - 2) := by
      rw [List.prefix_iff_eq_take, List.length_range, List.take_range, min_eq_left (by omega)]
    exact hr.flatMap _
  obtain ⟨suffix, hsuffix⟩ := hpre
  have hword : farWord n = farPrefixWord n j ++ (suffix ++ pWord (n - 1)) := by
    change pWord (n - 1) ++ ([.d] ++ allRStages n (n - 2) ++ pWord (n - 1)) = _
    rw [← hsuffix]
    simp [farPrefixWord, List.append_assoc]
  have halog : (completeFusionLog F seed (farPrefixWord n j)).length = j := by
    change (completeFusionLog F seed (pWord (n - 1) ++ body)).length = j
    rw [completeFusionLog_append, pWord_eq_replicate, completeFusionLog_pWord,
      List.nil_append, completeFusionLog_map (shift n) F F _ _ hrot,
      List.length_map, hlength]
  have hfull := (farWord_realizes (n := n) hn).log_eq
  constructor
  · rw [hword, completeFusionLog_append] at hfull
    rw [← hfull, List.take_left' halog]
  · change (run F seed (pWord (n - 1) ++ body)).placed = _
    rw [run_append, pWord_eq_replicate, run_placed_map (shift n) F F _ _ hrot, hbody]

/-- With the carrier parked at zero, the first `k` outside packets have crossed
the `j` holes, which now occupy sites `k+1, …, k+j`. -/
private def carrierPacking (j k : ℕ) : Placement n (Finset (ZMod n)) := fun q =>
  if q = 0 then some ((allRCarrier n j).map (shift n))
  else if q.val ≤ k then some {q + (j : ZMod n) + 1}
  else if q.val ≤ k + j then none
  else some {q + 1}

private theorem carrierPacking_zero (j : ℕ) :
    carrierPacking (n := n) j 0 = mapPlaced (shift n) (allRBoundaryPlaced j) := by
  funext q
  by_cases hq : q = 0
  · simp [carrierPacking, mapPlaced, allRBoundaryPlaced, hq]
  have hv : ¬q.val ≤ 0 := by
    intro h
    exact hq ((ZMod.val_eq_zero q).mp (by omega))
  by_cases hqj : q.val ≤ j <;>
    simp [carrierPacking, mapPlaced, allRBoundaryPlaced, hq, hv, hqj, shift]

private theorem carrierPacking_batch (F : Finset (ZMod n))
    (hn : 3 ≤ n) (j k : ℕ) (hj : 1 ≤ j) (hk : k + 1 + j < n)
    (e : Execution n (ZMod n)) (he : e.placed = carrierPacking j k) :
    let w := batchWord ((k + 1 + j : ℕ) : ZMod n) j
    FusionFree F e w ∧ (run F e w).placed = carrierPacking j (k + 1) := by
  let q : ZMod n := ((k + 1 + j : ℕ) : ZMod n)
  let dest : ZMod n := ((k + 1 : ℕ) : ZMod n)
  have hq : q.val = k + 1 + j := ZMod.val_natCast_of_lt hk
  have hd : dest.val = k + 1 := ZMod.val_natCast_of_lt (by omega)
  have hq0 : q ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hq; omega
  have hd0 : dest ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hd; omega
  have hdest : q - (j : ZMod n) = dest := by
    simp [q, dest, Nat.cast_add]
  have hpacket : e.placed q = some {q + 1} := by
    rw [he]
    simp [carrierPacking, hq0, hq, show ¬k + 1 + j ≤ k by omega,
      show ¬k + 1 + j ≤ k + j by omega]
  have hholes (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      e.placed (q - (i : ZMod n)) = none := by
    have ha : q - (i : ZMod n) = ((k + 1 + j - i : ℕ) : ZMod n) := by
      rw [Nat.cast_sub (by omega)]
    have hv : (q - (i : ZMod n)).val = k + 1 + j - i := by
      rw [ha, ZMod.val_natCast_of_lt (by omega)]
    have h0 : q - (i : ZMod n) ≠ 0 := by
      intro h
      rw [h, ZMod.val_zero] at hv
      omega
    rw [he]
    simp [carrierPacking, h0, hv, show ¬k + 1 + j - i ≤ k by omega,
      show k + 1 + j - i ≤ k + j by omega]
  obtain ⟨hfree, hrun, _⟩ := batchWord_spec F e q {q + 1} j hn hj
    (by omega) hpacket hholes
  refine ⟨hfree, ?_⟩
  rw [hrun]
  change batchTarget e.placed q j = carrierPacking j (k + 1)
  funext a
  simp only [batchTarget, hdest, hpacket, he]
  by_cases haq : a = q
  · subst a
    have hne : q ≠ dest := fun eq => by rw [eq, hd] at hq; omega
    simp [carrierPacking, hne, hq0, hq, show ¬k + 1 + j ≤ k + 1 by omega]
  by_cases had : a = dest
  · subst a
    have hsum : q + 1 = dest + (j : ZMod n) + 1 := by simp [q, dest, Nat.cast_add]
    simp [carrierPacking, hd0, hd, hsum]
  have hvq : a.val ≠ k + 1 + j := fun h => haq (ZMod.val_injective n (h.trans hq.symm))
  have hvd : a.val ≠ k + 1 := fun h => had (ZMod.val_injective n (h.trans hd.symm))
  have hearly : a.val ≤ k + 1 ↔ a.val ≤ k := by omega
  have hlate : a.val ≤ k + 1 + j ↔ a.val ≤ k + j := by omega
  simp [carrierPacking, haq, had, hearly, hlate]

private def carrierPackingWord (n j k : ℕ) [NeZero n] : List Letter :=
  (List.range k).flatMap (fun i => batchWord ((i + 1 + j : ℕ) : ZMod n) j)

private theorem carrierPackingWord_spec (F : Finset (ZMod n))
    (hn : 3 ≤ n) (j k : ℕ) (hj : 1 ≤ j) (hk : k + j < n)
    (e : Execution n (ZMod n)) (he : e.placed = carrierPacking j 0) :
    FusionFree F e (carrierPackingWord n j k) ∧
      (run F e (carrierPackingWord n j k)).placed = carrierPacking j k := by
  induction k with
  | zero => exact ⟨trivial, he⟩
  | succ k ih =>
      obtain ⟨hfree, hplaced⟩ := ih (by omega)
      have hbatch := carrierPacking_batch F hn j k hj (by omega) _ hplaced
      rw [show carrierPackingWord n j (k + 1) = carrierPackingWord n j k ++
        batchWord ((k + 1 + j : ℕ) : ZMod n) j by
          simp [carrierPackingWord, List.range_succ, List.flatMap_append],
        fusionFree_append, run_append]
      exact ⟨⟨hfree, hbatch.1⟩, hbatch.2⟩

/-- The packed endpoint has its shifted carrier at `j`, followed by all
remaining singleton packets on consecutive sites through `n-1`. -/
def packedCarrierEndpoint (n j : ℕ) [NeZero n] : Placement n (Finset (ZMod n)) :=
  rotate (j : ZMod n) (carrierPacking j (n - j - 1))

/-- A genuine execution with the ordered far-log prefix and the packed
endpoint. First bring each outside singleton across the hole interval,
then restore the target phase by rotating `j` times. -/
def packedCarrierWord (n j : ℕ) [NeZero n] : List Letter :=
  farPrefixWord n j ++ (carrierPackingWord n j (n - j - 1) ++ pWord j)

theorem packedCarrierWord_spec (hn : 3 ≤ n) (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    completeFusionLog (allRSelectedPair n) (singletonExecution n) (packedCarrierWord n j) =
      (farLog n).take j ∧
    (run (allRSelectedPair n) (singletonExecution n) (packedCarrierWord n j)).placed =
      packedCarrierEndpoint n j := by
  let F := allRSelectedPair n
  let seed := singletonExecution n
  let parked := run F seed (farPrefixWord n j)
  let w := carrierPackingWord n j (n - j - 1)
  have hpre := farPrefixWord_spec hn j hj hjn
  obtain ⟨hfree, hpacked⟩ := carrierPackingWord_spec F hn j (n - j - 1) hj
    (by omega) parked (hpre.2.trans (carrierPacking_zero j).symm)
  change completeFusionLog F seed (farPrefixWord n j ++ (w ++ pWord j)) = _ ∧
    (run F seed (farPrefixWord n j ++ (w ++ pWord j))).placed = _
  constructor
  · rw [completeFusionLog_append, hpre.1]
    have hnil : completeFusionLog F parked (w ++ pWord j) = [] :=
      (completeFusionLog_eq_nil_iff_fusionFree F parked _).mpr
        ((fusionFree_append F parked _ _).mpr ⟨hfree, fusionFree_pWord F _ _⟩)
    change _ ++ completeFusionLog F parked (w ++ pWord j) = _
    rw [hnil, List.append_nil]
  · rw [run_append, run_append, run_pWord]
    change rotate (j : ZMod n) (run F parked w).placed = _
    rw [hpacked]
    rfl

theorem packedCarrierEndpoint_carrier (j : ℕ) :
    packedCarrierEndpoint n j (j : ZMod n) = some ((allRCarrier n j).map (shift n)) := by
  simp [packedCarrierEndpoint, rotate, carrierPacking]

theorem packedCarrierEndpoint_singleton {j q : ℕ} (hq : j + 2 ≤ q) (hqn : q ≤ n) :
    packedCarrierEndpoint n j ((q - 1 : ℕ) : ZMod n) = some {(q : ZMod n)} := by
  let r := q - 1 - j
  have hr : r ≤ n - j - 1 := by dsimp [r]; omega
  have hrn : r < n := by dsimp [r]; omega
  have hrpos : 0 < r := by dsimp [r]; omega
  have hrval : (r : ZMod n).val = r := ZMod.val_natCast_of_lt hrn
  have hr0 : (r : ZMod n) ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hrval; omega
  have hsite : ((q - 1 : ℕ) : ZMod n) - (j : ZMod n) = (r : ZMod n) := by
    exact (Nat.cast_sub (by omega : j ≤ q - 1)).symm
  have hatom : (r : ZMod n) + (j : ZMod n) + 1 = (q : ZMod n) := by
    rw [← Nat.cast_add, ← Nat.cast_one (R := ZMod n), ← Nat.cast_add]
    congr 1
    dsimp [r]
    omega
  simp [packedCarrierEndpoint, rotate, carrierPacking, hsite, hr0, hrval, hr, hatom]

/-- Every integer representative from `1` through `j+1` belongs to the
shifted carrier used at the packed endpoint. -/
private theorem packedCarrier_mem (j : ℕ) (hjn : j < n) (q : ℤ)
    (hq : 1 ≤ q) (hqj : q ≤ (j : ℤ) + 1) :
    (q : ZMod n) ∈ (allRCarrier n j).map (shift n) := by
  let r := (q - 1).toNat
  have hri : (r : ℤ) = q - 1 := Int.toNat_of_nonneg (by omega)
  have hrn : r < n := by omega
  refine Finset.mem_map.mpr ⟨(r : ZMod n), ?_, ?_⟩
  · simpa [allRCarrier, ZMod.val_natCast_of_lt hrn] using (show r ≤ j by omega)
  · change (r : ZMod n) + 1 = (q : ZMod n)
    rw [← Int.cast_natCast, hri, Int.cast_sub, Int.cast_one]
    exact sub_add_cancel _ _

/-- The two atom-site projections used in the rotation and pull lower
bounds hold for the literal packed endpoint witness. -/
theorem packedCarrierWord_atom_sites (hn : 3 ≤ n) (j : ℕ) (hj : 1 ≤ j) (hjn : j < n) :
    forwardMapRun (fun x : ZMod n => x) (packedCarrierWord n j) 1 = (j : ZMod n) ∧
    ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) (packedCarrierWord n j) (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n) := by
  let F := allRSelectedPair n
  let w := packedCarrierWord n j
  have hplaced := (packedCarrierWord_spec hn j hj hjn).2
  have hcarrier : (run F (singletonExecution n) w).placed (j : ZMod n) =
      some ((allRCarrier n j).map (shift n)) := by
    dsimp [F, w]
    rw [hplaced, packedCarrierEndpoint_carrier]
  have hsite (q : ℤ) (hq : 1 ≤ q) (hqj : q ≤ (j : ℤ) + 1) :
      forwardMapRun (fun x : ZMod n => x) w (q : ZMod n) = (j : ZMod n) := by
    rw [← liftedAtomPosition_intCast]
    exact liftedAtomPosition_intCast_of_mem_placed (by omega) F w q _ _ hcarrier
      (packedCarrier_mem j hjn q hq hqj)
  refine ⟨by simpa [w] using hsite 1 (by omega) (by omega), ?_⟩
  intro q hq hqn
  by_cases hqj : q = (j : ℤ) + 1
  · have heq : ((q - 1 : ℤ) : ZMod n) = (j : ZMod n) := by
      rw [show q - 1 = (j : ℤ) by omega, Int.cast_natCast]
    simpa only [w, heq] using hsite q (by omega) (by omega)
  · let a := q.toNat
    have ha : (a : ℤ) = q := Int.toNat_of_nonneg (by omega)
    have haAtom : (a : ZMod n) = (q : ZMod n) := by
      rw [← Int.cast_natCast, ha]
    have haSite : ((a - 1 : ℕ) : ZMod n) = ((q - 1 : ℤ) : ZMod n) := by
      rw [Nat.cast_sub (by omega : 1 ≤ a), haAtom, Nat.cast_one,
        Int.cast_sub, Int.cast_one]
    have hsingleton := packedCarrierEndpoint_singleton (n := n) (j := j) (q := a)
      (by omega) (by omega)
    rw [haAtom, haSite] at hsingleton
    rw [← hplaced] at hsingleton
    rw [← liftedAtomPosition_intCast]
    exact liftedAtomPosition_intCast_of_mem_placed (by omega) F w q _ _ hsingleton
      (Finset.mem_singleton_self _)

private theorem carrierPacking_ride (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (j k : ℕ) (hj : 1 ≤ j) (hk : k + 1 + j < n) (e : Execution n (ZMod n))
    (he : e.placed = rotate (-(k : ZMod n)) (carrierPacking j k)) :
    (run F e (pWord (n - j) ++ rideWord j)).placed =
      rotate (-((k + 1 : ℕ) : ZMod n)) (carrierPacking j (k + 1)) := by
  let base : ZMod n := ((k + 1 + j : ℕ) : ZMod n)
  let site : ZMod n := ((j + 1 : ℕ) : ZMod n)
  have hrotate : site + (k : ZMod n) = base := by
    simp only [site, base, Nat.cast_add, Nat.cast_one]
    ring
  have hrotate' (i : ℕ) : site - (i : ZMod n) + (k : ZMod n) = base - (i : ZMod n) := by
    rw [← hrotate]
    ring
  have hphase : (1 - site).val = n - j := by
    have heq : 1 - site = ((n - j : ℕ) : ZMod n) := by
      simp [site, Nat.cast_sub (by omega : j ≤ n)]
    rw [heq, ZMod.val_natCast_of_lt (by omega)]
  have hdest : site - (j : ZMod n) = 1 := by
    simp [site, Nat.cast_add]
  have hsite : base.val = k + 1 + j := ZMod.val_natCast_of_lt hk
  have hsite_ne : base ≠ 0 := fun h => by rw [h, ZMod.val_zero] at hsite; omega
  have hpacket : e.placed site = some {base + 1} := by
    rw [he]
    simp [rotate, hrotate, carrierPacking, hsite_ne, hsite,
      show ¬k + 1 + j ≤ k by omega, show ¬k + 1 + j ≤ k + j by omega]
  have hholes (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
      e.placed (site - (i : ZMod n)) = none := by
    have hcoord : base - (i : ZMod n) = ((k + 1 + j - i : ℕ) : ZMod n) := by
      exact (Nat.cast_sub (by omega : i ≤ k + 1 + j)).symm
    have hval : (base - (i : ZMod n)).val = k + 1 + j - i := by
      rw [hcoord, ZMod.val_natCast_of_lt (by omega)]
    have hne : base - (i : ZMod n) ≠ 0 := by
      intro h
      rw [h, ZMod.val_zero] at hval
      omega
    rw [he]
    simp [rotate, hrotate', carrierPacking, hne, hval,
      show ¬k + 1 + j - i ≤ k by omega, show k + 1 + j - i ≤ k + j by omega]
  have hbatch := (batchWord_spec F e site {base + 1} j hn hj (by omega) hpacket hholes).2.1
  have hword : batchWord site j = (pWord (n - j) ++ rideWord j) ++ pWord 1 := by
    have hride : rideWord j = [.d] ++ pdWord (j - 1) := by
      cases j with
      | zero => omega
      | succ j => simp [rideWord]
    have : Fact (1 < n) := ⟨by omega⟩
    simp [batchWord, hphase, hdest, hride, ZMod.val_one, List.append_assoc]
  have htarget : batchTarget e.placed site j =
      rotate (-(k : ZMod n)) (carrierPacking j (k + 1)) := by
    have hlocal := (carrierPacking_batch F hn j k hj hk
      (withPlaced e (carrierPacking j k)) rfl).2
    have hlocal_run : run F (withPlaced e (carrierPacking j k)) (batchWord base j) =
        withPlaced (withPlaced e (carrierPacking j k)) (batchTarget (carrierPacking j k) base j) := by
      let source := withPlaced e (carrierPacking j k)
      have hsource : source.placed base = some {base + 1} := by
        change carrierPacking j k base = _
        simpa only [he, rotate, sub_neg_eq_add, hrotate] using hpacket
      have hs (i : ℕ) (hi : 1 ≤ i) (hij : i ≤ j) :
          source.placed (base - (i : ZMod n)) = none := by
        change carrierPacking j k (base - (i : ZMod n)) = _
        simpa only [he, rotate, sub_neg_eq_add, hrotate'] using hholes i hi hij
      exact run_batchWord F source base {base + 1} j hn hj (by omega) hsource hs
    rw [hlocal_run] at hlocal
    change batchTarget (carrierPacking j k) base j = carrierPacking j (k + 1) at hlocal
    rw [← hlocal, he]
    funext z
    have h₁ : z = site - (j : ZMod n) ↔ z + (k : ZMod n) = base - (j : ZMod n) := by
      rw [← hrotate']
      exact (add_left_inj (k : ZMod n)).symm
    have h₂ : z = site ↔ z + (k : ZMod n) = base := by
      rw [← hrotate]
      exact (add_left_inj (k : ZMod n)).symm
    simp [batchTarget, rotate, h₁, h₂, hrotate]
  rw [hword, run_append, run_pWord] at hbatch
  have hrot := congrArg (fun x : Execution n (ZMod n) => x.placed) hbatch
  simp only [withPlaced, Nat.cast_one] at hrot
  rw [htarget] at hrot
  have hback := congrArg (rotate (-1 : ZMod n)) hrot
  rw [rotate_add, neg_add_cancel, rotate_zero, rotate_add] at hback
  convert hback using 2
  push_cast
  ring

private theorem run_repeated_packing_rides (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (j : ℕ) (hj : 1 ≤ j) (e : Execution n (ZMod n))
    (he : e.placed = carrierPacking j 0) (k : ℕ) (hk : k + j < n) :
    (run F e ((List.replicate k (pWord (n - j) ++ rideWord j)).flatten)).placed =
      rotate (-(k : ZMod n)) (carrierPacking j k) := by
  induction k with
  | zero =>
      simpa only [List.replicate_zero, List.flatten_nil, Nat.cast_zero, neg_zero,
        rotate_zero, run, List.foldl] using he
  | succ k ih =>
      have hrep : List.replicate (k + 1) (pWord (n - j) ++ rideWord j) =
          List.replicate k (pWord (n - j) ++ rideWord j) ++
            [pWord (n - j) ++ rideWord j] := by
        simp [List.replicate_succ']
      rw [hrep, List.flatten_append, List.flatten_singleton, run_append]
      exact carrierPacking_ride F hn j k hj (by omega) _ (ih (by omega))

private theorem sum_map_le_of_mem_le {α : Type*} (xs : List α)
    (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ xs, f x ≤ b) :
    (xs.map f).sum ≤ xs.length * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (List.mem_cons_self)
      have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul]
      omega

private theorem eq_of_sum_map_eq_of_mem_le {α : Type*} (xs : List α)
    (f : α → ℕ) (b : ℕ) (h : ∀ x ∈ xs, f x ≤ b)
    (hs : (xs.map f).sum = xs.length * b) :
    ∀ x ∈ xs, f x = b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      have hx := h x (List.mem_cons_self)
      have hxs (y : α) (hy : y ∈ xs) := h y (List.mem_cons_of_mem _ hy)
      have htail := sum_map_le_of_mem_le xs f b hxs
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, one_mul] at hs
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · omega
      · exact ih hxs (by omega) y hy

private theorem map_eq_replicate_of_const_on_mem {α β : Type*} (xs : List α)
    (f : α → β) (value : β) (hf : ∀ x ∈ xs, f x = value) :
    xs.map f = List.replicate xs.length value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ,
        hf x List.mem_cons_self, ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))]

/-- For the parked far-log prefix, a finishing route that exhausts both
budgets reaches the literal packed endpoint. The end of each saturated ride
moves one position backward in the unrotated packing coordinates. -/
theorem packedCarrierEndpoint_of_tight_finish (hn : 3 ≤ n) (F : Finset (ZMod n))
    (e : Execution n (ZMod n)) (j : ℕ) (hj : 1 ≤ j) (hjn : j + 2 ≤ n)
    (he : e.placed = mapPlaced (shift n) (allRBoundaryPlaced j))
    (schedule : FlowFinishSchedule n) (budget : FlowFinishBudget n (n - j) schedule)
    (hcap : ∀ ride ∈ schedule.rides, ride.f ≤ n - (n - j))
    (htight : schedule.word.length =
      (n - j) * (n - 1) + (n - j - 1) * (n - (n - j))) :
    (run F e schedule.word).placed = packedCarrierEndpoint n j := by
  let k := n - j - 1
  have hnj : n - (n - j) = j := by omega
  have hcard : schedule.rides.length ≤ k := budget.hcard
  have hpull (r : FlowRide n) (hr : r ∈ schedule.rides) : r.dCount ≤ j := by
    rw [FlowRide.dCount, ← hnj]
    exact hcap r hr
  have hsumP := sum_map_le_of_mem_le schedule.rides FlowRide.pCount (n - 1) budget.hlegs
  have hsumD := sum_map_le_of_mem_le schedule.rides FlowRide.dCount j hpull
  change schedule.dCount ≤ schedule.rides.length * j at hsumD
  have hsumD' := hsumD.trans (Nat.mul_le_mul_right j hcard)
  have hsumP' := hsumP.trans (Nat.mul_le_mul_right (n - 1) hcard)
  have hrot := budget.hfin
  have hpBudget : k * (n - 1) + (n - 1) = (n - j) * (n - 1) := by
    have hk1 : k + 1 = n - j := by dsimp [k]; omega
    rw [← Nat.succ_mul, show k.succ = k + 1 by omega, hk1]
  rw [schedule.length_eq, hnj, ← hpBudget] at htight
  change (schedule.rides.map FlowRide.pCount).sum + schedule.finalRot +
    schedule.dCount = k * (n - 1) + (n - 1) + k * j at htight
  have hD : schedule.dCount = k * j := by omega
  have hP : (schedule.rides.map FlowRide.pCount).sum = k * (n - 1) := by omega
  have hfin : schedule.finalRot = n - 1 := by omega
  have hlen : schedule.rides.length = k := by
    apply le_antisymm hcard
    exact Nat.le_of_mul_le_mul_right (by rw [← hD]; exact hsumD) (by omega)
  rw [← hlen] at hD hP
  have hword (r : FlowRide n) (hr : r ∈ schedule.rides) :
      r.word = pWord (n - j) ++ rideWord j := by
    have hf := eq_of_sum_map_eq_of_mem_le schedule.rides FlowRide.dCount j hpull hD r hr
    have hp := eq_of_sum_map_eq_of_mem_le schedule.rides FlowRide.pCount (n - 1)
      budget.hlegs hP r hr
    change r.f = j at hf
    change r.rot + (r.f - 1) = n - 1 at hp
    have hstart : r.rot = n - j := by omega
    simp [FlowRide.word, hstart, hf]
  have hwords := map_eq_replicate_of_const_on_mem schedule.rides FlowRide.word
    (pWord (n - j) ++ rideWord j) hword
  have hflat : schedule.rides.flatMap FlowRide.word =
      (List.replicate k (pWord (n - j) ++ rideWord j)).flatten := by
    rw [List.flatMap_def, hwords, hlen]
  simp only [FlowFinishSchedule.word, hflat, hfin]
  rw [run_append, run_pWord]
  have hplacement := run_repeated_packing_rides F hn j hj e
    (he.trans (carrierPacking_zero j).symm) k (by dsimp [k]; omega)
  change rotate ((n - 1 : ℕ) : ZMod n)
    (run F e ((List.replicate k (pWord (n - j) ++ rideWord j)).flatten)).placed = _
  rw [hplacement, rotate_add]
  have hphase : ((n - 1 : ℕ) : ZMod n) + -(k : ZMod n) = (j : ZMod n) := by
    rw [← sub_eq_add_neg, ← Nat.cast_sub (by dsimp [k]; omega : k ≤ n - 1)]
    congr 1
    dsimp [k]
    omega
  rw [hphase]
  rfl

end FusionLogEn
