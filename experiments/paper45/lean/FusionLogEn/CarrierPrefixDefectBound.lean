import FusionLogEn.CarrierPrefixFinalDisplacements
import FusionLogEn.CarrierPrefixFusionTimes
import FusionLogEn.DistinctAtomPulls

/-! # Defect-letter bound for the packed carrier-prefix target

Charge each absorbed right singleton up to and including its own fusion.
Charge each outside singleton up to the terminal placement. The right
singleton at each fusion certifies separation from every other tracked
atom until that step.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ}

private theorem natCast_site_ne_of_lt
    {a b : ℕ} (ha : a < n) (hb : b < n) (hne : a ≠ b) :
    (a : ZMod n) ≠ (b : ZMod n) := by
  intro heq
  apply hne
  simpa only [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    using congrArg ZMod.val heq

private theorem neededPulls_sum (j k : ℕ) :
    (∑ i ∈ Finset.range (j + k), if i < j then i + 1 else j) =
      j * (j + 1) / 2 + j * k := by
  rw [Finset.sum_range_add]
  have hleft : (∑ i ∈ Finset.range j, if i < j then i + 1 else j) =
      ∑ i ∈ Finset.range j, (i + 1) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact if_pos (Finset.mem_range.mp hi)
  have hright : (∑ i ∈ Finset.range k, if j + i < j then j + i + 1 else j) = k * j := by
    simp
  rw [hleft, hright]
  have htri := Finset.sum_range_id (j + 1)
  rw [Finset.sum_range_succ'] at htri
  simp only [add_zero, Nat.add_sub_cancel] at htri
  rw [htri, Nat.mul_comm (j + 1) j, Nat.mul_comm k j]

/-- In the packed carrier-prefix target, the first `j` right singletons
need respective displacements at least `1, …, j`. Each outside singleton
needs displacement at least `j`. Here `fusionTime i` is the index of the
letter absorbing atom `i+2` when `i < j`. -/
theorem carrierPrefix_count_d_lower_bound [NeZero n]
    (word : List Letter) (F : Finset (ZMod n)) (j : ℕ) (hj : j + 2 ≤ n)
    (fusionTime : Fin (n - 1) → ℕ)
    (hbefore : ∀ i : Fin (n - 1), i.val < j → fusionTime i < word.length)
    (hright : ∀ i : Fin (n - 1), i.val < j →
      (run F (singletonExecution n) (word.take (fusionTime i))).placed 1 =
        some {(((i.val : ℤ) + 2 : ℤ) : ZMod n)})
    (hjoined : ∀ i : Fin (n - 1), i.val < j →
      configurationAtomPosition n (word.take (fusionTime i + 1)) ((i.val : ℤ) + 2) =
        configurationAtomPosition n (word.take (fusionTime i + 1)) 1)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) =
      (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n)) :
    j * (j + 1) / 2 + j * (n - j - 1) ≤ word.count .d := by
  let atom := fun i : Fin (n - 1) => (i.val : ℤ) + 2
  let stop := fun i : Fin (n - 1) =>
    if i.val < j then fusionTime i + 1 else word.length
  let cost := fun i : ℕ => if i < j then i + 1 else j
  let seedMap : ZMod n → ZMod n := fun x => x
  have hstop (i : Fin (n - 1)) : stop i ≤ word.length := by
    by_cases hi : i.val < j
    · simpa [stop, hi] using (hbefore i hi)
    · simp [stop, hi]
  have hatomCast (i : Fin (n - 1)) : (atom i : ZMod n) = (i.val : ZMod n) + 2 := by
    simp [atom]
  have hatomDistinct {i k : Fin (n - 1)} (hne : i ≠ k) :
      (atom i : ZMod n) ≠ (atom k : ZMod n) := by
    intro heq
    rw [hatomCast, hatomCast, add_right_cancel_iff] at heq
    exact natCast_site_ne_of_lt (by have := i.isLt; omega)
      (by have := k.isLt; omega) (fun he => hne (Fin.ext he)) heq
  have hprior {i k : Fin (n - 1)} (hi : i.val < j) (hne : i ≠ k) (t : ℕ)
      (ht : t ≤ fusionTime i) :
      forwardMapRun seedMap (word.take t) (atom i : ZMod n) ≠
        forwardMapRun seedMap (word.take t) (atom k : ZMod n) := by
    let pre := word.take (fusionTime i)
    have hpre : forwardMapRun seedMap pre (atom i : ZMod n) ≠
        forwardMapRun seedMap pre (atom k : ZMod n) := by
      intro heq
      have hsite : forwardMapRun seedMap pre (atom i : ZMod n) = 1 := by
        rw [← liftedAtomPosition_intCast]
        exact liftedAtomPosition_intCast_of_mem_placed (by omega) F pre (atom i) 1 _
          (hright i hi) (Finset.mem_singleton_self _)
      have hplacement := run_singleton_placed_eq_liftedMap (by omega) F pre
      have hport : (run F (singletonExecution n) pre).placed 1 =
          some {(atom i : ZMod n)} := hright i hi
      rw [hplacement] at hport
      let forward : ZMod n → ZMod n := fun a => (liftedAtomMap n pre a.val : ZMod n)
      have hfiber := ((placementOfMap_some_iff forward 1 _).mp hport).1
      have hmem : (atom k : ZMod n) ∈ sourceFiber forward 1 := by
        rw [mem_sourceFiber]
        exact (liftedAtomPosition_cast pre (atom k : ZMod n)).trans (heq.symm.trans hsite)
      rw [hfiber, Finset.mem_singleton] at hmem
      exact hatomDistinct hne hmem.symm
    have hprefix := prefix_sites_ne_of_final_sites_ne seedMap
      (pre.take t) (pre.drop t) (atom i : ZMod n) (atom k : ZMod n)
      (by simpa only [List.take_append_drop] using hpre)
    simpa [pre, List.take_take, min_eq_left ht] using hprefix
  have hdistinct (t : ℕ) (i k : Fin (n - 1)) (hti : t < stop i)
      (htk : t < stop k) (hne : i ≠ k) :
      forwardMapRun seedMap (word.take t) (atom i : ZMod n) ≠
        forwardMapRun seedMap (word.take t) (atom k : ZMod n) := by
    by_cases hi : i.val < j
    · exact hprior hi hne t (by simpa [stop, hi] using hti)
    by_cases hk : k.val < j
    · exact (hprior hk hne.symm t (by simpa [stop, hk] using htk)).symm
    have hout (m : Fin (n - 1)) (hm : ¬ m.val < j) :
        forwardMapRun seedMap word (atom m : ZMod n) = ((m.val + 1 : ℕ) : ZMod n) := by
      have hq := hpacked (atom m) (by dsimp [atom]; omega)
        (by have := m.isLt; dsimp [atom]; omega)
      change forwardMapRun seedMap word (atom m : ZMod n) = _ at hq
      rw [hq, Int.cast_sub, hatomCast]
      push_cast
      ring
    exact prefix_sites_ne_of_final_sites_ne seedMap (word.take t) (word.drop t)
      (atom i : ZMod n) (atom k : ZMod n) (by
        rw [List.take_append_drop, hout i hi, hout k hk]
        exact natCast_site_ne_of_lt (by have := i.isLt; omega)
          (by have := k.isLt; omega) (fun he => hne (Fin.ext (by omega))))
  have hanchor (t : ℕ) (ht : t ≤ word.length) :
      configurationAtomPosition n (word.take t) 1 ≤ 1 := by
    have hpull := atomPullTimesBefore_card_eq_configurationDisplacement (n := n) word 1 t ht
    omega
  have hcost (i : Fin (n - 1)) :
      (cost i.val : ℤ) ≤ atom i - configurationAtomPosition n (word.take (stop i)) (atom i) := by
    by_cases hi : i.val < j
    · have h := hanchor (fusionTime i + 1) (hbefore i hi)
      simp only [cost, hi, if_pos, stop, atom, Nat.cast_add, Nat.cast_one]
      rw [hjoined i hi]
      omega
    · have h := hanchor word.length le_rfl
      rw [List.take_of_length_le le_rfl] at h
      have hpos := configurationAtomPosition_packed_endpoint word j hj hfirst hpacked
        (atom i) (by dsimp [atom]; omega) (by have := i.isLt; dsimp [atom]; omega)
      simp only [cost, hi, if_false, stop, List.take_of_length_le le_rfl]
      omega
  have hrate := sum_stopped_configuration_displacements_le_count_d word atom stop hstop hdistinct
  have hsum : (∑ i : Fin (n - 1), (cost i.val : ℤ)) ≤ (word.count .d : ℤ) :=
    (Finset.sum_le_sum fun i _ => hcost i).trans hrate
  rw [Fin.sum_univ_eq_sum_range (fun index => (cost index : ℤ))] at hsum
  rw [← Nat.cast_sum] at hsum
  have hnat : (∑ i ∈ Finset.range (n - 1), cost i) ≤ word.count .d := by
    exact_mod_cast hsum
  rw [show n - 1 = j + (n - j - 1) by omega] at hnat
  exact (neededPulls_sum j (n - j - 1)).ge.trans hnat

private theorem configuration_eq_of_same_prefix_site [NeZero n]
    (word : List Letter) (t : ℕ) (a : ℤ) (ha : 1 ≤ a) (han : a ≤ n)
    (hseparated : forwardMapRun (fun x : ZMod n => x) word ((n : ℤ) : ZMod n) ≠
      forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n))
    (hsame : forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n) =
      forwardMapRun (fun x : ZMod n => x) (word.take t) (1 : ZMod n)) :
    configurationAtomPosition n (word.take t) a =
      configurationAtomPosition n (word.take t) 1 := by
  let pre := word.take t
  have hstrict : configurationAtomPosition n pre n <
      configurationAtomPosition n pre (1 + n) := by
    apply configurationAtomPosition_strict_at_prefix_of_final_sites_ne word t (by omega)
    simpa using hseparated
  have hperiod := configurationAtomPosition_periodic (n := n) pre 1 1
  simp only [one_mul] at hperiod
  rw [hperiod] at hstrict
  have hlo : 0 ≤ configurationAtomPosition n pre a -
      configurationAtomPosition n pre 1 := by
    have h := liftedAtomPosition_monotone (n := n) pre ha
    unfold configurationAtomPosition
    omega
  have hhi : configurationAtomPosition n pre a -
      configurationAtomPosition n pre 1 < n := by
    have hle : configurationAtomPosition n pre a ≤
        configurationAtomPosition n pre n := by
      have h := liftedAtomPosition_monotone (n := n) pre han
      unfold configurationAtomPosition
      omega
    omega
  have hmod : (configurationAtomPosition n pre a -
      configurationAtomPosition n pre 1) % n = 0 := by
    have hcast : ((configurationAtomPosition n pre a -
        configurationAtomPosition n pre 1 : ℤ) : ZMod n) = ((0 : ℤ) : ZMod n) := by
      rw [Int.cast_sub, configurationAtomPosition_intCast, configurationAtomPosition_intCast]
      simp [pre, hsame]
    simpa using (ZMod.intCast_eq_intCast_iff' _ _ n).mp hcast
  rw [Int.emod_eq_of_lt hlo hhi] at hmod
  exact sub_eq_zero.mp hmod

/-- The joint target specified by a far-log prefix and its packed endpoint
forces the same defect-letter bound in every representative word. -/
theorem farLog_prefix_count_d_lower_bound [NeZero n]
    (hn : 3 ≤ n) (F : Finset (ZMod n)) (word : List Letter)
    (j : ℕ) (hj : j + 2 ≤ n)
    (hlog : completeFusionLog F (singletonExecution n) word = (farLog n).take j)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) =
      (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n)) :
    j * (j + 1) / 2 + j * (n - j - 1) ≤ word.count .d := by
  classical
  have hseparated : forwardMapRun (fun x : ZMod n => x) word ((n : ℤ) : ZMod n) ≠
      forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) := by
    rw [hpacked (n : ℤ) (by omega) le_rfl, hfirst]
    intro heq
    have hmod := (ZMod.intCast_eq_intCast_iff' ((n : ℤ) - 1) (j : ℤ) n).mp
      (by simpa using heq)
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hmod
    omega
  have hexists (i : Fin (n - 1)) : ∃ t, i.val < j →
      t < word.length ∧
      (run F (singletonExecution n) (word.take t)).placed 1 =
        some {(((i.val : ℤ) + 2 : ℤ) : ZMod n)} ∧
      configurationAtomPosition n (word.take (t + 1)) ((i.val : ℤ) + 2) =
        configurationAtomPosition n (word.take (t + 1)) 1 := by
    by_cases hi : i.val < j
    · obtain ⟨pre, post, hw, _, _, hleft, hright, _⟩ :=
        farLog_take_indexed_fusion hn F word j i.val (by omega) hi hlog
      have hport : (run F (singletonExecution n) pre).placed 1 =
          some {(((i.val : ℤ) + 2 : ℤ) : ZMod n)} := by simpa using hright
      have htake : word.take pre.length = pre := by simp [hw]
      have htakeNext : word.take (pre.length + 1) = pre ++ [.d] := by
        simp [hw, List.take_append, List.take_of_length_le]
      refine ⟨pre.length, fun _ => ⟨by simp [hw], ?_, ?_⟩⟩
      · rw [htake]
        exact hport
      apply configuration_eq_of_same_prefix_site word (pre.length + 1)
        ((i.val : ℤ) + 2) (by omega) (by omega) hseparated
      rw [htakeNext, forwardMapRun_append_apply, forwardMapRun_append_apply]
      have hsiteRight : forwardMapRun (fun x : ZMod n => x) pre
          (((i.val : ℤ) + 2 : ℤ) : ZMod n) = 1 := by
        rw [← liftedAtomPosition_intCast]
        exact liftedAtomPosition_intCast_of_mem_placed (by omega) F pre _ _ _ hport
          (Finset.mem_singleton_self _)
      have hsiteLeft : forwardMapRun (fun x : ZMod n => x) pre (1 : ZMod n) = 0 := by
        cases h0 : (run F (singletonExecution n) pre).placed 0 with
        | none => simp [h0] at hleft
        | some left =>
            rw [h0, Option.getD_some] at hleft
            have h := liftedAtomPosition_intCast_of_mem_placed (by omega) F pre (1 : ℤ)
              0 left h0 (by simpa using hleft)
            simpa [liftedAtomPosition_intCast] using h
      change collapsePosition (forwardMapRun (fun x : ZMod n => x) pre
          (((i.val : ℤ) + 2 : ℤ) : ZMod n)) =
        collapsePosition (forwardMapRun (fun x : ZMod n => x) pre (1 : ZMod n))
      rw [hsiteRight, hsiteLeft]
      have hn01 : (0 : ZMod n) ≠ 1 := by
        simpa using natCast_site_ne_of_lt (n := n) (a := 0) (b := 1)
          (by omega) (by omega) (by decide)
      simp [collapsePosition, hn01]
    · exact ⟨0, fun h => (hi h).elim⟩
  choose time htime using hexists
  exact carrierPrefix_count_d_lower_bound word F j hj time (fun i hi => (htime i hi).1)
    (fun i hi => (htime i hi).2.1) (fun i hi => (htime i hi).2.2) hfirst hpacked

end FusionLogEn
