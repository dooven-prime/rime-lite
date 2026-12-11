import FusionLogEn.GapFlowInduction

/-! # Physical displacement along the existing sequence of gap rides -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n sRank : ℕ} [NeZero n]

def rideRotations (steps : List (GapRideStep n)) : ℕ :=
  (steps.map (fun step => step.toSpec.pCount)).sum

/-- One planned ride of edge `i` slides named packet `i + 1` to the left. -/
def rideDisplacement (sRank : ℕ) (rides : List (ℕ × ℕ)) (k : ℕ) : ℕ :=
  (rides.map (fun ride => if k = (ride.1 + 1) % sRank then ride.2 else 0)).sum

private theorem afterRide_port_eq (ff : FlowForest n sRank) (i f : ℕ)
    (hi : i < sRank) (hs2 : 2 ≤ sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ ff.gapAt i hi) (k : ℕ) (hk : k < sRank) :
    (ff.afterRide i f hi hs2 hf).portAt k hk =
      ff.portAt k hk + ((gapRideStepAtFF ff i f hi hf0 hfn).toSpec.pCount : ZMod n) -
        (if k = (i + 1) % sRank then (f : ZMod n) else 0) := by
  let v := ff.portAt ((i + 1) % sRank) (ff.succ_lt i hi)
  have hcast : ((gapRideStepAtFF ff i f hi hf0 hfn).toSpec.pCount : ZMod n) =
      (f : ZMod n) - v := by
    change ((rotToPort1 v + (f - 1) : ℕ) : ZMod n) = _
    rw [Nat.cast_add, Nat.cast_sub hf0, Nat.cast_one,
      show (rotToPort1 v : ZMod n) = 1 - v from ZMod.natCast_zmod_val _]
    ring
  rw [hcast]
  by_cases h : k = (i + 1) % sRank
  · subst k
    rw [afterRide_port_ride, if_pos rfl]
    change (0 : ZMod n) = v + (↑f - v) - ↑f
    ring
  · rw [afterRide_port_other ff i f hi hs2 hf k hk h, if_neg h]
    change ff.portAt k hk - v + ↑f = ff.portAt k hk + (↑f - v) - 0
    ring

/-- The final forest is realized by the actual generated word. Each physical
port is its starting port plus all rotations minus that named packet's
slides. The proof uses the existing one-ride restoration lemma. -/
theorem ridesSteps_endpoint (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (rides : List (ℕ × ℕ))
    (s : Execution n (ZMod n)) (ff : FlowForest n sRank)
    (hfit : RidesFit hs2 ff rides) (hR : RealizesFlowForest s.placed ff)
    (hD : ff.PortsDistinct) (hM : ff.GapsMatchPorts) :
    let steps := ridesSteps hs2 ff rides hfit
    ∃ mid : FlowForest n sRank,
      RealizesFlowForest
        (run F s (steps.flatMap (fun step => step.toSpec.toRide.word))).placed mid ∧
      mid.PortsDistinct ∧ mid.GapsMatchPorts ∧
      mid.sizes = ff.sizes ∧ mid.starts = ff.starts ∧
      ∀ k (hk : k < sRank),
        mid.portAt k hk = ff.portAt k hk + (rideRotations steps : ZMod n) -
          (rideDisplacement sRank rides k : ZMod n) := by
  induction rides generalizing s ff with
  | nil =>
      exact ⟨ff, by simpa [ridesSteps, run] using hR, hD, hM, rfl, rfl,
        by intro k hk; simp [ridesSteps, rideRotations, rideDisplacement]⟩
  | cons ride rest ih =>
      rcases ride with ⟨i, f⟩
      let hi := hfit.choose
      let hf0 := hfit.choose_spec.choose
      let hfn := hfit.choose_spec.choose_spec.choose
      let hf := hfit.choose_spec.choose_spec.choose_spec.choose
      let tailFit := hfit.choose_spec.choose_spec.choose_spec.choose_spec
      let head := gapRideStepAtFF ff i f hi hf0 hfn
      let after := ff.afterRide i f hi hs2 hf
      let tail := ridesSteps hs2 after rest tailFit
      let next := run F s head.toSpec.toRide.word
      have hReal : RealizesFlowForest next.placed after :=
        realizes_after_gapRide_uncond hn hs2 F s ff hR hD hM i f hi hf0 hfn hf
          (gapAt_lt_n ff hD i hi)
      have hDistinct := afterRide_portsDistinct ff i f hi hs2 hf hD hR hf0
      have hMatch := afterRide_gapsMatchPorts ff i f hi hs2 hf hM
      obtain ⟨mid, hmid, distinct, gapMatch, sizes, starts, ports⟩ :=
        ih next after tailFit hReal hDistinct hMatch
      refine ⟨mid, ?_, distinct, gapMatch, sizes, starts, ?_⟩
      · change RealizesFlowForest (run F s ((head :: tail).flatMap _)).placed mid
        rw [List.flatMap_cons, run_append]
        exact hmid
      · intro k hk
        change mid.portAt k hk = ff.portAt k hk + (rideRotations (head :: tail) : ZMod n) -
          (rideDisplacement sRank ((i, f) :: rest) k : ZMod n)
        rw [ports k hk, afterRide_port_eq ff i f hi hs2 hf0 hfn hf]
        change _ = ff.portAt k hk +
          ((head.toSpec.pCount + rideRotations tail : ℕ) : ZMod n) -
          (((if k = (i + 1) % sRank then f else 0) + rideDisplacement sRank rest k : ℕ) : ZMod n)
        rw [Nat.cast_add, Nat.cast_add]
        by_cases h : k = (i + 1) % sRank <;> simp only [h, if_true, if_false, Nat.cast_zero] <;> ring

private theorem cutIndexNat_surjective (hs : 0 < sRank) (b i : ℕ) (hi : i < sRank) :
    ∃ t < sRank, (b + t + 1) % sRank = i := by
  let index : Fin sRank → Fin sRank :=
    fun t => ⟨(b + t.val + 1) % sRank, Nat.mod_lt _ hs⟩
  have hindex : Function.Injective index := by
    intro t t' eq
    exact Fin.ext (add_mod_inj_of_lt t.isLt t'.isLt (congrArg Fin.val eq))
  obtain ⟨t, ht⟩ := (Finite.injective_iff_surjective.mp hindex) ⟨i, hi⟩
  exact ⟨t.val, t.isLt, congrArg Fin.val ht⟩

theorem succ_mod_surjective_below (hs : 0 < sRank) (i : ℕ) (hi : i < sRank) :
    ∃ j < sRank, (j + 1) % sRank = i := by
  simpa using cutIndexNat_surjective hs 0 i hi

private theorem finRides_displacement_aux (hs : 0 < sRank) (b : ℕ) (flow : ℕ → ℕ)
    (t : ℕ) (ht : t < sRank) (i : ℕ) (hi : (b + t + 1) % sRank = i) :
    ∀ count k, k + count ≤ sRank →
      rideDisplacement sRank (finRides sRank b flow k count) ((i + 1) % sRank) =
        if k ≤ t ∧ t < k + count then flow i else 0 := by
  intro count
  induction count with
  | zero => intro k _; simp [finRides, rideDisplacement]
  | succ count ih =>
      intro k hcount
      let edge := (b + k + 1) % sRank
      have hiLt : i < sRank := hi ▸ Nat.mod_lt _ hs
      have head_iff : (i + 1) % sRank = (edge + 1) % sRank ↔ k = t := by
        constructor
        · intro eq
          have he := succ_mod_inj (by omega) hiLt (Nat.mod_lt _ hs) eq
          exact add_mod_inj_of_lt (by omega) ht (he.symm.trans hi.symm)
        · rintro rfl
          have he : edge = i := hi
          rw [he]
      have tailEq := ih (k + 1) (by omega)
      change rideDisplacement sRank
        (if flow edge = 0 then finRides sRank b flow (k + 1) count
          else (edge, flow edge) :: finRides sRank b flow (k + 1) count) _ = _
      by_cases hkt : k = t
      · subst t
        have he : edge = i := hi
        have htail : rideDisplacement sRank (finRides sRank b flow (k + 1) count)
            ((i + 1) % sRank) = 0 := by simpa using tailEq
        have hhead : k ≤ k ∧ k < k + (count + 1) := by omega
        rw [he]
        by_cases hz : flow i = 0
        · rw [if_pos hz, htail, if_pos hhead, hz]
        · rw [if_neg hz, if_pos hhead]
          change (if (i + 1) % sRank = (i + 1) % sRank then flow i else 0) +
            rideDisplacement sRank (finRides sRank b flow (k + 1) count) ((i + 1) % sRank) = _
          simp [htail]
      · have hrange : (k ≤ t ∧ t < k + (count + 1)) ↔
          (k + 1 ≤ t ∧ t < k + 1 + count) := by omega
        by_cases hz : flow edge = 0
        · simp only [if_pos hz, tailEq, hrange]
        · rw [if_neg hz]
          change (if (i + 1) % sRank = (edge + 1) % sRank then flow edge else 0) +
            rideDisplacement sRank (finRides sRank b flow (k + 1) count) ((i + 1) % sRank) = _
          simp only [head_iff, hkt, if_false, zero_add, tailEq, hrange]

/-- In cut order every edge other than the cut is processed once. The cut
has zero flow, so its successor packet only undergoes the common rotations. -/
theorem finRides_displacement (hs : 0 < sRank) (b : ℕ) (flow : ℕ → ℕ)
    (zero : flow (b % sRank) = 0) (i : ℕ) (hi : i < sRank) :
    rideDisplacement sRank (finRides sRank b flow 0 (sRank - 1)) ((i + 1) % sRank) =
      flow i := by
  obtain ⟨t, ht, he⟩ := cutIndexNat_surjective hs b i hi
  have h := finRides_displacement_aux hs b flow t ht i he (sRank - 1) 0 (by omega)
  by_cases ht' : t < sRank - 1
  · simpa [ht'] using h
  · have hlast : t + 1 = sRank := by omega
    have he' : i = b % sRank := by
      rw [← he, show b + t + 1 = b + sRank by omega, Nat.add_mod_right]
    simpa [ht', he', zero] using h

end FusionLogEn
