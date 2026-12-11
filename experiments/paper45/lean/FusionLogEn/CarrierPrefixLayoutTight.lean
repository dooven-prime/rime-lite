import FusionLogEn.PackedCarrierWitness
import FusionLogEn.ChronologicalLayout

/-! # Rigidity of tight fusion-stage layouts

If each chronological merge stage saturates its rotation and packet-size
budget, the layout word is exactly the corresponding far-log prefix word.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay
open FusionLogEn.RadiusArith

variable {n : ℕ} [NeZero n]

private theorem layoutChainWord_eq_indexed (origin : ZMod n)
    (ms : List (IntervalMerge n)) :
    layoutChainWord origin ms = (List.range ms.length).flatMap
      (fun i => stageWordFrom (layoutChainVs origin ms i) (layoutChainKs origin ms i)) := by
  induction ms generalizing origin with
  | nil => rfl
  | cons m rest ih =>
      rw [layoutChainWord, ih m.a, List.length_cons, List.range_succ_eq_map,
        List.flatMap_cons, List.flatMap_map]
      simp [layoutChainVs, layoutChainKs]

/-- When every stage in a nonempty prefix takes its sharp phase bound and
uses the largest possible growing left parent, the generated layout word is
the explicit word realizing that prefix of the far log. -/
theorem layout_eq_farPrefix_of_tight (hn : 3 ≤ n)
    (ms : List (IntervalMerge n)) (j : ℕ)
    (hlen : ms.length = j) (hj : 1 ≤ j) (hjn : j < n)
    (hfirst : rotToPort1 (layoutChainVs 0 ms 0) + layoutChainKs 0 ms 0 - 1 = n - 1)
    (hlegs : ∀ i, 1 ≤ i → i < j →
      rotToPort1 (layoutChainVs 0 ms i) + layoutChainKs 0 ms i - 1 = n)
    (hks : ∀ i, i < j → layoutChainKs 0 ms i = i + 1) :
    layoutChainWord 0 ms = farPrefixWord n j := by
  let stage := fun i => stageWordFrom (layoutChainVs 0 ms i) (layoutChainKs 0 ms i)
  have headSize := hks 0 (by omega)
  have headRot : rotToPort1 (layoutChainVs 0 ms 0) = n - 1 := by omega
  have head : stage 0 = pWord (n - 1) ++ [.d] := by
    simp [stage, stageWordFrom, stageWord, headSize, headRot, rideWord, pdWord]
  have tail : (List.range (j - 1)).flatMap (fun i => stage (i + 1)) =
      allRStages n (j - 1) := by
    unfold allRStages
    apply List.flatMap_congr
    intro i hi
    have hi' : i + 1 < j := by
      have := List.mem_range.mp hi
      omega
    have size := hks (i + 1) hi'
    have leg := hlegs (i + 1) (by omega) hi'
    have rot : rotToPort1 (layoutChainVs 0 ms (i + 1)) = n - (i + 1) := by omega
    simp [stage, stageWordFrom, stageWord, size, rot, rideWord, allRStage,
      List.append_assoc]
  have indices : List.range j = 0 :: (List.range (j - 1)).map Nat.succ := by
    conv_lhs => rw [show j = (j - 1) + 1 by omega, List.range_succ_eq_map]
  rw [layoutChainWord_eq_indexed, hlen, indices, List.flatMap_cons, List.flatMap_map]
  change stage 0 ++ (List.range (j - 1)).flatMap (fun i => stage (i + 1)) = _
  rw [head, tail]
  simp [farPrefixWord, List.append_assoc]

end FusionLogEn
