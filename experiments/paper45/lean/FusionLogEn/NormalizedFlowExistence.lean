import FusionLogEn.FlowTargetInterface
import FusionLogCompression.M3CyclicSchedule

/-! # Normalized flows for the target's actual gaps -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression

variable {n sRank : ℕ}

theorem gapMass_list (gaps : List ℕ) (hlen : gaps.length = sRank)
    [NeZero sRank] :
    gapMass (fun i : Fin sRank => gaps[i.val]?.getD 0) = gaps.sum := by
  rw [gapMass_eq_sum, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using hlen.symm
  · intro i hi hi'
    have h : i < sRank := by simpa only [List.length_ofFn] using hi
    simp [List.getElem_ofFn, List.getElem?_eq_getElem hi']

/-- Equal gap masses yield nonnegative capacity-bounded flow with a zero
edge. The balance includes the edge across the cyclic cut. -/
theorem exists_normalizedFlows_of_gap_sum_eq (source target : List ℕ)
    (hs : 0 < sRank) (hsource : source.length = sRank) (htarget : target.length = sRank)
    (hmass : source.sum = n - sRank) (htotal : target.sum = source.sum) :
    ∃ φ : NormalizedFlows n sRank, ∃ b < sRank, φ.flowD b = 0 ∧
      ∀ i < sRank, let j := (i + 1) % sRank
        target[j]?.getD 0 + φ.flowD j = source[j]?.getD 0 + φ.flowD i := by
  let _ : NeZero sRank := ⟨Nat.ne_of_gt hs⟩
  let g : Gaps sRank := fun i => source[i.val]?.getD 0
  let gStar : Gaps sRank := fun i => target[i.val]?.getD 0
  have hg : gapMass g = source.sum := gapMass_list source hsource
  have hgStar : gapMass gStar = target.sum := gapMass_list target htarget
  obtain ⟨flow, cap, ⟨cut, zero⟩, balance⟩ :=
    gapFlow_exists_normalized g gStar (hg.trans (htotal.symm.trans hgStar.symm))
  have getFlow (i : Fin sRank) : (List.ofFn flow)[i.val]?.getD 0 = flow i := by simp
  let φ : NormalizedFlows n sRank :=
    ⟨List.ofFn flow, List.length_ofFn, ⟨cut.val, cut.isLt, (getFlow cut).trans zero⟩,
      fun f hf => by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hf
        simpa [hg, hmass] using cap i⟩
  refine ⟨φ, cut.val, cut.isLt, (getFlow cut).trans zero, ?_⟩
  intro i hi
  let j : Fin sRank := ⟨(i + 1) % sRank, Nat.mod_lt _ hs⟩
  have hprev : previousGap j = ⟨i, hi⟩ := by
    apply Fin.ext
    by_cases h : i + 1 = sRank
    · simp [previousGap, j, h]
      omega
    · have hlt : i + 1 < sRank := by omega
      simp [previousGap, j, Nat.mod_eq_of_lt hlt]
  change gStar j + φ.flowD j.val = g j + φ.flowD i
  have hf (i' : Fin sRank) : φ.flowD i'.val = flow i' := getFlow i'
  rw [hf j, hf ⟨i, hi⟩]
  simpa only [hprev, Nat.add_comm (flow j)] using balance j

/-- The same conserved flow supplies the residual schedule and its full
cyclic balance, including the zero edge used for phase alignment. -/
theorem FlowTarget.exists_normalizedFlows [NeZero n] (target : FlowTarget n sRank)
    (source : FlowForest n sRank) :
    ∃ φ : NormalizedFlows n sRank, ∃ b < sRank,
      target.BalancedFrom source φ b ∧
      ∀ i < sRank, let j := (i + 1) % sRank
        target.targetGap j + φ.flowD j = source.gapD j + φ.flowD i := by
  have hs : 0 < sRank := source.hs
  obtain ⟨φ, b, hb, zero, balance⟩ :=
    exists_normalizedFlows_of_gap_sum_eq source.gaps target.forest.gaps hs source.hlenG
      target.forest.hlenG source.hsumG (target.forest.hsumG.trans source.hsumG.symm)
  refine ⟨φ, b, hb, ⟨by simpa [Nat.mod_eq_of_lt hb] using zero, ?_⟩, balance⟩
  intro m _
  have h := balance ((b + m) % sRank) (Nat.mod_lt _ hs)
  simpa [FlowTarget.targetGap, FlowForest.gapD, Nat.mod_add_mod] using h

end FusionLogEn
