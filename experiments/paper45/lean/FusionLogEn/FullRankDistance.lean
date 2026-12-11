import FusionLogEn.JointDistanceLayers

/-! # Exact distances at full rank

Full rank forces a rotation word. The source atom at site zero determines
the phase, whose least nonnegative representative is the exact distance.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogReplay

variable {n : ℕ} [NeZero n]

private theorem fullRank_iff_empty_log (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) :
    packetRank (run F (singletonExecution n) word).placed = n ↔
      completeFusionLog F (singletonExecution n) word = [] := by
  have ledger := packetRank_run_ledger F (singletonExecution n) word hn singletonExecution_ordered
  rw [← completeFusionLog_eq_eventTrace, singleton_packetRank] at ledger
  constructor
  · intro rank
    apply List.length_eq_zero_iff.mp
    omega
  · intro empty
    simpa [empty] using ledger

theorem fullRank_word_eq_pWord (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) (rank : packetRank (run F (singletonExecution n) word).placed = n) :
    word = pWord word.length :=
  fusionFree_full_only_rotations F (singletonExecution n) word
    (by intro q; simp [singletonExecution])
    ((completeFusionLog_eq_nil_iff_fusionFree F _ _).mp
      ((fullRank_iff_empty_log hn F word).mp rank))

theorem fullRank_pWord (hn : 3 ≤ n) (F : Finset (ZMod n)) (k : ℕ) :
    packetRank (run F (singletonExecution n) (pWord k)).placed = n := by
  apply (fullRank_iff_empty_log hn F _).mpr
  rw [pWord_eq_replicate, completeFusionLog_pWord]

private theorem sameJointObject_pWords_iff (F : Finset (ZMod n)) (k l : ℕ) :
    SameJointObject F (pWord k) (pWord l) ↔ (k : ZMod n) = (l : ZMod n) := by
  have place (m : ℕ) (q : ZMod n) :
      (run F (singletonExecution n) (pWord m)).placed q = some {q - m} := by
    rw [pWord_eq_replicate, run_replicate_placed]
  constructor
  · intro same
    have site := congrFun same.2 0
    rw [place, place, zero_sub, zero_sub] at site
    exact neg_injective (Finset.singleton_injective (Option.some.inj site))
  · intro phase
    constructor
    · simp only [pWord_eq_replicate, completeFusionLog_pWord]
    · funext q
      rw [place, place, phase]

/-- Every full-rank joint object's exact distance is its rotation residue. -/
theorem fullRank_joint_distance_exact (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) (rank : packetRank (run F (singletonExecution n) word).placed = n) :
    IsLeast {k | ∃ representative : List Letter,
      SameJointObject F representative word ∧ representative.length = k} (word.length % n) := by
  have pure := fullRank_word_eq_pWord hn F word rank
  have phase : ((word.length % n : ℕ) : ZMod n) = (word.length : ZMod n) := by
    rw [← ZMod.val_natCast, ZMod.natCast_zmod_val]
  constructor
  · refine ⟨pWord (word.length % n), ?_, by simp [pWord_eq_replicate]⟩
    conv_rhs => rw [pure]
    exact (sameJointObject_pWords_iff F _ _).mpr phase
  · rintro k ⟨representative, same, rfl⟩
    have rank' : packetRank (run F (singletonExecution n) representative).placed = n :=
      (congrArg packetRank same.2).trans rank
    have pure' := fullRank_word_eq_pWord hn F representative rank'
    have same' : SameJointObject F (pWord representative.length) (pWord word.length) := by
      conv_lhs at same => rw [pure']
      conv_rhs at same => rw [pure]
      exact same
    have phase' := congrArg ZMod.val ((sameJointObject_pWords_iff F _ _).mp same')
    rw [ZMod.val_natCast, ZMod.val_natCast] at phase'
    rw [← phase']
    exact Nat.mod_le _ _

/-- The only full-rank joint object at distance `n - 1` is the seed rotated
by `n - 1` letters. -/
theorem fullRank_joint_unique_attainer (hn : 3 ≤ n) (F : Finset (ZMod n))
    (word : List Letter) (rank : packetRank (run F (singletonExecution n) word).placed = n) :
    SameJointObject F word (pWord (n - 1)) ↔
      ∀ representative, SameJointObject F representative word → n - 1 ≤ representative.length := by
  have pure := fullRank_word_eq_pWord hn F word rank
  have exactCost := fullRank_joint_distance_exact hn F word rank
  have phaseEquiv : SameJointObject F word (pWord (n - 1)) ↔ word.length % n = n - 1 := by
    constructor
    · intro same
      conv_lhs at same => rw [pure]
      have phase := congrArg ZMod.val ((sameJointObject_pWords_iff F _ _).mp same)
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (by omega : n - 1 < n)] at phase
    · intro residue
      have phase : (word.length : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        have eq := congrArg (fun k : ℕ => (k : ZMod n)) residue
        rwa [← ZMod.val_natCast, ZMod.natCast_zmod_val] at eq
      conv_lhs => rw [pure]
      exact (sameJointObject_pWords_iff F _ _).mpr phase
  rw [phaseEquiv]
  constructor
  · intro residue representative same
    have lower := exactCost.2 ⟨representative, same, rfl⟩
    rwa [residue] at lower
  · intro lower
    obtain ⟨representative, same, length⟩ := exactCost.1
    have lower' := lower representative same
    have upper := Nat.mod_lt word.length (by omega : 0 < n)
    omega

/-- The least uniform bound on the full-rank layer is `n - 1`. -/
theorem joint_fullRank_radius_exact (hn : 3 ≤ n) (F : Finset (ZMod n)) :
    IsLeast {B : ℕ | ∀ word : List Letter,
      packetRank (run F (singletonExecution n) word).placed = n →
      ∃ representative : List Letter, SameJointObject F representative word ∧
        representative.length ≤ B} (n - 1) := by
  constructor
  · intro word rank
    obtain ⟨representative, same, length⟩ := (fullRank_joint_distance_exact hn F word rank).1
    have upper := Nat.mod_lt word.length (by omega : 0 < n)
    exact ⟨representative, same, by omega⟩
  · intro B bound
    let word := pWord (n - 1)
    have rank := fullRank_pWord hn F (n - 1)
    obtain ⟨representative, same, length⟩ := bound word rank
    have lower := (fullRank_joint_unique_attainer hn F word rank).mp ⟨rfl, rfl⟩
    exact (lower representative same).trans length

end FusionLogEn
