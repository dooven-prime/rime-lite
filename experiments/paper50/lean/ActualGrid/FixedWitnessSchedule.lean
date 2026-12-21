import FusionLogEnumeration.BoundaryBijection
import ActualGrid.RankFourSentinelPullback

/-!
# Fixed factorial-witness deletion schedules

The fixed witness uses the even boundaries as a permuted prefix and the odd
boundaries below `n - 1` as an increasing suffix. Schedule existence is
inherited directly from XLVIII's deletion-list/schedule equivalence.
-/

namespace ComposableWitnessGeometry.FixedWitnessSchedule

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
  ComposableWitnessGeometry.ActualSurvivorCut

variable {n : ℕ}

def variableCount : ℕ := n / 2

def sentinelCount : ℕ := (n - 1) / 2

def variableBoundary (i : Fin (variableCount (n := n))) (_hn : 4 ≤ n) : Fin n :=
  ⟨2 * i.val, by
    have hi : i.val < n / 2 := i.isLt
    omega⟩

def sentinelBoundary (i : Fin (sentinelCount (n := n))) (hn : 4 ≤ n) : Fin n :=
  ⟨2 * i.val + 1, by
    have hi : i.val < (n - 1) / 2 := i.isLt
    omega⟩

def variablePrefix (π : Equiv.Perm (Fin (variableCount (n := n))))
    (hn : 4 ≤ n) : List (Fin n) :=
  List.ofFn (fun i => variableBoundary (π i) hn)

def sentinelSuffix (hn : 4 ≤ n) : List (Fin n) :=
  List.ofFn (fun i => sentinelBoundary i hn)

def fixedWitnessEdges (π : Equiv.Perm (Fin (variableCount (n := n))))
    (hn : 4 ≤ n) : List (Fin n) :=
  variablePrefix π hn ++ sentinelSuffix hn

def fixedWitnessDeletions (π : Equiv.Perm (Fin (variableCount (n := n))))
    (hn : 4 ≤ n) : List (ZMod n) :=
  (fixedWitnessEdges π hn).map fun edge => (edge.val : ZMod n)

theorem variableBoundary_lt_survivor
    (hn : 4 ≤ n) (i : Fin (variableCount (n := n))) :
    (variableBoundary i hn).val < n - 1 := by
  have hi : i.val < n / 2 := i.isLt
  simp only [variableBoundary]
  omega

theorem sentinelBoundary_lt_survivor
    (hn : 4 ≤ n) (i : Fin (sentinelCount (n := n))) :
    (sentinelBoundary i hn).val < n - 1 := by
  have hi : i.val < (n - 1) / 2 := i.isLt
  simp only [sentinelBoundary]
  omega

private theorem variablePrefix_nodup
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    (variablePrefix π hn).Nodup := by
  classical
  unfold variablePrefix
  apply List.nodup_ofFn_ofInjective
  intro i j heq
  have hvals : (2 * (π i).val : ℕ) = 2 * (π j).val := by
    exact congrArg Fin.val heq
  have hperm : π i = π j := by
    apply Fin.ext
    omega
  have hinput := π.injective hperm
  exact hinput

private theorem sentinelSuffix_nodup (hn : 4 ≤ n) :
    (sentinelSuffix hn).Nodup := by
  classical
  unfold sentinelSuffix
  apply List.nodup_ofFn_ofInjective
  intro i j heq
  have hvals : (2 * i.val + 1 : ℕ) = 2 * j.val + 1 := by
    exact congrArg Fin.val heq
  apply Fin.ext
  omega

private theorem variable_sentinel_disjoint
    (hn : 4 ≤ n) (π : Equiv.Perm (Fin (variableCount (n := n)))) :
    ∀ edge ∈ variablePrefix π hn, ∀ sentinel ∈ sentinelSuffix hn,
      edge ≠ sentinel := by
  intro edge hedge sentinel hsentinel heq
  obtain ⟨i, hi, rfl⟩ := List.mem_ofFn.mp hedge
  obtain ⟨j, hj, rfl⟩ := List.mem_ofFn.mp hsentinel
  have hvals := congrArg Fin.val heq
  have hieven : Even (2 * (π i).val) := by
    refine ⟨(π i).val, ?_⟩
    omega
  have hiodd : ¬ Even (2 * j.val + 1) := by
    simp only [Even]
    rintro ⟨q, hq⟩
    omega
  have : Even (2 * j.val + 1) := by
    have hparity : 2 * (π i).val = 2 * j.val + 1 := by
      simpa [variableBoundary, sentinelBoundary] using hvals
    rw [← hparity]
    exact hieven
  exact hiodd this

theorem fixedWitnessEdges_nodup
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    (fixedWitnessEdges π hn).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨variablePrefix_nodup π hn, sentinelSuffix_nodup hn, ?_⟩
  intro edge hedge sentinel hsentinel heq
  exact variable_sentinel_disjoint hn π edge hedge sentinel hsentinel heq

theorem fixedWitnessEdges_length
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    (fixedWitnessEdges π hn).length = n - 1 := by
  have hdiv : n / 2 + (n - 1) / 2 = n - 1 := by omega
  simp [fixedWitnessEdges, variablePrefix, sentinelSuffix, variableCount,
    sentinelCount, hdiv]

theorem fixedWitnessEdges_mem_range
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n)
    {edge : Fin n} (hmem : edge ∈ fixedWitnessEdges π hn) : edge.val < n - 1 := by
  rcases List.mem_append.mp hmem with hvar | hsent
  · obtain ⟨i, hi, rfl⟩ := List.mem_ofFn.mp hvar
    exact variableBoundary_lt_survivor hn (π i)
  · obtain ⟨i, hi, rfl⟩ := List.mem_ofFn.mp hsent
    exact sentinelBoundary_lt_survivor hn i

theorem mem_variablePrefix_iff
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n)
    {edge : Fin n} :
    edge ∈ variablePrefix π hn ↔ Even edge.val ∧ edge.val < n - 1 := by
  constructor
  · intro hmem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    have hval := congrArg Fin.val hi
    refine ⟨?_, ?_⟩
    refine ⟨(π i).val, ?_⟩
    simp only [variableBoundary] at hval
    omega
    have hordinary := variableBoundary_lt_survivor hn (π i)
    omega
  · intro heven
    rcases heven.1 with ⟨q, hq⟩
    have hq_lt : q < variableCount (n := n) := by
      dsimp [variableCount]
      omega
    let qi : Fin (variableCount (n := n)) := ⟨q, hq_lt⟩
    obtain ⟨i, hi⟩ := π.surjective qi
    apply List.mem_ofFn.mpr
    refine ⟨i, ?_⟩
    apply Fin.ext
    simp only [variableBoundary]
    have hiVal : (π i).val = q := congrArg Fin.val hi
    omega

theorem survivor_not_deleted
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    ((n - 1 : ℕ) : ZMod n) ∉ fixedWitnessDeletions π hn := by
  intro hmem
  rcases List.mem_map.mp hmem with ⟨edge, hedge, heq⟩
  have heq' : ((edge.val : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    simpa using heq
  have hvalue := congrArg ZMod.val heq'
  have hnat : edge.val = n - 1 := by
    calc
      edge.val = (((edge.val : ℕ) : ZMod n).val) :=
        (ZMod.val_natCast_of_lt (by omega : edge.val < n)).symm
      _ = (((n - 1 : ℕ) : ZMod n).val) := hvalue
      _ = n - 1 := ZMod.val_natCast_of_lt (by omega : n - 1 < n)
  exact (Nat.ne_of_lt (fixedWitnessEdges_mem_range π hn hedge)) hnat

theorem fixedWitnessDeletions_nodup
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    (fixedWitnessDeletions π hn).Nodup := by
  unfold fixedWitnessDeletions
  apply List.Nodup.map
  · intro a b hab
    apply Fin.ext
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at hval
    exact hval
  · exact fixedWitnessEdges_nodup π hn

variable [NeZero n]

theorem fixedWitnessDeletions_inside
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    ∀ edge ∈ fixedWitnessDeletions π hn, edge ∈ (singletonCircle n).boundaries := by
  intro edge hedge
  obtain ⟨sourceEdge, hsource, rfl⟩ := List.mem_map.mp hedge
  exact ActualSurvivorCut.singleton_boundary_mem _

/-- Every fixed witness deletion order is realized by a genuine XLVIII
contraction schedule with terminal rank one. -/
theorem exists_fixedWitnessSchedule
    (π : Equiv.Perm (Fin (variableCount (n := n)))) (hn : 4 ≤ n) :
    ∃ path : Schedule (singletonCircle n) (fixedWitnessDeletions π hn).length,
      path.deletions = fixedWitnessDeletions π hn ∧
      path.terminalCircle.rank = 1 := by
  have hlength : (fixedWitnessDeletions π hn).length = n - 1 := by
    simp [fixedWitnessDeletions, fixedWitnessEdges_length π hn]
  obtain ⟨path0, hpath0⟩ := exists_schedule_of_deletions
    (singletonCircle n) (fixedWitnessDeletions π hn)
    (fixedWitnessDeletions_nodup π hn)
    (fixedWitnessDeletions_inside π hn)
    (by rw [hlength, singletonCircle_rank]; omega)
  have hterminal : path0.terminalCircle.rank = 1 := by
    have hrank := path0.terminalCircle_rank
    rw [singletonCircle_rank] at hrank
    omega
  exact ⟨path0, hpath0, hterminal⟩

end ComposableWitnessGeometry.FixedWitnessSchedule

#print axioms ComposableWitnessGeometry.FixedWitnessSchedule.exists_fixedWitnessSchedule
