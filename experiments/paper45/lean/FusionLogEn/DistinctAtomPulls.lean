import FusionLogEn.LiftedPullAccounting

/-! # Disjoint accounting for pulls of tracked atoms

For a tracked atom, count a `d` time only while its tracking interval is
active and the atom is at port one immediately before that letter. If the
tracked atoms occupy distinct packets throughout their overlapping active
intervals, these time sets are pairwise disjoint. Their total cardinality is
therefore bounded by the total number of `d` letters.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains Classical

variable {n : ℕ}

/-- Whether a letter at index `t` pulls source atom `a`. -/
def atomPulledAt (n : ℕ) (word : List Letter) (a : ℤ) (t : ℕ) : Prop :=
  word[t]? = some .d ∧
    forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n) = 1

/-- Pull times for one source atom before a given stopping time. -/
noncomputable def atomPullTimesBefore
    (n : ℕ) (word : List Letter) (a : ℤ) (stop : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range stop).filter (atomPulledAt n word a)

/-- Indices at which `d` acts as a pull on the tracked source atom, before its
individual stopping time. -/
noncomputable def trackedPullTimes
    (n : ℕ) (word : List Letter) {ι : Type*} [DecidableEq ι]
    (atom : ι → ℤ) (stop : ι → ℕ) (i : ι) : Finset ℕ :=
  atomPullTimesBefore n word (atom i) (stop i)

/-- Increasing a stopping time by one adds exactly the pull decision at that
letter index. -/
theorem atomPullTimesBefore_card_succ (word : List Letter) (a : ℤ) (t : ℕ) :
    (atomPullTimesBefore n word a (t + 1)).card =
      (atomPullTimesBefore n word a t).card +
        if atomPulledAt n word a t then 1 else 0 := by
  classical
  have hrange : Finset.range (t + 1) = insert t (Finset.range t) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert]
    omega
  rw [atomPullTimesBefore, atomPullTimesBefore, hrange, Finset.filter_insert]
  change (if atomPulledAt n word a t then
      insert t ((Finset.range t).filter (atomPulledAt n word a))
    else (Finset.range t).filter (atomPulledAt n word a)).card = _
  by_cases h : atomPulledAt n word a t
  · rw [if_pos h]
    have ht : t ∉ (Finset.range t).filter (atomPulledAt n word a) := by simp
    simp [ht, h]
  · simp [h]

/-- The number of pulls experienced by one source atom is exactly its
configuration-frame displacement up to the stopping prefix. -/
theorem atomPullTimesBefore_card_eq_configurationDisplacement [NeZero n]
    (word : List Letter) (a : ℤ) (t : ℕ) (ht : t ≤ word.length) :
    (atomPullTimesBefore n word a t).card =
      a - configurationAtomPosition n (word.take t) a := by
  induction t with
  | zero =>
      simp [atomPullTimesBefore, configurationAtomPosition, liftedAtomPosition,
        liftedWord, SourceOrderLift.seed]
  | succ t ih =>
      have ht' : t < word.length := by omega
      have htake := List.take_succ_eq_append_getElem (l := word) ht'
      rw [atomPullTimesBefore_card_succ, htake]
      cases hletter : word[t] with
      | p =>
          have hnoPull : ¬ atomPulledAt n word a t := by
            simp [atomPulledAt, hletter, List.getElem?_eq_getElem ht']
          rw [if_neg hnoPull, configurationAtomPosition_append_p]
          simpa using ih (by omega)
      | d =>
          have hmap : ((liftedWord n (word.take t)).map a : ZMod n) =
              forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n) := by
            change (liftedAtomPosition n (word.take t) a : ZMod n) = _
            exact liftedAtomPosition_intCast (word.take t) a
          rw [configurationAtomPosition_append_d]
          have hpull : atomPulledAt n word a t ↔
              ((liftedWord n (word.take t)).map a : ZMod n) = 1 := by
            simp [atomPulledAt, hletter, List.getElem?_eq_getElem ht', hmap]
          rw [if_congr hpull rfl rfl]
          have hi := ih (by omega)
          by_cases hsite : ((liftedWord n (word.take t)).map a : ZMod n) = 1
          · simp [hsite, hi]
            omega
          · simp [hsite, hi]

/-- Positions in the word occupied by `d`. -/
def defectLetterTimes (word : List Letter) : Finset ℕ :=
  (Finset.range word.length).filter fun t => word[t]? = some .d

/-- Counting the indices of `d` gives the ordinary letter count. -/
theorem defectLetterTimes_card_eq_count_d (word : List Letter) :
    (defectLetterTimes word).card = word.count .d := by
  induction word with
  | nil => simp [defectLetterTimes]
  | cons letter word ih =>
      let succEmb : ℕ ↪ ℕ := ⟨Nat.succ, Nat.succ_injective⟩
      let later := (defectLetterTimes word).map succEmb
      have hzero : (0 : ℕ) ∉ later := by
        simp [later, succEmb]
      have shift : defectLetterTimes (letter :: word) =
          if letter = .d then insert 0 later else later := by
        ext t
        cases t with
        | zero =>
            cases letter <;> simp [defectLetterTimes, hzero]
        | succ t =>
            have hmem : t.succ ∈ later ↔ t ∈ defectLetterTimes word := by
              simp [later, succEmb]
            cases letter <;> simp [defectLetterTimes, hmem]
      rw [shift]
      cases letter <;> simp [hzero, later, ih]

/-- Each tracked pull time is an actual `d` position in the word, provided
the stopping time lies within the word. -/
theorem trackedPullTimes_subset_defectLetterTimes
    (word : List Letter) {ι : Type*} [DecidableEq ι]
    (atom : ι → ℤ) (stop : ι → ℕ) (i : ι)
    (hstop : stop i ≤ word.length) :
    trackedPullTimes n word atom stop i ⊆ defectLetterTimes word := by
  intro t ht
  simp only [trackedPullTimes, atomPullTimesBefore, Finset.mem_filter,
    Finset.mem_range] at ht
  simp only [defectLetterTimes, Finset.mem_filter, Finset.mem_range]
  exact ⟨lt_of_lt_of_le ht.1 hstop, ht.2.1⟩

/-- Pull-time sets for distinct tracked atoms are disjoint when those atoms
occupy distinct physical sites throughout every overlapping active prefix. -/
theorem trackedPullTimes_pairwise_disjoint
    (word : List Letter) {ι : Type*} [DecidableEq ι]
    (atom : ι → ℤ) (stop : ι → ℕ)
    (hdistinct : ∀ t i j, t < stop i → t < stop j → i ≠ j →
      forwardMapRun (fun x : ZMod n => x) (word.take t) (atom i : ZMod n) ≠
        forwardMapRun (fun x : ZMod n => x) (word.take t) (atom j : ZMod n)) :
    ∀ i j, i ≠ j → Disjoint
      (trackedPullTimes n word atom stop i)
      (trackedPullTimes n word atom stop j) := by
  intro i j hij
  rw [Finset.disjoint_left]
  intro t hi hj
  simp only [trackedPullTimes, atomPullTimesBefore, Finset.mem_filter,
    Finset.mem_range] at hi hj
  exact (hdistinct t i j hi.1 hj.1 hij) (hi.2.2.trans hj.2.2.symm)

/-- Finite disjoint pull-time sets cannot account for more events than the
ambient `d`-letter set. -/
theorem sum_trackedPullTimes_card_le_defectLetterTimes_card
    (word : List Letter) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (atom : ι → ℤ) (stop : ι → ℕ)
    (hstop : ∀ i, stop i ≤ word.length)
    (hdistinct : ∀ t i j, t < stop i → t < stop j → i ≠ j →
      forwardMapRun (fun x : ZMod n => x) (word.take t) (atom i : ZMod n) ≠
        forwardMapRun (fun x : ZMod n => x) (word.take t) (atom j : ZMod n)) :
    (∑ i, (trackedPullTimes n word atom stop i).card) ≤
      (defectLetterTimes word).card := by
  classical
  let times : ι → Finset ℕ := trackedPullTimes n word atom stop
  have hdisjoint :
      (↑(Finset.univ : Finset ι) : Set ι).PairwiseDisjoint times := by
    intro i _ j _ hij
    exact trackedPullTimes_pairwise_disjoint word atom stop hdistinct i j hij
  have hsub : (Finset.univ.biUnion times) ⊆ defectLetterTimes word := by
    intro t ht
    rcases Finset.mem_biUnion.mp ht with ⟨i, hi, hit⟩
    exact trackedPullTimes_subset_defectLetterTimes word atom stop i (hstop i) hit
  calc
    (∑ i, (trackedPullTimes n word atom stop i).card) =
        (Finset.univ.biUnion times).card := by
      simpa [times] using (Finset.card_biUnion hdisjoint).symm
    _ ≤ (defectLetterTimes word).card := Finset.card_le_card hsub

/-- The total stopped displacement of atoms in distinct active packets
is a lower bound on the number of `d` letters. -/
theorem sum_stopped_configuration_displacements_le_count_d [NeZero n]
    (word : List Letter) {ι : Type*} [Fintype ι] [DecidableEq ι]
    (atom : ι → ℤ) (stop : ι → ℕ)
    (hstop : ∀ i, stop i ≤ word.length)
    (hdistinct : ∀ t i j, t < stop i → t < stop j → i ≠ j →
      forwardMapRun (fun x : ZMod n => x) (word.take t) (atom i : ZMod n) ≠
        forwardMapRun (fun x : ZMod n => x) (word.take t) (atom j : ZMod n)) :
    (∑ i, (atom i - configurationAtomPosition n (word.take (stop i)) (atom i))) ≤
      (word.count .d : ℤ) := by
  have counted :=
    sum_trackedPullTimes_card_le_defectLetterTimes_card word atom stop hstop hdistinct
  rw [defectLetterTimes_card_eq_count_d] at counted
  calc
    (∑ i, (atom i - configurationAtomPosition n (word.take (stop i)) (atom i))) =
        ∑ i, ((trackedPullTimes n word atom stop i).card : ℤ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      exact (atomPullTimesBefore_card_eq_configurationDisplacement
        word (atom i) (stop i) (hstop i)).symm
    _ ≤ (word.count .d : ℤ) := by exact_mod_cast counted

end FusionLogEn
