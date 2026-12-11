import FusionLogEn.LastPullOrdering
import FusionLogEn.CursorTravelLowerBound

/-! # Last pulls of atoms in distinct terminal packets -/

namespace FusionLogEn

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

/-- If a prefix step changes the configuration coordinate, the next letter
pulls the atom to port zero. -/
theorem configurationAtomPosition_change_at_prefix
    (word : List Letter) (t : ℕ) (a : ℤ)
    (hchange : configurationAtomPosition n (word.take (t + 1)) a ≠
      configurationAtomPosition n (word.take t) a) :
    word[t]? = some .d ∧
      forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n) = 1 ∧
      forwardMapRun (fun x : ZMod n => x) (word.take (t + 1)) (a : ZMod n) = 0 := by
  have hstep := configurationAtomPosition_take_succ (n := n) word t a
  cases hletter : word[t]? with
  | none => exact (hchange (by simpa [hletter] using hstep)).elim
  | some letter =>
      cases letter with
      | p => exact (hchange (by simpa [hletter] using hstep)).elim
      | d =>
          have hsite : forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n) = 1 := by
            by_contra hne
            exact hchange (by simpa [hletter, hne] using hstep)
          refine ⟨rfl, hsite, ?_⟩
          rw [List.take_add_one, hletter, Option.toList_some, forwardMapRun_append_apply]
          change collapsePosition
            (forwardMapRun (fun x : ZMod n => x) (word.take t) (a : ZMod n)) = 0
          simp [collapsePosition, hsite]

/-- The first arrival at the terminal configuration coordinate is the last
pull of every tracked atom that moves. Distinct terminal sites ensure that
the tracked atoms stay separate at every prefix. -/
theorem actual_firstTargetTimes_ordered
    (word : List Letter) (atom : Fin count → ℤ)
    (hsource : StrictMono atom)
    (hdistinct : Function.Injective fun i =>
      forwardMapRun (fun x : ZMod n => x) word (atom i : ZMod n))
    (hstart : ∀ i, configurationAtomPosition n word (atom i) <
      configurationAtomPosition n [] (atom i))
    (hconsecutive : ∀ (i : Fin count) (hi : i.val + 1 < count),
      configurationAtomPosition n word (atom (nextIndex i hi)) =
        configurationAtomPosition n word (atom i) + 1) :
    ∃ time : Fin count → ℕ,
      (∀ i, 0 < time i ∧ time i ≤ word.length ∧
        word[time i - 1]? = some .d ∧
        cursorResidue (n := n) (word.take (time i)) =
          (configurationAtomPosition n word (atom i) : ZMod n) ∧
        ∀ t, time i ≤ t → t ≤ word.length →
          configurationAtomPosition n (word.take t) (atom i) =
            configurationAtomPosition n word (atom i)) ∧
      ∀ (i : Fin count) (hi : i.val + 1 < count), time i < time (nextIndex i hi) := by
  let position := fun i t => configurationAtomPosition n (word.take t) (atom i)
  let target := fun i => configurationAtomPosition n word (atom i)
  have hfinal : ∀ i, position i word.length = target i := by
    intro i
    simp [position, target]
  let time := firstTargetTime position target word.length hfinal
  have hstep : ∀ i t, position i (t + 1) ≤ position i t := by
    intro i t
    unfold position
    rw [List.take_add_one]
    exact configurationAtomPosition_append_le_of_suffix _ _ _
  have hstart' : ∀ i, target i < position i 0 := by
    intro i
    simpa [target, position] using hstart i
  have hsingle : ∀ t i k, i ≠ k →
      position i (t + 1) ≠ position i t → position k (t + 1) = position k t := by
    intro t i k hik hmoved
    by_contra hmoveK
    have hi := (configurationAtomPosition_change_at_prefix word t (atom i) hmoved).2.1
    have hk := (configurationAtomPosition_change_at_prefix word t (atom k) hmoveK).2.1
    apply prefix_sites_ne_of_final_sites_ne (fun x : ZMod n => x)
      (word.take t) (word.drop t) (atom i : ZMod n) (atom k : ZMod n) _ (hi.trans hk.symm)
    simpa only [List.take_append_drop] using (fun heq => hik (hdistinct heq))
  have horder : ∀ i k t, i.val < k.val → position i t < position k t := by
    intro i k t hik
    exact configurationAtomPosition_strict_at_prefix_of_final_sites_ne word t
      (hsource hik).le (fun heq => (ne_of_lt hik) (congrArg Fin.val (hdistinct heq)))
  refine ⟨time, ?_, firstTargetTimes_strictlyOrdered position target word.length
    hfinal hstep hstart' hsingle horder hconsecutive⟩
  intro i
  have hhit : position i (time i) = target i :=
    firstTargetTime_spec position target word.length hfinal i
  have hpos : 0 < time i := by
    by_contra h
    have : time i = 0 := by omega
    rw [this] at hhit
    exact (hstart' i).ne hhit.symm
  have hle : time i ≤ word.length :=
    firstTargetTime_le_of_hit position target word.length hfinal i _ (hfinal i)
  have hsucc : time i - 1 + 1 = time i := by omega
  have hmoved : position i (time i - 1 + 1) ≠ position i (time i - 1) := by
    rw [hsucc, hhit]
    exact (firstTargetTime_not_hit_before position target word.length hfinal i _
      (by change time i - 1 < time i; omega)).symm
  obtain ⟨hletter, _, hsite⟩ :=
    configurationAtomPosition_change_at_prefix word (time i - 1) (atom i) hmoved
  rw [hsucc] at hsite
  have hcursor := cursorResidue_eq_configurationAtomPosition_of_site_zero _ _ hsite
  change cursorResidue (word.take (time i)) = (position i (time i) : ZMod n) at hcursor
  rw [hhit] at hcursor
  exact ⟨hpos, hle, hletter, hcursor, fun t ht hlast =>
    firstTargetTime_stable position target word.length hfinal hstep i t ht hlast⟩

/-- Ordered pull times whose cursor advances by one at every tracked atom,
followed by one final cursor advance, force one full positive turn per gap. -/
theorem p_count_lower_bound_of_ordered_cursor_times
    (word : List Letter) (time : Fin count → ℕ)
    (hcount : 1 ≤ count)
    (htime : ∀ (i : Fin count) (hi : i.val + 1 < count),
      time i < time (nextIndex i hi))
    (hadvance : ∀ (i : Fin count) (hi : i.val + 1 < count),
      cursorResidue (n := n) (word.take (time (nextIndex i hi))) =
        cursorResidue (word.take (time i)) + 1)
    (hfinalAdvance :
      cursorResidue (n := n) word =
        cursorResidue (word.take (time ⟨count - 1, by omega⟩)) + 1) :
    (word.take (time ⟨0, by omega⟩)).count .p + count * (n - 1) ≤ word.count .p := by
  let rotations := fun i => (word.take (time i)).count .p
  let first : Fin count := ⟨0, by omega⟩
  have hprefix : ∀ k (hk : k < count),
      rotations first + k * (n - 1) ≤ rotations ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero =>
        intro hk
        simp [first]
    | succ k ih =>
        intro hk
        have hkprev : k < count := by omega
        let i : Fin count := ⟨k, hkprev⟩
        let next : Fin count := ⟨k + 1, hk⟩
        have hi : i.val + 1 < count := by dsimp [i]; omega
        have htimes : time i ≤ time next := (htime i hi).le
        have hcounts : rotations i ≤ rotations next :=
          (List.take_sublist_take_left htimes).count_le Letter.p
        have hcursor : -(rotations next : ZMod n) = -(rotations i : ZMod n) + 1 :=
          hadvance i hi
        have hgap := nat_sub_ge_modulus_pred_of_neg_cursor_step n _ _ hcounts hcursor
        have hprev : rotations first + k * (n - 1) ≤ rotations i := ih hkprev
        change rotations first + (k + 1) * (n - 1) ≤ rotations next
        rw [Nat.add_mul]
        omega
  let last : Fin count := ⟨count - 1, by omega⟩
  have hlastPrefix :
      rotations first + (count - 1) * (n - 1) ≤ rotations last :=
    hprefix (count - 1) (by omega)
  have hcounts : rotations last ≤ word.count .p :=
    (List.take_sublist (time last) word).count_le Letter.p
  have hcursor :
      -(word.count .p : ZMod n) =
        -(rotations last : ZMod n) + 1 := hfinalAdvance
  have hgap := nat_sub_ge_modulus_pred_of_neg_cursor_step n _ _ hcounts hcursor
  have hmul : count * (n - 1) = (count - 1) * (n - 1) + (n - 1) := by
    conv_lhs => rw [show count = count - 1 + 1 by omega, Nat.add_mul, one_mul]
  change rotations first + count * (n - 1) ≤ word.count .p
  rw [hmul]
  omega

end FusionLogEn
