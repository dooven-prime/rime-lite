import FusionLogEn.ActualLastPulls
import FusionLogEn.CarrierPrefixFinalDisplacements

/-! # Rotation cost after the final carrier fusion at a packed endpoint -/

namespace FusionLogEn

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

/-- A pull of the last absorbed atom at index `t` puts the first tracked
last-pull time at or after `t + 1`. The remaining last pulls and the terminal
phase force a further `(n - j) * (n - 1)` rotations. -/
theorem packed_endpoint_rotation_bound (word : List Letter) (j t : ℕ)
    (hj_pos : 1 ≤ j) (hj : j + 2 ≤ n)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) = (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n))
    (ht : t < word.length)
    (hletter : word[t]? = some .d)
    (hport : forwardMapRun (fun x : ZMod n => x) (word.take t)
      ((j : ZMod n) + 1) = 1) :
    (word.take (t + 1)).count .p + (n - j) * (n - 1) ≤ word.count .p := by
  let first : Fin (n - j) := ⟨0, by omega⟩
  let last : Fin (n - j) := ⟨n - j - 1, by omega⟩
  have htarget := packedAtom_final_position word j hj hfirst hpacked
  have hconsecutive : ∀ (i : Fin (n - j)) (hi : i.val + 1 < n - j),
      configurationAtomPosition n word (packedAtom j (nextIndex i hi)) =
        configurationAtomPosition n word (packedAtom j i) + 1 := by
    intro i hi
    rw [htarget, htarget]
    simp [nextIndex, Nat.cast_add, add_assoc]
  obtain ⟨time, htimes, horder⟩ := actual_firstTargetTimes_ordered word
    (packedAtom (n := n) j) (packedAtom_strictMono n j)
    (packedAtom_final_sites_injective hpacked)
    (packedAtom_final_lt_initial word j hj_pos hj hfirst hpacked) hconsecutive
  have hadvance : ∀ (i : Fin (n - j)) (hi : i.val + 1 < n - j),
      cursorResidue (n := n) (word.take (time (nextIndex i hi))) =
        cursorResidue (word.take (time i)) + 1 := by
    intro i hi
    rw [(htimes (nextIndex i hi)).2.2.2.1, (htimes i).2.2.2.1, hconsecutive i hi,
      Int.cast_add, Int.cast_one]
  have hlastAtom : packedAtom j last = (n : ℤ) := by
    unfold packedAtom last
    change (j : ℤ) + 1 + ((n - j - 1 : ℕ) : ℤ) = (n : ℤ)
    omega
  have hlastSite : forwardMapRun (fun x : ZMod n => x) word (packedAtom j last : ZMod n) =
      -1 := by
    rw [hlastAtom, hpacked (n : ℤ) (by omega) le_rfl]
    simp [Int.cast_sub]
  have hfinalAdvance : cursorResidue (n := n) word =
      cursorResidue (word.take (time last)) + 1 := by
    rw [(htimes last).2.2.2.1, configurationAtomPosition_intCast, hlastSite]
    unfold cursorResidue
    ring
  have hcut : t + 1 ≤ time first := by
    by_contra hlate
    have hfirstTime : time first ≤ t := by omega
    have hstable := (htimes first).2.2.2.2
    have hbefore := hstable t hfirstTime ht.le
    have hafter := hstable (t + 1) (by omega) (by omega)
    have hsite : forwardMapRun (fun x : ZMod n => x) (word.take t)
        (packedAtom j first : ZMod n) = 1 := by
      simpa [packedAtom, first] using hport
    have hmove := configurationAtomPosition_take_succ (n := n) word t (packedAtom j first)
    rw [hletter] at hmove
    change configurationAtomPosition n (word.take (t + 1)) (packedAtom j first) =
      (if _ then _ else _) at hmove
    rw [if_pos hsite, hafter, hbefore] at hmove
    omega
  have hprefix := (List.take_sublist_take_left (l := word) hcut).count_le Letter.p
  have hcost := p_count_lower_bound_of_ordered_cursor_times word time (by omega)
    horder hadvance hfinalAdvance
  exact (Nat.add_le_add_right hprefix _).trans hcost

end FusionLogEn
