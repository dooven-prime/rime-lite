import MinimalSummary
import FusionLogEnumeration.ActualJointCounting

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay
  FusionLogSchedule FusionLogEnumeration

variable {n : ℕ} [NeZero n]

def singletonMarkedPacket (i : Fin n) : MarkedPacket (ZMod n) :=
  ⟨(i.val : ZMod n), {(i.val : ZMod n)}, by simp⟩

def singletonCircle (n : ℕ) [NeZero n] : MarkedCircle (ZMod n) where
  packets := List.ofFn singletonMarkedPacket
  nonempty := by
    intro h
    have hz := congrArg List.length h
    exact NeZero.ne n (by simpa using hz)
  disjoint := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    have hi' : i < n := by simpa using hi
    have hj' : j < n := by simpa using hj
    have hcast : (i : ZMod n) ≠ (j : ZMod n) := by
      intro he
      have hv := congrArg ZMod.val he
      rw [ZMod.val_natCast_of_lt hi', ZMod.val_natCast_of_lt hj'] at hv
      omega
    simpa [singletonMarkedPacket] using hcast

@[simp] theorem singletonCircle_rank : (singletonCircle n).rank = n := by
  simp [MarkedCircle.rank, singletonCircle]

instance : NeZero (singletonCircle n).rank := ⟨by simpa using NeZero.ne n⟩

def singletonNamedFor (r : ℕ) [NeZero r] (hr : r = n) :
    LegalNamedPlacement n r (ZMod n) := by
  subst r
  exact {
    placed := (singletonExecution n).placed
    position := id
    block := fun a => {a}
    position_injective := fun _ _ h => h
    placed_at := fun _ => rfl
    only_named := fun q _ => ⟨q, rfl⟩
    block_nonempty := fun a => ⟨a, by simp⟩
    block_disjoint := fun i j h => by simpa using h
    atom_covered := fun a => ⟨a, by simp⟩ }

theorem singletonNamedFor_positive (r : ℕ) [NeZero r] (hr : r = n) :
    (singletonNamedFor r hr).PositivelyOrdered := by
  subst r
  intro k hk
  change (if k < n then ((k : ZMod n) - 0).val else n) <
    (if k + 1 < n then (((k + 1 : ℕ) : ZMod n) - 0).val else n)
  rw [if_pos hk, sub_zero, ZMod.val_natCast_of_lt hk]
  by_cases h : k + 1 < n
  · rw [if_pos h, sub_zero, ZMod.val_natCast_of_lt h]
    omega
  · rw [if_neg h]
    exact hk

theorem singletonNamedFor_block (r : ℕ) [NeZero r] (hr : r = n) (k : ℕ) :
    (singletonNamedFor r hr).block (k : ZMod r) = {(k : ZMod n)} := by
  subst r
  rfl

theorem singletonNamedFor_placed (r : ℕ) [NeZero r] (hr : r = n) :
    (singletonNamedFor r hr).placed = (singletonExecution n).placed := by
  subst r
  rfl

def singletonXLVStart (n : ℕ) [NeZero n] :
    LiteralPacketStart (singletonCircle n) n where
  initial := (singletonExecution n).placed
  named := singletonNamedFor _ singletonCircle_rank
  initial_eq_named := (singletonNamedFor_placed _ singletonCircle_rank).symm
  circleBlocks i := by
    rw [singletonNamedFor_block]
    have hi : i.val < (List.ofFn (singletonMarkedPacket (n := n))).length := by
      simpa only [List.length_ofFn, singletonCircle_rank] using i.isLt
    change {(i.val : ZMod n)} =
      ((List.ofFn (singletonMarkedPacket (n := n)))[i.val]'hi).atoms
    exact (congrArg MarkedPacket.atoms (List.getElem_ofFn hi)).symm
  positiveOrder := singletonNamedFor_positive _ singletonCircle_rank

abbrev ActualRawSlice (F : Finset (ZMod n)) (d : ℕ) :=
  {a : RawSummary n // a.history.length = d ∧ ∃ w : Word, summarize F w = a}

/-- XLV's literal endpoint carries exactly the same labelled map data.
The event list stays unchanged, and both types require actual reachability. -/
noncomputable def actualRawSliceEquivXLV (F : Finset (ZMod n)) (d : ℕ) (hn : 3 ≤ n) :
    ActualRawSlice F d ≃ RawJoint F (singletonXLVStart n) d := by
  let toJoint (a : ActualRawSlice F d) : RawJoint F (singletonXLVStart n) d :=
    ⟨(a.1.history, placementOfMap a.1.position), a.2.1, by
      obtain ⟨w, hw⟩ := a.2.2
      refine ⟨w, congrArg RawSummary.history hw, ?_⟩
      change (run F (singletonExecution n) w).placed = _
      rw [summarize_placed F w (by omega), hw]⟩
  apply Equiv.ofBijective toJoint
  constructor
  · intro a b h
    have hlog := congrArg (fun j : RawJoint F (singletonXLVStart n) d => j.1.1) h
    have hp := congrArg (fun j : RawJoint F (singletonXLVStart n) d => j.1.2) h
    apply Subtype.ext
    apply RawSummary.ext
    · apply map_eq_of_placement_eq
      exact congrFun hp
    · exact hlog
  · intro a
    obtain ⟨w, he, hp⟩ := a.2.2
    change (run F (singletonExecution n) w).placed = _ at hp
    have hl : (summarize F w).history.length = d := (congrArg List.length he).trans a.2.1
    refine ⟨⟨summarize F w, hl, w, rfl⟩, Subtype.ext (Prod.ext he ?_)⟩
    exact (summarize_placed F w (by omega)).symm.trans hp

theorem card_actualRawSlice (F : Finset (ZMod n)) (s : ℕ)
    (hn : 3 ≤ n) (positive : 1 ≤ s) (bounded : s ≤ n) :
    Nat.card (ActualRawSlice F (n - s)) =
      (n.factorial / s.factorial) * (s * Nat.choose n s) := by
  have hb : s ≤ (singletonCircle n).rank := by simpa using bounded
  have hcard := card_rawJoint F (singletonXLVStart n) s hn positive hb
  let := rawJointFintype F (singletonXLVStart n) s hn hb
  have hx : Nat.card (RawJoint F (singletonXLVStart n) ((singletonCircle n).rank - s)) =
      ((singletonCircle n).rank.factorial / s.factorial) * (s * Nat.choose n s) := by
    simpa only [Nat.card_eq_fintype_card] using hcard
  rw [Nat.card_congr (actualRawSliceEquivXLV F (n - s) hn)]
  simpa only [singletonCircle_rank] using hx

end HistoryContextAlgebra
