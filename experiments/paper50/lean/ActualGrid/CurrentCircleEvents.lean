import ActualGrid.RankFourFiltering
import FusionLogEnumeration.LiteralSurvivorRecovery

/-!
# Local geometry for a current contraction circle

These lemmas depend only on the current packet circle, its boundary-successor
invariant, and one surviving cut boundary. They do not require packaging the
preceding contractions as a separate schedule.
-/

namespace ComposableWitnessGeometry.CurrentCircleEvents

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
  ComposableWitnessGeometry.ActualSurvivorCut
  ComposableWitnessGeometry.OrderedPathContraction
  ComposableWitnessGeometry.RankFourFiltering
  ComposableWitnessGeometry.SurvivorCut

variable {n : ℕ} [NeZero n]

private theorem fusionRecord_ext {α : Type*} [DecidableEq α]
    {a b : FusionRecord α}
    (hleft : a.left = b.left) (hright : a.right = b.right)
    (hresult : a.result = b.result) : a = b := by
  cases a with
  | mk al ar au =>
    cases b with
    | mk bl br bu => simp_all

/-- A packet whose two adjacent cut-path boundaries are still live can only
contain the vertex between them. -/
theorem packet_atoms_eq_singleton_of_live_neighbors
    (C : MarkedCircle (ZMod n))
    (visible : 2 ≤ C.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (hn : 2 ≤ n)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll) (vertex : Fin n)
    (leftLive : vertex.val = 0 ∨ vertex.val - 1 ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n))
    (rightLive : vertex.val = n - 1 ∨ vertex.val ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n))
    {i : Fin C.rank}
    (hvertex : (vertex.val : ZMod n) ∈ C.packets[i].atoms) :
    C.packets[i].atoms = {(vertex.val : ZMod n)} := by
  let survivor : ZMod n := (n - 1 : ℕ)
  have hsurvivor : survivor ∈ C.boundaries := by simpa [survivor] using survivorLive
  have hpath_of_share : ∀ atom, atom ∈ C.packets[i].atoms →
      connectedByDeleted
        (Finset.range (n - 1) \ cutBoundaryCoordinates C survivor)
        vertex.val atom.val := by
    intro atom hatom
    have hshare : sharePacket C (vertex.val : ZMod n) atom :=
      ⟨C.packets[i], List.getElem_mem i.isLt, hvertex, hatom⟩
    have hpath := (sharePacket_iff_connectedByCutBoundaries C visible survivor
      hsurvivor hn inv covers).mp hshare
    have hvertexCoord := coordinate_last_cut_eq_val (vertex.val : ZMod n)
    have hatomCoord := coordinate_last_cut_eq_val atom
    have hvertexVal : ((vertex.val : ℕ) : ZMod n).val = vertex.val :=
      ZMod.val_natCast_of_lt vertex.isLt
    rw [hvertexCoord, hatomCoord] at hpath
    rw [hvertexVal] at hpath
    exact hpath
  have hno_other : ∀ atom, atom ∈ C.packets[i].atoms →
      atom = (vertex.val : ZMod n) := by
    intro atom hatom
    by_contra hne
    have hatom_lt : atom.val < n := ZMod.val_lt atom
    have hval_ne : atom.val ≠ vertex.val := by
      intro hval
      have hval' : atom.val = ((vertex.val : ℕ) : ZMod n).val := by
        rw [ZMod.val_natCast_of_lt vertex.isLt]
        exact hval
      exact hne (ZMod.val_injective n hval')
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hmark : vertex.val - 1 ∈ cutBoundaryCoordinates C survivor := by
        rcases leftLive with hzero | hleft
        · omega
        · exact hleft
      have hconn := hpath_of_share atom hatom
      have hsegment : ∀ e, atom.val ≤ e → e < vertex.val →
          e ∈ Finset.range (n - 1) \ cutBoundaryCoordinates C survivor := by
        simpa only [connectedByDeleted, if_neg (not_le_of_gt hlt)] using hconn
      have hblocked := hsegment (vertex.val - 1) (by omega) (by omega)
      exact (Finset.mem_sdiff.mp hblocked).2 hmark
    · have hmark : vertex.val ∈ cutBoundaryCoordinates C survivor := by
        rcases rightLive with hlast | hright
        · omega
        · exact hright
      have hconn := hpath_of_share atom hatom
      have hsegment : ∀ e, vertex.val ≤ e → e < atom.val →
          e ∈ Finset.range (n - 1) \ cutBoundaryCoordinates C survivor := by
        have hle : vertex.val ≤ atom.val := by omega
        simpa only [connectedByDeleted, if_pos hle] using hconn
      have hblocked := hsegment vertex.val (by omega) (by omega)
      exact (Finset.mem_sdiff.mp hblocked).2 hmark
  ext atom
  constructor
  · intro hatom
    have heq := hno_other atom hatom
    simp [heq]
  · intro hatom
    have heq : atom = (vertex.val : ZMod n) := by simpa using hatom
    simpa [heq] using hvertex

/-- The event deleting a live ordinary boundary has the exact ordered
singleton parents on its left and right. -/
theorem event_eq_singletonBoundary_of_live_neighbors
    (C : MarkedCircle (ZMod n))
    (visible : 2 ≤ C.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (hn : 2 ≤ n)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll) (edge : Fin n) (edgeLt : edge.val < n - 1)
    (edgeLive : (edge.val : ZMod n) ∈ C.boundaries)
    (incomingLive : edge.val = 0 ∨
      (((edge.val - 1 : ℕ) : ZMod n) ∈ C.boundaries))
    (outgoingLive : edge.val + 1 = n - 1 ∨
      (((edge.val + 1 : ℕ) : ZMod n) ∈ C.boundaries)) :
    C.event (C.boundaryEquiv.symm ⟨(edge.val : ZMod n), edgeLive⟩) visible =
      singletonBoundaryRecord (edge.val : ZMod n) := by
  let e : ZMod n := (edge.val : ZMod n)
  let i := C.boundaryEquiv.symm ⟨e, edgeLive⟩
  have hi : C.packets[i].boundary = e :=
    congrArg Subtype.val (C.boundaryEquiv.apply_symm_apply ⟨e, edgeLive⟩)
  have prevCoord : coordinate ((n - 1 : ℕ) : ZMod n)
      (((edge.val - 1 : ℕ) : ZMod n)) = edge.val - 1 := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt]
    omega
  have edgeCoord : coordinate ((n - 1 : ℕ) : ZMod n)
      ((edge.val : ZMod n)) = edge.val := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt edge.isLt]
  have leftMarks : edge.val = 0 ∨ edge.val - 1 ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    rcases incomingLive with hzero | hprev
    · exact Or.inl hzero
    · exact Or.inr (Finset.mem_image.mpr ⟨_, hprev, prevCoord⟩)
  have rightMarks : edge.val = n - 1 ∨ edge.val ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    exact Or.inr (Finset.mem_image.mpr ⟨_, edgeLive, edgeCoord⟩)
  have hleftSingleton : C.packets[i].atoms = {e} := by
    have hvertex : (edge.val : ZMod n) ∈ C.packets[i].atoms := by
      change e ∈ C.packets[i].atoms
      rw [← hi]
      exact C.packets[i].boundary_mem
    have hsingle := packet_atoms_eq_singleton_of_live_neighbors C visible survivorLive
      hn inv covers edge leftMarks rightMarks (i := i) (by simpa [e] using hvertex)
    simpa [e] using hsingle
  have hnextMember : e + 1 ∈ C.packets[C.nextIndex i].atoms := by
    have hout := inv.outgoing i
    rw [hi, singleton_boundarySuccessor] at hout
    exact hout
  let nextVertex : Fin n := ⟨edge.val + 1, by omega⟩
  have nextCoord : coordinate ((n - 1 : ℕ) : ZMod n)
      ((nextVertex.val : ZMod n)) = nextVertex.val := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt nextVertex.isLt]
  have nextLeftMarks : nextVertex.val = 0 ∨ nextVertex.val - 1 ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    right
    have hcoord : nextVertex.val - 1 = edge.val := by simp [nextVertex]
    rw [hcoord]
    exact Finset.mem_image.mpr ⟨_, edgeLive, edgeCoord⟩
  have nextRightMarks : nextVertex.val = n - 1 ∨
      nextVertex.val ∈ cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    rcases outgoingLive with hlast | hnext
    · exact Or.inl (by dsimp [nextVertex]; omega)
    · right
      exact Finset.mem_image.mpr ⟨_, hnext, nextCoord⟩
  have hrightSingleton : C.packets[C.nextIndex i].atoms = {e + 1} := by
    have hnextMember' : (nextVertex.val : ZMod n) ∈ C.packets[C.nextIndex i].atoms := by
      simpa [e, nextVertex] using hnextMember
    have hsingle := packet_atoms_eq_singleton_of_live_neighbors C visible survivorLive
      hn inv covers nextVertex nextLeftMarks nextRightMarks hnextMember'
    simpa [e, nextVertex] using hsingle
  apply fusionRecord_ext
  · change (C.frontAt i visible).left.atoms = {e}
    rw [MarkedCircle.frontAt_left]
    exact hleftSingleton
  · change (C.frontAt i visible).right.atoms = {e + 1}
    rw [MarkedCircle.frontAt_right]
    exact hrightSingleton
  · change (C.frontAt i visible).left.atoms ∪ (C.frontAt i visible).right.atoms = _
    rw [MarkedCircle.frontAt_left, MarkedCircle.frontAt_right,
      hleftSingleton, hrightSingleton]
    rfl

end ComposableWitnessGeometry.CurrentCircleEvents

#print axioms ComposableWitnessGeometry.CurrentCircleEvents.packet_atoms_eq_singleton_of_live_neighbors
#print axioms ComposableWitnessGeometry.CurrentCircleEvents.event_eq_singletonBoundary_of_live_neighbors
