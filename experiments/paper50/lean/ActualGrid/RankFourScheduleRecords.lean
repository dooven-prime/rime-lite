import ActualGrid.RankFourFiltering
import FusionLogEnumeration.LiteralSurvivorRecovery

/-!
# Ordered records at selected boundaries in a delayed schedule

The survivor-cut packet/component theorem gives a concise singleton criterion
for an actual partial schedule. The following adapter then reads the actual
ordered XLVIII record at a selected boundary.
-/

namespace ComposableWitnessGeometry.RankFourScheduleRecords

open FusionLogEnumeration FusionLogInterpretation HistoryContextAlgebra RegisteredAbsorptionChains
  ComposableWitnessGeometry.ActualSurvivorCut ComposableWitnessGeometry.RankFourFiltering
  ComposableWitnessGeometry.SurvivorCut ComposableWitnessGeometry.OrderedPathContraction

variable {n : ℕ} [NeZero n]

private theorem fusionRecord_ext {α : Type*} [DecidableEq α]
    {a b : FusionRecord α}
    (hleft : a.left = b.left) (hright : a.right = b.right)
    (hresult : a.result = b.result) : a = b := by
  cases a with
  | mk al ar au =>
    cases b with
    | mk bl br bu =>
      simp_all

omit [NeZero n] in
private theorem cutBoundary_mem_of_live
    (C : MarkedCircle (ZMod n)) {edge : ZMod n}
    (hboundary : edge ∈ C.boundaries) {coordinateValue : ℕ}
    (hcoord : coordinate ((n - 1 : ℕ) : ZMod n) edge = coordinateValue) :
    coordinateValue ∈ cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
  exact Finset.mem_image.mpr ⟨edge, hboundary, hcoord⟩

/-- A packet containing vertex `k` is a singleton when both incident
cut-path boundaries remain present. Endpoints use the surviving wrap edge. -/
theorem packet_atoms_eq_singleton_of_cut_neighbors
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (hn : 2 ≤ n) (k : Fin n)
    (leftLive : k.val = 0 ∨ k.val - 1 ∈
      cutBoundaryCoordinates prePath.terminalCircle ((n - 1 : ℕ) : ZMod n))
    (rightLive : k.val = n - 1 ∨ k.val ∈
      cutBoundaryCoordinates prePath.terminalCircle ((n - 1 : ℕ) : ZMod n))
    {i : Fin prePath.terminalCircle.rank}
    (hvertex : (k.val : ZMod n) ∈ prePath.terminalCircle.packets[i].atoms) :
    prePath.terminalCircle.packets[i].atoms = {(k.val : ZMod n)} := by
  let C := prePath.terminalCircle
  let survivor : ZMod n := (n - 1 : ℕ)
  have hsurvivor : survivor ∈ C.boundaries := by simpa [survivor, C] using survivorLive
  have hpath_of_share : ∀ atom, atom ∈ C.packets[i].atoms →
      OrderedPathContraction.connectedByDeleted
        (Finset.range (n - 1) \ cutBoundaryCoordinates C survivor)
        k.val atom.val := by
    intro atom hatom
    have hshare : sharePacket C (k.val : ZMod n) atom :=
      ⟨C.packets[i], List.getElem_mem i.isLt, hvertex, hatom⟩
    have hpath := (sharePacket_iff_connectedByDeleted prePath visible survivor hsurvivor hn).mp hshare
    have hkcoord := coordinate_last_cut_eq_val (k.val : ZMod n)
    have hacoord := coordinate_last_cut_eq_val atom
    have hkval : ((k.val : ℕ) : ZMod n).val = k.val := ZMod.val_natCast_of_lt k.isLt
    simpa [C, survivor, hkcoord, hacoord, hkval] using hpath
  have hno_other : ∀ atom, atom ∈ C.packets[i].atoms →
      atom = (k.val : ZMod n) := by
    intro atom hatom
    by_contra hne
    have hatom_lt : atom.val < n := ZMod.val_lt atom
    have hval_ne : atom.val ≠ k.val := by
      intro hval
      have hval' : atom.val = ((k.val : ℕ) : ZMod n).val := by
        rw [ZMod.val_natCast_of_lt k.isLt]
        exact hval
      exact hne (ZMod.val_injective n hval')
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hmark : k.val - 1 ∈ cutBoundaryCoordinates C survivor := by
        rcases leftLive with hzero | hleft
        · omega
        · exact hleft
      have hconn := hpath_of_share atom hatom
      have hsegment : ∀ e, atom.val ≤ e → e < k.val →
          e ∈ Finset.range (n - 1) \ cutBoundaryCoordinates C survivor := by
        simpa only [OrderedPathContraction.connectedByDeleted,
          if_neg (not_le_of_gt hlt)] using hconn
      have hblocked := hsegment (k.val - 1) (by omega) (by omega)
      exact (Finset.mem_sdiff.mp hblocked).2 hmark
    · have hmark : k.val ∈ cutBoundaryCoordinates C survivor := by
        rcases rightLive with hlast | hright
        · omega
        · exact hright
      have hconn := hpath_of_share atom hatom
      have hsegment : ∀ e, k.val ≤ e → e < atom.val →
          e ∈ Finset.range (n - 1) \ cutBoundaryCoordinates C survivor := by
        have hle : k.val ≤ atom.val := by omega
        simpa only [OrderedPathContraction.connectedByDeleted, if_pos hle] using hconn
      have hblocked := hsegment k.val (by omega) (by omega)
      exact (Finset.mem_sdiff.mp hblocked).2 hmark
  ext atom
  constructor
  · intro hatom
    have heq := hno_other atom hatom
    simp [heq]
  · intro hatom
    have heq : atom = (k.val : ZMod n) := by simpa using hatom
    simpa [heq] using hvertex

/-- The actual ordered event record is determined by its two singleton
endpoint packets. The right parent is the positive cyclic successor packet. -/
theorem event_eq_singletonBoundary_of_endpoint_packets
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (edge : ZMod n) (i : Fin prePath.terminalCircle.rank)
    (leftSingleton : prePath.terminalCircle.packets[i].atoms = {edge})
    (rightSingleton : prePath.terminalCircle.packets[prePath.terminalCircle.nextIndex i].atoms =
      {edge + 1}) :
    prePath.terminalCircle.event i visible = singletonBoundaryRecord edge := by
  apply fusionRecord_ext
  · change (prePath.terminalCircle.frontAt i visible).left.atoms = {edge}
    rw [MarkedCircle.frontAt_left]
    exact leftSingleton
  · change (prePath.terminalCircle.frontAt i visible).right.atoms = {edge + 1}
    rw [MarkedCircle.frontAt_right]
    exact rightSingleton
  · change (prePath.terminalCircle.frontAt i visible).left.atoms ∪
      (prePath.terminalCircle.frontAt i visible).right.atoms = _
    rw [MarkedCircle.frontAt_left, MarkedCircle.frontAt_right]
    rw [leftSingleton, rightSingleton]
    rfl

/-- If an edge and its two adjacent cut boundaries are live immediately
before contraction, the actual XLVIII event has the ordered singleton
parents `({edge},{edge+1})`. -/
theorem event_eq_singletonBoundary_of_live_neighbors
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (hn : 2 ≤ n) (edge : Fin n) (edgeLt : edge.val < n - 1)
    (edgeLive : (edge.val : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (incomingLive : edge.val = 0 ∨
      (((edge.val - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries))
    (outgoingLive : edge.val + 1 = n - 1 ∨
      (((edge.val + 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries)) :
    prePath.terminalCircle.event
        (prePath.terminalCircle.boundaryEquiv.symm ⟨(edge.val : ZMod n), edgeLive⟩)
        visible = singletonBoundaryRecord (edge.val : ZMod n) := by
  let C := prePath.terminalCircle
  let e : ZMod n := (edge.val : ZMod n)
  let i := C.boundaryEquiv.symm ⟨e, edgeLive⟩
  have hi : C.packets[i].boundary = e := by
    exact congrArg Subtype.val (C.boundaryEquiv.apply_symm_apply ⟨e, edgeLive⟩)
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
    · exact Or.inr (cutBoundary_mem_of_live C hprev prevCoord)
  have rightMarks : edge.val = n - 1 ∨ edge.val ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    exact Or.inr (cutBoundary_mem_of_live C edgeLive edgeCoord)
  have hleftSingleton : C.packets[i].atoms = {e} := by
    have hvertex : (edge.val : ZMod n) ∈ prePath.terminalCircle.packets[i].atoms := by
      change e ∈ C.packets[i].atoms
      rw [← hi]
      exact C.packets[i].boundary_mem
    have hsingle := packet_atoms_eq_singleton_of_cut_neighbors prePath visible survivorLive hn
      edge leftMarks rightMarks (i := i) (by simpa [e] using hvertex)
    simpa [C, e] using hsingle
  have hinv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C :=
    prePath.terminalCircle_boundarySuccessorInvariant
      (MarkedCircle.boundarySuccessorInvariant_initial (singletonCircle n)) visible
  have hnextMember : e + 1 ∈ C.packets[C.nextIndex i].atoms := by
    have hout := hinv.outgoing i
    rw [hi, singleton_boundarySuccessor] at hout
    exact hout
  let nextAtom : Fin n := ⟨edge.val + 1, by omega⟩
  have nextEdgeCoord : coordinate ((n - 1 : ℕ) : ZMod n)
      ((nextAtom.val : ZMod n)) = nextAtom.val := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt nextAtom.isLt]
  have nextPrev : nextAtom.val = 0 ∨ nextAtom.val - 1 ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    right
    have hcoordEq : nextAtom.val - 1 = edge.val := by simp [nextAtom]
    rw [hcoordEq]
    exact cutBoundary_mem_of_live C edgeLive edgeCoord
  have nextOutLive : nextAtom.val = n - 1 ∨
      ((nextAtom.val : ZMod n) ∈ C.boundaries) := by
    rcases outgoingLive with hlast | hnext
    · exact Or.inl (by dsimp [nextAtom]; omega)
    · exact Or.inr (by simpa [nextAtom] using hnext)
  have nextRight : nextAtom.val = n - 1 ∨ nextAtom.val ∈
      cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) := by
    rcases nextOutLive with hlast | hnext
    · exact Or.inl hlast
    · exact Or.inr (cutBoundary_mem_of_live C hnext nextEdgeCoord)
  have hrightSingleton : C.packets[C.nextIndex i].atoms = {e + 1} := by
    have hnextMember' : (nextAtom.val : ZMod n) ∈
        prePath.terminalCircle.packets[C.nextIndex i].atoms := by
      simpa [C, e, nextAtom] using hnextMember
    have hsingle := packet_atoms_eq_singleton_of_cut_neighbors prePath visible
      survivorLive hn nextAtom nextPrev nextRight hnextMember'
    simpa [C, e, nextAtom] using hsingle
  exact event_eq_singletonBoundary_of_endpoint_packets prePath visible e i
    hleftSingleton hrightSingleton

/-- Filtering the actual event at a live-neighbor boundary returns its exact
ordered packet pair whenever the corresponding prefix fibres are nonempty. -/
theorem filtered_actual_singleton_event
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (hn : 2 ≤ n) (edge : Fin n) (edgeLt : edge.val < n - 1)
    (edgeLive : (edge.val : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (incomingLive : edge.val = 0 ∨
      (((edge.val - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries))
    (outgoingLive : edge.val + 1 = n - 1 ∨
      (((edge.val + 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries))
    (M : ZMod n → ZMod n) (left right : Finset (ZMod n))
    (hleft : sourceFiber M (edge.val : ZMod n) = left)
    (hright : sourceFiber M ((edge.val + 1 : ℕ) : ZMod n) = right)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    filteredRecord (sourceFiber M)
      (prePath.terminalCircle.event
        (prePath.terminalCircle.boundaryEquiv.symm
          ⟨(edge.val : ZMod n), edgeLive⟩) visible) =
      some ⟨left, right, left ∪ right⟩ := by
  rw [event_eq_singletonBoundary_of_live_neighbors prePath visible survivorLive hn edge
    edgeLt edgeLive incomingLive outgoingLive]
  exact filteredRecord_singletonBoundary M (edge.val : ZMod n)
    left right hleft (by simpa only [Nat.cast_add, Nat.cast_one] using hright)
    leftNonempty rightNonempty

/-- A live-neighbor singleton event is erased when either endpoint site has
empty prefix fibre. -/
theorem filtered_actual_singleton_event_eq_none_of_empty_fibre
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (hn : 2 ≤ n) (edge : Fin n) (edgeLt : edge.val < n - 1)
    (edgeLive : (edge.val : ZMod n) ∈ prePath.terminalCircle.boundaries)
    (incomingLive : edge.val = 0 ∨
      (((edge.val - 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries))
    (outgoingLive : edge.val + 1 = n - 1 ∨
      (((edge.val + 1 : ℕ) : ZMod n) ∈ prePath.terminalCircle.boundaries))
    (M : ZMod n → ZMod n) :
    sourceFiber M (edge.val : ZMod n) = ∅ ∨
      sourceFiber M ((edge.val + 1 : ℕ) : ZMod n) = ∅ →
    filteredRecord (sourceFiber M)
      (prePath.terminalCircle.event
        (prePath.terminalCircle.boundaryEquiv.symm
          ⟨(edge.val : ZMod n), edgeLive⟩) visible) = none := by
  intro hempty
  rw [event_eq_singletonBoundary_of_live_neighbors prePath visible survivorLive hn edge
    edgeLt edgeLive incomingLive outgoingLive]
  rcases hempty with hleft | hright
  · exact filteredRecord_singletonBoundary_eq_none_of_empty_left M _ hleft
  · exact filteredRecord_singletonBoundary_eq_none_of_empty_right M _
      (by simpa only [Nat.cast_add, Nat.cast_one] using hright)

/-- A selected coarse schedule record filters to the same ordered parent
fibres. This is the interface for the unique sentinel fusion. -/
theorem filtered_actual_coarse_event
    {d : ℕ} (prePath : Schedule (singletonCircle n) d)
    (visible : 2 ≤ prePath.terminalCircle.rank)
    (i : Fin prePath.terminalCircle.rank)
    (M : ZMod n → ZMod n) (leftSites rightSites left right : Finset (ZMod n))
    (hleft : (prePath.terminalCircle.event i visible).left = leftSites)
    (hright : (prePath.terminalCircle.event i visible).right = rightSites)
    (hleftFiber : expandBlock (sourceFiber M) leftSites = left)
    (hrightFiber : expandBlock (sourceFiber M) rightSites = right)
    (leftNonempty : left.Nonempty) (rightNonempty : right.Nonempty) :
    filteredRecord (sourceFiber M) (prePath.terminalCircle.event i visible) =
      some ⟨left, right, left ∪ right⟩ := by
  have hrecord : prePath.terminalCircle.event i visible =
      ⟨leftSites, rightSites, leftSites ∪ rightSites⟩ := by
    apply fusionRecord_ext
    · exact hleft
    · exact hright
    · rw [← hleft, ← hright]
      rfl
  rw [hrecord]
  exact filteredRecord_coarseRecord M leftSites rightSites left right
    hleftFiber hrightFiber leftNonempty rightNonempty

end ComposableWitnessGeometry.RankFourScheduleRecords

#print axioms ComposableWitnessGeometry.RankFourScheduleRecords.packet_atoms_eq_singleton_of_cut_neighbors
#print axioms ComposableWitnessGeometry.RankFourScheduleRecords.event_eq_singletonBoundary_of_live_neighbors
#print axioms ComposableWitnessGeometry.RankFourScheduleRecords.filtered_actual_singleton_event
#print axioms ComposableWitnessGeometry.RankFourScheduleRecords.filtered_actual_coarse_event
