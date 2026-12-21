import ActualGrid.FixedVariablePhase

/-!
# Pullback of the selected sentinel event

At the selected sentinel, all ordinary cuts to its left have disappeared,
the sentinel itself remains, and the right marked pair has already fused.
The survivor-cut component theorem then identifies the two ordered parent
fibres without reconstructing the full filtered log.
-/

namespace ComposableWitnessGeometry.RankFourSentinelPullback

open FusionLogEnumeration HistoryContextAlgebra RegisteredAbsorptionChains
  FusionLogInterpretation
  ComposableWitnessGeometry.ActualSurvivorCut
  ComposableWitnessGeometry.CurrentCircleEvents
  ComposableWitnessGeometry.SurvivorCut

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
private theorem share_member_of_specific_packet
    (C : MarkedCircle (ZMod n)) {i : Fin C.rank} {x y : ZMod n}
    (hx : x ∈ C.packets[i].atoms) (hshare : sharePacket C x y) :
    y ∈ C.packets[i].atoms := by
  rcases hshare with ⟨packet, hpacket, hxPacket, hyPacket⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hpacket
  let jFin : Fin C.rank := ⟨j, by simpa [MarkedCircle.rank] using hj⟩
  have hji : jFin = i := by
    by_contra hne
    exact (Finset.disjoint_left.mp (C.packet_disjoint hne)) hxPacket hx
  have hAtoms : C.packets[jFin].atoms = C.packets[i].atoms :=
    congrArg (fun q : Fin C.rank => C.packets[q].atoms) hji
  have hyPacket' : y ∈ C.packets[jFin].atoms := by simpa [jFin] using hyPacket
  rw [hAtoms] at hyPacket'
  exact hyPacket'

private theorem cut_mark_mem_iff
    (C : MarkedCircle (ZMod n)) (edge : ℕ) (edgeLt : edge < n) :
    edge ∈ cutBoundaryCoordinates C ((n - 1 : ℕ) : ZMod n) ↔
      (edge : ZMod n) ∈ C.boundaries := by
  rw [mem_cutBoundaryCoordinates_iff C _ edgeLt]
  have hvertex : vertexAtCut ((n - 1 : ℕ) : ZMod n) edge = (edge : ZMod n) := by
    apply coordinate_injective ((n - 1 : ℕ) : ZMod n)
    rw [coordinate_vertexAtCut _ edgeLt, coordinate_last_cut_eq_val]
    exact (ZMod.val_natCast_of_lt edgeLt).symm
  rw [hvertex]

private theorem share_packet_with_cutpoint
    (C : MarkedCircle (ZMod n)) (visible : 2 ≤ C.rank)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll) (hn : 2 ≤ n)
    (k vertex : Fin n) (hvk : vertex.val ≤ k.val)
    (lowerDeleted : ∀ edge, edge < k.val →
      (edge : ZMod n) ∉ C.boundaries) :
    sharePacket C (vertex.val : ZMod n) (k.val : ZMod n) := by
  let survivor : ZMod n := (n - 1 : ℕ)
  let marks := cutBoundaryCoordinates C survivor
  have hsurvivor : survivor ∈ C.boundaries := by simpa [survivor] using survivorLive
  have hconnected :
      OrderedPathContraction.connectedByDeleted
        (Finset.range (n - 1) \ marks) vertex.val k.val := by
    rw [OrderedPathContraction.connectedByDeleted, if_pos hvk]
    intro edge hleft hright
    have hedgeLt : edge < n - 1 := by omega
    have hnotBoundary := lowerDeleted edge (by omega)
    have hnotMark : edge ∉ marks := by
      intro hmark
      exact hnotBoundary ((cut_mark_mem_iff C edge (by omega)).mp hmark)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr hedgeLt, hnotMark⟩
  have hvertexCoord :
      coordinate survivor (vertex.val : ZMod n) = vertex.val := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt vertex.isLt]
  have hkCoord : coordinate survivor (k.val : ZMod n) = k.val := by
    rw [coordinate_last_cut_eq_val, ZMod.val_natCast_of_lt k.isLt]
  apply (sharePacket_iff_connectedByCutBoundaries C visible survivor hsurvivor
    hn inv covers).2
  simpa [hvertexCoord, hkCoord] using hconnected

/-- The selected sentinel's actual ordered parents pull back to the unions of
the two marked variable pairs. The hypotheses name the precise state just
before deleting the sentinel. -/
theorem selected_sentinel_filtered_record
    (C : MarkedCircle (ZMod n)) (visible : 2 ≤ C.rank) (hn : 4 ≤ n)
    (survivorLive : ((n - 1 : ℕ) : ZMod n) ∈ C.boundaries)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll)
    (a b k : Fin n)
    (a_before_b : a.val + 1 < b.val)
    (sentinel_eq : k.val + 1 = b.val)
    (_sentinel_ordinary : k.val < n - 1)
    (right_pair_in_range : b.val + 1 < n)
    (sentinelLive : (k.val : ZMod n) ∈ C.boundaries)
    (lowerDeleted : ∀ edge, edge < k.val →
      (edge : ZMod n) ∉ C.boundaries)
    (rightPairDeleted : (b.val : ZMod n) ∉ C.boundaries)
    (M : ZMod n → ZMod n)
    (leftFibresNonempty :
      (sourceFiber M (a.val : ZMod n) ∪
        sourceFiber M ((a.val + 1 : ℕ) : ZMod n)).Nonempty)
    (rightFibresNonempty :
      (sourceFiber M (b.val : ZMod n) ∪
        sourceFiber M ((b.val + 1 : ℕ) : ZMod n)).Nonempty)
    (image_four_sites : ∀ atom,
      M atom = (a.val : ZMod n) ∨
      M atom = ((a.val + 1 : ℕ) : ZMod n) ∨
      M atom = (b.val : ZMod n) ∨
      M atom = ((b.val + 1 : ℕ) : ZMod n)) :
    filteredRecord (sourceFiber M)
      (C.event (C.boundaryEquiv.symm ⟨(k.val : ZMod n), sentinelLive⟩) visible) =
      some ⟨sourceFiber M (a.val : ZMod n) ∪
              sourceFiber M ((a.val + 1 : ℕ) : ZMod n),
            sourceFiber M (b.val : ZMod n) ∪
              sourceFiber M ((b.val + 1 : ℕ) : ZMod n),
            (sourceFiber M (a.val : ZMod n) ∪
              sourceFiber M ((a.val + 1 : ℕ) : ZMod n)) ∪
            (sourceFiber M (b.val : ZMod n) ∪
              sourceFiber M ((b.val + 1 : ℕ) : ZMod n))⟩ := by
  let kSite : ZMod n := (k.val : ZMod n)
  let aSite : ZMod n := (a.val : ZMod n)
  let aNext : Fin n := ⟨a.val + 1, by omega⟩
  let aNextSite : ZMod n := (aNext.val : ZMod n)
  let bSite : ZMod n := (b.val : ZMod n)
  let bNext : Fin n := ⟨b.val + 1, by omega⟩
  let bNextSite : ZMod n := (bNext.val : ZMod n)
  have haNextSite_eq : aNextSite = aSite + 1 := by
    simp [aNextSite, aNext, aSite, Nat.cast_add]
  have hbNextSite_eq : bNextSite = bSite + 1 := by
    simp [bNextSite, bNext, bSite, Nat.cast_add]
  let i := C.boundaryEquiv.symm ⟨kSite, sentinelLive⟩
  have hindex : C.packets[i].boundary = kSite :=
    congrArg Subtype.val (C.boundaryEquiv.apply_symm_apply ⟨kSite, sentinelLive⟩)
  have hleftMember : kSite ∈ C.packets[i].atoms := by
    rw [← hindex]
    exact C.packets[i].boundary_mem
  have hshareA := share_packet_with_cutpoint C visible survivorLive inv covers
    (by omega) k a (by omega) lowerDeleted
  have haNextVal : aNext.val = a.val + 1 := rfl
  have haNextLe : aNext.val ≤ k.val := by omega
  have hshareANext := share_packet_with_cutpoint C visible survivorLive inv covers
    (by omega) k aNext (by change a.val + 1 ≤ k.val; omega)
      lowerDeleted
  have hsiteA : aSite ∈ C.packets[i].atoms := by
    apply share_member_of_specific_packet C hleftMember
    exact sharePacket_symm C hshareA
  have hsiteANext : aNextSite ∈ C.packets[i].atoms := by
    apply share_member_of_specific_packet C hleftMember
    have htmp := sharePacket_symm C hshareANext
    change sharePacket C kSite aNextSite at htmp
    exact htmp
  have hrightB : bSite ∈ C.packets[C.nextIndex i].atoms := by
    have hout := inv.outgoing i
    rw [hindex, singleton_boundarySuccessor] at hout
    have hknext : kSite + 1 = bSite := by
      simpa [kSite, bSite, Nat.cast_add] using
        congrArg (fun value : ℕ => (value : ZMod n)) sentinel_eq
    simpa [hknext, bSite] using hout
  have hshareB : sharePacket C bSite bNextSite := by
    have hshare := (sharePacket_successor_iff_not_boundary C
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor inv
      visible covers bSite (ActualSurvivorCut.singleton_boundary_mem bSite)).2
      rightPairDeleted
    have hsuc := singleton_boundarySuccessor bSite
    rw [hsuc] at hshare
    simpa [hbNextSite_eq] using hshare
  have hrightBNext : bNextSite ∈ C.packets[C.nextIndex i].atoms :=
    share_member_of_specific_packet C hrightB hshareB
  have hdisjoint : Disjoint C.packets[i].atoms C.packets[C.nextIndex i].atoms :=
    C.packet_disjoint (C.nextIndex_ne visible i).symm
  have hsiteB_not_left : bSite ∉ C.packets[i].atoms := by
    intro h
    exact (Finset.disjoint_left.mp hdisjoint) h hrightB
  have hsiteBNext_not_left : bNextSite ∉ C.packets[i].atoms := by
    intro h
    exact (Finset.disjoint_left.mp hdisjoint) h hrightBNext
  have hsiteA_not_right : aSite ∉ C.packets[C.nextIndex i].atoms := by
    intro h
    exact (Finset.disjoint_left.mp hdisjoint.symm) h hsiteA
  have hsiteANext_not_right : aNextSite ∉ C.packets[C.nextIndex i].atoms := by
    intro h
    exact (Finset.disjoint_left.mp hdisjoint.symm) h hsiteANext
  have hleftSites : (C.event i visible).left = C.packets[i].atoms :=
    MarkedCircle.event_left C i visible
  have hrightSites : (C.event i visible).right = C.packets[C.nextIndex i].atoms := by
    change (C.frontAt i visible).right.atoms = _
    rw [MarkedCircle.frontAt_right]
  have hleftFiber : expandBlock (sourceFiber M) (C.event i visible).left =
      sourceFiber M aSite ∪ sourceFiber M aNextSite := by
    rw [hleftSites]
    ext atom
    rw [HistoryContextAlgebra.mem_expandBlock_sourceFiber,
      Finset.mem_union, RegisteredAbsorptionChains.mem_sourceFiber,
      RegisteredAbsorptionChains.mem_sourceFiber]
    constructor
    · intro hatom
      rcases image_four_sites atom with hA | hANext | hB | hBNext
      · exact Or.inl hA
      · exact Or.inr hANext
      · have hbad := hatom
        rw [hB] at hbad
        exact (hsiteB_not_left (by simpa [bSite] using hbad)).elim
      · have hbad := hatom
        rw [hBNext] at hbad
        exact (hsiteBNext_not_left (by simpa [hbNextSite_eq] using hbad)).elim
    · rintro (hA | hANext)
      · rw [hA]
        exact hsiteA
      · rw [hANext]
        exact hsiteANext
  have hrightFiber : expandBlock (sourceFiber M) (C.event i visible).right =
      sourceFiber M bSite ∪ sourceFiber M bNextSite := by
    rw [hrightSites]
    ext atom
    rw [HistoryContextAlgebra.mem_expandBlock_sourceFiber,
      Finset.mem_union, RegisteredAbsorptionChains.mem_sourceFiber,
      RegisteredAbsorptionChains.mem_sourceFiber]
    constructor
    · intro hatom
      rcases image_four_sites atom with hA | hANext | hB | hBNext
      · have hbad := hatom
        rw [hA] at hbad
        exact (hsiteA_not_right (by simpa [aSite] using hbad)).elim
      · have hbad := hatom
        rw [hANext] at hbad
        exact (hsiteANext_not_right (by simpa [haNextSite_eq] using hbad)).elim
      · exact Or.inl hB
      · exact Or.inr hBNext
    · rintro (hB | hBNext)
      · rw [hB]
        exact hrightB
      · rw [hBNext]
        exact hrightBNext
  have hleftNonempty : (sourceFiber M aSite ∪ sourceFiber M aNextSite).Nonempty := by
    simpa [aSite, aNextSite, aNext] using leftFibresNonempty
  have hrightNonempty : (sourceFiber M bSite ∪ sourceFiber M bNextSite).Nonempty := by
    simpa [bSite, bNextSite, bNext] using rightFibresNonempty
  change filteredRecord (sourceFiber M) (C.event i visible) = _
  have hrecord : C.event i visible =
      ⟨(C.event i visible).left, (C.event i visible).right,
        (C.event i visible).left ∪ (C.event i visible).right⟩ := by
    unfold MarkedCircle.event
    rfl
  rw [hrecord]
  simpa [i, kSite, aSite, aNextSite, aNext, bSite, bNextSite, bNext,
    haNextSite_eq, hbNextSite_eq] using
    RankFourFiltering.filteredRecord_coarseRecord M
      (C.event i visible).left (C.event i visible).right
      (sourceFiber M aSite ∪ sourceFiber M aNextSite)
      (sourceFiber M bSite ∪ sourceFiber M bNextSite)
      hleftFiber hrightFiber hleftNonempty hrightNonempty

end ComposableWitnessGeometry.RankFourSentinelPullback

#print axioms ComposableWitnessGeometry.RankFourSentinelPullback.selected_sentinel_filtered_record
