import XLVRankBridge
import FusionLogEnumeration.SurvivorRecovery
import ComposableWitnessGeometry.SurvivorCut

/-!
# Survivor cuts for the frozen XLVIII contraction schedule

This adapter uses XLVIII's published singleton circle and record-only
contraction schedule. It identifies the unique boundary left by a complete
schedule and proves that the schedule deletes every ordinary edge of the
cut-open path exactly once.
-/

namespace ComposableWitnessGeometry.ActualSurvivorCut

open FusionLogEnumeration HistoryContextAlgebra

variable {n : ℕ} [NeZero n]

/-- The deletion labels of an XLVIII schedule, written in coordinates after
cutting at `survivor`. -/
def cutDeletionOrder {d : ℕ}
    (path : Schedule (singletonCircle n) d) (survivor : ZMod n) : List ℕ :=
  path.deletions.map (ComposableWitnessGeometry.SurvivorCut.coordinate survivor)

theorem singleton_packet_boundary (i : Fin (singletonCircle n).rank) :
    (singletonCircle n).packets[i].boundary = (i.val : ZMod n) := by
  have hi : i.val < n := by
    simpa [MarkedCircle.rank, singletonCircle] using i.isLt
  have hiList : i.val < (List.ofFn (singletonMarkedPacket (n := n))).length := by
    simpa using hi
  change ((List.ofFn (singletonMarkedPacket (n := n)))[i.val]'hiList).boundary = _
  rw [List.getElem_ofFn hiList]
  rfl

theorem finEquiv_symm_val (atom : ZMod n) :
    ((ZMod.finEquiv n).symm atom).val = atom.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n' => rfl

theorem singletonCircle_coversAll : (singletonCircle n).CoversAll := by
  intro atom
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n' =>
      let i : Fin (n' + 1) := (ZMod.finEquiv (n' + 1)).symm atom
      have hcast : (i.val : ZMod (n' + 1)) = atom := by
        apply ZMod.val_injective
        rw [ZMod.val_natCast_of_lt i.isLt, finEquiv_symm_val]
      refine ⟨singletonMarkedPacket i, ?_, ?_⟩
      · change singletonMarkedPacket i ∈ List.ofFn singletonMarkedPacket
        rw [List.mem_ofFn']
        exact ⟨i, rfl⟩
      · change atom ∈ {(i.val : ZMod (n' + 1))}
        simp [hcast]

theorem singleton_boundarySuccessor (atom : ZMod n) :
    (singletonCircle n).boundarySuccessor atom = atom + 1 := by
  let i : Fin (singletonCircle n).rank :=
    Fin.cast singletonCircle_rank.symm ((ZMod.finEquiv n).symm atom)
  have hiVal : i.val = atom.val := by
    simp [i, finEquiv_symm_val]
  have hboundary : (singletonCircle n).packets[i].boundary = atom := by
    apply ZMod.val_injective
    rw [singleton_packet_boundary, hiVal, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (ZMod.val_lt atom)
  have hrank : (singletonCircle n).rank = n := singletonCircle_rank
  have hmod : (i.val + 1) % (singletonCircle n).rank = (i.val + 1) % n :=
    congrArg (fun r : ℕ => (i.val + 1) % r) hrank
  calc
    (singletonCircle n).boundarySuccessor atom =
        (singletonCircle n).boundarySuccessor
          (singletonCircle n).packets[i].boundary := by rw [hboundary]
    _ = (singletonCircle n).packets[(singletonCircle n).nextIndex i].boundary :=
      MarkedCircle.boundarySuccessor_at _ _
    _ = (((i.val + 1) % (singletonCircle n).rank : ℕ) : ZMod n) := by
      rw [singleton_packet_boundary]
      rfl
    _ = (((i.val + 1) % n : ℕ) : ZMod n) := by
      exact congrArg (fun k : ℕ => (k : ZMod n)) hmod
    _ = (i.val + 1 : ZMod n) := by
      calc
        (((i.val + 1) % n : ℕ) : ZMod n) =
            ((i.val + 1 : ℕ) : ZMod n) := ZMod.natCast_mod _ _
        _ = (i.val : ZMod n) + 1 := by simp
    _ = atom + 1 := by rw [hiVal, ZMod.natCast_zmod_val]

/-- A complete singleton-circle schedule leaves exactly one original
boundary. -/
theorem exists_terminal_survivor
    (path : Schedule (singletonCircle n) (n - 1)) :
    ∃ survivor : ZMod n, path.terminalCircle.boundaries = {survivor} := by
  have hcard : path.terminalCircle.boundaries.card = 1 := by
    rw [MarkedCircle.card_boundaries]
    have hrank := path.terminalCircle_rank
    rw [singletonCircle_rank] at hrank
    have hnz : n ≠ 0 := NeZero.ne n
    omega
  exact Finset.card_eq_one.mp hcard

/-- The boundary remaining at the end of a schedule is absent from its
deletion list. -/
theorem terminal_survivor_not_deleted
    (path : Schedule (singletonCircle n) (n - 1))
    {survivor : ZMod n}
    (hsurvivor : path.terminalCircle.boundaries = {survivor}) :
    survivor ∉ path.deletions.toFinset := by
  have hmem : survivor ∈ path.terminalCircle.boundaries := by
    rw [hsurvivor]
    simp
  rw [path.terminalCircle_boundaries_eq_survivors] at hmem
  exact (Finset.mem_sdiff.mp hmem).2

theorem cutDeletionOrder_nodup
    {d : ℕ} (path : Schedule (singletonCircle n) d) (survivor : ZMod n) :
    (cutDeletionOrder path survivor).Nodup := by
  unfold cutDeletionOrder
  exact List.Nodup.map
    (ComposableWitnessGeometry.SurvivorCut.coordinate_injective survivor)
    path.deletions_nodup

theorem cutDeletionOrder_edges_lt
    (path : Schedule (singletonCircle n) (n - 1))
    {survivor : ZMod n}
    (hsurvivor : path.terminalCircle.boundaries = {survivor})
    (hn : 2 ≤ n) :
    ∀ edge ∈ cutDeletionOrder path survivor, edge < n - 1 := by
  intro edge hedge
  obtain ⟨originalEdge, hdeleted, rfl⟩ := List.mem_map.mp hedge
  have hnot : originalEdge ≠ survivor := by
    intro hEq
    subst originalEdge
    exact terminal_survivor_not_deleted path hsurvivor
      (List.mem_toFinset.mpr hdeleted)
  have hsurvivorCoord :=
    ComposableWitnessGeometry.SurvivorCut.coordinate_survivor_edge survivor hn
  have hcoord :
      ComposableWitnessGeometry.SurvivorCut.coordinate survivor originalEdge ≠ n - 1 := by
    intro hEq
    apply hnot
    apply ComposableWitnessGeometry.SurvivorCut.coordinate_injective survivor
    exact hEq.trans hsurvivorCoord.symm
  have hrange :=
    ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor originalEdge
  omega

/-- After cutting at its survivor, a complete XLVIII schedule deletes every
ordinary edge of the resulting linear path exactly once. -/
theorem cutDeletionOrder_toFinset_eq_range
    (path : Schedule (singletonCircle n) (n - 1))
    {survivor : ZMod n}
    (hsurvivor : path.terminalCircle.boundaries = {survivor})
    (hn : 2 ≤ n) :
    (cutDeletionOrder path survivor).toFinset = Finset.range (n - 1) := by
  let order := cutDeletionOrder path survivor
  have hnodup : order.Nodup := cutDeletionOrder_nodup path survivor
  have hlength : order.length = n - 1 := by
    simp [order, cutDeletionOrder, path.deletions_length]
  have hsubset : order.toFinset ⊆ Finset.range (n - 1) := by
    intro edge hedge
    rw [Finset.mem_range]
    exact cutDeletionOrder_edges_lt path hsurvivor hn edge
      (List.mem_toFinset.mp hedge)
  have hcard : order.toFinset.card = n - 1 := by
    rw [List.toFinset_card_of_nodup hnodup, hlength]
  apply Finset.eq_of_subset_of_card_le hsubset
  rw [Finset.card_range, hcard]

/-- The survivor supplied by the terminal circle gives the required full path
edge order. -/
theorem exists_complete_survivor_cut_order
    (path : Schedule (singletonCircle n) (n - 1)) (hn : 2 ≤ n) :
    ∃ survivor : ZMod n,
      path.terminalCircle.boundaries = {survivor} ∧
      (cutDeletionOrder path survivor).toFinset = Finset.range (n - 1) := by
  obtain ⟨survivor, hsurvivor⟩ := exists_terminal_survivor path
  exact ⟨survivor, hsurvivor,
    cutDeletionOrder_toFinset_eq_range path hsurvivor hn⟩

/-- Two source labels belong to the same current packet. -/
def sharePacket (C : MarkedCircle (ZMod n)) (a b : ZMod n) : Prop :=
  ∃ p ∈ C.packets, a ∈ p.atoms ∧ b ∈ p.atoms

/-- Current packet boundary coordinates after cutting at `survivor`. -/
def cutBoundaryCoordinates (C : MarkedCircle (ZMod n))
    (survivor : ZMod n) : Finset ℕ :=
  C.boundaries.image (ComposableWitnessGeometry.SurvivorCut.coordinate survivor)

theorem mem_cutBoundaryCoordinates_iff
    (C : MarkedCircle (ZMod n)) (survivor : ZMod n)
    {i : ℕ} (hi : i < n) :
    i ∈ cutBoundaryCoordinates C survivor ↔
      ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor i ∈ C.boundaries := by
  unfold cutBoundaryCoordinates
  constructor
  · intro h
    obtain ⟨a, ha, hcoord⟩ := Finset.mem_image.mp h
    have hvertex :
        ComposableWitnessGeometry.SurvivorCut.coordinate survivor
          (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor i) = i :=
      ComposableWitnessGeometry.SurvivorCut.coordinate_vertexAtCut survivor hi
    have heq := ComposableWitnessGeometry.SurvivorCut.coordinate_injective
      survivor (hcoord.trans hvertex.symm)
    simpa [heq] using ha
  · intro hiBoundary
    apply Finset.mem_image.mpr
    exact ⟨ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor i,
      hiBoundary,
      ComposableWitnessGeometry.SurvivorCut.coordinate_vertexAtCut survivor hi⟩

omit [NeZero n] in
theorem sharePacket_refl (C : MarkedCircle (ZMod n))
    (covers : C.CoversAll) (a : ZMod n) : sharePacket C a a := by
  obtain ⟨p, hp, ha⟩ := covers a
  exact ⟨p, hp, ha, ha⟩

omit [NeZero n] in
theorem sharePacket_symm (C : MarkedCircle (ZMod n)) {a b : ZMod n}
    (h : sharePacket C a b) : sharePacket C b a := by
  rcases h with ⟨p, hp, ha, hb⟩
  exact ⟨p, hp, hb, ha⟩

omit [NeZero n] in
theorem sharePacket_trans (C : MarkedCircle (ZMod n)) {a b c : ZMod n}
    (hab : sharePacket C a b) (hbc : sharePacket C b c) :
    sharePacket C a c := by
  rcases hab with ⟨p, hp, ha, hb⟩
  rcases hbc with ⟨q, hq, hbq, hc⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
  let iFin : Fin C.rank := ⟨i, by simpa [MarkedCircle.rank] using hi⟩
  let jFin : Fin C.rank := ⟨j, by simpa [MarkedCircle.rank] using hj⟩
  have hindex : iFin = jFin := by
    by_contra hne
    exact (Finset.disjoint_left.mp (C.packet_disjoint hne)) hb hbq
  have hvalue : i = j := congrArg Fin.val hindex
  subst j
  exact ⟨C.packets[i], List.getElem_mem hi, ha, hc⟩

omit [NeZero n] in
theorem sharePacket_boundaries_eq
    (C : MarkedCircle (ZMod n)) {a b : ZMod n}
    (ha : a ∈ C.boundaries) (hb : b ∈ C.boundaries)
    (hshare : sharePacket C a b) : a = b := by
  obtain ⟨ia, hia⟩ := C.boundaryEquiv.surjective ⟨a, ha⟩
  obtain ⟨ib, hib⟩ := C.boundaryEquiv.surjective ⟨b, hb⟩
  have hboundarya : C.packets[ia].boundary = a := congrArg Subtype.val hia
  have hboundaryb : C.packets[ib].boundary = b := congrArg Subtype.val hib
  rcases hshare with ⟨p, hp, hpa, hpb⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
  let jFin : Fin C.rank := ⟨j, by simpa [MarkedCircle.rank] using hj⟩
  have hjia : jFin = ia := by
    by_contra hne
    exact (Finset.disjoint_left.mp (C.packet_disjoint hne)) hpa
      (hboundarya ▸ C.packets[ia].boundary_mem)
  have hjib : jFin = ib := by
    by_contra hne
    exact (Finset.disjoint_left.mp (C.packet_disjoint hne)) hpb
      (hboundaryb ▸ C.packets[ib].boundary_mem)
  have hiaib : ia = ib := hjia.symm.trans hjib
  calc
    a = C.packets[ia].boundary := hboundarya.symm
    _ = C.packets[ib].boundary := congrArg (fun k : Fin C.rank => C.packets[k].boundary) hiaib
    _ = b := hboundaryb

theorem singleton_boundary_mem (atom : ZMod n) :
    atom ∈ (singletonCircle n).boundaries := by
  let i : Fin (singletonCircle n).rank :=
    Fin.cast singletonCircle_rank.symm ((ZMod.finEquiv n).symm atom)
  have hiVal : i.val = atom.val := by simp [i, finEquiv_symm_val]
  have hboundary : (singletonCircle n).packets[i].boundary = atom := by
    apply ZMod.val_injective
    rw [singleton_packet_boundary, hiVal, ZMod.val_natCast]
    exact Nat.mod_eq_of_lt (ZMod.val_lt atom)
  rw [MarkedCircle.boundaries]
  apply List.mem_toFinset.mpr
  apply List.mem_map.mpr
  exact ⟨(singletonCircle n).packets[i], List.getElem_mem i.isLt, hboundary⟩

omit [NeZero n] in
/-- Under XLVIII's boundary-successor invariant, the source successor stays
in the same packet exactly away from a current packet boundary. -/
theorem sharePacket_successor_iff_not_boundary
    (C : MarkedCircle (ZMod n)) (labels : Finset (ZMod n))
    (next : ZMod n → ZMod n)
    (inv : MarkedCircle.BoundarySuccessorInvariant labels next C)
    (visible : 2 ≤ C.rank) (covers : C.CoversAll)
    (a : ZMod n) (ha : a ∈ labels) :
    sharePacket C a (next a) ↔ a ∉ C.boundaries := by
  constructor
  · rintro ⟨p, hp, hleft, hright⟩ hboundary
    obtain ⟨i, hi⟩ := C.boundaryEquiv.surjective ⟨a, hboundary⟩
    have hlabel : C.packets[i].boundary = a := congrArg Subtype.val hi
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    let jFin : Fin C.rank := ⟨j, by simpa [MarkedCircle.rank] using hj⟩
    have hji : jFin = i := by
      by_contra hne
      exact (Finset.disjoint_left.mp (C.packet_disjoint hne)) hleft
        (hlabel ▸ C.packets[i].boundary_mem)
    have hrightOwner : next a ∈ C.packets[i].atoms := by
      have hrightJ : next a ∈ C.packets[jFin].atoms := by
        simpa [jFin] using hright
      have hAtoms : C.packets[jFin].atoms = C.packets[i].atoms :=
        congrArg (fun k : Fin C.rank => C.packets[k].atoms) hji
      rw [hAtoms] at hrightJ
      exact hrightJ
    have hout : next a ∈ C.packets[C.nextIndex i].atoms := by
      simpa only [hlabel] using inv.outgoing i
    exact (Finset.disjoint_left.mp
      (C.packet_disjoint (C.nextIndex_ne visible i).symm)) hrightOwner hout
  · intro hnot
    obtain ⟨p, hp, hleft⟩ := covers a
    have hne : a ≠ p.boundary := by
      intro heq
      apply hnot
      rw [MarkedCircle.boundaries]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, heq.symm⟩)
    exact ⟨p, hp, hleft, inv.internal p hp a ha hleft hne⟩

/-- At any visible stage of an actual singleton-circle schedule, adjacent
source atoms share a packet exactly when their boundary has already been
deleted by the schedule. -/
theorem terminal_successor_share_iff_deleted
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (visible : 2 ≤ path.terminalCircle.rank) (a : ZMod n)
    (ha : a ∈ (singletonCircle n).boundaries) :
    sharePacket path.terminalCircle a (a + 1) ↔
      a ∈ path.deletions.toFinset := by
  let C := singletonCircle n
  have inv : MarkedCircle.BoundarySuccessorInvariant C.boundaries
      C.boundarySuccessor path.terminalCircle :=
    path.terminalCircle_boundarySuccessorInvariant
      (MarkedCircle.boundarySuccessorInvariant_initial C) visible
  have hlocal := sharePacket_successor_iff_not_boundary path.terminalCircle
    C.boundaries C.boundarySuccessor inv visible
    (path.terminalCircle_coversAll singletonCircle_coversAll)
    a ha
  have hlocal' : sharePacket path.terminalCircle a
      ((singletonCircle n).boundarySuccessor a) ↔
        a ∉ path.terminalCircle.boundaries := by
    simpa [C] using hlocal
  rw [singleton_boundarySuccessor a] at hlocal'
  have hsurvivors := path.terminalCircle_boundaries_eq_survivors
  rw [hlocal', hsurvivors]
  simp [ha]

/-- For any visible circle satisfying the singleton successor invariant,
packet membership is connectivity through the ordinary path edges that are
not current packet boundaries. -/
theorem sharePacket_iff_connectedByCutBoundaries
    (C : MarkedCircle (ZMod n))
    (visible : 2 ≤ C.rank)
    (survivor : ZMod n) (hsurvivor : survivor ∈ C.boundaries)
    (hn : 2 ≤ n)
    (inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C)
    (covers : C.CoversAll) {u v : ZMod n} :
    sharePacket C u v ↔
      ComposableWitnessGeometry.OrderedPathContraction.connectedByDeleted
        (Finset.range (n - 1) \ cutBoundaryCoordinates C survivor)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor u)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor v) := by
  let marks := cutBoundaryCoordinates C survivor
  let same : ℕ → ℕ → Prop := fun i j =>
    sharePacket C
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor i)
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor j)
  have htop : n - 1 ∈ marks := by
    rw [mem_cutBoundaryCoordinates_iff C survivor (by omega)]
    rw [ComposableWitnessGeometry.SurvivorCut.vertexAtCut_last_eq_survivor survivor hn]
    exact hsurvivor
  have hlocal : ∀ k, k < n - 1 → (same k (k + 1) ↔ k ∉ marks) := by
    intro k hk
    have hvertex :=
      ComposableWitnessGeometry.SurvivorCut.coordinate_vertexAtCut survivor (by omega : k < n)
    have hlabel_mem :
        ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k ∈
          (singletonCircle n).boundaries := singleton_boundary_mem _
    have hcurrent_iff :
        ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k ∈ C.boundaries ↔
          k ∈ marks := by
      exact (mem_cutBoundaryCoordinates_iff C survivor (by omega)).symm
    have hlocal := sharePacket_successor_iff_not_boundary C
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor inv
      visible covers (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k)
      hlabel_mem
    change sharePacket C
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k)
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor (k + 1)) ↔
        k ∉ marks
    rw [ComposableWitnessGeometry.SurvivorCut.vertexAtCut_succ]
    have hlocal' : sharePacket C
        (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k)
        ((singletonCircle n).boundarySuccessor
          (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k)) ↔
        (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor k) ∉ C.boundaries := by
      simpa using hlocal
    rw [singleton_boundarySuccessor] at hlocal'
    exact hlocal'.trans (not_congr hcurrent_iff)
  have hseparate : ∀ i j, i < n → j < n → i ∈ marks → j ∈ marks →
      same i j → i = j := by
    intro i j hi hj himark hjmark hshare
    have hboundary_i := (mem_cutBoundaryCoordinates_iff C survivor hi).mp himark
    have hboundary_j := (mem_cutBoundaryCoordinates_iff C survivor hj).mp hjmark
    have heq := sharePacket_boundaries_eq C hboundary_i hboundary_j hshare
    have hcoord_i := ComposableWitnessGeometry.SurvivorCut.coordinate_vertexAtCut survivor hi
    have hcoord_j := ComposableWitnessGeometry.SurvivorCut.coordinate_vertexAtCut survivor hj
    have := congrArg (ComposableWitnessGeometry.SurvivorCut.coordinate survivor) heq
    simpa [same, hcoord_i, hcoord_j] using this
  have hsame_indices := ComposableWitnessGeometry.SurvivorCut.sameClass_iff_firstMarkedEdge_eq
    marks same
    (fun i hi => sharePacket_refl C
      covers _)
    (fun i j hi hj hij => sharePacket_symm C hij)
    (fun i j k hi hj hk hij hjk => sharePacket_trans C hij hjk)
    hlocal hseparate htop
    (i := ComposableWitnessGeometry.SurvivorCut.coordinate survivor u)
    (j := ComposableWitnessGeometry.SurvivorCut.coordinate survivor v)
    (ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor u)
    (ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor v)
  have hcoord_u_lt := ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor u
  have hcoord_v_lt := ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor v
  have hconnected_indices := ComposableWitnessGeometry.SurvivorCut.connectedByDeleted_iff_firstMarkedEdge_eq
    marks htop (i := ComposableWitnessGeometry.SurvivorCut.coordinate survivor u)
    (j := ComposableWitnessGeometry.SurvivorCut.coordinate survivor v)
    hcoord_u_lt hcoord_v_lt
  have hactual_indices :
      sharePacket C u v ↔
        same (ComposableWitnessGeometry.SurvivorCut.coordinate survivor u)
          (ComposableWitnessGeometry.SurvivorCut.coordinate survivor v) := by
    change sharePacket C u v ↔ sharePacket C
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor u))
      (ComposableWitnessGeometry.SurvivorCut.vertexAtCut survivor
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor v))
    rw [ComposableWitnessGeometry.SurvivorCut.vertexAtCut_coordinate,
      ComposableWitnessGeometry.SurvivorCut.vertexAtCut_coordinate]
  exact hactual_indices.trans (hsame_indices.trans hconnected_indices.symm)

/-- A schedule-specific form of the path-component theorem. This wrapper is
useful when the current circle is presented as the endpoint of an actual
singleton-seed schedule. -/
theorem sharePacket_iff_connectedByDeleted
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (visible : 2 ≤ path.terminalCircle.rank)
    (survivor : ZMod n) (hsurvivor : survivor ∈ path.terminalCircle.boundaries)
    (hn : 2 ≤ n) {u v : ZMod n} :
    sharePacket path.terminalCircle u v ↔
      ComposableWitnessGeometry.OrderedPathContraction.connectedByDeleted
        (Finset.range (n - 1) \ cutBoundaryCoordinates path.terminalCircle survivor)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor u)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor v) := by
  let C := path.terminalCircle
  have inv : MarkedCircle.BoundarySuccessorInvariant
      (singletonCircle n).boundaries (singletonCircle n).boundarySuccessor C :=
    path.terminalCircle_boundarySuccessorInvariant
      (MarkedCircle.boundarySuccessorInvariant_initial (singletonCircle n)) visible
  have covers : C.CoversAll := path.terminalCircle_coversAll singletonCircle_coversAll
  exact sharePacket_iff_connectedByCutBoundaries C visible survivor hsurvivor hn inv covers

/-- For an actual visible schedule, two atoms share a packet exactly when the
first surviving packet-boundary coordinate to their right is the same. -/
theorem sharePacket_iff_firstSurvivingCutBoundary_eq
    {d : ℕ} (path : Schedule (singletonCircle n) d)
    (visible : 2 ≤ path.terminalCircle.rank)
    (survivor : ZMod n) (hsurvivor : survivor ∈ path.terminalCircle.boundaries)
    (hn : 2 ≤ n) {u v : ZMod n} :
    sharePacket path.terminalCircle u v ↔
      ComposableWitnessGeometry.SurvivorCut.firstMarkedEdge
        (cutBoundaryCoordinates path.terminalCircle survivor)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor u) =
      ComposableWitnessGeometry.SurvivorCut.firstMarkedEdge
        (cutBoundaryCoordinates path.terminalCircle survivor)
        (ComposableWitnessGeometry.SurvivorCut.coordinate survivor v) := by
  exact (sharePacket_iff_connectedByDeleted path visible survivor hsurvivor hn).trans
    (ComposableWitnessGeometry.SurvivorCut.connectedByDeleted_iff_firstMarkedEdge_eq
      (cutBoundaryCoordinates path.terminalCircle survivor)
      (by
        rw [mem_cutBoundaryCoordinates_iff _ _ (by omega)]
        rw [ComposableWitnessGeometry.SurvivorCut.vertexAtCut_last_eq_survivor survivor hn]
        exact hsurvivor)
      (ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor u)
      (ComposableWitnessGeometry.SurvivorCut.coordinate_range survivor v))

#print axioms exists_terminal_survivor
#print axioms terminal_survivor_not_deleted
#print axioms cutDeletionOrder_toFinset_eq_range
#print axioms exists_complete_survivor_cut_order
#print axioms sharePacket_successor_iff_not_boundary
#print axioms terminal_successor_share_iff_deleted
#print axioms sharePacket_iff_connectedByCutBoundaries
#print axioms sharePacket_iff_connectedByDeleted
#print axioms sharePacket_iff_firstSurvivingCutBoundary_eq

end ComposableWitnessGeometry.ActualSurvivorCut
