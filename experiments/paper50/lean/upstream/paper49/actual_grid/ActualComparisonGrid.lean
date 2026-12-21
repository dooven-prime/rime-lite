import FusionLogCompression.M3Placement
import RegisteredAbsorptionChains.CyclicOrderAdmission
import QuotientCounting
import Mathlib.Analysis.InnerProductSpace.Basic

/-! The actual comparison grid, over the frozen XLVIII source interface. -/

namespace WitnessGeometry.ActualComparisonGrid

open RegisteredAbsorptionChains FusionLogCompression FusionLogReplay
open FusionLogInterpretation HistoryContextAlgebra
open scoped BigOperators

noncomputable section

variable {n k : ℕ} [NeZero n] [NeZero k]
variable {α : Type*} [Fintype α] [DecidableEq α]

def siteCast (p : Fin n) : ZMod n := (p.val : ZMod n)

omit [NeZero n] in
@[simp] theorem siteCast_val (p : Fin n) : (siteCast p).val = p.val :=
  ZMod.val_natCast_of_lt p.isLt

omit [NeZero n] in
theorem siteCast_injective : Function.Injective (siteCast (n := n)) :=
  fun _ _ eq => Fin.ext (by simpa only [siteCast_val] using congrArg ZMod.val eq)

def occupied (f : α → Fin n) : Finset (Fin n) := Finset.univ.image f

def occupiedAt (f : α → Fin n) (a : α) : occupied f :=
  ⟨f a, Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩⟩

def fiber (f : α → Fin n) (q : ZMod n) : Finset α :=
  Finset.univ.filter fun a => siteCast (f a) = q

omit [NeZero n] [DecidableEq α] in
@[simp] theorem mem_fiber (f : α → Fin n) (q : ZMod n) (a : α) :
    a ∈ fiber f q ↔ siteCast (f a) = q := by simp [fiber]

def fiberPlacement (f : α → Fin n) : Placement n (Finset α) :=
  fun q => normalizePacket (fiber f q)

omit [NeZero n] in
theorem fiberPlacement_at (f : α → Fin n) (a : α) :
    fiberPlacement f (siteCast (f a)) = some (fiber f (siteCast (f a))) := by
  have h : (fiber f (siteCast (f a))).Nonempty := ⟨a, by simp⟩
  simp [fiberPlacement, normalizePacket, h.ne_empty]

omit [Fintype α] [DecidableEq α] in
private theorem positivelyOrdered_of_strictVal (R : LegalNamedPlacement n k α)
    (h : ∀ i j : ZMod k, i.val < j.val → (R.position i).val < (R.position j).val) :
    R.PositivelyOrdered := by
  have hbase (j : ZMod k) : (R.position 0).val ≤ (R.position j).val := by
    by_cases hj : j = 0
    · simp [hj]
    · have hpos : 0 < j.val := Nat.pos_of_ne_zero (fun e => hj (ZMod.val_injective k (by simpa using e)))
      exact le_of_lt (h 0 j (by simpa using hpos))
  intro j hj
  unfold LegalNamedPlacement.offset
  rw [if_pos hj, ZMod.val_sub (hbase _)]
  by_cases hj' : j + 1 < k
  · rw [if_pos hj', ZMod.val_sub (hbase _)]
    have hs : (R.position (j : ZMod k)).val < (R.position ((j + 1 : ℕ) : ZMod k)).val :=
      h _ _ (by rw [ZMod.val_natCast_of_lt hj, ZMod.val_natCast_of_lt hj']; omega)
    have h0 := hbase (j : ZMod k)
    omega
  · rw [if_neg hj']
    have hb := ZMod.val_lt (R.position (j : ZMod k))
    omega

private def indexedSite (f : α → Fin n) (e : Fin k ≃o occupied f) (i : ZMod k) : Fin n :=
  (e ⟨i.val, ZMod.val_lt i⟩).val

omit [NeZero n] [DecidableEq α] in
private theorem indexedSite_strict (f : α → Fin n) (e : Fin k ≃o occupied f)
    (i j : ZMod k) (h : i.val < j.val) : indexedSite f e i < indexedSite f e j :=
  e.strictMono h

omit [NeZero n] [DecidableEq α] in
private theorem indexedSite_injective (f : α → Fin n) (e : Fin k ≃o occupied f) :
    Function.Injective (indexedSite f e) := by
  intro i j h
  have h' := e.injective (Subtype.ext h)
  exact ZMod.val_injective k (congrArg Fin.val h')

omit [NeZero n] [DecidableEq α] in
private theorem indexedSite_surj (f : α → Fin n) (e : Fin k ≃o occupied f) (a : α) :
    ∃ i, indexedSite f e i = f a := by
  let i := e.symm (occupiedAt f a)
  refine ⟨(i.val : ZMod k), ?_⟩
  unfold indexedSite
  simp only [ZMod.val_natCast_of_lt i.isLt]
  exact congrArg Subtype.val (e.apply_symm_apply (occupiedAt f a))

/-- A sorted enumeration of the occupied sites gives the positive cyclic
naming required by XLV. The wrap from the last site is handled by admission. -/
def namedFromSorted (f : α → Fin n) (e : Fin k ≃o occupied f) :
    NamedCyclicPlacement n k α := by
  let R : LegalNamedPlacement n k α :=
    { placed := fiberPlacement f
      position := siteCast ∘ indexedSite f e
      block := fun i => fiber f (siteCast (indexedSite f e i))
      position_injective := siteCast_injective.comp (indexedSite_injective f e)
      placed_at := by
        intro i
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e ⟨i.val, ZMod.val_lt i⟩).property
        have h := fiberPlacement_at f a
        simpa only [ha, Function.comp_apply, indexedSite] using h
      only_named := by
        intro q hq
        have hne : (fiber f q).Nonempty := Finset.nonempty_iff_ne_empty.mpr fun he =>
          hq (by simp [fiberPlacement, normalizePacket, he])
        obtain ⟨a, ha⟩ := hne
        obtain ⟨i, hi⟩ := indexedSite_surj f e a
        exact ⟨i, (congrArg siteCast hi).trans ((mem_fiber f q a).mp ha)⟩
      block_nonempty := by
        intro i
        obtain ⟨a, _, ha⟩ := Finset.mem_image.mp (e ⟨i.val, ZMod.val_lt i⟩).property
        exact ⟨a, by simp only [mem_fiber, indexedSite, ha]⟩
      block_disjoint := by
        intro i j h
        rw [Finset.disjoint_left]
        intro a hi hj
        have eq := ((mem_fiber _ _ _).mp hi).symm.trans ((mem_fiber _ _ _).mp hj)
        exact h (indexedSite_injective f e (siteCast_injective eq))
      atom_covered := by
        intro a
        obtain ⟨i, hi⟩ := indexedSite_surj f e a
        exact ⟨i, by simp [hi]⟩ }
  exact R.admit (positivelyOrdered_of_strictVal R (by
    intro i j h
    change (siteCast (indexedSite f e i)).val < (siteCast (indexedSite f e j)).val
    rw [siteCast_val, siteCast_val]
    exact indexedSite_strict f e i j h))

theorem namedFromSorted_placed (f : α → Fin n) (e : Fin k ≃o occupied f) :
    (namedFromSorted f e).placed = fiberPlacement f := rfl

theorem namedFromSorted_block (f : α → Fin n) (e : Fin k ≃o occupied f) (i : ZMod k) :
    (namedFromSorted f e).block i = fiber f (siteCast (indexedSite f e i)) := rfl

/-- The comparison contract retains ties as well as the order of distinct
occupied sites, so there is one physical packet per tie class. -/
def SameComparisons (f g : α → Fin n) : Prop :=
  ∀ a b, f a < f b ↔ g a < g b

omit [NeZero n] [Fintype α] [DecidableEq α] in
theorem SameComparisons.eq_iff {f g : α → Fin n} (h : SameComparisons f g) (a b : α) :
    f a = f b ↔ g a = g b := by
  have eq (p q : Fin n) : p = q ↔ ¬ p < q ∧ ¬ q < p := by omega
  rw [eq (f a) (f b), eq (g a) (g b), h a b, h b a]

private def pickAtom (f : α → Fin n) (q : occupied f) : α :=
  Classical.choose (Finset.mem_image.mp q.property)

omit [NeZero n] [DecidableEq α] in
private theorem pickAtom_eq (f : α → Fin n) (q : occupied f) : f (pickAtom f q) = q :=
  (Classical.choose_spec (Finset.mem_image.mp q.property)).2

private def occupiedTransport {f g : α → Fin n} (h : SameComparisons f g) :
    occupied f ≃o occupied g where
  toEquiv := Equiv.ofBijective (fun q => occupiedAt g (pickAtom f q)) (by
    constructor
    · intro p q eq
      apply Subtype.ext
      have hab := (h.eq_iff (pickAtom f p) (pickAtom f q)).mpr (congrArg Subtype.val eq)
      rwa [pickAtom_eq f p, pickAtom_eq f q] at hab
    · intro q
      obtain ⟨a, _, ha⟩ := Finset.mem_image.mp q.property
      refine ⟨occupiedAt f a, Subtype.ext ?_⟩
      exact ((h.eq_iff _ _).mp (pickAtom_eq f (occupiedAt f a))).trans ha)
  map_rel_iff' := by
    intro p q
    change g (pickAtom f p) ≤ g (pickAtom f q) ↔ p.val ≤ q.val
    rw [← pickAtom_eq f p, ← pickAtom_eq f q, ← not_lt, ← not_lt, h _ _]

omit [NeZero n] [DecidableEq α] in
private theorem occupiedTransport_fiber {f g : α → Fin n} (h : SameComparisons f g)
    (e : Fin k ≃o occupied f) (i : ZMod k) (a : α) :
    f a = indexedSite f e i ↔ g a = indexedSite g (e.trans (occupiedTransport h)) i := by
  let q := e ⟨i.val, ZMod.val_lt i⟩
  change f a = q.val ↔ g a = g (pickAtom f q)
  rw [← pickAtom_eq f q]
  exact h.eq_iff _ _

theorem route_of_sameComparisons [Nonempty α] {f g : α → Fin n}
    (h : SameComparisons f g) (hn : 3 ≤ n)
    (F : Finset α) (s : Execution n α) (hs : s.placed = fiberPlacement f) :
    ∃ w : Word, FusionFree F s w ∧ (run F s w).placed = fiberPlacement g := by
  let m := (occupied f).card
  have hm : m ≠ 0 := by
    obtain ⟨a⟩ := ‹Nonempty α›
    exact Finset.card_ne_zero.mpr ⟨f a, (occupiedAt f a).property⟩
  let _ : NeZero m := ⟨hm⟩
  let e : Fin m ≃o occupied f := (occupied f).orderIsoOfFin rfl
  let p := namedFromSorted f e
  let q := namedFromSorted g (e.trans (occupiedTransport h))
  have hb : p.block = q.block := by
    funext i
    ext a
    simp only [p, q, namedFromSorted_block, mem_fiber, siteCast_injective.eq_iff]
    exact occupiedTransport_fiber h e i a
  obtain ⟨w, hfree, hend, _⟩ := sameOrderPlacement_short F s p q hn hs hb
  exact ⟨w, hfree, congrArg Execution.placed hend⟩

abbrev Grid (r : ℕ) := Fin r → Fin 4

def gridSite (room : 4 * k ≤ n) (x : Grid k) (i : Fin k) : Fin n :=
  ⟨4 * i.val + (x i).val, by have := i.isLt; have := (x i).isLt; omega⟩

omit [NeZero n] [NeZero k] in
theorem gridSite_lt_of_index_lt (room : 4 * k ≤ n) (x y : Grid k)
    {i j : Fin k} (h : i < j) : gridSite room x i < gridSite room y j := by
  change 4 * i.val + (x i).val < 4 * j.val + (y j).val
  have := (x i).isLt
  have := (y j).isLt
  have : i.val < j.val := h
  omega

omit [NeZero n] [NeZero k] in
@[simp] theorem gridSite_lt_same (room : 4 * k ≤ n) (x y : Grid k) (i : Fin k) :
    gridSite room x i < gridSite room y i ↔ x i < y i := by
  change 4 * i.val + (x i).val < 4 * i.val + (y i).val ↔ (x i).val < (y i).val
  omega

def comparison (x y : Grid k) (i : Fin k) : Ordering := compare (x i) (y i)

def comparisonEntry (o : Ordering) (a b : Fin 4) : ℝ := if compare a b = o then 1 else 0

omit [NeZero k] in
theorem prod_comparisonEntry (x y : Grid k) (o : Fin k → Ordering) :
    (∏ i, comparisonEntry (o i) (x i) (y i)) = if comparison x y = o then 1 else 0 := by
  by_cases h : comparison x y = o
  · subst o
    simp [comparisonEntry, comparison]
  · rw [if_neg h]
    obtain ⟨i, hi⟩ : ∃ i, comparison x y i ≠ o i := by simpa [funext_iff] using h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def taggedSite (room : 4 * k ≤ n) (label : α → Fin k) (x y : Grid k) :
    α × Bool → Fin n := fun a => gridSite room (if a.2 then y else x) (label a.1)

omit [NeZero n] [NeZero k] [Fintype α] [DecidableEq α] in
theorem taggedSite_sameComparisons (room : 4 * k ≤ n) (label : α → Fin k)
    {x y x' y' : Grid k} (h : comparison x y = comparison x' y') :
    SameComparisons (taggedSite room label x y) (taggedSite room label x' y') := by
  intro a b
  rcases lt_trichotomy (label a.1) (label b.1) with hab | hab | hab
  · exact iff_of_true (gridSite_lt_of_index_lt room _ _ hab) (gridSite_lt_of_index_lt room _ _ hab)
  · have hc := congrFun h (label b.1)
    unfold comparison at hc
    simp only [taggedSite, hab, gridSite_lt_same]
    cases a.2 <;> cases b.2 <;> simp only [Bool.false_eq_true, if_false, if_true]
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
    · rw [← compare_lt_iff_lt, ← compare_lt_iff_lt, hc]
    · rw [← compare_gt_iff_gt, ← compare_gt_iff_gt, hc]
    · exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  · exact iff_of_false (not_lt_of_gt (gridSite_lt_of_index_lt room _ _ hab))
      (not_lt_of_gt (gridSite_lt_of_index_lt room _ _ hab))

def selectCopy (b : Bool) (a : α × Bool) : Finset α :=
  if a.2 = b then {a.1} else ∅

omit [NeZero n] in
theorem expandBlock_fiber_selectCopy (f : α × Bool → Fin n) (b : Bool) (q : ZMod n) :
    expandBlock (selectCopy b) (fiber f q) = fiber (fun a => f (a, b)) q := by
  ext a
  simp only [expandBlock, Finset.mem_biUnion, mem_fiber]
  constructor
  · rintro ⟨⟨c, i⟩, hq, hc⟩
    by_cases hi : i = b
    · subst i
      have he : a = c := by simpa [selectCopy] using hc
      rwa [he]
    · simp [selectCopy, hi] at hc
  · intro ha
    exact ⟨(a, b), ha, by simp [selectCopy]⟩

omit [NeZero n] in
theorem filteredPlacement_fiber_selectCopy (f : α × Bool → Fin n) (b : Bool) :
    filteredPlacement (selectCopy b) (fiberPlacement f) =
      fiberPlacement (fun a => f (a, b)) := by
  funext q
  unfold filteredPlacement fiberPlacement
  by_cases h : fiber f q = ∅
  · have he := expandBlock_fiber_selectCopy f b q
    rw [h] at he
    simp [normalizePacket, expandBlock, h, ← he]
  · simp [normalizePacket, h, expandBlock_fiber_selectCopy]

omit [Fintype α] in
theorem silent_descent {γ : Type*} [DecidableEq γ] (labels : γ → Finset α)
    (G : Finset γ) (F : Finset α) (source : Execution n γ) (actual : Execution n α)
    (same : actual.placed = filteredPlacement labels source.placed) (w : Word)
    (hfree : FusionFree G source w) :
    FusionFree F actual w ∧
      (run F actual w).placed = filteredPlacement labels (run G source w).placed := by
  refine ⟨?_, run_placement_filtered labels G F source actual same w⟩
  rw [← eventTrace_eq_nil_iff, eventTrace_filtered labels G F source actual same w,
      (eventTrace_eq_nil_iff G source w).mpr hfree]
  rfl

omit [NeZero k] in
/-- The routed object is an auxiliary tagged placement. It need not be an
actual singleton-seed history. Its two projections execute the same word. -/
theorem common_silent_grid_route [Nonempty α] (room : 4 * k ≤ n) (label : α → Fin k)
    (hn : 3 ≤ n) {x y x' y' : Grid k} (hc : comparison x y = comparison x' y')
    (F : Finset α) (a b : Execution n α)
    (ha : a.placed = fiberPlacement (gridSite room x ∘ label))
    (hb : b.placed = fiberPlacement (gridSite room y ∘ label)) :
    ∃ w : Word, FusionFree F a w ∧ FusionFree F b w ∧
      (run F a w).placed = fiberPlacement (gridSite room x' ∘ label) ∧
      (run F b w).placed = fiberPlacement (gridSite room y' ∘ label) := by
  let s : Execution n (α × Bool) := ⟨fiberPlacement (taggedSite room label x y), none, []⟩
  obtain ⟨w, hw, hend⟩ := route_of_sameComparisons
    (taggedSite_sameComparisons room label hc) hn ∅ s rfl
  obtain ⟨hfa, hea⟩ := silent_descent (selectCopy false) ∅ F s a
    (by rw [ha]; simp [s, filteredPlacement_fiber_selectCopy, taggedSite, Function.comp_def]) w hw
  obtain ⟨hfb, heb⟩ := silent_descent (selectCopy true) ∅ F s b
    (by rw [hb]; simp [s, filteredPlacement_fiber_selectCopy, taggedSite, Function.comp_def]) w hw
  refine ⟨w, hfa, hfb, ?_, ?_⟩
  · simpa [hend, filteredPlacement_fiber_selectCopy, taggedSite, Function.comp_def] using hea
  · simpa [hend, filteredPlacement_fiber_selectCopy, taggedSite, Function.comp_def] using heb

def packetName (base : NamedCyclicPlacement n k α) (a : α) : ZMod k :=
  Classical.choose (base.atom_covered a)

omit [Fintype α] [DecidableEq α] in
theorem packetName_mem (base : NamedCyclicPlacement n k α) (a : α) :
    a ∈ base.block (packetName base a) := Classical.choose_spec (base.atom_covered a)

omit [Fintype α] [DecidableEq α] in
theorem packetName_eq_iff (base : NamedCyclicPlacement n k α) (a : α) (i : ZMod k) :
    packetName base a = i ↔ a ∈ base.block i := by
  constructor
  · rintro rfl
    exact packetName_mem base a
  · intro hi
    by_contra h
    exact Finset.disjoint_left.mp (base.block_disjoint _ _ h) (packetName_mem base a) hi

def nameIndex (i : ZMod k) : Fin k := ⟨i.val, ZMod.val_lt i⟩

theorem nameIndex_injective : Function.Injective (nameIndex (k := k)) :=
  fun _ _ h => ZMod.val_injective k (congrArg Fin.val h)

def gridLabel (base : NamedCyclicPlacement n k α) (a : α) : Fin k :=
  nameIndex (packetName base a)

omit [Fintype α] [DecidableEq α] in
theorem gridLabel_surjective (base : NamedCyclicPlacement n k α) :
    Function.Surjective (gridLabel base) := by
  intro i
  obtain ⟨a, ha⟩ := base.block_nonempty (i.val : ZMod k)
  refine ⟨a, ?_⟩
  rw [gridLabel, (packetName_eq_iff base a _).mpr ha]
  exact Fin.ext (ZMod.val_natCast_of_lt i.isLt)

omit [NeZero n] [NeZero k] in
theorem strict_gridSite (room : 4 * k ≤ n) (x : Grid k) :
    StrictMono (gridSite room x) := fun _ _ h => gridSite_lt_of_index_lt room x x h

/-- Relocate the named blocks to an increasing list of sites in their
positive cyclic order. -/
def namedAtSites (base : NamedCyclicPlacement n k α) (site : Fin k → Fin n)
    (hsite : StrictMono site) :
    NamedCyclicPlacement n k α := by
  let f := site ∘ gridLabel base
  let q := siteCast ∘ site ∘ nameIndex
  have hblock (i : ZMod k) : fiber f (q i) = base.block i := by
    ext a
    simp only [mem_fiber, f, q, Function.comp_apply, siteCast_injective.eq_iff,
      hsite.injective.eq_iff, gridLabel, nameIndex_injective.eq_iff,
      packetName_eq_iff]
  let R : LegalNamedPlacement n k α :=
    { placed := fiberPlacement f
      position := q
      block := base.block
      position_injective := siteCast_injective.comp
        (hsite.injective.comp nameIndex_injective)
      placed_at := fun i => by
        simp [fiberPlacement, normalizePacket, hblock, (base.block_nonempty i).ne_empty]
      only_named := by
        intro p hp
        have he : fiber f p ≠ ∅ := fun e => hp (by simp [fiberPlacement, normalizePacket, e])
        obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr he
        exact ⟨packetName base a, (mem_fiber f p a).mp ha⟩
      block_nonempty := base.block_nonempty
      block_disjoint := base.block_disjoint
      atom_covered := base.atom_covered }
  exact R.admit (positivelyOrdered_of_strictVal R (by
    intro i j h
    change (q i).val < (q j).val
    simp only [q, Function.comp_apply, siteCast_val]
    exact hsite (show nameIndex i < nameIndex j from h)))

def namedGrid (base : NamedCyclicPlacement n k α) (room : 4 * k ≤ n) (x : Grid k) :
    NamedCyclicPlacement n k α :=
  namedAtSites base (gridSite room x) (strict_gridSite room x)

theorem seed_route_to_sites (F : Finset α) (start : Execution n α)
    (base : NamedCyclicPlacement n k α) (hs : start.placed = base.placed)
    (site : Fin k → Fin n) (hsite : StrictMono site) (hn : 3 ≤ n) :
    ∃ w : Word, FusionFree F start w ∧
      (run F start w).placed = fiberPlacement (site ∘ gridLabel base) := by
  obtain ⟨w, hw, hend, _⟩ := sameOrderPlacement_short F start base
    (namedAtSites base site hsite) hn hs rfl
  exact ⟨w, hw, congrArg Execution.placed hend⟩

theorem seed_route_to_grid (F : Finset α) (start : Execution n α)
    (base : NamedCyclicPlacement n k α) (hs : start.placed = base.placed)
    (room : 4 * k ≤ n) (x : Grid k) (hn : 3 ≤ n) :
    ∃ w : Word, FusionFree F start w ∧
      (run F start w).placed = fiberPlacement (gridSite room x ∘ gridLabel base) :=
  seed_route_to_sites F start base hs (gridSite room x) (strict_gridSite room x) hn

theorem fiberPlacement_eq_placementOfMap (f : ZMod n → Fin n) :
    fiberPlacement f = placementOfMap (siteCast ∘ f) := by
  funext q
  have he : fiber f q = sourceFiber (siteCast ∘ f) q := by
    ext a
    rw [mem_fiber, mem_sourceFiber]
    rfl
  by_cases h : (sourceFiber (siteCast ∘ f) q).Nonempty
  · simp [fiberPlacement, normalizePacket, he, placementOfMap, h, h.ne_empty]
  · simp [fiberPlacement, normalizePacket, he, placementOfMap, Finset.not_nonempty_iff_eq_empty.mp h]

theorem placementOfMap_injective : Function.Injective (placementOfMap (n := n)) := by
  intro f g hg
  exact map_eq_of_placement_eq f g (congrFun hg)

def actualWord (F : Finset (ZMod n)) (w : Word) : ActualMinimalSummary F :=
  ⟨minimize (summarize F w), w, rfl⟩

theorem same_actual_of_placed_log (F : Finset (ZMod n)) {u v : Word} (hn : 2 ≤ n)
    (hp : (run F (singletonExecution n) u).placed = (run F (singletonExecution n) v).placed)
    (hh : (summarize F u).history = (summarize F v).history) :
    actualWord F u = actualWord F v := by
  apply Subtype.ext
  change minimize (summarize F u) = minimize (summarize F v)
  rw [minimize_eq_iff]
  rw [summarize_placed F u hn, summarize_placed F v hn] at hp
  exact ⟨hh, Or.inl (placementOfMap_injective hp)⟩

theorem append_history_silent (F : Finset (ZMod n)) (u v : Word)
    (h : FusionFree F (run F (singletonExecution n) u) v) :
    (summarize F (u ++ v)).history = (summarize F u).history := by
  simp [summarize, eventTrace_append, (eventTrace_eq_nil_iff _ _ _).mpr h]

/-- Each grid point comes with an actual singleton-seed representative,
its literal placement, and the same complete ordered log. -/
structure ActualGrid (F : Finset (ZMod n)) (room : 4 * k ≤ n)
    (label : ZMod n → Fin k) (L : Log n) where
  word : Grid k → Word
  placed : ∀ x, (run F (singletonExecution n) (word x)).placed =
    fiberPlacement (gridSite room x ∘ label)
  history : ∀ x, (summarize F (word x)).history = L

def gridFromSeed (F : Finset (ZMod n)) (u : Word)
    (base : NamedCyclicPlacement n k (ZMod n))
    (hs : (run F (singletonExecution n) u).placed = base.placed)
    (room : 4 * k ≤ n) (hn : 3 ≤ n) :
    ActualGrid F room (gridLabel base) (summarize F u).history := by
  let h := fun x => seed_route_to_grid F _ base hs room x hn
  refine ⟨fun x => u ++ Classical.choose (h x), ?_, ?_⟩
  · intro x
    rw [run_append]
    exact (Classical.choose_spec (h x)).2
  · intro x
    exact append_history_silent F u _ (Classical.choose_spec (h x)).1

/-- The ranked source is supplied by the frozen XLV/XLVIII existence and
counting interface; no admissibility hypothesis on a guessed history. -/
theorem exists_ranked_seed (F : Finset (ZMod n)) (hn : 3 ≤ n) (hk : k ≤ n) :
    ∃ (w : Word) (base : NamedCyclicPlacement n k (ZMod n)),
      (run F (singletonExecution n) w).placed = base.placed := by
  have hpos := NeZero.pos k
  have hcnt := card_actualRawSlice F k hn hpos hk
  have hc : 0 < Nat.card (ActualRawSlice F (n - k)) := by
    rw [hcnt]
    exact Nat.mul_pos (Nat.div_pos (Nat.factorial_le hk) (Nat.factorial_pos _))
      (Nat.mul_pos hpos (Nat.choose_pos hk))
  obtain ⟨⟨a, ha, w, hw⟩⟩ : Nonempty (ActualRawSlice F (n - k)) := (Nat.card_pos_iff.mp hc).1
  have hl : (summarize F w).history.length = n - k := by rwa [hw]
  have hr := actual_summary_rank_add_length F w hn
  have hrank : summaryRank (summarize F w) = k := by omega
  let P := (run F (singletonExecution n) w).placed
  have hP : SourceOrdered P := run_ordered F (singletonExecution n) w (by omega)
    singletonExecution_ordered
  have hcard : (placedBlocks P).card = k := by
    rw [← packetSet_eq_placedBlocks P hP]
    change packetRank P = k
    dsimp [P]
    rw [summarize_placed F w (by omega), packetRank_placementOfMap]
    exact hrank
  let _ : NeZero (placedBlocks P).card := ⟨by rw [hcard]; exact NeZero.ne k⟩
  obtain ⟨base, _, hb, _, _⟩ := admit_same_oriented_block_cycle P P
    (sourceOrdered_same_blocks_admit P P hP hP rfl)
  have transport {r s : ℕ} [NeZero r] [NeZero s] (e : r = s)
      (B : NamedCyclicPlacement n r (ZMod n)) :
      ∃ B' : NamedCyclicPlacement n s (ZMod n), B'.placed = B.placed := by
    subst s
    exact ⟨B, rfl⟩
  obtain ⟨target, ht⟩ := transport hcard base
  exact ⟨w, target, hb.symm.trans ht.symm⟩

namespace ActualGrid

variable {F : Finset (ZMod n)} {room : 4 * k ≤ n} {label : ZMod n → Fin k} {L : Log n}

def state (G : ActualGrid F room label L) (x : Grid k) : ActualMinimalSummary F :=
  actualWord F (G.word x)

omit [NeZero k] in
theorem summary_position (G : ActualGrid F room label L) (hn : 2 ≤ n) (x : Grid k) :
    (summarize F (G.word x)).position = siteCast ∘ gridSite room x ∘ label := by
  have h := G.placed x
  rw [summarize_placed F _ hn, fiberPlacement_eq_placementOfMap] at h
  exact placementOfMap_injective h

theorem state_injective (G : ActualGrid F room label L) (hn : 2 ≤ n) (hk : 2 ≤ k)
    (surj : Function.Surjective label) : Function.Injective G.state := by
  intro x y h
  have hmin := (minimize_eq_iff _ _).mp (congrArg Subtype.val h)
  have hnconst : ¬ IsConstant (summarize F (G.word x)).position := by
    intro hc
    obtain ⟨a, ha⟩ := surj ⟨0, by omega⟩
    obtain ⟨b, hb⟩ := surj ⟨1, by omega⟩
    have hab := hc a b
    simp only [summary_position G hn, Function.comp_apply, siteCast_injective.eq_iff,
      (strict_gridSite room x).injective.eq_iff, ha, hb] at hab
    exact (show (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ by simp [Fin.ext_iff]) hab
  obtain he | hc := hmin.2
  · funext i
    obtain ⟨a, ha⟩ := surj i
    have e := congrFun he a
    simp only [summary_position G hn, Function.comp_apply, ha, siteCast_injective.eq_iff] at e
    have ev := congrArg Fin.val e
    change 4 * i.val + (x i).val = 4 * i.val + (y i).val at ev
    exact Fin.ext (Nat.add_left_cancel ev)
  · exact (hnconst hc.1).elim

omit [NeZero k] in
theorem common_word (G : ActualGrid F room label L) (hn : 3 ≤ n)
    {x y x' y' : Grid k} (hc : comparison x y = comparison x' y') :
    ∃ w, FusionFree F (run F (singletonExecution n) (G.word x)) w ∧
      FusionFree F (run F (singletonExecution n) (G.word y)) w ∧
      actualWord F (G.word x ++ w) = G.state x' ∧ actualWord F (G.word y ++ w) = G.state y' := by
  obtain ⟨w, hfx, hfy, hx, hy⟩ := common_silent_grid_route room label hn hc F
    _ _ (G.placed x) (G.placed y)
  refine ⟨w, hfx, hfy, ?_, ?_⟩
  · exact same_actual_of_placed_log F (by omega)
      (by rw [run_append, hx, G.placed x'])
      (by rw [append_history_silent F _ _ hfx, G.history x, G.history x'])
  · exact same_actual_of_placed_log F (by omega)
      (by rw [run_append, hy, G.placed y'])
      (by rw [append_history_silent F _ _ hfy, G.history y, G.history y'])

variable {V : Type*} [PseudoMetricSpace V]

/-- The right-letter nonexpansion contract, stated on representatives of the
actual quotient so no unproved auxiliary right action is introduced. -/
def RightNonexpansive (F : Finset (ZMod n)) (E : ActualMinimalSummary F → V) : Prop :=
  ∀ u v a, dist (E (actualWord F (u ++ [a]))) (E (actualWord F (v ++ [a]))) ≤
    dist (E (actualWord F u)) (E (actualWord F v))

theorem right_word_nonexpansive (E : ActualMinimalSummary F → V) (he : RightNonexpansive F E)
    (u v w : Word) :
    dist (E (actualWord F (u ++ w))) (E (actualWord F (v ++ w))) ≤
      dist (E (actualWord F u)) (E (actualWord F v)) := by
  induction w generalizing u v with
  | nil => simp
  | cons a w ih =>
    simpa only [List.append_assoc, List.singleton_append] using
      (ih (u ++ [a]) (v ++ [a])).trans (he u v a)

omit [NeZero k] in
/-- Both directions are actual words on the same two placements. Neither
word is assumed to invert the other's letters on arbitrary states. -/
theorem distance_eq_of_comparison (G : ActualGrid F room label L) (hn : 3 ≤ n)
    (E : ActualMinimalSummary F → V) (he : RightNonexpansive F E)
    {x y x' y' : Grid k} (hc : comparison x y = comparison x' y') :
    dist (E (G.state x)) (E (G.state y)) = dist (E (G.state x')) (E (G.state y')) := by
  have one_way {a b c d : Grid k} (h : comparison a b = comparison c d) :
      dist (E (G.state c)) (E (G.state d)) ≤ dist (E (G.state a)) (E (G.state b)) := by
    obtain ⟨w, _, _, hw₁, hw₂⟩ := G.common_word hn h
    have h := right_word_nonexpansive E he (G.word a) (G.word b) w
    rwa [hw₁, hw₂] at h
  exact le_antisymm (one_way hc.symm) (one_way hc)

omit [NeZero k] in
/-- The uncentered squared-distance matrix is a sum of tensor products of
the three comparison indicators. No spectral or rank hypothesis is needed. -/
theorem squared_distance_tensor_expansion (G : ActualGrid F room label L) (hn : 3 ≤ n)
    (E : ActualMinimalSummary F → V) (he : RightNonexpansive F E) :
    ∃ c : (Fin k → Ordering) → ℝ, ∀ x y : Grid k,
      dist (E (G.state x)) (E (G.state y)) ^ 2 =
        ∑ o, c o * ∏ i, comparisonEntry (o i) (x i) (y i) := by
  let S : Grid k × Grid k → Fin k → Ordering := fun p => comparison p.1 p.2
  let D : Grid k × Grid k → ℝ := fun p => dist (E (G.state p.1)) (E (G.state p.2)) ^ 2
  have hd : D.FactorsThrough S := by
    intro p q h
    exact congrArg (fun z : ℝ => z ^ 2) (G.distance_eq_of_comparison hn E he h)
  let c := Function.extend S D (fun _ => 0)
  refine ⟨c, fun x y => ?_⟩
  have hc : c (comparison x y) = dist (E (G.state x)) (E (G.state y)) ^ 2 :=
    hd.extend_apply (fun _ => 0) (x, y)
  simp_rw [prod_comparisonEntry, mul_ite, mul_one, mul_zero]
  simpa only [Finset.sum_ite_eq, Finset.mem_univ, if_true] using hc.symm

theorem terminal_fixed (F : Finset (ZMod n)) (u w : Word) (hn : 2 ≤ n)
    (hc : IsConstant (summarize F u).position) : actualWord F (u ++ w) = actualWord F u := by
  apply Subtype.ext
  change minimize (summarize F (u ++ w)) = minimize (summarize F u)
  rw [minimize_eq_iff]
  refine ⟨suffix_history_of_constant F u w hn hc, Or.inr ⟨?_, hc⟩⟩
  intro a b
  rw [summarize_append F u w hn]
  exact congrArg (summarize F w).position (hc a b)

omit [NeZero k] in
theorem distance_to_terminal_eq (G : ActualGrid F room label L) (hn : 3 ≤ n)
    (E : ActualMinimalSummary F → V) (he : RightNonexpansive F E)
    (x y : Grid k) (u : Word) (hu : IsConstant (summarize F u).position) :
    dist (E (G.state x)) (E (actualWord F u)) = dist (E (G.state y)) (E (actualWord F u)) := by
  have image_le (a b : Grid k) :
      dist (E (G.state b)) (E (actualWord F u)) ≤ dist (E (G.state a)) (E (actualWord F u)) := by
    have hcmp : comparison a a = comparison b b := by ext i; simp [comparison]
    obtain ⟨w, _, _, hw, _⟩ := G.common_word hn hcmp
    have h := right_word_nonexpansive E he (G.word a) u w
    rwa [hw, terminal_fixed F u w (by omega) hu] at h
  exact le_antisymm (image_le y x) (image_le x y)

omit [NeZero k] in
open scoped RealInnerProductSpace in
/-- Polarization separates the directions available to the grid from those
spanned by differences of terminal codes. This is not a packing estimate. -/
theorem terminal_directions_orthogonal {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℝ W] (G : ActualGrid F room label L) (hn : 3 ≤ n)
    (E : ActualMinimalSummary F → W) (he : RightNonexpansive F E)
    (x y : Grid k) (u v : Word) (hu : IsConstant (summarize F u).position)
    (hv : IsConstant (summarize F v).position) :
    ⟪E (G.state x) - E (G.state y), E (actualWord F u) - E (actualWord F v)⟫ = 0 := by
  have h₁ := G.distance_to_terminal_eq hn E he x y u hu
  have h₂ := G.distance_to_terminal_eq hn E he x y v hv
  simp only [dist_eq_norm] at h₁ h₂
  have q₁ := congrArg (fun a : ℝ => a ^ 2) h₁
  have q₂ := congrArg (fun a : ℝ => a ^ 2) h₂
  simp only [norm_sub_sq_real] at q₁ q₂
  simp only [inner_sub_left, inner_sub_right]
  linarith

end ActualGrid

/-- Every admissible rank with room for four sites per block contains an
actual embedded grid, with comparison-invariant distances. -/
theorem exists_actual_comparison_grid (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (hk : 2 ≤ k) (room : 4 * k ≤ n) :
    ∃ (label : ZMod n → Fin k) (L : Log n) (G : ActualGrid F room label L),
      Function.Injective G.state := by
  obtain ⟨w, base, hw⟩ := exists_ranked_seed F hn (by omega : k ≤ n)
  let G := gridFromSeed F w base hw room hn
  exact ⟨gridLabel base, (summarize F w).history, G,
    G.state_injective (by omega) hk (gridLabel_surjective base)⟩

omit [NeZero k] in
theorem exists_floor_comparison_grid (F : Finset (ZMod n)) (hn : 8 ≤ n) :
    ∃ (label : ZMod n → Fin (n / 4)) (L : Log n)
      (G : ActualGrid F (show 4 * (n / 4) ≤ n by omega) label L), Function.Injective G.state := by
  let _ : NeZero (n / 4) := ⟨by omega⟩
  exact exists_actual_comparison_grid F (by omega) (by omega) (by omega)

end

end WitnessGeometry.ActualComparisonGrid

#print axioms WitnessGeometry.ActualComparisonGrid.route_of_sameComparisons
#print axioms WitnessGeometry.ActualComparisonGrid.common_silent_grid_route
#print axioms WitnessGeometry.ActualComparisonGrid.exists_ranked_seed
#print axioms WitnessGeometry.ActualComparisonGrid.exists_actual_comparison_grid
#print axioms WitnessGeometry.ActualComparisonGrid.exists_floor_comparison_grid
#print axioms WitnessGeometry.ActualComparisonGrid.ActualGrid.common_word
#print axioms WitnessGeometry.ActualComparisonGrid.ActualGrid.distance_eq_of_comparison
#print axioms WitnessGeometry.ActualComparisonGrid.ActualGrid.squared_distance_tensor_expansion
#print axioms WitnessGeometry.ActualComparisonGrid.ActualGrid.terminal_directions_orthogonal
