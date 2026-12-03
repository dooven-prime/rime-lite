import QMSG.LiteralCornerSlots
import QMSG.CornerSlotIndexing

/-! At strict low defect, four interior populations and the two vertical
totals recover the actual rooted gaps, including the empty first gap. -/

namespace QMSG.Heisenberg

open scoped BigOperators
open Letter

def AdmissibleLiteralCorners (i j δ : ℕ) :=
  {G : RootedVerticalGaps i //
    let w := fillVerticalGaps (cornerTape i) G.val.val
    w.count yp = j ∧ w.count ym = j ∧ (i : ℤ) * j - area w = δ}

private def literalGap {i : ℕ} (G : RootedVerticalGaps i) (k : ℕ) : List Letter :=
  G.val.val[k]?.getD []

private def literalNorth {i : ℕ} (G : RootedVerticalGaps i) (k : ℕ) : ℕ :=
  (literalGap G k).count yp

private def literalSouth {i : ℕ} (G : RootedVerticalGaps i) (k : ℕ) : ℕ :=
  (literalGap G k).count ym

private theorem gaps_length {i : ℕ} (G : RootedVerticalGaps i) :
    G.val.val.length = 2 * i + 1 :=
  G.val.property.1.trans (by rw [cornerTape_length])

private theorem gap_at {i : ℕ} (G : RootedVerticalGaps i) {k : ℕ} (hk : k ≤ 2 * i) :
    G.val.val[k]? = some (literalGap G k) := by
  have hl : k < G.val.val.length := by rw [gaps_length]; omega
  simp [literalGap, List.getElem?_eq_getElem hl]

private theorem positioned_at {i : ℕ} (G : RootedVerticalGaps i) {k : ℕ} (hk : k ≤ 2 * i) :
    (positionedGaps 0 (cornerTape i) G.val.val)[k]? =
      some ((slotAbscissa i k : ℤ), literalGap G k) :=
  positionedCornerGap_at i G hk _ (gap_at G hk)

private theorem positioned_mem {i : ℕ} (G : RootedVerticalGaps i) {k : ℕ} (hk : k ≤ 2 * i) :
    ((slotAbscissa i k : ℤ), literalGap G k) ∈ positionedGaps 0 (cornerTape i) G.val.val :=
  List.mem_iff_getElem?.mpr ⟨k, positioned_at G hk⟩

private theorem range_sum_getD {α M : Type*} [AddCommMonoid M]
    (l : List α) (d : α) (f : α → M) :
    ∑ k ∈ Finset.range l.length, f (l[k]?.getD d) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.length_cons, Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.map_cons, List.sum_cons, ih]
    ac_rfl

private theorem indexed_defect {i : ℕ} (G : RootedVerticalGaps i) :
    ((∑ k ∈ Finset.range (2 * i + 1), physicalSlotCharge i (literalNorth G) (literalSouth G) k :
        ℕ) : ℤ) =
      (i : ℤ) * (fillVerticalGaps (cornerTape i) G.val.val).count yp -
        area (fillVerticalGaps (cornerTape i) G.val.val) := by
  rw [rooted_corner_defect_eq i G]
  rw [← range_sum_getD _ (0, []) (literalGapCharge 0 i), positionedCornerGaps_length]
  push_cast
  apply Finset.sum_congr rfl
  intro k hk
  rw [positioned_at G (by have := Finset.mem_range.mp hk; omega), Option.getD_some]
  simp only [physicalSlotCharge, Nat.cast_add, Nat.cast_mul, Nat.cast_sub (slotAbscissa_le i k),
    literalGapCharge, literalNorth, literalSouth, sub_zero]

private theorem indexed_total {i : ℕ} (G : RootedVerticalGaps i) (c : Letter)
    (hc : horizontalLetter c = false) :
    ∑ k ∈ Finset.range (2 * i + 1), (literalGap G k).count c =
      (fillVerticalGaps (cornerTape i) G.val.val).count c := by
  rw [← gaps_length G]
  exact (range_sum_getD G.val.val [] (fun l => l.count c)).trans
    (rooted_corner_vertical_count_sum i G c hc)

private theorem strict_defect {i j δ : ℕ} (G : AdmissibleLiteralCorners i j δ) (hi : δ < i) :
    let w := fillVerticalGaps (cornerTape i) G.val.val.val
    (i : ℤ) * w.count yp - area w < i := by
  dsimp only
  rw [G.property.1, G.property.2.2]
  exact_mod_cast hi

private theorem literal_boundaries {i j δ : ℕ} (G : AdmissibleLiteralCorners i j δ)
    (hi : δ < i) :
    literalNorth G.val 0 = 0 ∧ literalSouth G.val 0 = 0 ∧
      literalNorth G.val (2 * i) = 0 ∧ literalSouth G.val i = 0 := by
  have h0 : G.val.val.val[0]? = some [] := by
    simpa only [List.head?_eq_getElem?] using G.val.property
  have hL := rooted_corner_gap_constraints i G.val (strict_defect G hi)
    (positioned_mem G.val (k := 2 * i) le_rfl)
  have hR := rooted_corner_gap_constraints i G.val (strict_defect G hi)
    (positioned_mem G.val (k := i) (by omega))
  refine ⟨by simp [literalNorth, literalGap, h0], by simp [literalSouth, literalGap, h0],
    hL.2.1 ?_, hR.2.2 ?_⟩
  · simp [slotAbscissa]
  · rw [slotAbscissa_east le_rfl]

def literalCornerOffsets {i j δ : ℕ} (hi : δ < i)
    (G : AdmissibleLiteralCorners i j δ) : CornerSlots i δ := by
  refine ⟨readPhysicalOffsets i (literalNorth G.val) (literalSouth G.val), ?_, ?_⟩
  · intro c r hr
    simp [readPhysicalOffsets, hr]
  · obtain ⟨hn0, _, hnL, hsR⟩ := literal_boundaries G hi
    rw [slotWeight_readPhysicalOffsets i (by omega) _ _ hn0 hnL hsR]
    apply Int.ofNat.inj
    exact (indexed_defect G.val).trans (by rw [G.property.1, G.property.2.2]; rfl)

private def filledGaps {i j δ : ℕ} (F : CornerSlots i δ) : List (List Letter) :=
  (List.range (2 * i + 1)).map fun k =>
    List.replicate (fillNorthCounts i j F.val k) yp ++
      List.replicate (fillSouthCounts i j F.val k) ym

private theorem filledGaps_at {i j δ : ℕ} (F : CornerSlots i δ) {k : ℕ} (hk : k ≤ 2 * i) :
    (filledGaps (j := j) F)[k]? =
      some (List.replicate (fillNorthCounts i j F.val k) yp ++
        List.replicate (fillSouthCounts i j F.val k) ym) := by
  simp [filledGaps, show k < 2 * i + 1 by omega]

private def rootedFill {i j δ : ℕ} (F : CornerSlots i δ) : RootedVerticalGaps i := by
  refine ⟨⟨filledGaps (j := j) F, ?_, ?_⟩, ?_⟩
  · simp [filledGaps]
  · intro g hg c hc
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hg
    rcases List.mem_append.mp hc with h | h
    · rw [List.eq_of_mem_replicate h]; rfl
    · rw [List.eq_of_mem_replicate h]; rfl
  · rw [List.head?_eq_getElem?, filledGaps_at F (Nat.zero_le _)]
    simp [fillNorthCounts, fillSouthCounts]

private theorem rootedFill_counts {i j δ : ℕ} (F : CornerSlots i δ) {k : ℕ} (hk : k ≤ 2 * i) :
    literalNorth (rootedFill (j := j) F) k = fillNorthCounts i j F.val k ∧
    literalSouth (rootedFill (j := j) F) k = fillSouthCounts i j F.val k := by
  have h := filledGaps_at (j := j) F hk
  constructor <;> simp [literalNorth, literalSouth, literalGap, rootedFill, h, List.count_append,
    List.count_replicate]

private theorem read_rootedFill {i j δ : ℕ} (F : CornerSlots i δ) :
    readPhysicalOffsets i (literalNorth (rootedFill (j := j) F))
      (literalSouth (rootedFill (j := j) F)) = F.val := by
  rw [← read_fillCounts (j := j) F]
  funext c r
  by_cases hr : r ∈ interiorOffsets i
  · have h := Finset.mem_Ioo.mp hr
    cases c <;> simp only [readPhysicalOffsets, if_pos hr]
    · exact (rootedFill_counts F (show i - r ≤ 2 * i by omega)).1
    · exact (rootedFill_counts F (show r ≤ 2 * i by omega)).2
    · exact (rootedFill_counts F (show i + r ≤ 2 * i by omega)).1
    · exact (rootedFill_counts F (show 2 * i - r ≤ 2 * i by omega)).2
  · simp [readPhysicalOffsets, hr]

def fillLiteralCorners {i j δ : ℕ} (hi : δ < i) (hj : δ < j)
    (F : CornerSlots i δ) : AdmissibleLiteralCorners i j δ := by
  let G : RootedVerticalGaps i := rootedFill (j := j) F
  refine ⟨G, ?_⟩
  obtain ⟨hN, hS⟩ := fillCounts_totals (i := i) (j := j) (by omega) hj.le F
  have hN' : ∑ k ∈ Finset.range (2 * i + 1), literalNorth G k = j := by
    refine (Finset.sum_congr rfl ?_).trans hN
    intro k hk
    exact (rootedFill_counts F (by have := Finset.mem_range.mp hk; omega)).1
  have hS' : ∑ k ∈ Finset.range (2 * i + 1), literalSouth G k = j := by
    refine (Finset.sum_congr rfl ?_).trans hS
    intro k hk
    exact (rootedFill_counts F (by have := Finset.mem_range.mp hk; omega)).2
  have hn := (indexed_total G yp rfl).symm.trans hN'
  have hs := (indexed_total G ym rfl).symm.trans hS'
  obtain ⟨hn0, _, _, hsR, hnL, _⟩ := fillCounts_boundaries (j := j) (show 0 < i by omega) F.val
  refine ⟨hn, hs, ?_⟩
  rw [← hn, ← indexed_defect, ← slotWeight_readPhysicalOffsets i (by omega) _ _
    ((rootedFill_counts F (Nat.zero_le _)).1.trans hn0)
    ((rootedFill_counts F le_rfl).1.trans hnL)
    ((rootedFill_counts F (show i ≤ 2 * i by omega)).2.trans hsR),
    read_rootedFill, F.property.2]

private theorem offsets_fill {i j δ : ℕ} (hi : δ < i) (hj : δ < j) (F : CornerSlots i δ) :
    literalCornerOffsets hi (fillLiteralCorners hi hj F) = F := by
  apply Subtype.ext
  change readPhysicalOffsets i (literalNorth (rootedFill (j := j) F))
    (literalSouth (rootedFill (j := j) F)) = F.val
  exact read_rootedFill F

private theorem fill_offsets {i j δ : ℕ} (hi : δ < i) (hj : δ < j)
    (G : AdmissibleLiteralCorners i j δ) :
    fillLiteralCorners hi hj (literalCornerOffsets hi G) = G := by
  let G' := fillLiteralCorners hi hj (literalCornerOffsets hi G)
  obtain ⟨hn0, hs0, hnL, hsR⟩ := literal_boundaries G hi
  obtain ⟨hn0', hs0', hnL', hsR'⟩ := literal_boundaries G' hi
  have hN : (∑ k ∈ Finset.range (2 * i + 1), literalNorth G'.val k) =
      ∑ k ∈ Finset.range (2 * i + 1), literalNorth G.val k :=
    ((indexed_total G'.val yp rfl).trans G'.property.1).trans
      ((indexed_total G.val yp rfl).trans G.property.1).symm
  have hS : (∑ k ∈ Finset.range (2 * i + 1), literalSouth G'.val k) =
      ∑ k ∈ Finset.range (2 * i + 1), literalSouth G.val k :=
    ((indexed_total G'.val ym rfl).trans G'.property.2.1).trans
      ((indexed_total G.val ym rfl).trans G.property.2.1).symm
  have he := physicalCounts_unique (show 0 < i by omega) _ _ _ _
    hn0' hs0' hnL' hsR' hn0 hs0 hnL hsR hN hS
    (congrArg Subtype.val (offsets_fill hi hj (literalCornerOffsets hi G)))
  apply Subtype.ext
  apply Subtype.ext
  apply Subtype.ext
  apply List.ext_getElem?
  intro k
  by_cases hk : k ≤ 2 * i
  · rw [gap_at G'.val hk, gap_at G.val hk]
    have hg' := rooted_corner_gap_eq_replicates i G'.val (strict_defect G' hi) (positioned_mem G'.val hk)
    have hg := rooted_corner_gap_eq_replicates i G.val (strict_defect G hi) (positioned_mem G.val hk)
    obtain ⟨hn, hs⟩ := he k hk
    change literalGap G'.val k = _ at hg'
    change literalGap G.val k = _ at hg
    exact congrArg some (hg'.trans (by
      change List.replicate (literalNorth G'.val k) yp ++ List.replicate (literalSouth G'.val k) ym =
        literalGap G.val k
      rw [hn, hs]
      exact hg.symm))
  · rw [List.getElem?_eq_none (by rw [gaps_length G'.val]; omega),
      List.getElem?_eq_none (by rw [gaps_length G.val]; omega)]

/-- Both directions act on actual finite slot data. The inverse restores each
ordered slot literally, rather than just preserving the total defect. -/
def admissibleLiteralCornersEquivOffsets {i j δ : ℕ} (hi : δ < i) (hj : δ < j) :
    AdmissibleLiteralCorners i j δ ≃ CornerSlots i δ where
  toFun := literalCornerOffsets hi
  invFun := fillLiteralCorners hi hj
  left_inv := fill_offsets hi hj
  right_inv := offsets_fill hi hj

def admissibleLiteralCornersEquivFourParts {i j δ : ℕ} (hi : δ < i) (hj : δ < j) :=
  (admissibleLiteralCornersEquivOffsets hi hj).trans (cornerSlotsEquivFourCornerParts hi)

/-- Literal contents of a westward interior slot at abscissa `x`. -/
theorem westInterior_gap_eq_offsets {i j δ x : ℕ} (hi : δ < i) (hj : δ < j)
    (G : AdmissibleLiteralCorners i j δ) (hx : 0 < x) (hxi : x < i) :
    G.val.val.val[2 * i - x]? =
      some (List.replicate ((literalCornerOffsets hi G).val .westNorth (i - x)) yp ++
        List.replicate ((literalCornerOffsets hi G).val .westSouth x) ym) := by
  let F := literalCornerOffsets hi G
  have he := congrArg (fun g : AdmissibleLiteralCorners i j δ => g.val.val.val[2 * i - x]?)
    (fill_offsets hi hj G)
  change (filledGaps (j := j) F)[2 * i - x]? = G.val.val.val[2 * i - x]? at he
  have h := fillCounts_west (i := i) (j := j) F.val (k := i - x) (Finset.mem_Ioo.mpr (by omega))
  rw [show i + (i - x) = 2 * i - x by omega, show i - (i - x) = x by omega] at h
  rw [← he, filledGaps_at (j := j) F (k := 2 * i - x) (by omega), h.1, h.2]

/-- At the end of the westward leg, a south block must fit into the
residual budget after both sets of interior south offsets. -/
theorem terminal_south_prefix_iff_offset_capacity {i j δ : ℕ} (hi : δ < i) (hj : δ < j)
    (G : AdmissibleLiteralCorners i j δ) (b : ℕ) :
    List.replicate b ym <+: G.val.val.val[2 * i]?.getD [] ↔
      b + interiorSouth i (literalCornerOffsets hi G).val ≤ j := by
  change List.replicate b ym <+: literalGap G.val (2 * i) ↔ _
  let F := literalCornerOffsets hi G
  have he := congrArg (fun g : AdmissibleLiteralCorners i j δ => literalGap g.val (2 * i))
    (fill_offsets hi hj G)
  change literalGap (rootedFill (j := j) F) (2 * i) = literalGap G.val (2 * i) at he
  obtain ⟨_, _, _, _, hn, hs⟩ := fillCounts_boundaries (j := j) (show 0 < i by omega) F.val
  rw [← he]
  simp [literalGap, rootedFill, filledGaps_at (j := j) F le_rfl, hn, hs,
    List.prefix_replicate_iff]
  change b ≤ j - interiorSouth i F.val ↔ b + interiorSouth i F.val ≤ j
  have h := interior_populations_le_defect F
  omega

end QMSG.Heisenberg
