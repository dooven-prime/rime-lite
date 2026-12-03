import QMSG.CornerPartitionBijection

/-! Transport between physical slot populations and the four offsets.
Boundary populations are reconstructed from the two vertical totals. -/

namespace QMSG.Heisenberg

open scoped BigOperators
open CornerColour

def slotAbscissa (i k : ℕ) : ℕ := min k (2 * i - k)

def physicalSlotCharge (i : ℕ) (N S : ℕ → ℕ) (k : ℕ) : ℕ :=
  (i - slotAbscissa i k) * N k + slotAbscissa i k * S k

def readPhysicalOffsets (i : ℕ) (N S : ℕ → ℕ) (c : CornerColour) (r : ℕ) : ℕ :=
  if r ∈ interiorOffsets i then
    match c with
    | eastNorth => N (i - r)
    | eastSouth => S r
    | westNorth => N (i + r)
    | westSouth => S (2 * i - r)
  else 0

theorem sum_interior_reflect {M : Type*} [AddCommMonoid M] (i : ℕ) (f : ℕ → M) :
    ∑ r ∈ interiorOffsets i, f (i - r) = ∑ r ∈ interiorOffsets i, f r := by
  refine Finset.sum_bij (fun r _ => i - r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [interiorOffsets, Finset.mem_Ioo] at hr ⊢
    omega
  · intro r hr s hs he
    simp only [interiorOffsets, Finset.mem_Ioo] at hr hs
    omega
  · intro s hs
    have hh := Finset.mem_Ioo.mp hs
    exact ⟨i - s, Finset.mem_Ioo.mpr (by omega), by omega⟩
  · intro r _
    rfl

theorem sum_physical_slots (i : ℕ) (hi : 0 < i) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2 * i + 1), f k =
      f 0 + f i + f (2 * i) + (∑ r ∈ interiorOffsets i, f r) +
        ∑ r ∈ interiorOffsets i, f (i + r) := by
  have he : (Finset.range i).erase 0 = interiorOffsets i := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_range, interiorOffsets, Finset.mem_Ioo]
    omega
  have ha := Finset.sum_erase_add (Finset.range i) f (Finset.mem_range.mpr hi)
  have hb := Finset.sum_erase_add (Finset.range i) (fun r => f (i + r)) (Finset.mem_range.mpr hi)
  rw [he] at ha hb
  simp only [Nat.add_zero] at hb
  rw [Finset.sum_range_succ, two_mul, Finset.sum_range_add]
  omega

theorem sum_corner_colours (f : CornerColour → ℕ) :
    ∑ c, f c = f eastNorth + f eastSouth + f westNorth + f westSouth := by
  change ∑ c ∈ ({eastNorth, eastSouth, westNorth, westSouth} : Finset CornerColour), f c = _
  simp [Finset.sum_insert]
  omega

@[simp] theorem slotAbscissa_east {i k : ℕ} (hk : k ≤ i) :
    slotAbscissa i k = k := by
  unfold slotAbscissa
  omega

@[simp] theorem slotAbscissa_west {i k : ℕ} (hk : k ≤ i) :
    slotAbscissa i (i + k) = i - k := by
  unfold slotAbscissa
  omega

theorem slotAbscissa_le (i k : ℕ) : slotAbscissa i k ≤ i := by
  unfold slotAbscissa
  omega

theorem slotWeight_readPhysicalOffsets (i : ℕ) (hi : 0 < i) (N S : ℕ → ℕ)
    (hn0 : N 0 = 0) (hnL : N (2 * i) = 0) (hsR : S i = 0) :
    slotWeight i (readPhysicalOffsets i N S) =
      ∑ k ∈ Finset.range (2 * i + 1), physicalSlotCharge i N S k := by
  rw [sum_physical_slots i hi]
  have hz : physicalSlotCharge i N S 0 = 0 := by simp [physicalSlotCharge, hn0]
  have hm : physicalSlotCharge i N S i = 0 := by simp [physicalSlotCharge, hsR]
  have hl : physicalSlotCharge i N S (2 * i) = 0 := by simp [physicalSlotCharge, slotAbscissa, hnL]
  rw [hz, hm, hl]
  have he : ∑ k ∈ interiorOffsets i, physicalSlotCharge i N S k =
      (∑ k ∈ interiorOffsets i, (i - k) * N k) + ∑ k ∈ interiorOffsets i, k * S k := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    simp [physicalSlotCharge, slotAbscissa_east (Finset.mem_Ioo.mp hk).2.le]
  have hw : ∑ k ∈ interiorOffsets i, physicalSlotCharge i N S (i + k) =
      (∑ k ∈ interiorOffsets i, k * N (i + k)) + ∑ k ∈ interiorOffsets i, (i - k) * S (i + k) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    have h := (Finset.mem_Ioo.mp hk).2.le
    simp [physicalSlotCharge, slotAbscissa_west h, show i - (i - k) = k by omega]
  have hrefN : ∑ r ∈ interiorOffsets i, r * N (i - r) =
      ∑ k ∈ interiorOffsets i, (i - k) * N k := by
    rw [← sum_interior_reflect i (fun k => (i - k) * N k)]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (Finset.mem_Ioo.mp hr).2
    simp [show i - (i - r) = r by omega]
  have hrefS : ∑ r ∈ interiorOffsets i, r * S (2 * i - r) =
      ∑ k ∈ interiorOffsets i, (i - k) * S (i + k) := by
    rw [← sum_interior_reflect i (fun k => (i - k) * S (i + k))]
    apply Finset.sum_congr rfl
    intro r hr
    have h := (Finset.mem_Ioo.mp hr).2
    simp [show i - (i - r) = r by omega, show i + (i - r) = 2 * i - r by omega]
  rw [he, hw]
  unfold slotWeight
  have hread (c : CornerColour) :
      (∑ r ∈ interiorOffsets i, r * readPhysicalOffsets i N S c r) =
        ∑ r ∈ interiorOffsets i, r * (match c with
          | eastNorth => N (i - r)
          | eastSouth => S r
          | westNorth => N (i + r)
          | westSouth => S (2 * i - r)) := by
    apply Finset.sum_congr rfl
    intro r hr
    simp only [readPhysicalOffsets, if_pos hr]
  rw [sum_corner_colours, hread, hread, hread, hread]
  dsimp only
  rw [hrefN, hrefS]
  omega

def interiorNorth (i : ℕ) (F : CornerColour → ℕ → ℕ) : ℕ :=
  (∑ r ∈ interiorOffsets i, F eastNorth (i - r)) +
    ∑ r ∈ interiorOffsets i, F westNorth r

def interiorSouth (i : ℕ) (F : CornerColour → ℕ → ℕ) : ℕ :=
  (∑ r ∈ interiorOffsets i, F eastSouth r) +
    ∑ r ∈ interiorOffsets i, F westSouth (i - r)

theorem interior_populations_le_defect {i δ : ℕ} (F : CornerSlots i δ) :
    interiorNorth i F.val + interiorSouth i F.val ≤ δ := by
  have h := cornerSlots_total_letters_le_defect F
  rw [sum_corner_colours] at h
  unfold interiorNorth interiorSouth
  rw [sum_interior_reflect i (F.val eastNorth), sum_interior_reflect i (F.val westSouth)]
  omega

def fillNorthCounts (i j : ℕ) (F : CornerColour → ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k < i then F eastNorth (i - k)
  else if k = i then j - interiorNorth i F
  else if k < 2 * i then F westNorth (k - i) else 0

def fillSouthCounts (i j : ℕ) (F : CornerColour → ℕ → ℕ) (k : ℕ) : ℕ :=
  if k = 0 then 0 else if k < i then F eastSouth k else if k = i then 0
  else if k < 2 * i then F westSouth (2 * i - k)
  else if k = 2 * i then j - interiorSouth i F else 0

theorem fillCounts_east {i j k : ℕ} (F : CornerColour → ℕ → ℕ) (hk : k ∈ interiorOffsets i) :
    fillNorthCounts i j F k = F eastNorth (i - k) ∧
    fillSouthCounts i j F k = F eastSouth k := by
  have h := Finset.mem_Ioo.mp hk
  simp [fillNorthCounts, fillSouthCounts, h.1.ne', h.2]

theorem fillCounts_west {i j k : ℕ} (F : CornerColour → ℕ → ℕ) (hk : k ∈ interiorOffsets i) :
    fillNorthCounts i j F (i + k) = F westNorth k ∧
    fillSouthCounts i j F (i + k) = F westSouth (i - k) := by
  have h := Finset.mem_Ioo.mp hk
  have hl : i + k < 2 * i := by omega
  simp [fillNorthCounts, fillSouthCounts, h.1.ne', Nat.not_lt.mpr (show i ≤ i + k by omega), hl,
    show 2 * i - (i + k) = i - k by omega]

theorem fillCounts_boundaries {i j : ℕ} (hi : 0 < i) (F : CornerColour → ℕ → ℕ) :
    fillNorthCounts i j F 0 = 0 ∧ fillSouthCounts i j F 0 = 0 ∧
    fillNorthCounts i j F i = j - interiorNorth i F ∧ fillSouthCounts i j F i = 0 ∧
    fillNorthCounts i j F (2 * i) = 0 ∧ fillSouthCounts i j F (2 * i) = j - interiorSouth i F := by
  have h : 2 * i ≠ i := by omega
  have h' : ¬2 * i < i := by omega
  simp [fillNorthCounts, fillSouthCounts, hi.ne', h, h']

theorem read_fillCounts {i j δ : ℕ} (F : CornerSlots i δ) :
    readPhysicalOffsets i (fillNorthCounts i j F.val) (fillSouthCounts i j F.val) = F.val := by
  funext c r
  by_cases hr : r ∈ interiorOffsets i
  · have h := Finset.mem_Ioo.mp hr
    have hv : i - r ∈ interiorOffsets i := Finset.mem_Ioo.mpr (by omega)
    have he := fillCounts_east (j := j) F.val hr
    have he' := fillCounts_east (j := j) F.val hv
    have hw := fillCounts_west (j := j) F.val hr
    have hw' := fillCounts_west (j := j) F.val hv
    cases c <;> simp only [readPhysicalOffsets, hr, if_true]
    · rw [he'.1, show i - (i - r) = r by omega]
    · exact he.2
    · exact hw.1
    · rw [show 2 * i - r = i + (i - r) by omega, hw'.2, show i - (i - r) = r by omega]
  · simp [readPhysicalOffsets, hr, F.property.1 c r hr]

theorem fillCounts_totals {i j δ : ℕ} (hi : 0 < i) (hj : δ ≤ j) (F : CornerSlots i δ) :
    (∑ k ∈ Finset.range (2 * i + 1), fillNorthCounts i j F.val k) = j ∧
    (∑ k ∈ Finset.range (2 * i + 1), fillSouthCounts i j F.val k) = j := by
  obtain ⟨hn0, hs0, hnR, hsR, hnL, hsL⟩ := fillCounts_boundaries (j := j) hi F.val
  have hnE : ∑ r ∈ interiorOffsets i, fillNorthCounts i j F.val r =
      ∑ r ∈ interiorOffsets i, F.val eastNorth (i - r) :=
    Finset.sum_congr rfl (fun _ hr => (fillCounts_east F.val hr).1)
  have hsE : ∑ r ∈ interiorOffsets i, fillSouthCounts i j F.val r =
      ∑ r ∈ interiorOffsets i, F.val eastSouth r :=
    Finset.sum_congr rfl (fun _ hr => (fillCounts_east F.val hr).2)
  have hnW : ∑ r ∈ interiorOffsets i, fillNorthCounts i j F.val (i + r) =
      ∑ r ∈ interiorOffsets i, F.val westNorth r :=
    Finset.sum_congr rfl (fun _ hr => (fillCounts_west F.val hr).1)
  have hsW : ∑ r ∈ interiorOffsets i, fillSouthCounts i j F.val (i + r) =
      ∑ r ∈ interiorOffsets i, F.val westSouth (i - r) :=
    Finset.sum_congr rfl (fun _ hr => (fillCounts_west F.val hr).2)
  have h := interior_populations_le_defect F
  constructor
  · rw [sum_physical_slots i hi, hn0, hnR, hnL, hnE, hnW]
    unfold interiorNorth at h ⊢
    omega
  · rw [sum_physical_slots i hi, hs0, hsR, hsL, hsE, hsW]
    unfold interiorSouth at h ⊢
    omega

theorem physicalCounts_unique {i : ℕ} (hi : 0 < i) (N S N' S' : ℕ → ℕ)
    (hn0 : N 0 = 0) (hs0 : S 0 = 0) (hnL : N (2 * i) = 0) (hsR : S i = 0)
    (hn0' : N' 0 = 0) (hs0' : S' 0 = 0) (hnL' : N' (2 * i) = 0) (hsR' : S' i = 0)
    (hN : (∑ k ∈ Finset.range (2 * i + 1), N k) = ∑ k ∈ Finset.range (2 * i + 1), N' k)
    (hS : (∑ k ∈ Finset.range (2 * i + 1), S k) = ∑ k ∈ Finset.range (2 * i + 1), S' k)
    (hF : readPhysicalOffsets i N S = readPhysicalOffsets i N' S') :
    ∀ k ≤ 2 * i, N k = N' k ∧ S k = S' k := by
  have hr (k : ℕ) (hk : k ∈ interiorOffsets i) :
      i - k ∈ interiorOffsets i ∧ i - (i - k) = k ∧ 2 * i - (i - k) = i + k := by
    have h := Finset.mem_Ioo.mp hk
    exact ⟨Finset.mem_Ioo.mpr (by omega), by omega, by omega⟩
  have hav (c : CornerColour) (r : ℕ) := congrFun (congrFun hF c) r
  have he (k : ℕ) (hk : k ∈ interiorOffsets i) : N k = N' k ∧ S k = S' k := by
    obtain ⟨hv, heq, _⟩ := hr k hk
    exact ⟨by simpa [readPhysicalOffsets, hv, heq] using hav eastNorth (i - k),
      by simpa [readPhysicalOffsets, hk] using hav eastSouth k⟩
  have hw (k : ℕ) (hk : k ∈ interiorOffsets i) :
      N (i + k) = N' (i + k) ∧ S (i + k) = S' (i + k) := by
    obtain ⟨hv, _, heq⟩ := hr k hk
    exact ⟨by simpa [readPhysicalOffsets, hk] using hav westNorth k,
      by simpa [readPhysicalOffsets, hv, heq] using hav westSouth (i - k)⟩
  rw [sum_physical_slots i hi, sum_physical_slots i hi, hn0, hn0', hnL, hnL',
    Finset.sum_congr rfl (fun k hk => (he k hk).1),
    Finset.sum_congr rfl (fun k hk => (hw k hk).1)] at hN
  rw [sum_physical_slots i hi, sum_physical_slots i hi, hs0, hs0', hsR, hsR',
    Finset.sum_congr rfl (fun k hk => (he k hk).2),
    Finset.sum_congr rfl (fun k hk => (hw k hk).2)] at hS
  change 0 + N i + 0 + (∑ k ∈ interiorOffsets i, N' k) +
    (∑ k ∈ interiorOffsets i, N' (i + k)) =
    0 + N' i + 0 + (∑ k ∈ interiorOffsets i, N' k) +
    (∑ k ∈ interiorOffsets i, N' (i + k)) at hN
  change 0 + 0 + S (2 * i) + (∑ k ∈ interiorOffsets i, S' k) +
    (∑ k ∈ interiorOffsets i, S' (i + k)) =
    0 + 0 + S' (2 * i) + (∑ k ∈ interiorOffsets i, S' k) +
    (∑ k ∈ interiorOffsets i, S' (i + k)) at hS
  intro k hk
  by_cases hz : k = 0
  · subst k
    exact ⟨hn0.trans hn0'.symm, hs0.trans hs0'.symm⟩
  by_cases hb : k = i
  · subst k
    exact ⟨by omega, hsR.trans hsR'.symm⟩
  by_cases hl : k = 2 * i
  · subst k
    exact ⟨hnL.trans hnL'.symm, by omega⟩
  by_cases h : k < i
  · exact he k (Finset.mem_Ioo.mpr (by omega))
  · rw [show k = i + (k - i) by omega]
    exact hw (k - i) (Finset.mem_Ioo.mpr (by omega))

end QMSG.Heisenberg
