import QMSG.RectangleAreaDefect
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Data.List.Rotate

/-! The offset part of the corner bijection. Multiplicities are indexed
by positive offsets from the maximizing side, not by physical columns. -/

namespace QMSG.Heisenberg

open scoped BigOperators

inductive CornerColour
  | eastNorth | eastSouth | westNorth | westSouth
  deriving DecidableEq

instance : Fintype CornerColour :=
  ⟨{.eastNorth, .eastSouth, .westNorth, .westSouth}, by intro c; cases c <;> simp⟩

/-- Four labelled integer partitions with a shared size budget. -/
def FourCornerParts (δ : ℕ) :=
  { P : CornerColour → Multiset ℕ //
    (∀ c r, r ∈ P c → 0 < r) ∧ ∑ c, (P c).sum = δ }

def interiorOffsets (i : ℕ) : Finset ℕ := Finset.Ioo 0 i

def slotWeight (i : ℕ) (S : CornerColour → ℕ → ℕ) : ℕ :=
  ∑ c, ∑ r ∈ interiorOffsets i, r * S c r

def CornerSlots (i δ : ℕ) :=
  { S : CornerColour → ℕ → ℕ //
    (∀ c r, r ∉ interiorOffsets i → S c r = 0) ∧ slotWeight i S = δ }

private def slotParts (i : ℕ) (S : ℕ → ℕ) : Multiset ℕ :=
  ∑ r ∈ interiorOffsets i, Multiset.replicate (S r) r

private theorem slotParts_count (i : ℕ) (S : ℕ → ℕ) (a : ℕ) :
    (slotParts i S).count a = if a ∈ interiorOffsets i then S a else 0 := by
  classical
  simp [slotParts, Multiset.count_sum', Multiset.count_replicate]

private theorem slotParts_sum (i : ℕ) (S : ℕ → ℕ) :
    (slotParts i S).sum = ∑ r ∈ interiorOffsets i, r * S r := by
  change (Multiset.sumAddMonoidHom : Multiset ℕ →+ ℕ)
    (∑ r ∈ interiorOffsets i, Multiset.replicate (S r) r) = _
  rw [map_sum]
  simp [Nat.mul_comm]

theorem fourCornerParts_part_le_total {δ : ℕ} (P : FourCornerParts δ)
    (c : CornerColour) {r : ℕ} (hr : r ∈ P.val c) : r ≤ δ := by
  have h : (P.val c).sum ≤ ∑ c, (P.val c).sum :=
    Finset.single_le_sum (f := fun d => (P.val d).sum) (fun _ _ => Nat.zero_le _) (Finset.mem_univ c)
  exact (Multiset.le_sum_of_mem hr).trans (h.trans_eq P.property.2)

private def slotsToCornerParts {i δ : ℕ} (S : CornerSlots i δ) : FourCornerParts δ :=
  ⟨fun c => slotParts i (S.val c), by
    constructor
    · intro c r hr
      have hcount := Multiset.count_pos.mpr hr
      rw [slotParts_count] at hcount
      split_ifs at hcount with h
      · exact (Finset.mem_Ioo.mp h).1
      · omega
    · simpa only [slotParts_sum, slotWeight] using S.property.2⟩

private def cornerPartsToSlots {i δ : ℕ} (hδ : δ < i) (P : FourCornerParts δ) : CornerSlots i δ :=
  ⟨fun c r => (P.val c).count r, by
    have hmem (c : CornerColour) {r : ℕ} (hr : r ∈ P.val c) : r ∈ interiorOffsets i :=
      Finset.mem_Ioo.mpr ⟨P.property.1 c r hr, (fourCornerParts_part_le_total P c hr).trans_lt hδ⟩
    constructor
    · intro c r hr
      exact Multiset.count_eq_zero_of_notMem fun h => hr (hmem c h)
    · calc
        slotWeight i (fun c r => (P.val c).count r) = ∑ c, (P.val c).sum := by
          apply Finset.sum_congr rfl
          intro c _
          have hsubset : (P.val c).toFinset ⊆ interiorOffsets i := by
            intro r hr
            exact hmem c (Multiset.mem_toFinset.mp hr)
          simpa [nsmul_eq_mul, Nat.mul_comm] using
            (Finset.sum_multiset_count_of_subset (P.val c) (interiorOffsets i) hsubset).symm
        _ = δ := P.property.2⟩

/-- Offset extraction and reconstruction are inverse, including zero slots. -/
def cornerSlotsEquivFourCornerParts {i δ : ℕ} (hδ : δ < i) :
    CornerSlots i δ ≃ FourCornerParts δ where
  toFun := slotsToCornerParts
  invFun := cornerPartsToSlots hδ
  left_inv S := by
    apply Subtype.ext
    funext c r
    change (slotParts i (S.val c)).count r = S.val c r
    rw [slotParts_count]
    split_ifs with h
    · rfl
    · exact (S.property.1 c r h).symm
  right_inv P := by
    apply Subtype.ext
    funext c
    rw [Multiset.ext]
    intro r
    change (slotParts i (fun r => (P.val c).count r)).count r = (P.val c).count r
    rw [slotParts_count]
    split_ifs with h
    · rfl
    · exact (Multiset.count_eq_zero_of_notMem fun hr => h
        (Finset.mem_Ioo.mpr ⟨P.property.1 c r hr,
          (fourCornerParts_part_le_total P c hr).trans_lt hδ⟩)).symm

theorem cornerSlots_total_letters_le_defect {i δ : ℕ} (S : CornerSlots i δ) :
    (∑ c, ∑ r ∈ interiorOffsets i, S.val c r) ≤ δ := by
  apply le_trans _ S.property.2.le
  apply Finset.sum_le_sum
  intro c _
  apply Finset.sum_le_sum
  intro r hr
  have h := (Finset.mem_Ioo.mp hr).1
  simpa only [one_mul] using Nat.mul_le_mul_right (S.val c r) (show 1 ≤ r by omega)

/-- Opposite vertical signs in the same column pay two complementary
offsets. If the total deficit is below one span, they cannot coexist. -/
theorem cornerSlots_complementary_offsets_disjoint {i δ : ℕ}
    (S : CornerSlots i δ) (hδ : δ < i) {c d : CornerColour} (hcd : c ≠ d)
    {r s : ℕ} (hrs : r + s = i) : S.val c r = 0 ∨ S.val d s = 0 := by
  classical
  by_contra! h
  obtain ⟨hc, hd⟩ := h
  have hr : r ∈ interiorOffsets i := by by_contra hn; exact hc (S.property.1 c r hn)
  have hs : s ∈ interiorOffsets i := by by_contra hn; exact hd (S.property.1 d s hn)
  let W := fun c => ∑ r ∈ interiorOffsets i, r * S.val c r
  have hrc : r ≤ W c := by
    have hl := Finset.single_le_sum (f := fun r => r * S.val c r) (fun _ _ => Nat.zero_le _) hr
    have hb : r ≤ r * S.val c r := by
      simpa only [mul_one] using Nat.mul_le_mul_left r (show 1 ≤ S.val c r by omega)
    exact hb.trans hl
  have hsd : s ≤ W d := by
    have hl := Finset.single_le_sum (f := fun r => r * S.val d r) (fun _ _ => Nat.zero_le _) hs
    have hb : s ≤ s * S.val d s := by
      simpa only [mul_one] using Nat.mul_le_mul_left s (show 1 ≤ S.val d s by omega)
    exact hb.trans hl
  have hpair : ∑ c ∈ ({c, d} : Finset CornerColour), W c ≤ ∑ c, W c :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hcd] at hpair
  have hsum : ∑ c, W c = δ := S.property.2
  omega

/-- An actual positive low-defect closed word has, after a cyclic cut,
one eastward and one westward horizontal leg. Vertical letters remain
in place; this is not a permutation into a different path. -/
theorem lowDefect_cyclic_two_legs (w : List Letter) (hx : x w = 0) (hy : y w = 0)
    (hδ : (w.count .xp : ℤ) * w.count .yp - area w < w.count .yp) :
    ∃ e f : List Letter, List.IsRotated w (e ++ f) ∧
      e.count .xp = w.count .xp ∧ e.count .xm = 0 ∧
      f.count .xp = 0 ∧ f.count .xm = w.count .xp := by
  classical
  let prefixes := w.inits.toFinset
  have hne : prefixes.Nonempty := ⟨[], by simp [prefixes]⟩
  obtain ⟨u, hu, hmin⟩ := prefixes.exists_min_image x hne
  obtain ⟨v, hv, hmax⟩ := prefixes.exists_max_image x hne
  have hup : u <+: w := (List.mem_inits _ _).mp (by simpa [prefixes] using hu)
  have hvp : v <+: w := (List.mem_inits _ _).mp (by simpa [prefixes] using hv)
  have hstrip (t : List Letter) (ht : t <+: w) : x u ≤ x t ∧ x t ≤ x v := by
    have hm : t ∈ prefixes := by simpa [prefixes] using (List.mem_inits _ _).mpr ht
    exact ⟨hmin t hm, hmax t hm⟩
  have hspan := low_defect_forces_full_span w u v hup hvp hstrip (by rw [hx]) hy hδ
  have hbal : w.count .xp = w.count .xm := by rw [x_counts] at hx; omega
  have finish (e f : List Letter) (hr : List.IsRotated w (e ++ f))
      (he : x e = (w.count .xp : ℤ)) :
      ∃ e f : List Letter, List.IsRotated w (e ++ f) ∧
        e.count .xp = w.count .xp ∧ e.count .xm = 0 ∧
        f.count .xp = 0 ∧ f.count .xm = w.count .xp := by
    have hp := hr.perm.count_eq .xp
    have hm := hr.perm.count_eq .xm
    rw [List.count_append] at hp hm
    rw [x_counts] at he
    exact ⟨e, f, hr, by omega, by omega, by omega, by omega⟩
  rcases List.prefix_or_prefix_of_prefix hup hvp with huv | hvu
  · obtain ⟨e, rfl⟩ := huv
    obtain ⟨c, hc⟩ := hvp
    have hw : w = u ++ (e ++ c) := by simpa [List.append_assoc] using hc.symm
    apply finish e (c ++ u)
    · simpa only [← List.append_assoc, ← hw] using
        (List.isRotated_append (l := u) (l' := e ++ c))
    · simp only [x_append] at hspan
      omega
  · obtain ⟨f, rfl⟩ := hvu
    obtain ⟨c, hc⟩ := hup
    apply finish (c ++ v) f
    · simpa only [hc, ← List.append_assoc] using
        (List.isRotated_append (l := v ++ f) (l' := c))
    · rw [← hc] at hx
      simp only [x_append] at hx hspan ⊢
      omega

end QMSG.Heisenberg
