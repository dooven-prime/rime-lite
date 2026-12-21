import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Quantitative antipodal support on a three-point grid

The local midpoint rule suffices to find a large corner and control its
value under coordinate zeroing. The antipodal count uses symmetry at the
corners only.
-/

namespace ComposableWitnessGeometry.QuantitativeAntipodalSupport

open scoped BigOperators Classical

abbrev Point (ι : Type*) := ι → Option Bool

def corner {ι : Type*} (signs : ι → Bool) : Point ι := fun i => some (signs i)

def opposite {ι : Type*} (signs : ι → Bool) : ι → Bool := fun i => !(signs i)

def Midpoint {ι : Type*} [DecidableEq ι] (f : Point ι → ℝ) : Prop :=
  ∀ p i, p i = none →
    f p = (f (Function.update p i (some false)) + f (Function.update p i (some true))) / 2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private def zeroCoordinates (p : Point ι) : Finset ι :=
  Finset.univ.filter fun i => p i = none

private theorem zeros_update (p : Point ι) (i : ι) (b : Bool) :
    zeroCoordinates (Function.update p i (some b)) = (zeroCoordinates p).erase i := by
  ext j
  by_cases h : j = i
  · subst j
    simp [zeroCoordinates]
  · simp [zeroCoordinates, h]

theorem exists_corner_ge (f : Point ι → ℝ) (hmid : Midpoint f) (p : Point ι) :
    ∃ signs : ι → Bool, f p ≤ f (corner signs) := by
  have go (k : ℕ) (p : Point ι) (hk : (zeroCoordinates p).card = k) :
      ∃ signs : ι → Bool, f p ≤ f (corner signs) := by
    induction k using Nat.strong_induction_on generalizing p with
    | h k ih =>
      by_cases hzero : (zeroCoordinates p).Nonempty
      · obtain ⟨i, hi⟩ := hzero
        have hpi : p i = none := (Finset.mem_filter.mp hi).2
        have hstep : ∃ b : Bool, f p ≤ f (Function.update p i (some b)) := by
          by_contra! h
          linarith [h false, h true, hmid p i hpi]
        obtain ⟨b, hb⟩ := hstep
        have hlt : (zeroCoordinates (Function.update p i (some b))).card < k := by
          rw [zeros_update, ← hk]
          exact Finset.card_erase_lt_of_mem hi
        obtain ⟨signs, hsigns⟩ := ih _ hlt _ rfl
        exact ⟨signs, hb.trans hsigns⟩
      · refine ⟨fun i => (p i).getD false, le_of_eq (congrArg f ?_)⟩
        funext i
        cases hpi : p i with
        | none => exact (hzero ⟨i, by simp [zeroCoordinates, hpi]⟩).elim
        | some b => simp [corner, hpi]
  exact go _ p rfl

theorem exists_corner_of_mass (f : Point ι → ℝ) (hmid : Midpoint f) (v : ℝ)
    (hmass : v ≤ ∑ p : Point ι, f p) :
    ∃ signs : ι → Bool, v / (3 : ℝ) ^ Fintype.card ι ≤ f (corner signs) := by
  classical
  have hcard : Fintype.card (Point ι) = 3 ^ Fintype.card ι := by
    simp [Point]
  have hsum : (∑ _p : Point ι, v / (3 : ℝ) ^ Fintype.card ι) = v := by
    rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
    push_cast
    field_simp
  obtain ⟨p, _, hp⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty
    (le_of_eq hsum |>.trans hmass)
  obtain ⟨signs, hsigns⟩ := exists_corner_ge f hmid p
  exact ⟨signs, hp.trans hsigns⟩

def maskPoint (signs : ι → Bool) (s : Finset ι) : Point ι :=
  fun i => if i ∈ s then none else some (signs i)

private theorem zeros_mask (signs : ι → Bool) (s : Finset ι) :
    zeroCoordinates (maskPoint signs s) = s := by
  ext i
  by_cases hi : i ∈ s <;> simp [zeroCoordinates, maskPoint, hi]

private theorem maskPoint_injective (signs : ι → Bool) :
    Function.Injective (maskPoint signs) := by
  intro s t h
  simpa only [zeros_mask] using congrArg zeroCoordinates h

private theorem maskPoint_ne_opposite (signs : ι → Bool) (s t : Finset ι)
    (ht : t ≠ Finset.univ) : maskPoint signs s ≠ maskPoint (opposite signs) t := by
  intro heq
  have hst : s = t := by simpa only [zeros_mask] using congrArg zeroCoordinates heq
  subst s
  apply ht
  apply Finset.eq_univ_of_forall
  intro i
  by_contra hi
  have h := congrFun heq i
  cases hsign : signs i <;> simp [maskPoint, opposite, hi, hsign] at h

omit [Fintype ι] in
theorem mask_lower_bound (f : Point ι → ℝ) (hmid : Midpoint f)
    (hnonneg : ∀ p, 0 ≤ f p) (signs : ι → Bool) (s : Finset ι) :
    f (corner signs) / (2 : ℝ) ^ s.card ≤ f (maskPoint signs s) := by
  induction s using Finset.induction_on with
  | empty =>
      have hpoint : maskPoint signs ∅ = corner signs := by
        funext i
        simp [maskPoint, corner]
      simp [hpoint]
  | insert i s hi ih =>
    let p := maskPoint signs (insert i s)
    have hpi : p i = none := by simp [p, maskPoint]
    have hupdate : Function.update p i (some (signs i)) = maskPoint signs s := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [maskPoint, hi]
      · simp [p, maskPoint, Finset.mem_insert, hj]
    have hhalf : f (maskPoint signs s) / 2 ≤ f p := by
      rw [← hupdate]
      have hm := hmid p i hpi
      have h0 := hnonneg (Function.update p i (some false))
      have h1 := hnonneg (Function.update p i (some true))
      cases hsign : signs i <;> linarith
    rw [Finset.card_insert_of_notMem hi, pow_succ, ← div_div]
    exact (div_le_div_of_nonneg_right ih (by norm_num)).trans hhalf

private theorem two_mask_families_le_support
    (f : Point ι → ℝ) (hmid : Midpoint f) (hnonneg : ∀ p, 0 ≤ f p)
    (heven : ∀ signs, f (corner (opposite signs)) = f (corner signs))
    (v : ℝ) (hv : 0 < v) (hmass : v ≤ ∑ p : Point ι, f p)
    (k : ℕ) (left right : Finset (Finset ι))
    (hsize : ∀ s ∈ left ∪ right, s.card ≤ k) (hproper : Finset.univ ∉ right) :
    left.card + right.card ≤
      Fintype.card {p : Point ι // v / ((3 : ℝ) ^ Fintype.card ι * 2 ^ k) ≤ f p} := by
  classical
  obtain ⟨signs, hsigns⟩ := exists_corner_of_mass f hmid v hmass
  have hmask (u : ι → Bool) (hu : v / (3 : ℝ) ^ Fintype.card ι ≤ f (corner u))
      (s : Finset ι) (hs : s ∈ left ∪ right) :
      v / ((3 : ℝ) ^ Fintype.card ι * 2 ^ k) ≤ f (maskPoint u s) := by
    rw [← div_div]
    calc
      _ ≤ (v / (3 : ℝ) ^ Fintype.card ι) / (2 : ℝ) ^ s.card :=
        div_le_div_of_nonneg_left (by positivity) (by positivity)
          (pow_le_pow_right₀ (by norm_num) (hsize s hs))
      _ ≤ f (corner u) / (2 : ℝ) ^ s.card :=
        div_le_div_of_nonneg_right hu (by positivity)
      _ ≤ _ := mask_lower_bound f hmid hnonneg u s
  let S := {p : Point ι // v / ((3 : ℝ) ^ Fintype.card ι * 2 ^ k) ≤ f p}
  let embed : (↑left ⊕ ↑right) → S := Sum.elim
    (fun s => ⟨maskPoint signs s, hmask signs hsigns s (Finset.mem_union_left _ s.property)⟩)
    (fun s => ⟨maskPoint (opposite signs) s,
      hmask (opposite signs) (by rwa [heven]) s (Finset.mem_union_right _ s.property)⟩)
  have hinj : Function.Injective embed := by
    intro a b h
    have e := congrArg Subtype.val h
    rcases a with a | a <;> rcases b with b | b
    · exact congrArg Sum.inl (Subtype.ext (maskPoint_injective signs e))
    · exact False.elim (maskPoint_ne_opposite signs a b (fun hb => hproper (hb ▸ b.property)) e)
    · exact False.elim
        (maskPoint_ne_opposite signs b a (fun ha => hproper (ha ▸ a.property)) e.symm)
    · exact congrArg Sum.inr (Subtype.ext (maskPoint_injective (opposite signs) e))
  simpa only [Fintype.card_sum, Fintype.card_coe] using Fintype.card_le_of_injective embed hinj

theorem antipodal_support_bound
    (f : Point ι → ℝ) (hmid : Midpoint f) (hnonneg : ∀ p, 0 ≤ f p)
    (heven : ∀ signs, f (corner (opposite signs)) = f (corner signs))
    (v : ℝ) (hv : 0 < v) (hmass : v ≤ ∑ p : Point ι, f p) :
    2 ^ (Fintype.card ι + 1) - 1 ≤
      Fintype.card {p : Point ι // v / (6 : ℝ) ^ Fintype.card ι ≤ f p} := by
  classical
  have h := two_mask_families_le_support f hmid hnonneg heven v hv hmass (Fintype.card ι)
    Finset.univ (Finset.univ.erase Finset.univ)
    (fun s _ => s.card_le_univ) (Finset.notMem_erase _ _)
  have hden : (3 : ℝ) ^ Fintype.card ι * 2 ^ Fintype.card ι = 6 ^ Fintype.card ι := by
    rw [← mul_pow]
    norm_num
  rw [hden, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_finset] at h
  rw [pow_succ]
  have hpos : 0 < (2 : ℕ) ^ Fintype.card ι := pow_pos (by decide) _
  omega

private def smallMasks (k : ℕ) : Finset (Finset ι) :=
  Finset.univ.filter fun s : Finset ι => s.card ≤ k

omit [DecidableEq ι] in
private theorem card_smallMasks (k : ℕ) :
    (smallMasks (ι := ι) k).card = ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j := by
  classical
  have hfiber (j : ℕ) : (Finset.univ.filter fun s : Finset ι => s.card = j) =
      Finset.powersetCard j Finset.univ := by
    ext s
    simp [Finset.mem_powersetCard]
  have h := Finset.sum_card_fiberwise_eq_card_filter
    (s := (Finset.univ : Finset (Finset ι)))
    (t := Finset.range (k + 1))
    (g := fun s : Finset ι => s.card)
  calc
    (smallMasks (ι := ι) k).card =
        {s ∈ (Finset.univ : Finset (Finset ι)) | s.card ∈ Finset.range (k + 1)}.card := by
      simp [smallMasks, Finset.mem_range, Nat.lt_succ_iff]
    _ = ∑ j ∈ Finset.range (k + 1),
        {s ∈ (Finset.univ : Finset (Finset ι)) | s.card = j}.card := h.symm
    _ = ∑ j ∈ Finset.range (k + 1),
        (Finset.powersetCard j (Finset.univ : Finset ι)).card := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [hfiber]
    _ = ∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j := by
      simp [Finset.card_powersetCard]

theorem antipodal_support_bound_of_lt
    (f : Point ι → ℝ) (hmid : Midpoint f) (hnonneg : ∀ p, 0 ≤ f p)
    (heven : ∀ signs, f (corner (opposite signs)) = f (corner signs))
    (v : ℝ) (hv : 0 < v) (hmass : v ≤ ∑ p : Point ι, f p)
    (k : ℕ) (hk : k < Fintype.card ι) :
    2 * (∑ j ∈ Finset.range (k + 1), (Fintype.card ι).choose j) ≤
      Fintype.card {p : Point ι // v / ((3 : ℝ) ^ Fintype.card ι * 2 ^ k) ≤ f p} := by
  classical
  have h := two_mask_families_le_support f hmid hnonneg heven v hv hmass k
    (smallMasks k) (smallMasks k)
    (by
      intro s hs
      simp only [Finset.mem_union] at hs
      rcases hs with hs | hs <;> simpa [smallMasks] using hs)
    (by
      intro hmem
      have hcard : (Finset.univ : Finset ι).card ≤ k := by
        simpa [smallMasks] using hmem
      exact (not_le_of_gt hk) hcard)
  simpa only [card_smallMasks, two_mul] using h

end ComposableWitnessGeometry.QuantitativeAntipodalSupport

#print axioms ComposableWitnessGeometry.QuantitativeAntipodalSupport.antipodal_support_bound
#print axioms ComposableWitnessGeometry.QuantitativeAntipodalSupport.antipodal_support_bound_of_lt
