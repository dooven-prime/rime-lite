import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.Module.Submodule.Range

/-!
# Reusable image--kernel composition interface

The matrix-level image--kernel criterion used by Paper III is an instance of
the following linear-map statement.  Keeping this theorem at the level of
`LinearMap` makes the kernel compatibility interface available to other
finite-dimensional models without importing the Paper III matrix realization.
-/

namespace Paper3

/-- The composite `A.comp B` vanishes exactly when `range B` lies in `ker A`. -/
theorem linearMap_comp_eq_zero_iff_range_le_ker
    {R V W X : Type*}
    [Semiring R]
    [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    [AddCommMonoid X] [Module R X]
    (A : W →ₗ[R] X) (B : V →ₗ[R] W) :
    A.comp B = 0 ↔ LinearMap.range B ≤ LinearMap.ker A := by
  constructor
  · intro h w hw
    obtain ⟨v, rfl⟩ := hw
    have hv := congrArg (fun f : V →ₗ[R] X => f v) h
    exact (LinearMap.mem_ker).mpr (by simpa using hv)
  · intro h
    apply LinearMap.ext
    intro v
    apply (LinearMap.mem_ker).mp
    apply h
    exact ⟨v, rfl⟩

/-- A linear composite is nonzero exactly when the second map's image contains
a vector not annihilated by the first map. -/
theorem linearMap_comp_ne_zero_iff_exists_range
    {R V W X : Type*}
    [Semiring R]
    [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    [AddCommMonoid X] [Module R X]
    (A : W →ₗ[R] X) (B : V →ₗ[R] W) :
    A.comp B ≠ 0 ↔ ∃ w ∈ LinearMap.range B, A w ≠ 0 := by
  constructor
  · intro h
    by_contra hn
    apply h
    apply (linearMap_comp_eq_zero_iff_range_le_ker A B).2
    intro w hw
    apply (LinearMap.mem_ker).mpr
    by_contra hwA
    exact hn ⟨w, hw, hwA⟩
  · rintro ⟨w, hw, hwA⟩ h
    exact hwA ((LinearMap.mem_ker).mp
      (((linearMap_comp_eq_zero_iff_range_le_ker A B).1 h) hw))

/-- Injectivity of `A` on the image of a nonzero `B` prevents the composite
`A.comp B` from vanishing. -/
theorem linearMap_comp_ne_zero_of_injective_on_range
    {R V W X : Type*}
    [Semiring R]
    [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    [AddCommMonoid X] [Module R X]
    (A : W →ₗ[R] X) (B : V →ₗ[R] W) (hB : B ≠ 0)
    (hinj : ∀ w ∈ LinearMap.range B, A w = 0 → w = 0) :
    A.comp B ≠ 0 := by
  rw [linearMap_comp_ne_zero_iff_exists_range]
  by_contra hn
  apply hB
  apply LinearMap.ext
  intro v
  apply hinj (B v) (LinearMap.mem_range_self B v)
  by_contra hv
  exact hn ⟨B v, LinearMap.mem_range_self B v, hv⟩

/-- If `B` and `C` have the same image, any witness that `A` is nonzero on
`range C` also certifies that `A.comp B` is nonzero. -/
theorem linearMap_comp_ne_zero_of_range_eq
    {R V W X : Type*}
    [Semiring R]
    [AddCommMonoid V] [Module R V]
    [AddCommMonoid W] [Module R W]
    [AddCommMonoid X] [Module R X]
    (A : W →ₗ[R] X) (B C : V →ₗ[R] W)
    (hrange : LinearMap.range B = LinearMap.range C)
    (hA : ∃ w ∈ LinearMap.range C, A w ≠ 0) :
    A.comp B ≠ 0 := by
  rw [linearMap_comp_ne_zero_iff_exists_range, hrange]
  exact hA

end Paper3
