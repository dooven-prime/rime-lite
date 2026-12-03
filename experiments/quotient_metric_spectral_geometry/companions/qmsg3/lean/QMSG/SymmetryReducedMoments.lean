import QMSG.OrbitMomentReconstruction
import Mathlib.Data.ZMod.Basic

namespace QMSG.OrbitMoments

open scoped BigOperators

variable {I : Type*} [Fintype I]

theorem histogram_support_card_le_of_representatives (f : I → ℤ) (s : Finset ℤ)
    (hc : ∀ i, f i ∈ s) : (histogram f).toFinset.card ≤ s.card := by
  apply Finset.card_le_card
  intro x hx
  obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hx)
  exact hc i

/-- The mass is the shared number of positions, hence no separate
positive-order observation is needed for moment zero. -/
theorem histogram_eq_of_symmetry_reduced_moments (f g : I → ℤ) (r : ℕ) (hr : 0 < r)
    (hf : (histogram f).toFinset.card ≤ r) (hg : (histogram g).toFinset.card ≤ r)
    (h : ∀ k, 0 < k → k ≤ min (Fintype.card I) (2 * r - 1) →
      moment (histogram f) k = moment (histogram g) k) : histogram f = histogram g := by
  by_cases hN : Fintype.card I ≤ 2 * r - 1
  · exact histogram_eq_of_first_moments f g (by simpa [min_eq_left hN] using h)
  · apply histogram_eq_of_sparse_moments _ _ r hf hg
    intro k hk
    rcases k.eq_zero_or_pos with rfl | hp
    · simp [moment_zero, histogram]
    · exact h k hp (by omega)

theorem two_equal_weights_full_iff (x y : ℤ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * (2 * (x ^ 2 + y ^ 2)) < (2 * (x + y)) ^ 2 ↔ 0 < x ∧ 0 < y := by
  have h : (2 * (x + y)) ^ 2 - 2 * (2 * (x ^ 2 + y ^ 2)) = 8 * (x * y) := by ring
  constructor
  · intro he
    have hp : 0 < x * y := by omega
    exact ⟨lt_of_le_of_ne hx (fun e => by simp [← e] at hp),
      lt_of_le_of_ne hy (fun e => by simp [← e] at hp)⟩
  · rintro ⟨hx', hy'⟩
    have hp := mul_pos hx' hy'
    omega

theorem two_equal_weights_reconstruct (x y u v : ℤ)
    (h₁ : 2 * (x + y) = 2 * (u + v)) (h₂ : 2 * (x ^ 2 + y ^ 2) = 2 * (u ^ 2 + v ^ 2)) :
    (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  have hs : x + y = u + v := by omega
  have hq := congrArg (fun n : ℤ => n ^ 2) hs
  have hp : x * y = u * v := by nlinarith only [h₂, hq]
  have hm := congrArg (fun n : ℤ => x * n) hs
  have hz : (x - u) * (x - v) = 0 := by nlinarith only [hp, hm]
  rcases mul_eq_zero.mp hz with he | he
  · exact Or.inl ⟨by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega⟩

end QMSG.OrbitMoments

namespace QMSG.ModThreeSymmetries

abbrev Tangent := ZMod 3 × ZMod 3 × ZMod 3

def discriminant (x : Tangent) : ZMod 3 := x.1 ^ 2 + x.2.1 * x.2.2
def neg (x : Tangent) : Tangent := (-x.1, -x.2.1, -x.2.2)
def turn (x : Tangent) : Tangent := (-x.1, -x.2.2, -x.2.1)
def sign (x : Tangent) : Tangent := (x.1, -x.2.1, -x.2.2)

def images (x : Tangent) : Finset Tangent :=
  {x, neg x, turn x, neg (turn x), sign x, neg (sign x), turn (sign x), neg (turn (sign x))}

def representatives (D : ZMod 3) : Finset Tangent :=
  if D = 0 then {(0, 0, 0), (0, 0, 1), (1, 1, 2)}
  else if D = 1 then {(0, 1, 1), (1, 0, 0), (1, 0, 1)}
  else {(0, 1, 2), (1, 1, 1)}

/-- Finite certificate on 27 tangents. Keeping the zero orbit in the
D = 0 bucket is harmless for the uniform three-class bound. -/
theorem representatives_cover (x : Tangent) :
    ∃ y ∈ representatives (discriminant x), y ∈ images x := by
  have h : ∀ x : Tangent, ∃ y ∈ representatives (discriminant x), y ∈ images x := by decide
  exact h x

theorem representatives_card_le (D : ZMod 3) : (representatives D).card ≤ 3 := by
  have h : ∀ D : ZMod 3, (representatives D).card ≤ 3 := by decide
  exact h D

/-- The five-order conclusion needs only a bound on distinct values,
not a classification of the weights of an actual adjoint orbit. -/
theorem histogram_support_card_le_three {I : Type*} [Fintype I]
    (t : I → Tangent) (D : ZMod 3) (ht : ∀ i, discriminant (t i) = D)
    (f : Tangent → ℤ) (hn : ∀ x, f (neg x) = f x) (hj : ∀ x, f (turn x) = f x)
    (hd : ∀ x, f (sign x) = f x) :
    (OrbitMoments.histogram (f ∘ t)).toFinset.card ≤ 3 := by
  classical
  apply le_trans (OrbitMoments.histogram_support_card_le_of_representatives _
    ((representatives D).image f) ?_) (Finset.card_image_le.trans (representatives_card_le D))
  intro i
  obtain ⟨y, hy, hxy⟩ := representatives_cover (t i)
  rw [ht i] at hy
  refine Finset.mem_image.mpr ⟨y, hy, ?_⟩
  simp [images] at hxy
  rcases hxy with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
    simp [hn, hj, hd]

end QMSG.ModThreeSymmetries
