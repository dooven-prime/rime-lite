import QMSG.OrbitMomentReconstruction
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

namespace QMSG.OrbitMoments

/-- The moments for weights 8,2,2, divided by two. -/
def fixedMoment (x y z : ℝ) (k : ℕ) : ℝ := 4 * x ^ k + y ^ k + z ^ k

private theorem centered_identities (x y z : ℝ) (h : 4*x+y+z = 0) :
    let q := fixedMoment x y z 2
    fixedMoment x y z 3 = 60*x^3-6*q*x ∧
      fixedMoment x y z 4 = -180*x^4+12*q*x^2+q^2/2 ∧ 12*x^2 ≤ q := by
  have hz : z = -4*x-y := by linarith
  subst z
  dsimp only [fixedMoment]
  refine ⟨by ring, by ring, ?_⟩
  nlinarith only [sq_nonneg (2*x+y)]

private theorem centered_heavy_eq (x y z u v w : ℝ)
    (hx : 4*x+y+z = 0) (hu : 4*u+v+w = 0)
    (h₂ : fixedMoment x y z 2 = fixedMoment u v w 2)
    (h₃ : fixedMoment x y z 3 = fixedMoment u v w 3)
    (h₄ : fixedMoment x y z 4 = fixedMoment u v w 4) : x = u := by
  obtain ⟨hx₃, hx₄, hx₂⟩ := centered_identities x y z hx
  obtain ⟨hu₃, hu₄, _⟩ := centered_identities u v w hu
  let q := fixedMoment x y z 2
  change 12*x^2 ≤ q at hx₂
  have hf₃ : (x-u) * (10*(x^2+x*u+u^2)-q) = 0 := by
    rw [hx₃, hu₃, ← h₂] at h₃
    linear_combination h₃ / 6
  have hf₄ : (x^2-u^2) * (12*q-180*(x^2+u^2)) = 0 := by
    rw [hx₄, hu₄, ← h₂] at h₄
    linear_combination h₄
  by_contra hne
  have hs := (mul_eq_zero.mp hf₃).resolve_left (sub_ne_zero.mpr hne)
  rcases mul_eq_zero.mp hf₄ with he | he
  · have hfac : (x-u)*(x+u) = 0 := by linear_combination he
    have hsum := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
    have hneg : u = -x := by linarith
    have hnx : x ≠ 0 := fun hz => hne (by rw [hneg, hz, neg_zero])
    rw [hneg] at hs
    have hsx := sq_pos_of_ne_zero hnx
    nlinarith only [hs, hx₂, hsx]
  · have hz : (x-u)^2 = 0 := by linear_combination hs * (-(1/5 : ℝ)) + he * (-(1/60 : ℝ))
    rw [pow_two] at hz
    exact (sub_ne_zero.mpr hne) ((mul_eq_zero.mp hz).elim id id)

/-- The heavy value and the unordered pair of light values are
determined by four moments, including coincidences between values. -/
theorem fixed228_reconstruction (x y z u v w : ℝ)
    (h₁ : fixedMoment x y z 1 = fixedMoment u v w 1)
    (h₂ : fixedMoment x y z 2 = fixedMoment u v w 2)
    (h₃ : fixedMoment x y z 3 = fixedMoment u v w 3)
    (h₄ : fixedMoment x y z 4 = fixedMoment u v w 4) :
    x = u ∧ ((y = v ∧ z = w) ∨ (y = w ∧ z = v)) := by
  simp only [fixedMoment, pow_one] at h₁
  let m := (4*x+y+z)/6
  have hc₁ : 4*(x-m)+(y-m)+(z-m) = 0 := by dsimp [m]; ring
  have hc₁' : 4*(u-m)+(v-m)+(w-m) = 0 := by dsimp [m]; linear_combination -h₁
  have hc₂ : fixedMoment (x-m) (y-m) (z-m) 2 = fixedMoment (u-m) (v-m) (w-m) 2 := by
    simp only [fixedMoment] at h₂ ⊢
    linear_combination h₂ - 2*m*h₁
  have hc₃ : fixedMoment (x-m) (y-m) (z-m) 3 = fixedMoment (u-m) (v-m) (w-m) 3 := by
    simp only [fixedMoment] at h₂ h₃ ⊢
    linear_combination h₃ - 3*m*h₂ + 3*m^2*h₁
  have hc₄ : fixedMoment (x-m) (y-m) (z-m) 4 = fixedMoment (u-m) (v-m) (w-m) 4 := by
    simp only [fixedMoment] at h₂ h₃ h₄ ⊢
    linear_combination h₄ - 4*m*h₃ + 6*m^2*h₂ - 4*m^3*h₁
  have he := centered_heavy_eq _ _ _ _ _ _ hc₁ hc₁' hc₂ hc₃ hc₄
  have hx : x = u := by linarith
  subst u
  have hs : y+z = v+w := by linarith
  have hp : y*z = v*w := by
    have hsq := congrArg (fun t : ℝ => t^2) hs
    simp only [fixedMoment] at h₂
    linear_combination (hsq - h₂) / 2
  have hfac : (y-v)*(y-w) = 0 := by
    have hm := congrArg (fun t : ℝ => y*t) hs
    linear_combination hm - hp
  rcases mul_eq_zero.mp hfac with he | he
  · exact ⟨rfl, Or.inl ⟨by linarith, by linarith⟩⟩
  · exact ⟨rfl, Or.inr ⟨by linarith, by linarith⟩⟩

def fixed228Histogram (x y z : ℤ) : Multiset ℤ :=
  Multiset.replicate 8 x + Multiset.replicate 2 y + Multiset.replicate 2 z

def HasWeights228 (m : Multiset ℤ) : Prop := ∃ x y z, m = fixed228Histogram x y z

theorem moment_fixed228Histogram (x y z : ℤ) (k : ℕ) :
    moment (fixed228Histogram x y z) k = 8*x^k+2*y^k+2*z^k := by
  simp [moment, fixed228Histogram]
  ring

theorem histogram_eq_of_four_moments_weights228 {m n : Multiset ℤ}
    (hm : HasWeights228 m) (hn : HasWeights228 n)
    (h : ∀ k, 0 < k → k ≤ 4 → moment m k = moment n k) : m = n := by
  obtain ⟨x,y,z,rfl⟩ := hm
  obtain ⟨u,v,w,rfl⟩ := hn
  have he (k : ℕ) (hk : 0 < k) (hle : k ≤ 4) :
      fixedMoment x y z k = fixedMoment u v w k := by
    have hh := h k hk hle
    simp only [moment_fixed228Histogram] at hh
    have hh' : (8:ℝ)*(x:ℝ)^k+2*(y:ℝ)^k+2*(z:ℝ)^k =
        8*(u:ℝ)^k+2*(v:ℝ)^k+2*(w:ℝ)^k := by exact_mod_cast hh
    unfold fixedMoment
    linear_combination hh' / 2
  obtain ⟨hx, hs⟩ := fixed228_reconstruction _ _ _ _ _ _
    (he 1 (by decide) (by decide)) (he 2 (by decide) (by decide))
    (he 3 (by decide) (by decide)) (he 4 (by decide) (by decide))
  have hx' : x = u := by exact_mod_cast hx
  rcases hs with ⟨hy,hz⟩ | ⟨hy,hz⟩
  · have hy' : y = v := by exact_mod_cast hy
    have hz' : z = w := by exact_mod_cast hz
    rw [hx',hy',hz']
  · have hy' : y = w := by exact_mod_cast hy
    have hz' : z = v := by exact_mod_cast hz
    simp only [hx', hy', hz', fixed228Histogram, add_assoc]
    rw [add_comm (Multiset.replicate 2 w)]

/-- Three orders fail even for positive real assignments. The heavy
values differ, so the two real weighted histograms cannot coincide. -/
theorem fixed228_three_moments_not_enough_real :
    ∃ x y z u v w : ℝ, (0<x ∧ 0<y ∧ 0<z ∧ 0<u ∧ 0<v ∧ 0<w) ∧
      x ≠ u ∧ ∀ k, 0 < k → k ≤ 3 → fixedMoment x y z k = fixedMoment u v w k := by
  have ha := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 29)
  have hb := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 11)
  have ha0 := Real.sqrt_nonneg 29
  have hb0 := Real.sqrt_nonneg 11
  have hal : Real.sqrt 29 < 8 := by nlinarith only [ha, ha0]
  have hbl : Real.sqrt 11 < 6 := by nlinarith only [hb, hb0]
  refine ⟨11, 8+Real.sqrt 29, 8-Real.sqrt 29, 12, 6+Real.sqrt 11, 6-Real.sqrt 11,
    ⟨by norm_num, by linarith, by linarith, by norm_num, by linarith, by linarith⟩, by norm_num, ?_⟩
  intro k hlo hhi
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl
  · unfold fixedMoment
    ring
  · unfold fixedMoment
    linear_combination 2*ha - 2*hb
  · unfold fixedMoment
    linear_combination 48*ha - 36*hb

end QMSG.OrbitMoments
