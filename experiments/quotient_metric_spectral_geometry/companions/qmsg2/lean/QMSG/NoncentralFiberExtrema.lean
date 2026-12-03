import QMSG.FiniteAreaLift
import QMSG.FibreAmplitude

/-! All-parameter central and noncentral fibre extrema for the four-letter
finite Heisenberg metric. The proofs use integer area capacities and actual
finite words, including the short-word exclusion of modular horizontal lifts.
No primality assumption or externally supplied distance formula is used. -/

namespace QMSG.Heisenberg

def balanced (s : ℕ) : ℕ := (s / 2) * (s - s / 2)

theorem balanced_eq_div (s : ℕ) : balanced s = s * s / 4 := by
  have hs : s % 2 < 2 := Nat.mod_lt _ (by omega)
  have he : s % 2 + 2 * (s / 2) = s := Nat.mod_add_div _ _
  unfold balanced
  have hl : s / 2 ≤ s := Nat.div_le_self _ _
  have hsub : s - s / 2 + s / 2 = s := by omega
  have hsplit : s - s / 2 = s / 2 + s % 2 := by omega
  rw [hsplit]
  have hsq : s * s = 4 * ((s / 2) * (s / 2 + s % 2)) + s % 2 := by
    have hhe := congrArg (fun t : ℕ => t * t) he
    interval_cases s % 2 <;> nlinarith
  rw [hsq]
  omega

theorem product_le_balanced (a b : ℕ) : a * b ≤ balanced (a + b) := by
  rw [balanced_eq_div]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
  nlinarith [sq_nonneg ((a : ℤ) - b)]

theorem balanced_mono : Monotone balanced := by
  intro a b hab
  rw [balanced_eq_div, balanced_eq_div]
  exact Nat.div_le_div_right (Nat.mul_self_le_mul_self hab)

private theorem capacity_exists (h : ℕ) : ∃ s, h ≤ balanced s := by
  refine ⟨2 * h, ?_⟩
  have hs : 2 * h - h = h := by omega
  simpa [balanced, hs] using Nat.le_mul_self h

def areaThreshold (h : ℕ) : ℕ := Nat.find (capacity_exists h)

theorem threshold_capacity (h : ℕ) : h ≤ balanced (areaThreshold h) := Nat.find_spec (capacity_exists h)

theorem threshold_minimal (h s : ℕ) (hs : s < areaThreshold h) : balanced s < h := by
  have hh := Nat.find_min (capacity_exists h) hs
  omega

theorem threshold_le (h s : ℕ) (hs : h ≤ balanced s) : areaThreshold h ≤ s := Nat.find_min' (capacity_exists h) hs

theorem threshold_large {h : ℕ} (hh : 6 ≤ h) : 5 ≤ areaThreshold h := by
  have hc := threshold_capacity h
  by_contra hnot
  have hk : areaThreshold h ≤ 4 := by omega
  have hb := balanced_mono hk
  have hfour : balanced 4 = 4 := by decide
  rw [hfour] at hb
  omega

theorem threshold_lt_half {h : ℕ} (hh : 6 ≤ h) : areaThreshold h ≤ h - 1 := by
  apply threshold_le
  rw [balanced_eq_div]
  apply (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr
  nlinarith [show h - 1 + 1 = h by omega]

theorem threshold_is_ceil_sqrt (h s : ℕ) : areaThreshold h ≤ s ↔ 4 * h ≤ s * s := by
  constructor
  · intro hs
    have hc := (threshold_capacity h).trans (balanced_mono hs)
    rw [balanced_eq_div] at hc
    simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mp hc
  · intro hs
    apply threshold_le
    rw [balanced_eq_div]
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 4)).mpr (by simpa [Nat.mul_comm] using hs)

private theorem signed_minAbs (u : ZMod m) :
    (if decide (u.valMinAbs < 0) then -(u.valMinAbs.natAbs : ℤ) else u.valMinAbs.natAbs)
      = u.valMinAbs := by
  split_ifs <;> simp_all [abs_of_neg, abs_of_nonneg]

theorem nonzero_width_allocations (a b h : ℕ) (hh : 6 ≤ h) (hab : a + b ≠ 0) :
    ∃ i j : ℕ, i + j = areaThreshold h - 1 ∧
      2 * h ≤ 2 * (a + i) * (b + j) - a * b := by
  let K := areaThreshold h
  have hk : 5 ≤ K := threshold_large hh
  have hc : h ≤ (K / 2) * (K - K / 2) := threshold_capacity h
  have hp : 1 ≤ K / 2 := by omega
  have hq : 1 ≤ K - K / 2 := by omega
  have hbalance : K / 2 - 1 + 1 = K / 2 := by omega
  by_cases ha : 1 ≤ a
  · refine ⟨K / 2 - 1, K - K / 2, by omega, ?_⟩
    have hpos := Nat.mul_le_mul (show 1 + (K / 2 - 1) ≤ a + (K / 2 - 1) by omega)
      (show K - K / 2 ≤ b + (K - K / 2) by omega)
    have hmon : 2 * ((K / 2) * (K - K / 2)) + a * b ≤
        2 * (a + (K / 2 - 1)) * (b + (K - K / 2)) := by
      have hprod := Nat.mul_le_mul (show 1 ≤ a by omega) (show 0 ≤ b by omega)
      have habj := Nat.mul_le_mul_right (K - K / 2) ha
      nlinarith
    omega
  · have ha0 : a = 0 := by omega
    have hb : 1 ≤ b := by omega
    refine ⟨K - K / 2, K / 2 - 1, by omega, ?_⟩
    subst a
    have hmul := Nat.mul_le_mul_left (K - K / 2) (show K / 2 ≤ b + (K / 2 - 1) by omega)
    simp only [zero_add, zero_mul, Nat.sub_zero]
    nlinarith

noncomputable def heisenbergFibreAmplitude (m : ℕ) [NeZero m] (u v : ZMod m) : ℕ :=
  (finiteAlphabet m).fibreAmplitude (horizontalProjection m) (horizontalProjection_surjective m)
    (Multiplicative.ofAdd (u, v))

theorem noncentral_point_wordLength_bound (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) (hnon : p.px ≠ 0 ∨ p.py ≠ 0) :
    (finiteAlphabet m).wordLength p ≤ quotientCost p.px p.py + 2 * (areaThreshold (m / 2) - 1) := by
  let a := p.px.valMinAbs.natAbs
  let b := p.py.valMinAbs.natAbs
  have hab : a + b ≠ 0 := by
    intro heq
    have ha : p.px.valMinAbs = 0 := by dsimp [a] at heq; omega
    have hb : p.py.valMinAbs = 0 := by dsimp [b] at heq; omega
    have hau : p.px = 0 := (ZMod.valMinAbs_eq_zero _).mp ha
    have hbv : p.py = 0 := (ZMod.valMinAbs_eq_zero _).mp hb
    rcases hnon with h | h <;> contradiction
  obtain ⟨i, j, hij, hw⟩ := nonzero_width_allocations a b (m / 2) (by omega) hab
  have hprod : a * b ≤ 2 * (a + i) * (b + j) := by nlinarith
  have hwz : (m : ℤ) - 1 ≤ 2 * (a + i : ℤ) * (b + j) - (a : ℤ) * b := by
    have hnat : m - 1 ≤ 2 * (a + i) * (b + j) - a * b := by omega
    have hcast : ((2 * (a + i) * (b + j) - a * b : ℕ) : ℤ) =
        2 * (a + i : ℤ) * (b + j) - (a : ℤ) * b := by
      rw [Nat.cast_sub hprod]; push_cast; ring
    rw [← hcast]
    have hnz : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [← hnz]
    exact_mod_cast hnat
  have h := fibre_bound_of_area_width m a b i j
    (decide (p.px.valMinAbs < 0)) (decide (p.py.valMinAbs < 0)) hwz p.pz
  have heq : (⟨((if decide (p.px.valMinAbs < 0) then -(a : ℤ) else a) : ZMod m),
      ((if decide (p.py.valMinAbs < 0) then -(b : ℤ) else b) : ZMod m), p.pz⟩ : Point (ZMod m)) = p := by
    apply Point.ext
    · have hax := congrArg (fun t : ℤ => (t : ZMod m)) (signed_minAbs p.px)
      by_cases hs : p.px.valMinAbs < 0 <;> simpa [a, hs] using hax
    · have hby := congrArg (fun t : ℤ => (t : ZMod m)) (signed_minAbs p.py)
      by_cases hs : p.py.valMinAbs < 0 <;> simpa [b, hs] using hby
    · rfl
  rw [heq, hij] at h
  exact h

/-- The strict noncentral upper bound is certified on the actual finite
group and the word metric of its four marked letters. -/
theorem noncentral_fibre_amplitude_le (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (u v : ZMod m) (hnon : u ≠ 0 ∨ v ≠ 0) :
    heisenbergFibreAmplitude m u v ≤ 2 * (areaThreshold (m / 2) - 1) := by
  obtain ⟨p, hp, heq⟩ := (finiteAlphabet m).fibreAmplitude_attained
    (horizontalProjection m) (horizontalProjection_surjective m) (Multiplicative.ofAdd (u, v))
  have hxy : p.px = u ∧ p.py = v := Prod.mk.inj (congrArg Multiplicative.toAdd hp)
  have h := noncentral_point_wordLength_bound m hm p (by simpa [hxy.1, hxy.2] using hnon)
  have hq := horizontal_wordLength m u v
  change (finiteAlphabet m).wordLength p - (horizontalAlphabet m).wordLength (Multiplicative.ofAdd (p.px, p.py)) =
    heisenbergFibreAmplitude m u v at heq
  rw [hxy.1, hxy.2, hq] at heq
  rw [hxy.1, hxy.2] at h
  omega

private theorem min_centre_abs (m : ℕ) [NeZero m] (c : ℤ)
    (hc : (c : ZMod m) = (m / 2 : ℕ)) : ((m / 2 : ℕ) : ℤ) ≤ |c| := by
  let h : ℕ := m / 2
  have he : ((Int.ofNat h : ℤ) : ZMod m) = (c : ZMod m) := by
    simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using hc.symm
  have hn := ZMod.natAbs_min_of_le_div_two m (Int.ofNat h) c he (show (Int.ofNat h).natAbs ≤ m / 2 from le_refl _)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hn

private theorem exact_nonnegative_counts (w : List Letter) (a b : ℕ)
    (hx : x w = a) (hy : y w = b) :
    HasCounts a b (w.count .xm) (w.count .ym) w := by
  have hxc := x_counts w
  have hyc := y_counts w
  dsimp [HasCounts]
  omega

private theorem fixed_counts_abs_area {a b i j : ℕ} {w : List Letter}
    (hw : HasCounts a b i j w) : |area w| ≤ (a + i : ℤ) * (b + j) := by
  obtain ⟨hl, hu⟩ := fixed_counts_bounds hw
  rw [abs_le]
  constructor
  · have hp : (0 : ℤ) ≤ (a : ℤ) * b := by positivity
    linarith
  · exact hu

theorem central_wordLength_le (m : ℕ) [NeZero m] (z : ZMod m) :
    (finiteAlphabet m).wordLength ⟨0, 0, z⟩ ≤ 2 * areaThreshold (m / 2) := by
  let K := areaThreshold (m / 2)
  have hc := threshold_capacity (m / 2)
  change m / 2 ≤ (K / 2) * (K - K / 2) at hc
  have hwidth : (m : ℤ) - 1 ≤ 2 * ((0 : ℕ) + (K / 2 : ℕ) : ℤ) *
      ((0 : ℕ) + (K - K / 2 : ℕ) : ℤ) - 0 * 0 := by
    have hn : m - 1 ≤ 2 * ((K / 2) * (K - K / 2)) := by omega
    have hn' : ((m - 1 : ℕ) : ℤ) ≤ 2 * (((K / 2 : ℕ) : ℤ) * ((K - K / 2 : ℕ) : ℤ)) := by exact_mod_cast hn
    have hm : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by have := NeZero.pos m; omega)]; simp
    rw [hm] at hn'
    nlinarith
  have h := fibre_bound_of_area_width m 0 0 (K / 2) (K - K / 2) false false hwidth z
  have hsum : K / 2 + (K - K / 2) = K := by omega
  simpa [hsum] using h

theorem central_midpoint_wordLength (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    (finiteAlphabet m).wordLength ⟨0, 0, (m / 2 : ℕ)⟩ = 2 * areaThreshold (m / 2) := by
  apply Nat.le_antisymm (central_wordLength_le m _)
  by_contra hnot
  obtain ⟨w, hw, hlen⟩ := (finiteAlphabet m).wordLength_attained ⟨0, 0, (m / 2 : ℕ)⟩
  have hk := threshold_lt_half (h := m / 2) (by omega)
  have hshort : w.length < m := by omega
  have hp := (finite_word_lift_iff m w _).mp hw
  obtain ⟨hx, hy⟩ := short_zero_lift w hshort hp.1 hp.2.1
  have hc := exact_nonnegative_counts w 0 0 hx hy
  have hl := fixed_counts_length hc
  have ha := fixed_counts_abs_area hc
  norm_num only [Nat.cast_zero, zero_add] at ha
  have hb := product_le_balanced (w.count .xm) (w.count .ym)
  have hsum : w.count .xm + w.count .ym < areaThreshold (m / 2) := by omega
  have hcap := threshold_minimal (m / 2) _ hsum
  have hz := min_centre_abs m (area w) hp.2.2
  have hprod : ((w.count .xm : ℤ) * w.count .ym) < ((m / 2 : ℕ) : ℤ) := by exact_mod_cast hb.trans_lt hcap
  linarith

theorem central_fibre_amplitude (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    heisenbergFibreAmplitude m 0 0 = 2 * areaThreshold (m / 2) := by
  have hq : quotientCost (0 : ZMod m) 0 = 0 := by simp [quotientCost]
  have hmid := central_midpoint_wordLength m hm
  have hlo := (finiteAlphabet m).premium_le_fibreAmplitude (horizontalProjection m)
    (horizontalProjection_surjective m) (⟨0, 0, (m / 2 : ℕ)⟩ : Point (ZMod m))
  change (finiteAlphabet m).wordLength _ - (horizontalAlphabet m).wordLength 1 ≤
    heisenbergFibreAmplitude m 0 0 at hlo
  simp only [QMSG.GeneratingAlphabet.wordLength_one, Nat.sub_zero] at hlo
  rw [hmid] at hlo
  obtain ⟨p, hp, heq⟩ := (finiteAlphabet m).fibreAmplitude_attained
    (horizontalProjection m) (horizontalProjection_surjective m) (Multiplicative.ofAdd (0, 0))
  have hxy : p.px = 0 ∧ p.py = 0 := Prod.mk.inj (congrArg Multiplicative.toAdd hp)
  have hhi := central_wordLength_le m p.pz
  have hpoint : (⟨0, 0, p.pz⟩ : Point (ZMod m)) = p := Point.ext hxy.1.symm hxy.2.symm rfl
  rw [hpoint] at hhi
  change (finiteAlphabet m).wordLength p - (horizontalAlphabet m).wordLength (Multiplicative.ofAdd (p.px, p.py)) =
    heisenbergFibreAmplitude m 0 0 at heq
  rw [hxy.1, hxy.2, horizontal_wordLength, hq, Nat.sub_zero] at heq
  omega

theorem kernel_radius (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    (finiteAlphabet m).kernelRadius (horizontalProjection m) = 2 * areaThreshold (m / 2) := by
  have hc := central_fibre_amplitude m hm
  change (finiteAlphabet m).fibreAmplitude (horizontalProjection m)
    (horizontalProjection_surjective m) 1 = _ at hc
  simpa only [QMSG.GeneratingAlphabet.fibreAmplitude_one] using hc

private theorem short_axis_lift (m : ℕ) [NeZero m] (w : List Letter)
    (hlen : w.length + 1 < m) (hx : (x w : ZMod m) = 1) (hy : (y w : ZMod m) = 0) :
    x w = 1 ∧ y w = 0 := by
  have hb := horizontal_length_bound w
  have hxd : (m : ℤ) ∣ 1 - x w :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x w) 1 m).mp (by simpa using hx)
  have hyd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  have hxabs : |1 - x w| < m := by
    rw [abs_lt]
    have ha := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (y w))) hb))
    omega
  have hyabs : |y w| < m := by have := abs_nonneg (x w); omega
  have hzero := Int.eq_zero_of_abs_lt_dvd hxd hxabs
  exact ⟨by omega, Int.eq_zero_of_abs_lt_dvd hyd hyabs⟩

theorem axis_midpoint_wordLength (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    (finiteAlphabet m).wordLength ⟨1, 0, (m / 2 : ℕ)⟩ = 2 * areaThreshold (m / 2) - 1 := by
  have hK := threshold_large (h := m / 2) (by omega)
  have : Fact (1 < m) := ⟨by omega⟩
  have hq : quotientCost (1 : ZMod m) 0 = 1 := by
    have hv : (1 : ZMod m).valMinAbs = 1 := by
      simpa using ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
    simp [quotientCost, hv]
  apply Nat.le_antisymm
  · have h := noncentral_point_wordLength_bound m hm ⟨1, 0, (m / 2 : ℕ)⟩
      (Or.inl (one_ne_zero : (1 : ZMod m) ≠ 0))
    rw [hq] at h
    omega
  · by_contra hnot
    obtain ⟨w, hw, hlen⟩ := (finiteAlphabet m).wordLength_attained ⟨1, 0, (m / 2 : ℕ)⟩
    have hk := threshold_lt_half (h := m / 2) (by omega)
    have hshort : w.length + 1 < m := by omega
    have hp := (finite_word_lift_iff m w _).mp hw
    obtain ⟨hx, hy⟩ := short_axis_lift m w hshort hp.1 hp.2.1
    have hc := exact_nonnegative_counts w 1 0 hx hy
    have hl := fixed_counts_length hc
    have ha := fixed_counts_abs_area hc
    norm_num only [Nat.cast_zero, Nat.cast_one, zero_add] at ha
    have hb := product_le_balanced (1 + w.count .xm) (w.count .ym)
    have hsum : 1 + w.count .xm + w.count .ym < areaThreshold (m / 2) := by omega
    have hcap := threshold_minimal (m / 2) _ hsum
    have hz := min_centre_abs m (area w) hp.2.2
    have hprod : ((1 + w.count .xm : ℤ) * w.count .ym) < ((m / 2 : ℕ) : ℤ) := by exact_mod_cast hb.trans_lt hcap
    linarith

theorem axis_fibre_amplitude (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    heisenbergFibreAmplitude m 1 0 = 2 * (areaThreshold (m / 2) - 1) := by
  have hK := threshold_large (h := m / 2) (by omega)
  have : Fact (1 < m) := ⟨by omega⟩
  have hq : quotientCost (1 : ZMod m) 0 = 1 := by
    have hv : (1 : ZMod m).valMinAbs = 1 := by
      simpa using ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
    simp [quotientCost, hv]
  have hmid := axis_midpoint_wordLength m hm
  have hlo := (finiteAlphabet m).premium_le_fibreAmplitude (horizontalProjection m)
    (horizontalProjection_surjective m) (⟨1, 0, (m / 2 : ℕ)⟩ : Point (ZMod m))
  change (finiteAlphabet m).wordLength _ - (horizontalAlphabet m).wordLength (Multiplicative.ofAdd (1, 0)) ≤
    heisenbergFibreAmplitude m 1 0 at hlo
  rw [horizontal_wordLength, hq, hmid] at hlo
  have hhi := noncentral_fibre_amplitude_le m hm 1 0 (Or.inl (one_ne_zero : (1 : ZMod m) ≠ 0))
  omega

theorem noncentral_strict (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (u v : ZMod m) (hnon : u ≠ 0 ∨ v ≠ 0) :
    heisenbergFibreAmplitude m u v < heisenbergFibreAmplitude m 0 0 := by
  rw [central_fibre_amplitude m hm]
  have hK := threshold_large (h := m / 2) (by omega)
  have h := noncentral_fibre_amplitude_le m hm u v hnon
  omega

theorem fibre_amplitude_eq_central_iff (m : ℕ) [NeZero m] (hm : 12 ≤ m) (u v : ZMod m) :
    heisenbergFibreAmplitude m u v = heisenbergFibreAmplitude m 0 0 ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro heq
    by_contra hn
    have hnon : u ≠ 0 ∨ v ≠ 0 := by tauto
    have := noncentral_strict m hm u v hnon
    omega
  · rintro ⟨rfl, rfl⟩; rfl

theorem noncentral_maximum_attained (m : ℕ) [NeZero m] (hm : 12 ≤ m) :
    ∃ u v : ZMod m, (u ≠ 0 ∨ v ≠ 0) ∧
      heisenbergFibreAmplitude m u v = 2 * (areaThreshold (m / 2) - 1) ∧
      ∀ a b : ZMod m, (a ≠ 0 ∨ b ≠ 0) →
        heisenbergFibreAmplitude m a b ≤ heisenbergFibreAmplitude m u v := by
  have : Fact (1 < m) := ⟨by omega⟩
  refine ⟨1, 0, Or.inl one_ne_zero, axis_fibre_amplitude m hm, ?_⟩
  intro a b hab
  rw [axis_fibre_amplitude m hm]
  exact noncentral_fibre_amplitude_le m hm a b hab

private theorem point_premium_eq (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    (finiteAlphabet m).premium (horizontalProjection m) (horizontalProjection_surjective m) p =
      (finiteAlphabet m).wordLength p - quotientCost p.px p.py := by
  change (finiteAlphabet m).wordLength p -
    (horizontalAlphabet m).wordLength (Multiplicative.ofAdd (p.px, p.py)) = _
  rw [horizontal_wordLength]

private theorem amplitude_le_of_point_bound (m : ℕ) [NeZero m] (u v : ZMod m) (B : ℕ)
    (hb : ∀ p : Point (ZMod m), p.px = u → p.py = v →
      (finiteAlphabet m).wordLength p - quotientCost u v ≤ B) :
    heisenbergFibreAmplitude m u v ≤ B := by
  obtain ⟨p, hp, heq⟩ := (finiteAlphabet m).fibreAmplitude_attained
    (horizontalProjection m) (horizontalProjection_surjective m) (Multiplicative.ofAdd (u, v))
  have hxy : p.px = u ∧ p.py = v := Prod.mk.inj (congrArg Multiplicative.toAdd hp)
  rw [point_premium_eq, hxy.1, hxy.2] at heq
  change (finiteAlphabet m).wordLength p - quotientCost u v = heisenbergFibreAmplitude m u v at heq
  rw [← heq]
  exact hb p hxy.1 hxy.2

private theorem point_bound_of_amplitude (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    (finiteAlphabet m).wordLength p - quotientCost p.px p.py ≤
      heisenbergFibreAmplitude m p.px p.py := by
  have h := (finiteAlphabet m).premium_le_fibreAmplitude
    (horizontalProjection m) (horizontalProjection_surjective m) p
  rw [point_premium_eq] at h
  exact h

theorem fibreAmplitude_reflectX (m : ℕ) [NeZero m] (u v : ZMod m) :
    heisenbergFibreAmplitude m (-u) v = heisenbergFibreAmplitude m u v := by
  have bound : ∀ u v : ZMod m, heisenbergFibreAmplitude m (-u) v ≤ heisenbergFibreAmplitude m u v := by
    intro u v
    apply amplitude_le_of_point_bound
    intro p hx hy
    have h := point_bound_of_amplitude m (pointReflectX p)
    rw [wordLength_reflectX] at h
    simpa [pointReflectX, hx, hy, quotientCost] using h
  exact le_antisymm (bound u v) (by simpa using bound (-u) v)

theorem fibreAmplitude_reflectY (m : ℕ) [NeZero m] (u v : ZMod m) :
    heisenbergFibreAmplitude m u (-v) = heisenbergFibreAmplitude m u v := by
  have bound : ∀ u v : ZMod m, heisenbergFibreAmplitude m u (-v) ≤ heisenbergFibreAmplitude m u v := by
    intro u v
    apply amplitude_le_of_point_bound
    intro p hx hy
    have h := point_bound_of_amplitude m (pointReflectY p)
    rw [wordLength_reflectY] at h
    simpa [pointReflectY, hx, hy, quotientCost] using h
  exact le_antisymm (bound u v) (by simpa using bound u (-v))

theorem fibreAmplitude_exchange (m : ℕ) [NeZero m] (u v : ZMod m) :
    heisenbergFibreAmplitude m v u = heisenbergFibreAmplitude m u v := by
  have bound : ∀ u v : ZMod m, heisenbergFibreAmplitude m v u ≤ heisenbergFibreAmplitude m u v := by
    intro u v
    apply amplitude_le_of_point_bound
    intro p hx hy
    have h := point_bound_of_amplitude m (pointExchange p)
    rw [wordLength_exchange] at h
    simpa [pointExchange, hx, hy, quotientCost, Nat.add_comm] using h
  exact le_antisymm (bound u v) (bound v u)

def IsAxialUnit {m : ℕ} (u v : ZMod m) : Prop :=
  ((u = 1 ∨ u = -1) ∧ v = 0) ∨ (u = 0 ∧ (v = 1 ∨ v = -1))

def IsDiagonalUnit {m : ℕ} (u v : ZMod m) : Prop :=
  (u = 1 ∨ u = -1) ∧ (v = 1 ∨ v = -1)

theorem axial_fibre_amplitude (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (u v : ZMod m) (haxis : IsAxialUnit u v) :
    heisenbergFibreAmplitude m u v = 2 * (areaThreshold (m / 2) - 1) := by
  rcases haxis with ⟨hu, rfl⟩ | ⟨rfl, hv⟩
  · rcases hu with rfl | rfl
    · exact axis_fibre_amplitude m hm
    · rw [fibreAmplitude_reflectX]; exact axis_fibre_amplitude m hm
  · rw [fibreAmplitude_exchange]
    rcases hv with rfl | rfl
    · exact axis_fibre_amplitude m hm
    · rw [fibreAmplitude_reflectX]; exact axis_fibre_amplitude m hm

def ExceptionalDiagonal (m : ℕ) : Prop :=
  m % 2 = 1 ∧ balanced (areaThreshold (m / 2)) = m / 2

theorem exceptionalDiagonal_iff (m : ℕ) : ExceptionalDiagonal m ↔
    m % 2 = 1 ∧ areaThreshold (m / 2) ^ 2 / 4 = m / 2 := by
  simp only [ExceptionalDiagonal, balanced_eq_div, pow_two]

private theorem width_monotone (a b i j c d : ℕ) (ha : c ≤ a) (hb : d ≤ b) :
    2 * (c + i) * (d + j) + a * b ≤ 2 * (a + i) * (b + j) + c * d := by
  have h1 := Nat.mul_le_mul_right j ha
  have h2 := Nat.mul_le_mul_right i hb
  have h3 := Nat.mul_le_mul ha hb
  nlinarith

theorem next_width_allocations (m a b : ℕ) (hm : 12 ≤ m)
    (hab : 2 ≤ a ∨ 2 ≤ b ∨ (a = 1 ∧ b = 1 ∧ ¬ ExceptionalDiagonal m)) :
    ∃ i j : ℕ, i + j = areaThreshold (m / 2) - 2 ∧
      m - 1 + a * b ≤ 2 * (a + i) * (b + j) := by
  let K := areaThreshold (m / 2)
  have hk : 5 ≤ K := threshold_large (by omega)
  have hc : m / 2 ≤ (K / 2) * (K - K / 2) := threshold_capacity _
  have hp : 2 ≤ K / 2 := by omega
  have hq : 2 ≤ K - K / 2 := by omega
  have hc2 : m - 1 ≤ 2 * ((K / 2) * (K - K / 2)) := by omega
  rcases hab with ha | hb | ⟨rfl, rfl, hno⟩
  · refine ⟨K / 2 - 2, K - K / 2, by omega, ?_⟩
    have hs : 2 + (K / 2 - 2) = K / 2 := by omega
    have hw := width_monotone a b (K / 2 - 2) (K - K / 2) 2 0 ha (by omega)
    rw [hs] at hw
    simp only [zero_add, mul_zero] at hw
    nlinarith
  · refine ⟨K - K / 2, K / 2 - 2, by omega, ?_⟩
    have hs : 2 + (K / 2 - 2) = K / 2 := by omega
    have hw := width_monotone a b (K - K / 2) (K / 2 - 2) 0 2 (by omega) hb
    rw [hs] at hw
    simp only [zero_add, zero_mul] at hw
    nlinarith
  · refine ⟨K / 2 - 1, K - K / 2 - 1, by omega, ?_⟩
    have hpa : 1 + (K / 2 - 1) = K / 2 := by omega
    have hqa : 1 + (K - K / 2 - 1) = K - K / 2 := by omega
    rw [hpa, hqa]
    change ¬ (m % 2 = 1 ∧ balanced K = m / 2) at hno
    have he := Nat.mod_add_div m 2
    have hr := Nat.mod_lt m (by omega : 0 < 2)
    have hbal : balanced K = (K / 2) * (K - K / 2) := rfl
    have hcK : m / 2 ≤ balanced K := threshold_capacity _
    have hfull : m ≤ 2 * balanced K := by omega
    rw [hbal] at hfull
    nlinarith [Nat.sub_add_cancel (show 1 ≤ m by omega)]

private theorem minAbs_one_iff (m : ℕ) [NeZero m] (hm : 12 ≤ m) (u : ZMod m) :
    u.valMinAbs.natAbs = 1 ↔ u = 1 ∨ u = -1 := by
  have hv : (1 : ZMod m).valMinAbs = 1 := by
    simpa using ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
  have h := ZMod.natAbs_valMinAbs_eq_natAbs_valMinAbs (a := u) (b := (1 : ZMod m))
  simpa [hv] using h

theorem remaining_fibre_amplitude_le (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (u v : ZMod m) (hnon : u ≠ 0 ∨ v ≠ 0) (haxis : ¬ IsAxialUnit u v)
    (hdiag : ¬ (IsDiagonalUnit u v ∧ ExceptionalDiagonal m)) :
    heisenbergFibreAmplitude m u v ≤ 2 * (areaThreshold (m / 2) - 2) := by
  let a := u.valMinAbs.natAbs
  let b := v.valMinAbs.natAbs
  have ha0 : a = 0 ↔ u = 0 := by simp [a]
  have hb0 : b = 0 ↔ v = 0 := by simp [b]
  have ha1 : a = 1 ↔ u = 1 ∨ u = -1 := minAbs_one_iff m hm u
  have hb1 : b = 1 ↔ v = 1 ∨ v = -1 := minAbs_one_iff m hm v
  have hab : 2 ≤ a ∨ 2 ≤ b ∨ (a = 1 ∧ b = 1 ∧ ¬ ExceptionalDiagonal m) := by
    by_cases ha : 2 ≤ a
    · exact Or.inl ha
    by_cases hb : 2 ≤ b
    · exact Or.inr (Or.inl hb)
    have habne : a + b ≠ 0 := by intro h; have := ha0.mp (by omega); have := hb0.mp (by omega); tauto
    have habs : a = 1 ∧ b = 1 := by
      by_contra h
      have haxes : IsAxialUnit u v := by
        unfold IsAxialUnit
        by_cases haz : a = 0
        · exact Or.inr ⟨ha0.mp haz, hb1.mp (by omega)⟩
        · exact Or.inl ⟨ha1.mp (by omega), hb0.mp (by omega)⟩
      contradiction
    refine Or.inr (Or.inr ⟨habs.1, habs.2, ?_⟩)
    intro hex
    exact hdiag ⟨⟨ha1.mp habs.1, hb1.mp habs.2⟩, hex⟩
  obtain ⟨i, j, hij, hw⟩ := next_width_allocations m a b hm hab
  have hwz : (m : ℤ) - 1 ≤ 2 * (a + i : ℤ) * (b + j) - (a : ℤ) * b := by
    have hcast : ((m - 1 : ℕ) : ℤ) = (m : ℤ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hn : ((m - 1 : ℕ) : ℤ) + (a : ℤ) * b ≤ 2 * (a + i : ℤ) * (b + j) := by exact_mod_cast hw
    rw [hcast] at hn
    linarith
  apply amplitude_le_of_point_bound
  intro p hx hy
  have h := fibre_bound_of_area_width m a b i j (decide (u.valMinAbs < 0))
    (decide (v.valMinAbs < 0)) hwz p.pz
  have hpx : ((if decide (u.valMinAbs < 0) then -(a : ℤ) else a) : ZMod m) = u := by
    have hh := congrArg (fun t : ℤ => (t : ZMod m)) (signed_minAbs u)
    by_cases hs : u.valMinAbs < 0 <;> simpa [a, hs] using hh
  have hpy : ((if decide (v.valMinAbs < 0) then -(b : ℤ) else b) : ZMod m) = v := by
    have hh := congrArg (fun t : ℤ => (t : ZMod m)) (signed_minAbs v)
    by_cases hs : v.valMinAbs < 0 <;> simpa [b, hs] using hh
  have heq : (⟨u, v, p.pz⟩ : Point (ZMod m)) = p := Point.ext hx.symm hy.symm rfl
  rw [hpx, hpy, heq, hij] at h
  change (finiteAlphabet m).wordLength p - (a + b) ≤ _
  omega

private theorem short_diagonal_lift (m : ℕ) [NeZero m] (w : List Letter)
    (hlen : w.length + 1 < m) (hx : (x w : ZMod m) = 1) (hy : (y w : ZMod m) = 1) :
    x w = 1 ∧ y w = 1 := by
  have hb := horizontal_length_bound w
  have hxd : (m : ℤ) ∣ 1 - x w :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (x w) 1 m).mp (by simpa using hx)
  have hyd : (m : ℤ) ∣ 1 - y w :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub (y w) 1 m).mp (by simpa using hy)
  have hxabs : |1 - x w| < m := by
    rw [abs_lt]; have := (abs_le.mp (le_trans (le_add_of_nonneg_right (abs_nonneg (y w))) hb)); omega
  have hyabs : |1 - y w| < m := by
    rw [abs_lt]; have := (abs_le.mp (le_trans (le_add_of_nonneg_left (abs_nonneg (x w))) hb)); omega
  have hzx := Int.eq_zero_of_abs_lt_dvd hxd hxabs
  have hzy := Int.eq_zero_of_abs_lt_dvd hyd hyabs
  exact ⟨by omega, by omega⟩

theorem diagonal_missing_wordLength (m : ℕ) [NeZero m] (hm : 12 ≤ m) (hex : ExceptionalDiagonal m) :
    (finiteAlphabet m).wordLength ⟨1, 1, -((m / 2 : ℕ) : ZMod m)⟩ = 2 * areaThreshold (m / 2) := by
  have : Fact (1 < m) := ⟨by omega⟩
  have hv : (1 : ZMod m).valMinAbs = 1 := by
    simpa using ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
  have hq : quotientCost (1 : ZMod m) 1 = 2 := by simp [quotientCost, hv]
  apply Nat.le_antisymm
  · have h := noncentral_point_wordLength_bound m hm ⟨1, 1, -((m / 2 : ℕ) : ZMod m)⟩
      (Or.inl (one_ne_zero : (1 : ZMod m) ≠ 0))
    have hK := threshold_large (h := m / 2) (by omega)
    rw [hq] at h
    omega
  · by_contra hnot
    obtain ⟨w, hw, hlen⟩ := (finiteAlphabet m).wordLength_attained ⟨1, 1, -((m / 2 : ℕ) : ZMod m)⟩
    have hk := threshold_lt_half (h := m / 2) (by omega)
    have hp := (finite_word_lift_iff m w _).mp hw
    obtain ⟨hx, hy⟩ := short_diagonal_lift m w (by omega) hp.1 hp.2.1
    have hc := exact_nonnegative_counts w 1 1 hx hy
    have hl := fixed_counts_length hc
    have ha := fixed_counts_bounds hc
    have hb := product_le_balanced (1 + w.count .xm) (1 + w.count .ym)
    have hsum : 1 + w.count .xm + (1 + w.count .ym) ≤ areaThreshold (m / 2) := by omega
    have hcap := hb.trans (balanced_mono hsum)
    rw [hex.2] at hcap
    have hcapz : (1 + w.count .xm : ℤ) * (1 + w.count .ym) ≤ ((m / 2 : ℕ) : ℤ) := by exact_mod_cast hcap
    norm_num only [Nat.cast_one] at ha
    have hz : ((area w + Int.ofNat (m / 2) : ℤ) : ZMod m) = 0 := by
      simp only [Int.ofNat_eq_natCast, Int.cast_add, Int.cast_natCast]
      have hpz := hp.2.2
      exact add_eq_zero_iff_eq_neg.mpr hpz
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hmod := Nat.mod_add_div m 2
    have hr := hex.1
    have habs : |area w + ((m / 2 : ℕ) : ℤ)| < m := by rw [abs_lt]; constructor <;> omega
    have hzero := Int.eq_zero_of_abs_lt_dvd hd habs
    change area w + ((m / 2 : ℕ) : ℤ) = 0 at hzero
    omega

theorem diagonal_fibre_amplitude (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (u v : ZMod m) (hd : IsDiagonalUnit u v) (hex : ExceptionalDiagonal m) :
    heisenbergFibreAmplitude m u v = 2 * (areaThreshold (m / 2) - 1) := by
  have : Fact (1 < m) := ⟨by omega⟩
  have hK := threshold_large (h := m / 2) (by omega)
  have hv : (1 : ZMod m).valMinAbs = 1 := by
    simpa using ZMod.valMinAbs_natCast_of_le_half (n := m) (a := 1) (by omega)
  have hbase : heisenbergFibreAmplitude m 1 1 = 2 * (areaThreshold (m / 2) - 1) := by
    have hlo := point_bound_of_amplitude m (⟨1, 1, -((m / 2 : ℕ) : ZMod m)⟩ : Point (ZMod m))
    change (finiteAlphabet m).wordLength ⟨1, 1, -((m / 2 : ℕ) : ZMod m)⟩ -
      quotientCost (1 : ZMod m) 1 ≤ heisenbergFibreAmplitude m 1 1 at hlo
    rw [diagonal_missing_wordLength m hm hex] at hlo
    have hq : quotientCost (1 : ZMod m) 1 = 2 := by simp [quotientCost, hv]
    rw [hq] at hlo
    have hhi := noncentral_fibre_amplitude_le m hm 1 1 (Or.inl (one_ne_zero : (1 : ZMod m) ≠ 0))
    omega
  rcases hd with ⟨hu, hv⟩
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact hbase
  · rw [fibreAmplitude_reflectY]; exact hbase
  · rw [fibreAmplitude_reflectX]; exact hbase
  · rw [fibreAmplitude_reflectX, fibreAmplitude_reflectY]; exact hbase

theorem next_extremum_iff (m : ℕ) [NeZero m] (hm : 12 ≤ m) (u v : ZMod m) :
    heisenbergFibreAmplitude m u v = 2 * (areaThreshold (m / 2) - 1) ↔
      IsAxialUnit u v ∨ (IsDiagonalUnit u v ∧ ExceptionalDiagonal m) := by
  constructor
  · intro heq
    have hK := threshold_large (h := m / 2) (by omega)
    have hn : u ≠ 0 ∨ v ≠ 0 := by
      by_contra hnot
      have hu : u = 0 := by tauto
      have hv : v = 0 := by tauto
      rw [hu, hv, central_fibre_amplitude m hm] at heq
      omega
    by_contra hnot
    have h := remaining_fibre_amplitude_le m hm u v hn (by tauto) (by tauto)
    omega
  · rintro (ha | ⟨hd, hex⟩)
    · exact axial_fibre_amplitude m hm u v ha
    · exact diagonal_fibre_amplitude m hm u v hd hex

end QMSG.Heisenberg
