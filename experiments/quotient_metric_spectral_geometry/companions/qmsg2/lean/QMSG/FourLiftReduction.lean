import QMSG.NoncentralFiberExtrema

/-! Four horizontal lifts suffice for every finite Heisenberg ball when
`m ≥ 12`. This concerns literal words and all budgets, including saturation.
The interval characterization is inherited from the exact integer area theorem. -/

namespace QMSG.Heisenberg

def IsNearLift {m : ℕ} (u : ZMod m) (a : ℤ) : Prop :=
  a = (u.val : ℤ) ∨ a = (u.val : ℤ) - m

theorem minAbs_le_lift (m : ℕ) [NeZero m] (u : ZMod m) (a : ℤ)
    (ha : (a : ZMod m) = u) : (u.valMinAbs.natAbs : ℤ) ≤ |a| := by
  have h := ZMod.natAbs_min_of_le_div_two m u.valMinAbs a
    (by simpa using ha.symm) (ZMod.natAbs_valMinAbs_le _)
  rw [Int.abs_eq_natAbs]
  exact_mod_cast h

theorem near_lift_of_short (m : ℕ) [NeZero m] (u : ZMod m) (a : ℤ)
    (ha : (a : ZMod m) = u)
    (hshort : |a| < (u.valMinAbs.natAbs : ℤ) + m) : IsNearLift u a := by
  have hv : u.val < m := ZMod.val_lt _
  have hmin : u.valMinAbs.natAbs = min u.val (m - u.val) := ZMod.valMinAbs_natAbs_eq_min _
  have hcast : (a : ZMod m) = ((u.val : ℤ) : ZMod m) := by simpa using ha
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub a (u.val : ℤ) m).mp hcast
  have hmx : (u.valMinAbs.natAbs : ℤ) ≤ u.val := by
    exact_mod_cast hmin ▸ min_le_left u.val (m - u.val)
  have hmy : (u.valMinAbs.natAbs : ℤ) ≤ (m : ℤ) - u.val := by
    have hh : u.valMinAbs.natAbs ≤ m - u.val := hmin ▸ min_le_right u.val (m - u.val)
    have hs : (m - u.val : ℕ) + u.val = m := by omega
    omega
  have hklo : 0 ≤ k := by
    by_contra hn
    have hmpos : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
    have hh := mul_le_mul_of_nonneg_left (show k ≤ -1 by omega) hmpos.le
    rw [abs_lt] at hshort
    nlinarith
  have hkhi : k ≤ 1 := by
    by_contra hn
    have hmpos : (0 : ℤ) < m := by exact_mod_cast NeZero.pos m
    have hh := mul_le_mul_of_nonneg_left (show 2 ≤ k by omega) hmpos.le
    rw [abs_lt] at hshort
    nlinarith
  unfold IsNearLift
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · left; nlinarith
  · right; simpa using (show a = (u.val : ℤ) - m by nlinarith)

theorem short_word_near_lifts (m : ℕ) [NeZero m] (p : Point (ZMod m))
    (w : List Letter) (hw : finiteValue m w = p)
    (hlen : w.length < quotientCost p.px p.py + m) :
    IsNearLift p.px (x w) ∧ IsNearLift p.py (y w) := by
  obtain ⟨hx, hy, _⟩ := (finite_word_lift_iff m w p).mp hw
  have hb := horizontal_length_bound w
  have hxl := minAbs_le_lift m p.px (x w) hx
  have hyl := minAbs_le_lift m p.py (y w) hy
  constructor
  · apply near_lift_of_short m p.px (x w) hx
    dsimp [quotientCost] at hlen
    omega
  · apply near_lift_of_short m p.py (y w) hy
    dsimp [quotientCost] at hlen
    omega

theorem point_wordLength_lt_quotient_add_modulus (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) :
    (finiteAlphabet m).wordLength p < quotientCost p.px p.py + m := by
  have hk := threshold_lt_half (h := m / 2) (by omega)
  by_cases hx : p.px = 0
  · by_cases hy : p.py = 0
    · have h := central_wordLength_le m p.pz
      have heq : (⟨0, 0, p.pz⟩ : Point (ZMod m)) = p := Point.ext hx.symm hy.symm rfl
      rw [heq] at h
      omega
    · have h := noncentral_point_wordLength_bound m hm p (Or.inr hy)
      omega
  · have h := noncentral_point_wordLength_bound m hm p (Or.inl hx)
    omega

/-- At every budget there is a representing word whose integer endpoint is
one of the four lifts. In particular this also covers budgets above saturation. -/
theorem shortest_word_near_lifts (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) (w : List Letter) (hw : finiteValue m w = p)
    (hlen : w.length = (finiteAlphabet m).wordLength p) :
    IsNearLift p.px (x w) ∧ IsNearLift p.py (y w) :=
  short_word_near_lifts m p w hw
    (by rw [hlen]; exact point_wordLength_lt_quotient_add_modulus m hm p)

/-- Every ball can be computed using just the four integer lifts. -/
theorem four_lift_word_iff (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) (L : ℕ) :
    (finiteAlphabet m).wordLength p ≤ L ↔
    ∃ w : List Letter, finiteValue m w = p ∧ w.length ≤ L ∧
      IsNearLift p.px (x w) ∧ IsNearLift p.py (y w) := by
  constructor
  · intro h
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained p
    have hn := shortest_word_near_lifts m hm p w hw hl
    exact ⟨w, hw, hl ▸ h, hn⟩
  · rintro ⟨w, hw, hl, _, _⟩
    exact ((finiteAlphabet m).wordLength_le hw).trans hl

/-- Four-lift reduction in the signed fixed-count interval coordinates.
The indices `i,j` are the extra inverse-letter pairs, not word witnesses. -/
theorem four_lift_area_iff (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) (L : ℕ) :
    (finiteAlphabet m).wordLength p ≤ L ↔
    ∃ (a b i j : ℕ) (sx sy : Bool) (c : ℤ),
      IsNearLift p.px (if sx then -(a : ℤ) else a) ∧
      IsNearLift p.py (if sy then -(b : ℤ) else b) ∧
      ((if sx then -(a : ℤ) else a) : ZMod m) = p.px ∧
      ((if sy then -(b : ℤ) else b) : ZMod m) = p.py ∧
      ((if sx != sy then -c else c) : ZMod m) = p.pz ∧
      (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ c ∧
      c ≤ (a + i : ℤ) * (b + j) ∧ a + b + 2 * (i + j) ≤ L := by
  constructor
  · intro h
    obtain ⟨w, hw, hl, hnx, hny⟩ := (four_lift_word_iff m hm p L).mp h
    obtain ⟨a, b, i, j, sx, sy, c, hx, hy, hz, hcl, hcu, hc⟩ := word_signed_area_certificate w
    obtain ⟨hpx, hpy, hpz⟩ := (finite_word_lift_iff m w p).mp hw
    exact ⟨a, b, i, j, sx, sy, c, hx ▸ hnx, hy ▸ hny,
      by simpa [hx] using hpx, by simpa [hy] using hpy,
      by simpa [hz] using hpz, hcl, hcu, by omega⟩
  · rintro ⟨a, b, i, j, sx, sy, c, _, _, hx, hy, hz, hlo, hhi, hc⟩
    exact (finite_wordLength_le_area_iff m p L).mpr ⟨a, b, i, j, sx, sy, c, hx, hy, hz, hlo, hhi, hc⟩

end QMSG.Heisenberg
