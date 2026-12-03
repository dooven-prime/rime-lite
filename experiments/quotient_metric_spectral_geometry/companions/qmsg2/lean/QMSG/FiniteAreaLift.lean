import QMSG.AreaInterval
import QMSG.QuotientCost
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.DeriveFintype

namespace QMSG.Heisenberg

/-- The literal unitriangular coordinates, with their noncommutative product. -/
structure Point (R : Type*) where
  px : R
  py : R
  pz : R
  deriving DecidableEq, Repr, Fintype

@[ext] theorem Point.ext {R : Type*} {p q : Point R}
    (hx : p.px = q.px) (hy : p.py = q.py) (hz : p.pz = q.pz) : p = q := by
  cases p; cases q; simp_all

def pointMul {R : Type*} [CommRing R] (p q : Point R) : Point R :=
  ⟨p.px + q.px, p.py + q.py, p.pz + q.pz + p.px * q.py⟩

def pointOne {R : Type*} [CommRing R] : Point R := ⟨0, 0, 0⟩

def pointInv {R : Type*} [CommRing R] (p : Point R) : Point R :=
  ⟨-p.px, -p.py, p.px * p.py - p.pz⟩

instance {R : Type*} [CommRing R] : Group (Point R) where
  mul := pointMul
  one := pointOne
  inv := pointInv
  mul_assoc p q r := by
    change pointMul (pointMul p q) r = pointMul p (pointMul q r)
    apply Point.ext <;> dsimp [pointMul] <;> ring
  one_mul p := by
    change pointMul pointOne p = p
    apply Point.ext <;> dsimp [pointMul, pointOne] <;> ring
  mul_one p := by
    change pointMul p pointOne = p
    apply Point.ext <;> dsimp [pointMul, pointOne] <;> ring
  inv_mul_cancel p := by
    change pointMul (pointInv p) p = pointOne
    apply Point.ext <;> dsimp [pointMul, pointInv, pointOne] <;> ring

@[simp] theorem point_mul_px {R : Type*} [CommRing R] (p q : Point R) :
    (p * q).px = p.px + q.px := rfl
@[simp] theorem point_mul_py {R : Type*} [CommRing R] (p q : Point R) :
    (p * q).py = p.py + q.py := rfl
@[simp] theorem point_mul_pz {R : Type*} [CommRing R] (p q : Point R) :
    (p * q).pz = p.pz + q.pz + p.px * q.py := rfl
@[simp] theorem point_one_px {R : Type*} [CommRing R] : (1 : Point R).px = 0 := rfl
@[simp] theorem point_one_py {R : Type*} [CommRing R] : (1 : Point R).py = 0 := rfl
@[simp] theorem point_one_pz {R : Type*} [CommRing R] : (1 : Point R).pz = 0 := rfl
@[simp] theorem point_inv_px {R : Type*} [CommRing R] (p : Point R) :
    p⁻¹.px = -p.px := rfl
@[simp] theorem point_inv_py {R : Type*} [CommRing R] (p : Point R) :
    p⁻¹.py = -p.py := rfl
@[simp] theorem point_inv_pz {R : Type*} [CommRing R] (p : Point R) :
    p⁻¹.pz = p.px * p.py - p.pz := rfl

def letterValue {R : Type*} [CommRing R] (c : Letter) : Point R :=
  ⟨(dx c : R), (dy c : R), 0⟩

def inverseLetter : Letter → Letter
  | .xp => .xm | .xm => .xp | .yp => .ym | .ym => .yp

theorem letterValue_inverse {R : Type*} [CommRing R] (c : Letter) :
    letterValue (R := R) (inverseLetter c) = (letterValue c)⁻¹ := by
  cases c <;> ext <;> norm_num [inverseLetter, letterValue, dx, dy]

def integerValue (w : List Letter) : Point ℤ := (w.map letterValue).prod
def finiteValue (m : ℕ) (w : List Letter) : Point (ZMod m) := (w.map letterValue).prod

theorem integerValue_coordinates (w : List Letter) : integerValue w = ⟨x w, y w, area w⟩ := by
  induction w with
  | nil => rfl
  | cons c w ih =>
      change letterValue c * integerValue w = _
      rw [ih]
      ext <;> simp [letterValue]

def reduce (m : ℕ) : Point ℤ →* Point (ZMod m) where
  toFun p := ⟨p.px, p.py, p.pz⟩
  map_one' := by ext <;> simp
  map_mul' p q := by ext <;> simp

theorem finiteValue_eq_reduce (m : ℕ) (w : List Letter) :
    finiteValue m w = reduce m (integerValue w) := by
  induction w with
  | nil => simp [finiteValue, integerValue]
  | cons c w ih =>
      change letterValue c * finiteValue m w = reduce m (letterValue c * integerValue w)
      rw [map_mul, ih]
      congr 1
      ext <;> simp [reduce, letterValue]

theorem finiteValue_coordinates (m : ℕ) (w : List Letter) :
    finiteValue m w = ⟨(x w : ZMod m), (y w : ZMod m), (area w : ZMod m)⟩ := by
  rw [finiteValue_eq_reduce, integerValue_coordinates]
  rfl

/-- Finite execution is the coordinatewise reduction of the same actual
integer word; no existence-only choice of another execution is involved. -/
theorem finite_word_lift_iff (m : ℕ) (w : List Letter) (p : Point (ZMod m)) :
    finiteValue m w = p ↔
      (x w : ZMod m) = p.px ∧ (y w : ZMod m) = p.py ∧ (area w : ZMod m) = p.pz := by
  rw [finiteValue_coordinates]
  constructor
  · intro h; cases h; exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨hx, hy, hz⟩; exact Point.ext hx hy hz

theorem horizontal_length_bound (w : List Letter) : |x w| + |y w| ≤ w.length := by
  rw [x_counts, y_counts, length_eq_counts]
  have hx : |(w.count .xp : ℤ) - w.count .xm| ≤ w.count .xp + w.count .xm := by
    rw [abs_le]; omega
  have hy : |(w.count .yp : ℤ) - w.count .ym| ≤ w.count .yp + w.count .ym := by
    rw [abs_le]; omega
  push_cast
  omega

theorem short_zero_lift {m : ℕ} (w : List Letter) (hlen : w.length < m)
    (hx : (x w : ZMod m) = 0) (hy : (y w : ZMod m) = 0) :
    x w = 0 ∧ y w = 0 := by
  have hbound := horizontal_length_bound w
  have hm : (0 : ℤ) < m := by omega
  have hxl : |x w| < m := by have := abs_nonneg (y w); omega
  have hyl : |y w| < m := by have := abs_nonneg (x w); omega
  have hxd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hx
  have hyd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hy
  exact ⟨Int.eq_zero_of_abs_lt_dvd hxd hxl, Int.eq_zero_of_abs_lt_dvd hyd hyl⟩

/-- An area interval supplies literal finite words with exactly the declared
budget, not merely a residue-set overapproximation. -/
theorem fixed_counts_finite_iff (m a b i j : ℕ) (z : ZMod m) :
    (∃ w : List Letter, HasCounts a b i j w ∧
      finiteValue m w = ⟨a, b, z⟩) ↔
    ∃ c : ℤ, (c : ZMod m) = z ∧
      (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ c ∧
        c ≤ (a + i : ℤ) * (b + j) := by
  constructor
  · rintro ⟨w, hc, heq⟩
    have hz := ((finite_word_lift_iff m w _).mp heq).2.2
    exact ⟨area w, hz, fixed_counts_bounds hc⟩
  · rintro ⟨c, hcz, hcl, hcu⟩
    obtain ⟨w, hc, heq⟩ := (fixed_counts_area_iff a b i j c).mpr ⟨hcl, hcu⟩
    refine ⟨w, hc, ?_⟩
    rcases hc with ⟨hp, hn, hq, hm⟩
    have hx : x w = a := by rw [x_counts, hp, hn]; push_cast; ring
    have hy : y w = b := by rw [y_counts, hq, hm]; push_cast; ring
    rw [finiteValue_coordinates, hx, hy, heq]
    ext <;> simp [hcz]

/-- Actual four-letter generation, established by the area-word theorem. -/
theorem finiteValue_surjective (m : ℕ) [NeZero m] :
    Function.Surjective (finiteValue m) := by
  intro p
  let a := p.px.val
  let b := p.py.val
  let c := p.pz.val
  have hc : (c : ZMod m) = p.pz := ZMod.natCast_zmod_val _
  have hlo : (a : ℤ) * b - (a + (c + 1) : ℤ) * (b + (c + 1)) ≤ c := by
    have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg _
    have hcc : (0 : ℤ) ≤ c := Nat.cast_nonneg _
    nlinarith
  have hhi : (c : ℤ) ≤ (a + (c + 1) : ℤ) * (b + (c + 1)) := by
    have ha : (0 : ℤ) ≤ a := Nat.cast_nonneg _
    have hb : (0 : ℤ) ≤ b := Nat.cast_nonneg _
    have hcc : (0 : ℤ) ≤ c := Nat.cast_nonneg _
    nlinarith
  obtain ⟨w, _, hw⟩ := (fixed_counts_finite_iff m a b (c + 1) (c + 1) p.pz).mpr
    ⟨c, by simpa using hc, hlo, hhi⟩
  refine ⟨w, ?_⟩
  simpa [a, b] using hw

def finiteAlphabet (m : ℕ) [NeZero m] : QMSG.GeneratingAlphabet Letter (Point (ZMod m)) where
  letter := letterValue
  inverse := inverseLetter
  letter_inverse := letterValue_inverse
  generates := finiteValue_surjective m

@[simp] theorem finiteAlphabet_value (m : ℕ) [NeZero m] (w : List Letter) :
    (finiteAlphabet m).value w = finiteValue m w := rfl

theorem finite_wordLength_le_iff (m : ℕ) [NeZero m] (p : Point (ZMod m)) (L : ℕ) :
    (finiteAlphabet m).wordLength p ≤ L ↔
      ∃ w : List Letter, finiteValue m w = p ∧ w.length ≤ L := by
  constructor
  · intro h
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained p
    exact ⟨w, hw, by omega⟩
  · rintro ⟨w, hw, hl⟩
    exact ((finiteAlphabet m).wordLength_le hw).trans hl

def reflectX : Letter → Letter
  | .xp => .xm | .xm => .xp | .yp => .yp | .ym => .ym

def reflectY : Letter → Letter
  | .xp => .xp | .xm => .xm | .yp => .ym | .ym => .yp

theorem reflectX_coordinates (w : List Letter) :
    x (w.map reflectX) = -x w ∧ y (w.map reflectX) = y w ∧
      area (w.map reflectX) = -area w := by
  induction w with
  | nil => simp
  | cons c w ih =>
      rcases ih with ⟨hx, hy, ha⟩
      cases c <;> simp [reflectX, dx, dy, hx, hy, ha] <;> ring_nf <;> simp

theorem reflectY_coordinates (w : List Letter) :
    x (w.map reflectY) = x w ∧ y (w.map reflectY) = -y w ∧
      area (w.map reflectY) = -area w := by
  induction w with
  | nil => simp
  | cons c w ih =>
      rcases ih with ⟨hx, hy, ha⟩
      cases c <;> simp [reflectY, dx, dy, hx, hy, ha] <;> ring_nf

def changeSigns (sx sy : Bool) (w : List Letter) : List Letter :=
  let u := if sx then w.map reflectX else w
  if sy then u.map reflectY else u

theorem changeSigns_coordinates (sx sy : Bool) (w : List Letter) :
    x (changeSigns sx sy w) = (if sx then -x w else x w) ∧
    y (changeSigns sx sy w) = (if sy then -y w else y w) ∧
    area (changeSigns sx sy w) = (if sx != sy then -area w else area w) ∧
    (changeSigns sx sy w).length = w.length := by
  cases sx with
  | false =>
      cases sy <;> simp only [changeSigns, Bool.false_eq_true, ↓reduceIte]
      · simp
      · rcases reflectY_coordinates w with ⟨hx, hy, ha⟩
        simpa using And.intro hx (And.intro hy (And.intro ha (List.length_map (as := w) reflectY)))
  | true =>
      cases sy <;> simp only [changeSigns, Bool.false_eq_true, ↓reduceIte]
      · rcases reflectX_coordinates w with ⟨hx, hy, ha⟩
        simpa using And.intro hx (And.intro hy (And.intro ha (List.length_map (as := w) reflectX)))
      · have hx := reflectX_coordinates w
        have hy := reflectY_coordinates (w.map reflectX)
        constructor
        · simpa [hx.1] using hy.1
        constructor
        · simpa [hx.2.1] using hy.2.1
        constructor
        · simpa [hx.2.2] using hy.2.2
        · simp

/-- Exact signed integer endpoint criterion, including the actual cost.
The signs act on area as well as the two horizontal coordinates. -/
theorem signed_fixed_counts_exists (a b i j : ℕ) (sx sy : Bool) (c : ℤ)
    (hc : (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ c ∧
      c ≤ (a + i : ℤ) * (b + j)) :
    ∃ w : List Letter,
      x w = (if sx then -(a : ℤ) else a) ∧
      y w = (if sy then -(b : ℤ) else b) ∧
      area w = (if sx != sy then -c else c) ∧
      w.length = a + b + 2 * (i + j) := by
  obtain ⟨w, hw, ha⟩ := (fixed_counts_area_iff a b i j c).mpr hc
  have hx : x w = a := by rcases hw with ⟨hp, hn, _, _⟩; rw [x_counts, hp, hn]; push_cast; ring
  have hy : y w = b := by rcases hw with ⟨_, _, hp, hn⟩; rw [y_counts, hp, hn]; push_cast; ring
  have hl := fixed_counts_length hw
  refine ⟨changeSigns sx sy w, ?_⟩
  simpa [hx, hy, ha, hl] using changeSigns_coordinates sx sy w

private theorem nonnegative_counts (w : List Letter) (hx : 0 ≤ x w) (hy : 0 ≤ y w) :
    ∃ a b i j : ℕ, HasCounts a b i j w := by
  have hxc := x_counts w
  have hyc := y_counts w
  refine ⟨w.count .xp - w.count .xm, w.count .yp - w.count .ym,
    w.count .xm, w.count .ym, ?_⟩
  dsimp [HasCounts]
  omega

/-- Every literal word has a signed area-interval certificate. This is the
necessity direction needed when enumerating all integer endpoint lifts. -/
theorem word_signed_area_certificate (w : List Letter) :
    ∃ (a b i j : ℕ) (sx sy : Bool) (c : ℤ),
      x w = (if sx then -(a : ℤ) else a) ∧
      y w = (if sy then -(b : ℤ) else b) ∧
      area w = (if sx != sy then -c else c) ∧
      (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ c ∧
      c ≤ (a + i : ℤ) * (b + j) ∧ w.length = a + b + 2 * (i + j) := by
  let sx : Bool := decide (x w < 0)
  let sy : Bool := decide (y w < 0)
  let u := changeSigns sx sy w
  have hu := changeSigns_coordinates sx sy w
  have hx : 0 ≤ x u := by
    dsimp [u]
    rw [hu.1]
    simp only [sx, decide_eq_true_eq]
    split_ifs <;> omega
  have hy : 0 ≤ y u := by
    dsimp [u]
    rw [hu.2.1]
    simp only [sy, decide_eq_true_eq]
    split_ifs <;> omega
  obtain ⟨a, b, i, j, hc⟩ := nonnegative_counts u hx hy
  have hxu : x u = a := by rcases hc with ⟨hp, hn, _, _⟩; rw [x_counts, hp, hn]; push_cast; ring
  have hyu : y u = b := by rcases hc with ⟨_, _, hp, hn⟩; rw [y_counts, hp, hn]; push_cast; ring
  have hb := fixed_counts_bounds hc
  have hl := fixed_counts_length hc
  refine ⟨a, b, i, j, sx, sy, area u, ?_, ?_, ?_, hb.1, hb.2, ?_⟩
  · change x (changeSigns sx sy w) = _ at hxu
    rw [hu.1] at hxu
    cases hsx : sx <;> simp [hsx] at hxu ⊢ <;> omega
  · change y (changeSigns sx sy w) = _ at hyu
    rw [hu.2.1] at hyu
    cases hsy : sy <;> simp [hsy] at hyu ⊢ <;> omega
  · change area w = if sx != sy then -area (changeSigns sx sy w) else area (changeSigns sx sy w)
    rw [hu.2.2.1]
    cases sx <;> cases sy <;> simp
  · exact hu.2.2.2.symm.trans hl

/-- Exact finite-ball membership as a union of signed integer area intervals.
Every integer horizontal lift is represented, including modular wrapping. -/
theorem finite_wordLength_le_area_iff (m : ℕ) [NeZero m]
    (p : Point (ZMod m)) (L : ℕ) :
    (finiteAlphabet m).wordLength p ≤ L ↔
    ∃ (a b i j : ℕ) (sx sy : Bool) (c : ℤ),
      ((if sx then -(a : ℤ) else a) : ZMod m) = p.px ∧
      ((if sy then -(b : ℤ) else b) : ZMod m) = p.py ∧
      ((if sx != sy then -c else c) : ZMod m) = p.pz ∧
      (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ c ∧
      c ≤ (a + i : ℤ) * (b + j) ∧ a + b + 2 * (i + j) ≤ L := by
  rw [finite_wordLength_le_iff]
  constructor
  · rintro ⟨w, hw, hlen⟩
    obtain ⟨a, b, i, j, sx, sy, c, hx, hy, ha, hl, hr, hcost⟩ := word_signed_area_certificate w
    obtain ⟨hpx, hpy, hpz⟩ := (finite_word_lift_iff m w p).mp hw
    refine ⟨a, b, i, j, sx, sy, c, ?_, ?_, ?_, hl, hr, ?_⟩
    · simpa [hx] using hpx
    · simpa [hy] using hpy
    · simpa [ha] using hpz
    · omega
  · rintro ⟨a, b, i, j, sx, sy, c, hx, hy, ha, hl, hr, hcost⟩
    obtain ⟨w, hwx, hwy, hwa, hlen⟩ := signed_fixed_counts_exists a b i j sx sy c ⟨hl, hr⟩
    refine ⟨w, ?_, by omega⟩
    apply (finite_word_lift_iff m w p).mpr
    simpa [hwx, hwy, hwa] using And.intro hx (And.intro hy ha)

theorem residue_in_interval (m : ℕ) [NeZero m] (lo hi : ℤ)
    (hwidth : (m : ℤ) - 1 ≤ hi - lo) (z : ZMod m) :
    ∃ c : ℤ, lo ≤ c ∧ c ≤ hi ∧ (c : ZMod m) = z := by
  let r := (z - (lo : ZMod m)).val
  refine ⟨lo + r, by omega, ?_, ?_⟩
  · have hr : r < m := ZMod.val_lt _
    omega
  · simp [r]

/-- An explicit capacity test gives a uniform bound on every literal centre
in the signed horizontal fibre. This is the source-level routing interface
used by the proposed noncentral extremum classification. -/
theorem fibre_bound_of_area_width (m a b i j : ℕ) [NeZero m] (sx sy : Bool)
    (hwidth : (m : ℤ) - 1 ≤ 2 * (a + i : ℤ) * (b + j) - (a : ℤ) * b)
    (z : ZMod m) :
    (finiteAlphabet m).wordLength
      ⟨((if sx then -(a : ℤ) else a) : ZMod m),
       ((if sy then -(b : ℤ) else b) : ZMod m), z⟩ ≤ a + b + 2 * (i + j) := by
  let lo : ℤ := (a : ℤ) * b - (a + i : ℤ) * (b + j)
  let hi : ℤ := (a + i : ℤ) * (b + j)
  obtain ⟨c, hcl, hcu, hcz⟩ := residue_in_interval m lo hi (by dsimp [lo, hi]; linarith)
    (if sx != sy then -z else z)
  apply (finite_wordLength_le_area_iff m _ _).mpr
  refine ⟨a, b, i, j, sx, sy, c, rfl, rfl, ?_, hcl, hcu, le_refl _⟩
  cases sx <;> cases sy <;> simp_all

def horizontalProjection (m : ℕ) : Point (ZMod m) →* Multiplicative (ZMod m × ZMod m) where
  toFun p := Multiplicative.ofAdd (p.px, p.py)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem horizontalProjection_surjective (m : ℕ) : Function.Surjective (horizontalProjection m) := by
  intro q
  exact ⟨⟨q.toAdd.1, q.toAdd.2, 0⟩, rfl⟩

def horizontalAlphabet (m : ℕ) [NeZero m] :=
  (finiteAlphabet m).map (horizontalProjection m) (horizontalProjection_surjective m)

def quotientCost {m : ℕ} (u v : ZMod m) : ℕ :=
  u.valMinAbs.natAbs + v.valMinAbs.natAbs

theorem quotientCost_lower (m : ℕ) [NeZero m] (w : List Letter) :
    quotientCost (x w : ZMod m) (y w : ZMod m) ≤ w.length := by
  have hx := ZMod.natAbs_min_of_le_div_two m (x w : ZMod m).valMinAbs (x w)
    (by simp) (ZMod.natAbs_valMinAbs_le _)
  have hy := ZMod.natAbs_min_of_le_div_two m (y w : ZMod m).valMinAbs (y w)
    (by simp) (ZMod.natAbs_valMinAbs_le _)
  have hb := horizontal_length_bound w
  rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs] at hb
  dsimp [quotientCost]
  omega

theorem quotientCost_attained (m : ℕ) [NeZero m] (u v : ZMod m) :
    ∃ w : List Letter, (x w : ZMod m) = u ∧ (y w : ZMod m) = v ∧
      w.length = quotientCost u v := by
  let a := u.valMinAbs.natAbs
  let b := v.valMinAbs.natAbs
  let sx : Bool := decide (u.valMinAbs < 0)
  let sy : Bool := decide (v.valMinAbs < 0)
  obtain ⟨w, hx, hy, _, hl⟩ := signed_fixed_counts_exists a b 0 0 sx sy 0 (by simp; positivity)
  have hu : (if sx then -(a : ℤ) else a) = u.valMinAbs := by
    dsimp [sx, a]; split_ifs <;> simp_all [abs_of_neg, abs_of_nonneg]
  have hv : (if sy then -(b : ℤ) else b) = v.valMinAbs := by
    dsimp [sy, b]; split_ifs <;> simp_all [abs_of_neg, abs_of_nonneg]
  refine ⟨w, ?_, ?_, ?_⟩
  · rw [hx, hu]; simp
  · rw [hy, hv]; simp
  · simpa [quotientCost] using hl

theorem horizontal_wordLength (m : ℕ) [NeZero m] (u v : ZMod m) :
    (horizontalAlphabet m).wordLength (Multiplicative.ofAdd (u, v)) = quotientCost u v := by
  obtain ⟨w, hw, hlen⟩ := (horizontalAlphabet m).wordLength_attained (Multiplicative.ofAdd (u, v))
  have hproj : (horizontalProjection m) (finiteValue m w) = Multiplicative.ofAdd (u, v) := by
    simpa [horizontalAlphabet] using hw
  have hxy : (x w : ZMod m) = u ∧ (y w : ZMod m) = v := by
    rw [finiteValue_coordinates] at hproj
    exact Prod.mk.inj (congrArg Multiplicative.toAdd hproj)
  have hlo : quotientCost u v ≤ w.length := by simpa [hxy.1, hxy.2] using quotientCost_lower m w
  obtain ⟨s, hsx, hsy, hsl⟩ := quotientCost_attained m u v
  have hs : (horizontalAlphabet m).value s = Multiplicative.ofAdd (u, v) := by
    unfold horizontalAlphabet
    rw [QMSG.GeneratingAlphabet.map_value]
    rw [finiteAlphabet_value, finiteValue_coordinates]
    change Multiplicative.ofAdd ((x s : ZMod m), (y s : ZMod m)) = _
    rw [hsx, hsy]
  have hhi := (horizontalAlphabet m).wordLength_le hs
  omega

def exchange : Letter → Letter
  | .xp => .yp | .xm => .ym | .yp => .xp | .ym => .xm

theorem exchange_coordinates (w : List Letter) :
    x (w.map exchange) = y w ∧ y (w.map exchange) = x w ∧
      area (w.map exchange) = x w * y w - area w := by
  induction w with
  | nil => simp
  | cons c w ih =>
      rcases ih with ⟨hx, hy, ha⟩
      cases c <;> simp [exchange, dx, dy, hx, hy, ha] <;> ring_nf

def pointReflectX {R : Type*} [CommRing R] (p : Point R) : Point R := ⟨-p.px, p.py, -p.pz⟩
def pointReflectY {R : Type*} [CommRing R] (p : Point R) : Point R := ⟨p.px, -p.py, -p.pz⟩
def pointExchange {R : Type*} [CommRing R] (p : Point R) : Point R := ⟨p.py, p.px, p.px * p.py - p.pz⟩

theorem wordLength_reflectX (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    (finiteAlphabet m).wordLength (pointReflectX p) = (finiteAlphabet m).wordLength p := by
  have bound : ∀ p : Point (ZMod m),
      (finiteAlphabet m).wordLength (pointReflectX p) ≤ (finiteAlphabet m).wordLength p := by
    intro q
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained q
    have hp := (finite_word_lift_iff m w q).mp hw
    have hc := reflectX_coordinates w
    have hf : finiteValue m (w.map reflectX) = pointReflectX q := by
      rw [finiteValue_coordinates]
      ext <;> simp [pointReflectX, hc.1, hc.2.1, hc.2.2, hp.1, hp.2.1, hp.2.2]
    have hh := (finiteAlphabet m).wordLength_le hf
    simpa [hl] using hh
  have hinv : pointReflectX (pointReflectX p) = p := by ext <;> simp [pointReflectX]
  exact le_antisymm (bound p) (by simpa [hinv] using bound (pointReflectX p))

theorem wordLength_reflectY (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    (finiteAlphabet m).wordLength (pointReflectY p) = (finiteAlphabet m).wordLength p := by
  have bound : ∀ p : Point (ZMod m),
      (finiteAlphabet m).wordLength (pointReflectY p) ≤ (finiteAlphabet m).wordLength p := by
    intro q
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained q
    have hp := (finite_word_lift_iff m w q).mp hw
    have hc := reflectY_coordinates w
    have hf : finiteValue m (w.map reflectY) = pointReflectY q := by
      rw [finiteValue_coordinates]
      ext <;> simp [pointReflectY, hc.1, hc.2.1, hc.2.2, hp.1, hp.2.1, hp.2.2]
    have hh := (finiteAlphabet m).wordLength_le hf
    simpa [hl] using hh
  have hinv : pointReflectY (pointReflectY p) = p := by ext <;> simp [pointReflectY]
  exact le_antisymm (bound p) (by simpa [hinv] using bound (pointReflectY p))

theorem wordLength_exchange (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    (finiteAlphabet m).wordLength (pointExchange p) = (finiteAlphabet m).wordLength p := by
  have bound : ∀ p : Point (ZMod m),
      (finiteAlphabet m).wordLength (pointExchange p) ≤ (finiteAlphabet m).wordLength p := by
    intro q
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained q
    have hp := (finite_word_lift_iff m w q).mp hw
    have hc := exchange_coordinates w
    have hf : finiteValue m (w.map exchange) = pointExchange q := by
      rw [finiteValue_coordinates]
      ext <;> simp [pointExchange, hc.1, hc.2.1, hc.2.2, hp.1, hp.2.1, hp.2.2]
    have hh := (finiteAlphabet m).wordLength_le hf
    simpa [hl] using hh
  have hinv : pointExchange (pointExchange p) = p := by ext <;> simp [pointExchange, mul_comm]
  exact le_antisymm (bound p) (by simpa [hinv] using bound (pointExchange p))

end QMSG.Heisenberg
