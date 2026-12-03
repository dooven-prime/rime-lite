import QMSG.QuotientCost
import Mathlib.Data.ZMod.Units
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The height obstruction for small-prime words uses the high-modulus
alphabet throughout, with no generation or spectral assumptions on the
reachable ball. -/

namespace QMSG.ArithmeticHeight

/-- Two marks per admissible prime; `true` is the prime, `false` its inverse. -/
abbrev PrimeMark (Q X : ℕ) :=
  {p : Fin (X + 1) // (p : ℕ).Prime ∧ ¬ (p : ℕ) ∣ Q} × Bool

variable {Q D X : ℕ}

def markPrime (a : PrimeMark Q X) : ℕ := a.1.1

private theorem markPrime_prime (a : PrimeMark Q X) : (markPrime a).Prime := a.1.2.1

private theorem markPrime_le (a : PrimeMark Q X) : markPrime a ≤ X :=
  Nat.lt_succ_iff.mp a.1.1.isLt

private theorem markPrime_coprime (a : PrimeMark Q X) : (markPrime a).Coprime Q :=
  (markPrime_prime a).coprime_iff_not_dvd.mpr a.1.2.2

private def primeUnit (a : PrimeMark Q X) : (ZMod Q)ˣ :=
  ZMod.unitOfCoprime (markPrime a) (markPrime_coprime a)

private theorem coe_primeUnit (a : PrimeMark Q X) :
    (primeUnit a : ZMod Q) = (markPrime a : ZMod Q) :=
  ZMod.coe_unitOfCoprime _ _

def markValue (a : PrimeMark Q X) : (ZMod Q)ˣ :=
  if a.2 then primeUnit a else (primeUnit a)⁻¹

/-- An inverse permutation of the marks, including marks of order two. -/
def inverseMark : PrimeMark Q X ≃ PrimeMark Q X where
  toFun a := (a.1, !a.2)
  invFun a := (a.1, !a.2)
  left_inv := by intro ⟨a, s⟩; cases s <;> rfl
  right_inv := by intro ⟨a, s⟩; cases s <;> rfl

@[simp] theorem markValue_inverse (a : PrimeMark Q X) :
    markValue (inverseMark a) = (markValue a)⁻¹ := by
  obtain ⟨a, s⟩ := a
  cases s <;> simp [inverseMark, markValue, primeUnit, markPrime]

/-- The very same prime and sign remain admissible at a divisor modulus. -/
def reduceMark (hDQ : D ∣ Q) (a : PrimeMark Q X) : PrimeMark D X :=
  (⟨a.1.1, a.1.2.1, fun hp => a.1.2.2 (dvd_trans hp hDQ)⟩, a.2)

theorem unitsMap_markValue (hDQ : D ∣ Q) (a : PrimeMark Q X) :
    ZMod.unitsMap hDQ (markValue a) = markValue (reduceMark hDQ a) := by
  have h : ZMod.unitsMap hDQ (primeUnit a) = primeUnit (reduceMark hDQ a) := by
    apply Units.ext
    rw [ZMod.unitsMap_val, coe_primeUnit, ZMod.cast_natCast hDQ, coe_primeUnit]
    rfl
  have hs : (reduceMark hDQ a).2 = a.2 := rfl
  by_cases ha : a.2 = true <;> simp [markValue, hs, ha, h]

def wordValue (w : List (PrimeMark Q X)) : (ZMod Q)ˣ :=
  (w.map markValue).prod

@[simp] theorem wordValue_nil : wordValue ([] : List (PrimeMark Q X)) = 1 := rfl

@[simp] theorem wordValue_cons (a : PrimeMark Q X) (w : List (PrimeMark Q X)) :
    wordValue (a :: w) = markValue a * wordValue w := rfl

@[simp] theorem wordValue_append (u w : List (PrimeMark Q X)) :
    wordValue (u ++ w) = wordValue u * wordValue w := by
  simp [wordValue]

theorem wordValue_inverse (w : List (PrimeMark Q X)) :
    wordValue (w.reverse.map inverseMark) = (wordValue w)⁻¹ := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.reverse_cons, List.map_append, List.map_singleton, wordValue_append,
      wordValue_cons, wordValue_nil, mul_one, ih, markValue_inverse, mul_inv_rev]

/-- The two products of the original marked primes, without cancellation. -/
def wordFraction : List (PrimeMark Q X) → ℕ × ℕ
  | [] => (1, 1)
  | a :: w =>
    let (n, d) := wordFraction w
    if a.2 then (markPrime a * n, d) else (n, markPrime a * d)

/-- The word supplies positive, coprime-to-`Q` products, not abstract lifts. -/
theorem wordFraction_spec (w : List (PrimeMark Q X)) :
    let (n, d) := wordFraction w
    0 < n ∧ 0 < d ∧ n.Coprime Q ∧ d.Coprime Q ∧
      n ≤ X ^ w.length ∧ d ≤ X ^ w.length ∧
      (wordValue w : ZMod Q) * (d : ZMod Q) = (n : ZMod Q) := by
  induction w with
  | nil => simp [wordFraction]
  | cons a w ih =>
    cases h : wordFraction w with
    | mk n d =>
      rw [h] at ih
      obtain ⟨hn, hd, hnQ, hdQ, hnX, hdX, he⟩ := ih
      have hp := (markPrime_prime a).pos
      have hpX := markPrime_le a
      have hpQ := markPrime_coprime a
      have hX : 1 ≤ X := by omega
      have hstep (u : ℕ) (hu : u ≤ X ^ w.length) : u ≤ X ^ (w.length + 1) := by
        rw [pow_succ]
        exact hu.trans (Nat.le_mul_of_pos_right _ hX)
      have hmul (u : ℕ) (hu : u ≤ X ^ w.length) :
          markPrime a * u ≤ X ^ (w.length + 1) := by
        rw [pow_succ']
        exact Nat.mul_le_mul hpX hu
      simp only [wordFraction, h, List.length_cons, wordValue_cons, markValue]
      split
      · refine ⟨Nat.mul_pos hp hn, hd, hpQ.mul_left hnQ, hdQ, hmul _ hnX, hstep _ hdX, ?_⟩
        rw [Units.val_mul, mul_assoc, he, coe_primeUnit, Nat.cast_mul]
      · refine ⟨hn, Nat.mul_pos hp hd, hnQ, hpQ.mul_left hdQ, hstep _ hnX, hmul _ hdX, ?_⟩
        rw [Units.val_mul, Nat.cast_mul]
        calc
          _ = ((↑(primeUnit a)⁻¹ : ZMod Q) * (markPrime a : ZMod Q)) *
                ((wordValue w : ZMod Q) * (d : ZMod Q)) := by ring
          _ = _ := by rw [← coe_primeUnit, Units.inv_mul, one_mul, he]

private theorem cast_eq_in_reduction (hDQ : D ∣ Q) {u : (ZMod Q)ˣ}
    (hu : ZMod.unitsMap hDQ u = 1) {a b : ℕ}
    (hfrac : (u : ZMod Q) * (b : ZMod Q) = (a : ZMod Q)) :
    (a : ZMod D) = (b : ZMod D) := by
  let f := ZMod.castHom hDQ (ZMod D)
  have h := congrArg f hfrac
  have hv : f (u : ZMod Q) = 1 :=
    congrArg (fun v : (ZMod D)ˣ => (v : ZMod D)) hu
  simp only [map_mul, map_natCast, hv, one_mul] at h
  exact h.symm

/-- The word's fraction has a nonzero numerator-minus-denominator divisible by
the lower modulus when it represents a nonidentity element of the kernel. -/
theorem kernel_word_fraction_obstruction (hDQ : D ∣ Q) (w : List (PrimeMark Q X))
    (hker : ZMod.unitsMap hDQ (wordValue w) = 1) (hne : wordValue w ≠ 1) :
    let (a, b) := wordFraction w
    a ≠ b ∧ (D : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := by
  cases h : wordFraction w with
  | mk a b =>
    have hs := wordFraction_spec w
    rw [h] at hs
    obtain ⟨_, _, _, hbQ, _, _, hfrac⟩ := hs
    refine ⟨?_, ?_⟩
    · intro he
      have hb := (ZMod.unitOfCoprime b hbQ).isUnit
      rw [ZMod.coe_unitOfCoprime] at hb
      apply hne
      apply Units.ext
      apply hb.mul_right_cancel
      rw [he] at hfrac
      simpa only [Units.val_one, one_mul] using hfrac
    · have hmod := cast_eq_in_reduction hDQ hker hfrac
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      simp only [Int.cast_sub, Int.cast_natCast, hmod, sub_self]

/-- Every actual word for a nonidentity kernel element has height at least
`D + 1`, whether or not the entire alphabet generates the source group. -/
theorem kernel_word_height (hDQ : D ∣ Q) (w : List (PrimeMark Q X))
    (hker : ZMod.unitsMap hDQ (wordValue w) = 1) (hne : wordValue w ≠ 1) :
    D + 1 ≤ X ^ w.length := by
  cases h : wordFraction w with
  | mk a b =>
    have hs := wordFraction_spec w
    have hc := kernel_word_fraction_obstruction hDQ w hker hne
    rw [h] at hs hc
    obtain ⟨ha, hb, _, _, haX, hbX, _⟩ := hs
    obtain ⟨hab, hd⟩ := hc
    have hd' : D ∣ (a - b) ∧ D ∣ (b - a) := by
      have hmod : b ≡ a [MOD D] := Nat.modEq_of_dvd hd
      exact ⟨hmod.dvd', hmod.symm.dvd'⟩
    by_cases hlt : a < b
    · have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hd'.2
      omega
    · have hle := Nat.le_of_dvd (by omega : 0 < a - b) hd'.1
      omega

/-- A ball of actual marked words, even if there is no global word metric. -/
def wordBall (Q X r : ℕ) : Set (ZMod Q)ˣ :=
  {g | ∃ w : List (PrimeMark Q X), wordValue w = g ∧ w.length ≤ r}

theorem reduction_injOn_wordBall (hDQ : D ∣ Q) {r : ℕ}
    (hsmall : X ^ (2 * r) ≤ D) :
    Set.InjOn (ZMod.unitsMap hDQ) (wordBall Q X r) := by
  rintro g ⟨u, rfl, hu⟩ h ⟨v, rfl, hv⟩ he
  by_contra hn
  let w := u.reverse.map inverseMark ++ v
  have hw : wordValue w = (wordValue u)⁻¹ * wordValue v := by
    simp only [w, wordValue_append, wordValue_inverse]
  have hnone : wordValue w ≠ 1 := by
    intro hone
    exact hn (inv_mul_eq_one.mp (hw.symm.trans hone))
  have hker : ZMod.unitsMap hDQ (wordValue w) = 1 := by
    simp [hw, he]
  have hlen : w.length ≤ 2 * r := by
    simp only [w, List.length_append, List.length_map, List.length_reverse]
    omega
  have hbound := kernel_word_height hDQ w hker hnone
  have hX : 0 < X := by
    cases h : w with
    | nil => exact (hnone (h ▸ wordValue_nil)).elim
    | cons a _ => exact (markPrime_prime a).pos.trans_le (markPrime_le a)
  have hmono : X ^ w.length ≤ X ^ (2 * r) := Nat.pow_le_pow_right hX hlen
  omega

/-- Attach a global metric only when the literal marked alphabet generates. -/
def generatingAlphabet
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g) :
    QMSG.GeneratingAlphabet (PrimeMark Q X) (ZMod Q)ˣ where
  letter := markValue
  inverse := inverseMark
  letter_inverse := markValue_inverse
  generates := hgen

theorem kernel_wordLength_height
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g)
    (hDQ : D ∣ Q) (g : (ZMod Q)ˣ) (hg : ZMod.unitsMap hDQ g = 1) (hne : g ≠ 1) :
    D + 1 ≤ X ^ (generatingAlphabet hgen).wordLength g := by
  obtain ⟨w, hw, hl⟩ := (generatingAlphabet hgen).wordLength_attained g
  change wordValue w = g at hw
  rw [← hl]
  exact kernel_word_height hDQ w (hw ▸ hg) (hw ▸ hne)

theorem log_div_lt_kernel_wordLength
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g)
    (hDQ : D ∣ Q) (hD : 0 < D) (hX : 1 < X)
    (g : (ZMod Q)ˣ) (hg : ZMod.unitsMap hDQ g = 1) (hne : g ≠ 1) :
    Real.log D / Real.log X < ((generatingAlphabet hgen).wordLength g : ℝ) := by
  have h := kernel_wordLength_height hgen hDQ g hg hne
  have hpow : (D : ℝ) < (X : ℝ) ^ (generatingAlphabet hgen).wordLength g := by
    exact_mod_cast (show D < X ^ (generatingAlphabet hgen).wordLength g by omega)
  have hlog := Real.log_lt_log (by exact_mod_cast hD) hpow
  rw [Real.log_pow] at hlog
  exact (div_lt_iff₀ (Real.log_pos (by exact_mod_cast hX))).mpr hlog

theorem log_div_lt_kernelRadius [NeZero Q]
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g)
    (hDQ : D ∣ Q) (hD : 0 < D) (hX : 1 < X)
    (hnontrivial : ∃ g : (ZMod Q)ˣ, ZMod.unitsMap hDQ g = 1 ∧ g ≠ 1) :
    Real.log D / Real.log X <
      ((generatingAlphabet hgen).kernelRadius (ZMod.unitsMap hDQ) : ℝ) := by
  obtain ⟨g, hg, hne⟩ := hnontrivial
  refine (log_div_lt_kernel_wordLength hgen hDQ hD hX g hg hne).trans_le ?_
  exact_mod_cast (generatingAlphabet hgen).wordLength_le_kernelRadius (ZMod.unitsMap hDQ) hg

end QMSG.ArithmeticHeight
