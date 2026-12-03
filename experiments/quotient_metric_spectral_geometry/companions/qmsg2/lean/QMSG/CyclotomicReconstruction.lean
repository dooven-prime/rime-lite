import QMSG.CentralCharacterInversion
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Exact observations, with one primitive-root value per divisor.
Necessity here concerns the whole rational coefficient space, not the
restricted family of generated word-count vectors. -/

namespace QMSG.Cyclotomic

open Polynomial
open scoped BigOperators

private theorem cyclic_natDegree (m : ℕ) : (X ^ m - 1 : ℚ[X]).natDegree = m := by
  simpa only [C_1] using (@natDegree_X_pow_sub_C ℚ _ _ m 1)

private theorem cyclotomic_dvd_iff_eval_eq_zero {e : ℕ} {ζ : ℂ}
    (he : 0 < e) (hζ : IsPrimitiveRoot ζ e) (P : ℚ[X]) :
    cyclotomic e ℚ ∣ P ↔ aeval ζ P = 0 := by
  rw [cyclotomic_eq_minpoly_rat hζ he, minpoly.dvd_iff]

theorem primitive_evaluations_determine {m : ℕ} (hm : 0 < m) {ζ : ℕ → ℂ}
    (hζ : ∀ e ∈ m.divisors, IsPrimitiveRoot (ζ e) e)
    {P Q : ℚ[X]} (hP : P.natDegree < m) (hQ : Q.natDegree < m)
    (heval : ∀ e ∈ m.divisors, aeval (ζ e) P = aeval (ζ e) Q) : P = Q := by
  have hd : X ^ m - 1 ∣ P - Q := by
    rw [← prod_cyclotomic_eq_X_pow_sub_one hm ℚ]
    refine Finset.prod_dvd_of_coprime (fun i _ j _ hij => cyclotomic.isCoprime_rat hij) ?_
    intro e he
    rw [cyclotomic_dvd_iff_eval_eq_zero (Nat.pos_of_mem_divisors he) (hζ e he), map_sub,
      heval e he, sub_self]
  by_contra hne
  have hle := natDegree_le_of_dvd hd (sub_ne_zero.mpr hne)
  rw [cyclic_natDegree] at hle
  exact (not_lt_of_ge hle) (natDegree_sub_le P Q |>.trans_lt (max_lt hP hQ))

theorem prime_two_evaluations_determine {p : ℕ} (hp : p.Prime) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ p) {P Q : ℚ[X]} (hP : P.natDegree < p) (hQ : Q.natDegree < p)
    (h1 : aeval (1 : ℂ) P = aeval (1 : ℂ) Q) (hprim : aeval ζ P = aeval ζ Q) :
    P = Q := by
  have hcases (e : ℕ) (he : e ∈ p.divisors) : e = 1 ∨ e = p := by
    simpa [hp.divisors] using he
  refine primitive_evaluations_determine hp.pos (ζ := fun e => if e = 1 then 1 else ζ) ?_ hP hQ ?_
  · intro e he
    rcases hcases e he with rfl | rfl
    · simp
    · simpa [hp.ne_one] using hζ
  · intro e he
    rcases hcases e he with rfl | rfl
    · simpa using h1
    · simpa [hp.ne_one] using hprim

/-- If one divisor label is omitted, a nonzero degree-bounded vector is invisible
to all retained evaluations and visible at the omitted one. -/
theorem omitted_divisor_witness {m e : ℕ} (hm : 0 < m) (he : e ∈ m.divisors)
    {ζ : ℕ → ℂ} (hζ : ∀ i ∈ m.divisors, IsPrimitiveRoot (ζ i) i) :
    ∃ P : ℚ[X], P ≠ 0 ∧ P.natDegree < m ∧
      (∀ i ∈ m.divisors, i ≠ e → aeval (ζ i) P = 0) ∧ aeval (ζ e) P ≠ 0 := by
  classical
  let P : ℚ[X] := ∏ i ∈ m.divisors.erase e, cyclotomic i ℚ
  have hP : P.Monic := monic_prod_of_monic _ _ fun i _ => cyclotomic.monic i ℚ
  have hprod : P * cyclotomic e ℚ = X ^ m - 1 := by
    dsimp [P]
    rw [Finset.prod_erase_mul _ _ he, prod_cyclotomic_eq_X_pow_sub_one hm ℚ]
  have hdeg := congrArg natDegree hprod
  rw [natDegree_mul hP.ne_zero (cyclotomic_ne_zero e ℚ), natDegree_cyclotomic,
    cyclic_natDegree] at hdeg
  have hepos := Nat.pos_of_mem_divisors he
  have hφ := Nat.totient_pos.mpr hepos
  refine ⟨P, hP.ne_zero, by omega, ?_, ?_⟩
  · intro i hi hine
    exact (cyclotomic_dvd_iff_eval_eq_zero (Nat.pos_of_mem_divisors hi) (hζ i hi) P).mp
      (Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hine, hi⟩))
  · intro hz
    have hd := (cyclotomic_dvd_iff_eval_eq_zero hepos (hζ e he) P).mpr hz
    have hc : IsCoprime (cyclotomic e ℚ) P :=
      IsCoprime.prod_right fun i hi => cyclotomic.isCoprime_rat (Finset.mem_erase.mp hi).1.symm
    exact (cyclotomic.irreducible_rat hepos).1 (hc.isUnit_of_dvd hd)

end QMSG.Cyclotomic

namespace QMSG.Heisenberg

open Polynomial
open scoped BigOperators

/-- An order-e evaluation is a literal character observation of ZMod m. -/
def divisorCharacter (m : ℕ) [NeZero m] {e : ℕ} {ζ : ℂ}
    (he : e ∣ m) (hζ : IsPrimitiveRoot ζ e) : AddChar (ZMod m) ℂ :=
  (AddChar.zmodChar m ((hζ.pow_eq_one_iff_dvd m).mpr he))⁻¹

@[simp] theorem divisorCharacter_neg_one (m : ℕ) [NeZero m] {e : ℕ} {ζ : ℂ}
    (he : e ∣ m) (hζ : IsPrimitiveRoot ζ e) : divisorCharacter m he hζ (-1) = ζ := by
  change AddChar.zmodChar m ((hζ.pow_eq_one_iff_dvd m).mpr he) (-(-1)) = ζ
  rw [neg_neg]
  simpa only [Nat.cast_one, pow_one] using
    AddChar.zmodChar_apply' ((hζ.pow_eq_one_iff_dvd m).mpr he) 1

/-- Choose exponents 0 through m - 1 without changing the cyclic coefficients. -/
noncomputable def areaRepresentative (m : ℕ) [NeZero m] (P : AreaRing m) : ℚ[X] :=
  ∑ i ∈ Finset.range m, monomial i (P.coeff (i : ZMod m) : ℚ)

theorem areaRepresentative_coeff (m : ℕ) [NeZero m] (P : AreaRing m) (i : ℕ) :
    (areaRepresentative m P).coeff i =
      if i < m then (P.coeff (i : ZMod m) : ℚ) else 0 := by
  classical
  simp [areaRepresentative, coeff_monomial]

theorem areaRepresentative_natDegree_lt (m : ℕ) [NeZero m] (P : AreaRing m) :
    (areaRepresentative m P).natDegree < m := by
  have hm := NeZero.pos m
  have hle : (areaRepresentative m P).natDegree ≤ m - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro i hi
    rw [areaRepresentative_coeff, if_neg (by omega)]
  omega

theorem areaRepresentative_eval_character (m : ℕ) [NeZero m] (P : AreaRing m)
    (χ : AddChar (ZMod m) ℂ) :
    aeval (χ (-1)) (areaRepresentative m P) = areaCharacterValue m P χ := by
  classical
  let e : Fin m ≃ ZMod m := {
    toFun i := (i.val : ZMod m)
    invFun z := ⟨z.val, ZMod.val_lt z⟩
    left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
    right_inv := ZMod.natCast_zmod_val }
  simp only [areaRepresentative, map_sum, aeval_monomial, map_intCast, areaCharacterValue,
    centralTransform]
  rw [← Fin.sum_univ_eq_sum_range]
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  change (P.coeff (i.val : ZMod m) : ℂ) * χ (-1) ^ i.val =
    (P.coeff (i.val : ZMod m) : ℂ) * χ (-(i.val : ZMod m))
  rw [← χ.map_nsmul_eq_pow, smul_neg, nsmul_one]

/-- Divisor-labelled exact evaluations determine each actual marked word count. -/
theorem markedCounts_eq_of_primitive_evaluations (m : ℕ) [NeZero m]
    {ζ : ℕ → ℂ} (hζ : ∀ e ∈ m.divisors, IsPrimitiveRoot (ζ e) e)
    (L L' : ℕ) (u v u' v' : ZMod m)
    (heval : ∀ e ∈ m.divisors,
      aeval (ζ e) (areaRepresentative m (markedAreaPolynomial m L u v)) =
        aeval (ζ e) (areaRepresentative m (markedAreaPolynomial m L' u' v'))) (z : ZMod m) :
    markedWordCount m L ⟨u, v, z⟩ = markedWordCount m L' ⟨u', v', z⟩ := by
  have heq := Cyclotomic.primitive_evaluations_determine (NeZero.pos m) hζ
    (areaRepresentative_natDegree_lt m _) (areaRepresentative_natDegree_lt m _) heval
  have hc := congrArg (fun P : ℚ[X] => P.coeff z.val) heq
  simp only [areaRepresentative_coeff, ZMod.val_lt, if_true, ZMod.natCast_zmod_val,
    markedAreaPolynomial_coeff, Int.cast_natCast] at hc
  exact_mod_cast hc

/-- The same sufficiency statement phrased in actual character labels. -/
theorem markedCounts_eq_of_divisor_character_values (m : ℕ) [NeZero m]
    {ζ : ℕ → ℂ} (hζ : ∀ e ∈ m.divisors, IsPrimitiveRoot (ζ e) e)
    (L L' : ℕ) (u v u' v' : ZMod m)
    (hχ : ∀ e (he : e ∈ m.divisors),
      areaCharacterValue m (markedAreaPolynomial m L u v)
          (divisorCharacter m (Nat.dvd_of_mem_divisors he) (hζ e he)) =
        areaCharacterValue m (markedAreaPolynomial m L' u' v')
          (divisorCharacter m (Nat.dvd_of_mem_divisors he) (hζ e he))) (z : ZMod m) :
    markedWordCount m L ⟨u, v, z⟩ = markedWordCount m L' ⟨u', v', z⟩ := by
  apply markedCounts_eq_of_primitive_evaluations m hζ L L' u v u' v' _ z
  intro e he
  simpa only [← areaRepresentative_eval_character, divisorCharacter_neg_one] using hχ e he

end QMSG.Heisenberg
