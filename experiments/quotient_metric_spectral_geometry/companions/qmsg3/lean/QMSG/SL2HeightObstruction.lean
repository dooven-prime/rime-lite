import QMSG.SL2AdjacentKernel

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups

inductive ElementaryMark
  | U | u | V | v

def elementaryMatrix : ElementaryMark → Matrix (Fin 2) (Fin 2) ℤ
  | .U => !![1, 1; 0, 1]
  | .u => !![1, -1; 0, 1]
  | .V => !![1, 0; 1, 1]
  | .v => !![1, 0; -1, 1]

def integerWord (w : List ElementaryMark) : Matrix (Fin 2) (Fin 2) ℤ :=
  (w.map elementaryMatrix).prod

def integerWordMod (n : ℕ) (w : List ElementaryMark) : Mat n :=
  (Int.castRingHom (ZMod n)).mapMatrix (integerWord w)

/-- Entrywise height suffices: multiplying by a mark adds at most two
entries of the preceding matrix, with coefficients of absolute value at most one. -/
theorem integerWord_entry_height (w : List ElementaryMark) (i j : Fin 2) :
    |integerWord w i j| ≤ (2 : ℤ) ^ w.length := by
  have hmark (a : ElementaryMark) (i j : Fin 2) : |elementaryMatrix a i j| ≤ 1 := by
    cases a <;> fin_cases i <;> fin_cases j <;> decide
  induction w generalizing i with
  | nil =>
    change |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  | cons a w ih =>
    change |(elementaryMatrix a * integerWord w) i j| ≤ (2 : ℤ) ^ (w.length + 1)
    rw [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
    have term (k : Fin 2) : |elementaryMatrix a i k * integerWord w k j| ≤ 2 ^ w.length := by
      rw [abs_mul]
      exact (mul_le_mul (hmark a i k) (ih k) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    exact (abs_add_le _ _).trans (by have h := add_le_add (term 0) (term 1); linarith)

/-- A literal integer word that vanishes at the lower modulus but
not at the higher one has exponential height at least the lower modulus. -/
theorem modulus_le_height_of_nonidentity_kernel_word (d n : ℕ) (w : List ElementaryMark)
    (hlow : integerWordMod d w = 1) (hhigh : integerWordMod n w ≠ 1) :
    (d : ℤ) ≤ 2 ^ w.length + 1 := by
  obtain ⟨i, j, hij⟩ : ∃ i j, integerWordMod n w i j ≠ (1 : Mat n) i j := by
    by_contra! he
    exact hhigh (Matrix.ext he)
  let e : ℤ := integerWord w i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j
  have hcast (q : ℕ) : (e : ZMod q) = (integerWordMod q w - 1) i j := by
    change (Int.castRingHom (ZMod q)).mapMatrix (integerWord w - 1) i j = _
    rw [map_sub, map_one]
    rfl
  have he : e ≠ 0 := by
    intro hz
    exact hij (sub_eq_zero.mp (by simpa [hz] using (hcast n).symm))
  have hdiv : (d : ℤ) ∣ e := (ZMod.intCast_zmod_eq_zero_iff_dvd e d).1
    (by rw [hcast, hlow, sub_self]; rfl)
  have hone : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  calc
    (d : ℤ) ≤ |e| := Int.le_of_dvd (abs_pos.mpr he)
      (by rcases abs_choice e with hh | hh <;> rw [hh] <;> simp [hdiv])
    _ ≤ |integerWord w i j| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := abs_sub _ _
    _ ≤ 2 ^ w.length + 1 := add_le_add (integerWord_entry_height w i j) hone

end QMSG.SL2Tower
