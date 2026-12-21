import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Chebyshev

/-! Finite trace and rank estimates for positive semidefinite Gram matrices. -/

namespace WitnessGeometry.CriticalGramBound

open Matrix Unitary
open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem trace_mul_self_eq_sum_eigenvalue_sq (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    (A * A).trace = ∑ i, (hA.eigenvalues i) ^ 2 := by
  let U : Matrix.unitaryGroup ι ℝ := hA.eigenvectorUnitary
  let D : Matrix ι ι ℝ := diagonal hA.eigenvalues
  have hspec : A = (U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ) := by
    simpa [U, D, Unitary.conjStarAlgAut_apply] using hA.spectral_theorem
  have hprod : ((U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ)) *
      ((U : Matrix ι ι ℝ) * D * star (U : Matrix ι ι ℝ)) =
      (U : Matrix ι ι ℝ) * (D * D) * star (U : Matrix ι ι ℝ) := by
    calc
      _ = (U : Matrix ι ι ℝ) * D * (star (U : Matrix ι ι ℝ) * U) * D *
          star (U : Matrix ι ι ℝ) := by noncomm_ring
      _ = _ := by rw [Unitary.coe_star_mul_self]; noncomm_ring
  conv_lhs => rw [hspec]
  conv_lhs => rw [hprod]
  calc
    _ = (((star (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)) * (D * D))).trace := by
      simpa [Matrix.mul_assoc] using
        Matrix.trace_mul_cycle (U : Matrix ι ι ℝ) (D * D) (star (U : Matrix ι ι ℝ))
    _ = (D * D).trace := by simp
    _ = ∑ i, (hA.eigenvalues i) ^ 2 := by
      simp only [Matrix.trace_diagonal, Matrix.diagonal_mul_diagonal, D]
      exact Finset.sum_congr rfl fun i _ => by ring

/-- For a positive semidefinite real matrix, rank times the trace of its
square dominates the square of its trace. -/
theorem rank_mul_trace_square_ge_trace_sq (A : Matrix ι ι ℝ)
    (hA : A.PosSemidef) :
    (A.rank : ℝ) * (A * A).trace ≥ A.trace ^ 2 := by
  let hsymm := hA.isHermitian
  let eigenvalue : ι → ℝ := hsymm.eigenvalues
  let support : Finset ι := Finset.univ.filter fun i => eigenvalue i ≠ 0
  have htrace : A.trace = ∑ i, eigenvalue i := by
    simpa [eigenvalue] using hsymm.trace_eq_sum_eigenvalues
  have hsquare : (A * A).trace = ∑ i, eigenvalue i ^ 2 := by
    simpa [eigenvalue] using trace_mul_self_eq_sum_eigenvalue_sq A hsymm
  have hsupportEquiv : {i : ι // eigenvalue i ≠ 0} ≃ {i : ι // i ∈ support} :=
    { toFun := fun i => ⟨i.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩⟩
      invFun := fun i => ⟨i.1, (Finset.mem_filter.mp i.2).2⟩
      left_inv := by intro i; cases i; rfl
      right_inv := by intro i; cases i; rfl }
  have hsupportCard :
      Fintype.card {i : ι // hsymm.eigenvalues i ≠ 0} = support.card := by
    calc
      _ = Fintype.card {i : ι // eigenvalue i ≠ 0} := by simp [eigenvalue]
      _ = Fintype.card {i : ι // i ∈ support} := Fintype.card_congr hsupportEquiv
      _ = support.card := by simp
  have hsum : (∑ i ∈ support, eigenvalue i) = ∑ i, eigenvalue i := by
    exact Finset.sum_filter_ne_zero Finset.univ
  have hsumSquare : (∑ i ∈ support, eigenvalue i ^ 2) = ∑ i, eigenvalue i ^ 2 := by
    calc
      _ = ∑ i ∈ Finset.univ.filter (fun i => eigenvalue i ^ 2 ≠ 0), eigenvalue i ^ 2 := by
        congr 1
        ext i
        simp [support]
      _ = ∑ i, eigenvalue i ^ 2 := Finset.sum_filter_ne_zero Finset.univ
  have hcs := sq_sum_le_card_mul_sum_sq (s := support) (f := eigenvalue)
  rw [htrace, hsquare, ← hsum, ← hsumSquare, hsymm.rank_eq_card_non_zero_eigs,
    hsupportCard]
  exact hcs

/-- Trace and second-moment estimates give a quantitative rank lower bound. -/
theorem trace_moments_rank_lower_bound (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (lowerTrace upperSquare : ℝ) (hlower_nonneg : 0 ≤ lowerTrace)
    (hlower : lowerTrace ≤ A.trace) (hupper : (A * A).trace ≤ upperSquare) :
    lowerTrace ^ 2 ≤ (A.rank : ℝ) * upperSquare := by
  have hrank_nonneg : 0 ≤ (A.rank : ℝ) := Nat.cast_nonneg _
  have hlower_sq : lowerTrace ^ 2 ≤ A.trace ^ 2 := by
    nlinarith [sq_nonneg (A.trace - lowerTrace)]
  have htrace_sq := rank_mul_trace_square_ge_trace_sq A hA
  have hupper_mul : (A.rank : ℝ) * (A * A).trace ≤ (A.rank : ℝ) * upperSquare :=
    mul_le_mul_of_nonneg_left hupper hrank_nonneg
  exact le_trans hlower_sq (le_trans htrace_sq hupper_mul)

/-- Division form of `trace_moments_rank_lower_bound`, for a positive
second-moment budget. -/
theorem trace_moments_rank_ratio (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (lowerTrace upperSquare : ℝ) (hlower_nonneg : 0 ≤ lowerTrace)
    (hlower : lowerTrace ≤ A.trace) (hupper : (A * A).trace ≤ upperSquare)
    (hupper_pos : 0 < upperSquare) :
    lowerTrace ^ 2 / upperSquare ≤ (A.rank : ℝ) := by
  apply (div_le_iff₀ hupper_pos).2
  exact trace_moments_rank_lower_bound A hA lowerTrace upperSquare hlower_nonneg
    hlower hupper

private theorem sum_diagonal_else_constant (q : ℝ) :
    (∑ i : ι, ∑ j : ι, if i = j then (1 : ℝ) else q) =
      (Fintype.card ι : ℝ) + q * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1) := by
  let c : ℝ := Fintype.card ι
  have hinner (i : ι) : (∑ j, if i = j then (1 : ℝ) else q) =
      1 + q * (c - 1) := by
    calc
      _ = ∑ j, (q + if i = j then 1 - q else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [h]
      _ = c * q + (1 - q) := by simp [c, Finset.sum_add_distrib]
      _ = 1 + q * (c - 1) := by ring
  calc
    _ = ∑ i, (1 + q * (c - 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ = c * (1 + q * (c - 1)) := by simp [c]; ring
    _ = (Fintype.card ι : ℝ) + q * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1) := by
      dsimp [c]
      ring

private theorem sum_off_diagonal_constant (w : ℝ) :
    (∑ i : ι, ∑ j : ι, if i ≠ j then w else 0) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * w := by
  let c : ℝ := Fintype.card ι
  have hinner (i : ι) : (∑ j, if i ≠ j then w else 0) = (c - 1) * w := by
    calc
      _ = ∑ j, (w + if i = j then -w else 0) := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j <;> simp [h]
      _ = c * w - w := by simp [c, Finset.sum_add_distrib]; ring_nf
      _ = (c - 1) * w := by ring
  calc
    _ = ∑ i, ((c - 1) * w) := by
      apply Finset.sum_congr rfl
      intro i _
      exact hinner i
    _ = c * ((c - 1) * w) := by simp [c]
    _ = (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) * w := by
      dsimp [c]
      ring

omit [DecidableEq ι] in
private theorem psd_sum_entries_nonneg (A : Matrix ι ι ℝ) (hA : A.PosSemidef) :
    0 ≤ ∑ i : ι, ∑ j : ι, A i j := by
  have h := hA.dotProduct_mulVec_nonneg (fun _ => (1 : ℝ))
  simpa [dotProduct, Matrix.mulVec] using h

/-- A pairwise gap below the orthogonal threshold forces a lower trace
bound for any positive semidefinite Gram matrix. -/
theorem trace_lower_of_pair_gap (A : Matrix ι ι ℝ) (hA : A.PosSemidef) [Nonempty ι]
    (q : ℝ) (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ A i i + A j j - 2 * A i j) :
    ((Fintype.card ι : ℝ) - 1) * (1 - q) ≤ A.trace := by
  let c : ℝ := Fintype.card ι
  have hpair (i j : ι) :
      (if i ≠ j then 2 * (1 - q) else 0) ≤ A i i + A j j - 2 * A i j := by
    by_cases hij : i = j
    · subst j
      simp
      nlinarith
    · simpa [hij] using hgap i j hij
  have hsum :
      (∑ i : ι, ∑ j : ι, if i ≠ j then 2 * (1 - q) else 0) ≤
      (∑ i : ι, ∑ j : ι, (A i i + A j j - 2 * A i j)) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    exact hpair i j
  have hdiagLeft : (∑ i : ι, ∑ j : ι, A i i) = c * A.trace := by
    calc
      _ = ∑ i, ((Fintype.card ι : ℝ) * A i i) := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = c * A.trace := by simp [Matrix.trace, c, Finset.mul_sum]
  have hdiagRight : (∑ i : ι, ∑ j : ι, A j j) = c * A.trace := by
    rw [Finset.sum_comm]
    calc
      _ = ∑ j, ((Fintype.card ι : ℝ) * A j j) := by
        apply Finset.sum_congr rfl
        intro j _
        simp
      _ = c * A.trace := by simp [Matrix.trace, c, Finset.mul_sum]
  have hrhs : (∑ i : ι, ∑ j : ι, (A i i + A j j - 2 * A i j)) =
      2 * c * A.trace - 2 * (∑ i : ι, ∑ j : ι, A i j) := by
    calc
      _ = (∑ i : ι, ∑ j : ι, A i i) + (∑ i : ι, ∑ j : ι, A j j) -
          2 * (∑ i : ι, ∑ j : ι, A i j) := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by rw [hdiagLeft, hdiagRight]; ring
  have htotal := psd_sum_entries_nonneg A hA
  rw [sum_off_diagonal_constant] at hsum
  rw [hrhs] at hsum
  have hcpos : 0 < c := by
    dsimp [c]
    exact_mod_cast Fintype.card_pos_iff.mpr ‹Nonempty ι›
  have hmult : 2 * c * ((c - 1) * (1 - q)) ≤ 2 * c * A.trace := by
    nlinarith [hsum, htotal]
  exact le_of_mul_le_mul_left hmult (by positivity : 0 < 2 * c)

def positivePart (x : ℝ) : ℝ := max x 0

def negativePart (x : ℝ) : ℝ := max (-x) 0

private theorem parts_decompose (x : ℝ) :
    x = positivePart x - negativePart x := by
  by_cases hx : 0 ≤ x
  · have hn : -x ≤ 0 := by linarith
    simp [positivePart, negativePart, max_eq_left hx, max_eq_right hn]
  · have hx' : x < 0 := lt_of_not_ge hx
    have hp : 0 ≤ -x := by linarith
    simp [positivePart, negativePart, max_eq_right hx'.le, max_eq_left hp]

private theorem square_le_of_upper_abs (x q : ℝ) (hq : 0 ≤ q) (hxq : x ≤ q)
    (habs : |x| ≤ 1) : x ^ 2 ≤ q ^ 2 + negativePart x := by
  by_cases hx : 0 ≤ x
  · have hxsq : x ^ 2 ≤ q ^ 2 := by nlinarith
    have hn : -x ≤ 0 := by linarith
    simpa [negativePart, max_eq_right hn] using hxsq
  · have hx' : x < 0 := lt_of_not_ge hx
    have habs' := abs_le.mp habs
    have hneg : -x ≤ 1 := by linarith
    have hsq : x ^ 2 ≤ -x := by
      have hm := mul_le_mul_of_nonneg_left hneg (by linarith : 0 ≤ -x)
      nlinarith [hm]
    rw [negativePart, max_eq_left (by linarith : 0 ≤ -x)]
    nlinarith [hsq, sq_nonneg q]

omit [Fintype ι] in
theorem posSemidef_entry_abs_le_one (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    (hdiag : ∀ i, A i i ≤ 1) (i j : ι) : |A i j| ≤ 1 := by
  by_cases hij : i = j
  · subst j
    have hnonneg := hA.diag_nonneg (i := i)
    rw [abs_of_nonneg hnonneg]
    exact hdiag i
  · have hsymm : A j i = A i j := by
      have h := congrFun (congrFun hA.isHermitian.eq j) i
      simpa [Matrix.conjTranspose_apply] using h.symm
    let e : Fin 2 → ι := fun a => if a.val = 0 then i else j
    have hdet := (hA.submatrix e).det_nonneg
    rw [Matrix.det_fin_two] at hdet
    have hdet' : 0 ≤ A i i * A j j - A i j * A i j := by
      simpa [e, hsymm] using hdet
    have hprod : A i i * A j j ≤ 1 := by
      have hmul := mul_le_mul (hdiag i) (hdiag j) (hA.diag_nonneg (i := j))
        (by norm_num : 0 ≤ (1 : ℝ))
      simpa using hmul
    have hsq : (A i j) ^ 2 ≤ 1 := by nlinarith [hdet', hprod]
    rw [abs_le]
    constructor <;> nlinarith

omit [DecidableEq ι] in
private theorem trace_square_eq_frobenius (A : Matrix ι ι ℝ) (hA : A.IsHermitian) :
    (A * A).trace = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
  have hsymm (i j : ι) : A i j = A j i := by
    have h := congrFun (congrFun hA.eq i) j
    have h' : star (A j i) = A i j := by simpa [Matrix.conjTranspose_apply] using h
    simpa using h'.symm
  calc
    _ = ∑ i : ι, ∑ j : ι, A i j * A j i := by
      simp [Matrix.trace, Matrix.mul_apply]
    _ = ∑ i : ι, ∑ j : ι, (A i j) ^ 2 := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hsymm j i]
      simp [pow_two]

/-- The second-moment estimate used in the near-critical Gram bound. The
unit-ball assumptions are stated entrywise so the lemma can be reused for
Gram matrices built from any finite family of unit-ball vectors. -/
theorem trace_square_upper_bound (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (q : ℝ)
    (hq : 0 ≤ q) (hdiag : ∀ i, A i i ≤ 1)
    (hoff : ∀ i j, i ≠ j → A i j ≤ q) :
    (A * A).trace ≤ 2 * (Fintype.card ι : ℝ) +
      (q + q ^ 2) * (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) := by
  let c : ℝ := Fintype.card ι
  have habs (i j : ι) : |A i j| ≤ 1 := posSemidef_entry_abs_le_one A hA hdiag i j
  have hposPoint (i j : ι) : positivePart (A i j) ≤ if i = j then 1 else q := by
    by_cases hij : i = j
    · subst j
      simpa [positivePart] using max_le (hdiag i) (by norm_num : 0 ≤ (1 : ℝ))
    · simpa [positivePart, hij] using max_le (hoff i j hij) hq
  have hposBound : (∑ i : ι, ∑ j : ι, positivePart (A i j)) ≤
      c + q * c * (c - 1) := by
    calc
      _ ≤ ∑ i : ι, ∑ j : ι, if i = j then 1 else q := by
        apply Finset.sum_le_sum
        intro i _
        apply Finset.sum_le_sum
        intro j _
        exact hposPoint i j
      _ = (Fintype.card ι : ℝ) + q * (Fintype.card ι : ℝ) *
          ((Fintype.card ι : ℝ) - 1) := sum_diagonal_else_constant q
      _ = _ := by dsimp [c]
  have hdecomp : (∑ i : ι, ∑ j : ι, A i j) =
      (∑ i : ι, ∑ j : ι, positivePart (A i j)) -
      (∑ i : ι, ∑ j : ι, negativePart (A i j)) := by
    calc
      _ = ∑ i : ι, ∑ j : ι, (positivePart (A i j) - negativePart (A i j)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        exact parts_decompose _
      _ = _ := by simp [Finset.sum_sub_distrib]
  have hnegativeBound : (∑ i : ι, ∑ j : ι, negativePart (A i j)) ≤
      c + q * c * (c - 1) := by
    have hnonneg := psd_sum_entries_nonneg A hA
    nlinarith [hdecomp, hposBound, hnonneg]
  have hentry (i j : ι) : (A i j) ^ 2 ≤
      (if i = j then 1 else q ^ 2 + negativePart (A i j)) := by
    by_cases hij : i = j
    · subst j
      have hdiag0 : 0 ≤ A i i := hA.diag_nonneg (i := i)
      have hmul := mul_le_mul (hdiag i) (hdiag i) hdiag0 (by norm_num : 0 ≤ (1 : ℝ))
      simpa [pow_two] using hmul
    · simpa [hij] using square_le_of_upper_abs (A i j) q hq (hoff i j hij) (habs i j)
  have hentrySum : (∑ i : ι, ∑ j : ι, (A i j) ^ 2) ≤
      ∑ i : ι, ∑ j : ι, ((if i = j then 1 else q ^ 2) +
        (if i = j then 0 else negativePart (A i j))) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    have h := hentry i j
    by_cases hij : i = j <;> simp [hij] at * <;> linarith
  have hsplit : (∑ i : ι, ∑ j : ι,
      ((if i = j then 1 else q ^ 2) + (if i = j then 0 else negativePart (A i j)))) =
      (∑ i : ι, ∑ j : ι, if i = j then 1 else q ^ 2) +
      (∑ i : ι, ∑ j : ι, if i = j then 0 else negativePart (A i j)) := by
    simp [Finset.sum_add_distrib]
  have htail : (∑ i : ι, ∑ j : ι, if i = j then 0 else negativePart (A i j)) ≤
      ∑ i : ι, ∑ j : ι, negativePart (A i j) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases hij : i = j <;> simp [hij, negativePart]
  have hupper : (∑ i : ι, ∑ j : ι, (A i j) ^ 2) ≤
      2 * c + (q + q ^ 2) * c * (c - 1) := by
    calc
      _ ≤ (∑ i : ι, ∑ j : ι, if i = j then 1 else q ^ 2) +
          (∑ i : ι, ∑ j : ι, if i = j then 0 else negativePart (A i j)) := by
        rw [← hsplit]
        exact hentrySum
      _ ≤ ((Fintype.card ι : ℝ) + q ^ 2 * (Fintype.card ι : ℝ) *
          ((Fintype.card ι : ℝ) - 1)) + (c + q * c * (c - 1)) := by
        rw [sum_diagonal_else_constant]
        nlinarith [le_trans htail hnegativeBound]
      _ = _ := by dsimp [c]; ring
  rw [trace_square_eq_frobenius A hA.isHermitian]
  exact hupper

/-- The finite near-critical rank bound for a PSD Gram matrix. The pairwise
gap assumption is written as `2 * (1 - q)` so the theorem is independent of
the geometric notation used to define the gap. -/
theorem near_critical_gram_rank_lower_bound (A : Matrix ι ι ℝ) (hA : A.PosSemidef)
    [Nonempty ι] (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1)
    (hdiag : ∀ i, A i i ≤ 1)
    (hoff : ∀ i j, i ≠ j → A i j ≤ q)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ A i i + A j j - 2 * A i j) :
    (((Fintype.card ι : ℝ) - 1) ^ 2 * (1 - q) ^ 2) /
      (2 * (Fintype.card ι : ℝ) + (q + q ^ 2) * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) ≤ (A.rank : ℝ) := by
  let lowerTrace := ((Fintype.card ι : ℝ) - 1) * (1 - q)
  let upperSquare := 2 * (Fintype.card ι : ℝ) + (q + q ^ 2) *
    (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1)
  have hcardPositive : 1 ≤ (Fintype.card ι : ℝ) := by
    have hc : 1 ≤ Fintype.card ι := by
      have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ‹Nonempty ι›
      omega
    exact_mod_cast hc
  have hlowerNonneg : 0 ≤ lowerTrace := by
    dsimp [lowerTrace]
    positivity
  have hlower := trace_lower_of_pair_gap A hA q hgap
  have hupper := trace_square_upper_bound A hA q hq_nonneg hdiag hoff
  have hupperPos : 0 < upperSquare := by
    dsimp [upperSquare]
    positivity
  have hratio := trace_moments_rank_ratio A hA lowerTrace upperSquare hlowerNonneg
    (by simpa [lowerTrace] using hlower) (by simpa [upperSquare] using hupper) hupperPos
  dsimp [lowerTrace, upperSquare] at hratio ⊢
  have hidentity : (((Fintype.card ι : ℝ) - 1) * (1 - q)) ^ 2 =
      ((Fintype.card ι : ℝ) - 1) ^ 2 * (1 - q) ^ 2 := by ring
  rw [← hidentity]
  exact hratio

/-- The explicit-correlation hypothesis in the near-critical matrix bound is
redundant when diagonal entries are at most one and the pairwise gap is given. -/
theorem near_critical_gram_rank_lower_bound_of_diag_gap
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) [Nonempty ι]
    (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1)
    (hdiag : ∀ i, A i i ≤ 1)
    (hgap : ∀ i j, i ≠ j →
      2 * (1 - q) ≤ A i i + A j j - 2 * A i j) :
    (((Fintype.card ι : ℝ) - 1) ^ 2 * (1 - q) ^ 2) /
      (2 * (Fintype.card ι : ℝ) + (q + q ^ 2) * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) ≤ (A.rank : ℝ) := by
  apply near_critical_gram_rank_lower_bound A hA q hq_nonneg hq_le_one hdiag
    (fun i j hij => ?_) hgap
  have hi := hdiag i
  have hj := hdiag j
  have hg := hgap i j hij
  linarith

omit [DecidableEq ι] in
private theorem gram_posSemidef {β : Type*} [Fintype β] (X : Matrix ι β ℝ) :
    (X * Xᵀ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.isHermitian_mul_conjTranspose_self X
  · intro x
    rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
    rw [← Matrix.vecMul_transpose]
    have hsum : 0 ≤ ∑ k, (Matrix.vecMul x X k) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    simpa [dotProduct, pow_two] using hsum

/-- Coordinate-matrix form of the near-critical estimate. Its hypotheses state
that the rows lie in the unit ball, have pairwise inner product at most `q`,
and have squared separation at least `2 * (1 - q)`. -/
theorem finite_family_dimension_lower_bound {β : Type*} [Fintype β]
    (X : Matrix ι β ℝ) [Nonempty ι] (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hinner : ∀ i j, i ≠ j → ∑ k, X i k * X j k ≤ q)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2) :
    (((Fintype.card ι : ℝ) - 1) ^ 2 * (1 - q) ^ 2) /
      (2 * (Fintype.card ι : ℝ) + (q + q ^ 2) * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) ≤ (Fintype.card β : ℝ) := by
  let gram : Matrix ι ι ℝ := X * Xᵀ
  have hgram : gram.PosSemidef := by
    simpa [gram] using gram_posSemidef X
  have hentry (i j : ι) : gram i j = ∑ k, X i k * X j k := by
    simp [gram, Matrix.mul_apply, Matrix.transpose_apply]
  have hdiag : ∀ i, gram i i ≤ 1 := by
    intro i
    rw [hentry]
    simpa [pow_two] using hunit i
  have hoff : ∀ i j, i ≠ j → gram i j ≤ q := by
    intro i j hij
    rw [hentry]
    exact hinner i j hij
  have hgramGap : ∀ i j, i ≠ j →
      2 * (1 - q) ≤ gram i i + gram j j - 2 * gram i j := by
    intro i j hij
    rw [hentry, hentry, hentry]
    have hdist : (∑ k, (X i k - X j k) ^ 2) =
        (∑ k, (X i k) ^ 2) + (∑ k, (X j k) ^ 2) -
          2 * (∑ k, X i k * X j k) := by
      calc
        _ = ∑ k, ((X i k) ^ 2 + (X j k) ^ 2 - 2 * (X i k * X j k)) := by
          apply Finset.sum_congr rfl
          intro k _
          ring
        _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
    have hdist' : (∑ k, (X i k - X j k) ^ 2) =
        (∑ k, X i k * X i k) + (∑ k, X j k * X j k) -
          2 * (∑ k, X i k * X j k) := by simpa [pow_two] using hdist
    rw [← hdist']
    exact hgap i j hij
  have hrank := near_critical_gram_rank_lower_bound gram hgram q hq_nonneg hq_le_one
    hdiag hoff hgramGap
  have hrank_le : gram.rank ≤ Fintype.card β := by
    change (X * Xᵀ).rank ≤ Fintype.card β
    exact (Matrix.rank_mul_le_left X Xᵀ).trans (Matrix.rank_le_card_width X)
  exact hrank.trans (by exact_mod_cast hrank_le)

/-- The finite-family near-critical estimate needs only the unit-ball and
pair-gap assumptions. The pairwise inner-product bound follows from them. -/
theorem finite_family_dimension_lower_bound_of_unit_ball_and_gap
    {β : Type*} [Fintype β] (X : Matrix ι β ℝ) [Nonempty ι]
    (q : ℝ) (hq_nonneg : 0 ≤ q) (hq_le_one : q ≤ 1)
    (hunit : ∀ i, ∑ k, (X i k) ^ 2 ≤ 1)
    (hgap : ∀ i j, i ≠ j → 2 * (1 - q) ≤ ∑ k, (X i k - X j k) ^ 2) :
    (((Fintype.card ι : ℝ) - 1) ^ 2 * (1 - q) ^ 2) /
      (2 * (Fintype.card ι : ℝ) + (q + q ^ 2) * (Fintype.card ι : ℝ) *
        ((Fintype.card ι : ℝ) - 1)) ≤ (Fintype.card β : ℝ) := by
  apply finite_family_dimension_lower_bound X q hq_nonneg hq_le_one hunit
    (fun i j hij => ?_) hgap
  have hdist : (∑ k, (X i k - X j k) ^ 2) =
      (∑ k, (X i k) ^ 2) + (∑ k, (X j k) ^ 2) -
        2 * (∑ k, X i k * X j k) := by
    calc
      _ = ∑ k, ((X i k) ^ 2 + (X j k) ^ 2 - 2 * (X i k * X j k)) := by
        apply Finset.sum_congr rfl
        intro k _
        ring
      _ = _ := by simp [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.mul_sum]
  have hi := hunit i
  have hj := hunit j
  have hg := hgap i j hij
  rw [hdist] at hg
  linarith

private theorem sum_off_diagonal_entries_eq_total_sub_trace (A : Matrix ι ι ℝ) :
    (∑ i : ι, ∑ j : ι, if i ≠ j then A i j else 0) =
      (∑ i : ι, ∑ j : ι, A i j) - A.trace := by
  have hsplit : (∑ i : ι, ∑ j : ι, A i j) =
      (∑ i : ι, ∑ j : ι, if i = j then A i j else 0) +
        (∑ i : ι, ∑ j : ι, if i ≠ j then A i j else 0) := by
    calc
      _ = ∑ i : ι, ∑ j : ι,
          ((if i = j then A i j else 0) + (if i ≠ j then A i j else 0)) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hij : i = j <;> simp [hij]
      _ = _ := by simp [Finset.sum_add_distrib]
  have hdiag : (∑ i : ι, ∑ j : ι, if i = j then A i j else 0) = A.trace := by
    calc
      _ = ∑ i : ι, A i i := by
        apply Finset.sum_congr rfl
        intro i _
        simp
      _ = A.trace := by simp [Matrix.trace]
  linarith

/-- On the unit sphere, the near-critical second-moment estimate gives the
stronger rank bound `N / (2 + q * (N - 2))`. This is the normalized Gram
matrix form of the estimate. -/
theorem unit_sphere_gram_rank_lower_bound
    (A : Matrix ι ι ℝ) (hA : A.PosSemidef) (q : ℝ)
    (hq_nonneg : 0 ≤ q) (hq_lt_half : q < 1 / 2)
    (hcard : 2 ≤ Fintype.card ι)
    (hdiag : ∀ i, A i i = 1)
    (hoff_lower : ∀ i j, i ≠ j → -1 ≤ A i j)
    (hoff_upper : ∀ i j, i ≠ j → A i j ≤ q) :
    (Fintype.card ι : ℝ) / (2 + q * ((Fintype.card ι : ℝ) - 2)) ≤
      (A.rank : ℝ) := by
  let c : ℝ := Fintype.card ι
  let d : ℝ := 2 + q * (c - 2)
  let offSum : ℝ := ∑ i : ι, ∑ j : ι, if i ≠ j then A i j else 0
  let offSquare : ℝ := ∑ i : ι, ∑ j : ι, if i ≠ j then (A i j) ^ 2 else 0
  have hc : 2 ≤ c := by
    dsimp [c]
    exact_mod_cast hcard
  have hcpos : 0 < c := by linarith
  have htrace : A.trace = c := by
    simp [Matrix.trace, hdiag, c]
  have htotal := psd_sum_entries_nonneg A hA
  have hoffsum_lower : -c ≤ offSum := by
    have hsplit := sum_off_diagonal_entries_eq_total_sub_trace A
    dsimp [offSum]
    rw [hsplit, htrace]
    linarith
  have hpoly (i j : ι) (hij : i ≠ j) :
      (A i j) ^ 2 ≤ q - (1 - q) * A i j := by
    have hlo := hoff_lower i j hij
    have hhi := hoff_upper i j hij
    have hprod : (A i j + 1) * (A i j - q) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    nlinarith
  have hpoly_sum : offSquare ≤
      c * (c - 1) * q - (1 - q) * offSum := by
    have hpoint (i j : ι) :
        (if i ≠ j then (A i j) ^ 2 else 0) ≤
          if i ≠ j then q - (1 - q) * A i j else 0 := by
      by_cases hij : i = j
      · simp [hij]
      · simpa [hij] using hpoly i j hij
    have hsum :
        (∑ i : ι, ∑ j : ι, if i ≠ j then (A i j) ^ 2 else 0) ≤
          ∑ i : ι, ∑ j : ι, if i ≠ j then q - (1 - q) * A i j else 0 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact hpoint i j
    have hfactor :
        (∑ i : ι, ∑ j : ι, if i ≠ j then (1 - q) * A i j else 0) =
          (1 - q) * offSum := by
      simp [offSum, Finset.mul_sum]
    have hright :
        (∑ i : ι, ∑ j : ι, if i ≠ j then q - (1 - q) * A i j else 0) =
          c * (c - 1) * q - (1 - q) * offSum := by
      calc
        _ = ∑ i : ι, ∑ j : ι,
            ((if i ≠ j then q else 0) -
              (if i ≠ j then (1 - q) * A i j else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j <;> simp [hij]
        _ = (∑ i : ι, ∑ j : ι, if i ≠ j then q else 0) -
            (∑ i : ι, ∑ j : ι, if i ≠ j then (1 - q) * A i j else 0) := by
          simp [Finset.sum_sub_distrib]
        _ = _ := by rw [sum_off_diagonal_constant, hfactor]
    exact hsum.trans_eq hright
  have htraceSquare : (A * A).trace =
      c + offSquare := by
    rw [trace_square_eq_frobenius A hA.isHermitian]
    have hsplit : (∑ i : ι, ∑ j : ι, (A i j) ^ 2) =
        (∑ i : ι, ∑ j : ι, if i = j then (A i j) ^ 2 else 0) + offSquare := by
      dsimp [offSquare]
      calc
        _ = ∑ i : ι, ∑ j : ι,
            ((if i = j then (A i j) ^ 2 else 0) +
              (if i ≠ j then (A i j) ^ 2 else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro j _
          by_cases hij : i = j <;> simp [hij]
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hsplit]
    have hdiagSum :
        (∑ i : ι, ∑ j : ι, if i = j then (A i j) ^ 2 else 0) = c := by
      simp [hdiag, c]
    rw [hdiagSum]
  have htraceSquare_upper : (A * A).trace ≤ c * d := by
    rw [htraceSquare]
    dsimp [d]
    have hcoef : 0 ≤ 1 - q := by linarith
    have hcount := mul_le_mul_of_nonneg_left hoffsum_lower hcoef
    dsimp [offSum] at hcount
    nlinarith [hpoly_sum]
  have hdpos : 0 < d := by
    dsimp [d]
    have hcoef : 0 ≤ q * (c - 2) := mul_nonneg hq_nonneg (by linarith)
    linarith
  have hrankMoment := rank_mul_trace_square_ge_trace_sq A hA
  have hrankNonneg : 0 ≤ (A.rank : ℝ) := Nat.cast_nonneg _
  have hmul := mul_le_mul_of_nonneg_left htraceSquare_upper hrankNonneg
  have hcancel : c ≤ (A.rank : ℝ) * d := by
    apply le_of_mul_le_mul_left ?_ hcpos
    nlinarith [hrankMoment, htrace, hmul]
  exact (div_le_iff₀ hdpos).2 hcancel

end

end WitnessGeometry.CriticalGramBound
