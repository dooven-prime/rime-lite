import QMSG.KernelReturnGram
import Mathlib.Analysis.Matrix.Spectrum

/-! The spectral step consumes a bound on the new block only. The final
word witnesses come from the integer return certificate. -/

namespace QMSG.MarkedWalk

open scoped BigOperators Matrix

attribute [local instance] Classical.decEq

variable {A G H : Type*} [Fintype A] [Group G] [Group H] [Fintype G] [Fintype H]

private noncomputable abbrev realMatrix {I J : Type*} (C : Matrix I J ℤ) : Matrix I J ℝ :=
  C.map (Int.castRingHom ℝ)

private theorem realMatrix_mul {I J K : Type*} [Fintype J]
    (C : Matrix I J ℤ) (D : Matrix J K ℤ) :
    realMatrix (C * D) = realMatrix C * realMatrix D :=
  Matrix.map_mul (f := Int.castRingHom ℝ)

private theorem realMatrix_smul {I J : Type*} (a : ℤ) (C : Matrix I J ℤ) :
    realMatrix (a • C) = (a : ℝ) • realMatrix C := by
  ext i j
  change (↑(a * C i j) : ℝ) = (a : ℝ) * (C i j : ℝ)
  exact Int.cast_mul a (C i j)

/-- The nonlazy averaging matrix when the marked alphabet is nonempty. -/
noncomputable def walkOperator (label : A → G) : Matrix G G ℝ :=
  (Fintype.card A : ℝ)⁻¹ • realMatrix (adjacency label)

/-- Average over the fibres in counting measure. -/
noncomputable def fibreAverage (q : G →* H) : Matrix G G ℝ :=
  (kernelSize q : ℝ)⁻¹ • (realMatrix (incidence q) * (realMatrix (incidence q))ᵀ)

private noncomputable def rawNewPower (label : A → G) (q : G →* H) (s : ℕ) : Matrix G G ℝ :=
  (kernelSize q : ℝ)⁻¹ • realMatrix (residual label q s)

/-- The normalized source operator with the quotient-visible block removed. -/
noncomputable def newWalkBlock (label : A → G) (q : G →* H) : Matrix G G ℝ :=
  (Fintype.card A : ℝ)⁻¹ • rawNewPower label q 1

omit [Fintype H] in
private theorem kernelSize_real_pos (q : G →* H) : 0 < (kernelSize q : ℝ) := by
  exact_mod_cast kernelSize_pos q

private theorem residual_mul (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s t : ℕ) :
    residual label q s * residual label q t = kernelSize q • residual label q (s + t) := by
  simp only [residual, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_liftPower, liftPower_mul_pow label q inv hinv, liftPower_mul label q hq,
    ← pow_add, smul_sub]
  abel

private theorem rawNewPower_mul (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s t : ℕ) :
    rawNewPower label q s * rawNewPower label q t = rawNewPower label q (s + t) := by
  have hk := (kernelSize_real_pos q).ne'
  simp only [rawNewPower, Matrix.smul_mul, Matrix.mul_smul, ← realMatrix_mul,
    residual_mul label q hq inv hinv, realMatrix_smul, smul_smul,
    inv_mul_cancel₀ hk, mul_one]

private theorem newWalkBlock_pow (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (t : ℕ) (ht : 0 < t) :
    newWalkBlock label q ^ t = ((Fintype.card A : ℝ)⁻¹) ^ t • rawNewPower label q t := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ht.ne'
  induction s with
  | zero => simp [newWalkBlock]
  | succ s ih =>
    rw [pow_succ, ih (by omega)]
    simp only [newWalkBlock, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      rawNewPower_mul label q hq inv hinv, pow_succ' _ ((s + 1) : ℕ)]

theorem newWalkBlock_isHermitian (label : A → G) (q : G →* H)
    (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) :
    (newWalkBlock label q).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  simp only [newWalkBlock, rawNewPower, Matrix.transpose_smul, ← Matrix.transpose_map,
    residual, Matrix.transpose_sub, pow_one, liftPower_transpose label q inv hinv,
    adjacency_transpose label inv hinv]

private theorem fibreAverage_eq_inflate_identity (q : G →* H) :
    fibreAverage q = (kernelSize q : ℝ)⁻¹ • realMatrix (inflate q (1 : Matrix H H ℤ)) := by
  simp only [fibreAverage, inflate_eq, Matrix.mul_one, realMatrix_mul, Matrix.transpose_map]

theorem fibreAverage_apply (q : G →* H) (x y : G) :
    fibreAverage q x y = if q x = q y then (kernelSize q : ℝ)⁻¹ else 0 := by
  rw [fibreAverage_eq_inflate_identity q]
  by_cases h : q x = q y <;>
    simp [realMatrix, inflate, Matrix.smul_apply, Matrix.one_apply, h]

private theorem incidenceReal_gram (q : G →* H) (hq : Function.Surjective q) :
    (realMatrix (incidence q))ᵀ * realMatrix (incidence q) =
      (kernelSize q : ℝ) • (1 : Matrix H H ℝ) := by
  rw [← Matrix.transpose_map, ← realMatrix_mul, incidence_transpose_mul q hq,
    realMatrix_smul]
  congr 1
  exact map_one ((Int.castRingHom ℝ).mapMatrix)

theorem fibreAverage_idempotent (q : G →* H) (hq : Function.Surjective q) :
    fibreAverage q * fibreAverage q = fibreAverage q := by
  have hk := (kernelSize_real_pos q).ne'
  unfold fibreAverage
  simp only [Matrix.smul_mul, Matrix.mul_smul, ← Matrix.mul_assoc,
    Matrix.mul_assoc (realMatrix (incidence q)), incidenceReal_gram q hq,
    Matrix.mul_one, smul_smul, inv_mul_cancel₀ hk, mul_one]

theorem fibreAverage_transpose (q : G →* H) : (fibreAverage q)ᵀ = fibreAverage q := by
  rw [fibreAverage, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem newWalkBlock_eq_walk_mul_compl (label : A → G) (q : G →* H) :
    newWalkBlock label q = walkOperator label * (1 - fibreAverage q) := by
  have hk := (kernelSize_real_pos q).ne'
  have hp : adjacency label * liftPower label q 0 = liftPower label q 1 := by
    simpa only [pow_one, Nat.add_zero] using pow_mul_liftPower label q 1 0
  have hf : fibreAverage q = (kernelSize q : ℝ)⁻¹ • realMatrix (liftPower label q 0) := by
    simpa only [liftPower, pow_zero] using fibreAverage_eq_inflate_identity q
  rw [newWalkBlock, rawNewPower, residual, pow_one, walkOperator, hf]
  simp only [Matrix.smul_mul, mul_sub, Matrix.mul_one, Matrix.mul_smul, smul_sub,
    Matrix.map_sub _ (map_sub (Int.castRingHom ℝ)), realMatrix_smul, smul_smul,
    inv_mul_cancel₀ hk, one_smul, ← realMatrix_mul, hp]
  congr 2
  exact mul_comm _ _

private theorem newWalkBlock_mul_incidence (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) :
    newWalkBlock label q * realMatrix (incidence q) = 0 := by
  have hk := (kernelSize_real_pos q).ne'
  have h : fibreAverage q * realMatrix (incidence q) = realMatrix (incidence q) := by
    rw [fibreAverage, Matrix.smul_mul, Matrix.mul_assoc, incidenceReal_gram q hq,
      Matrix.mul_smul, Matrix.mul_one, smul_smul, inv_mul_cancel₀ hk, one_smul]
  rw [newWalkBlock_eq_walk_mul_compl, Matrix.mul_assoc, Matrix.sub_mul, Matrix.one_mul, h,
    sub_self, Matrix.mul_zero]

private theorem incidenceReal_rank (q : G →* H) (hq : Function.Surjective q) :
    (realMatrix (incidence q)).rank = Fintype.card H := by
  rw [← Matrix.rank_transpose_mul_self, incidenceReal_gram q hq,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (mem_nonZeroDivisors_of_ne_zero
      (kernelSize_real_pos q).ne'), Matrix.rank_one]

theorem fibreMeanZero_finrank (q : G →* H) (hq : Function.Surjective q) :
    Module.finrank ℝ (LinearMap.ker (fibreAverage q).mulVecLin) =
      Fintype.card G - Fintype.card H := by
  have hr : (fibreAverage q).rank = Fintype.card H := by
    rw [fibreAverage, Matrix.rank_smul_of_mem_nonZeroDivisors _
      (mem_nonZeroDivisors_of_ne_zero (inv_ne_zero (kernelSize_real_pos q).ne')),
      Matrix.rank_self_mul_transpose, incidenceReal_rank q hq]
  have he := LinearMap.finrank_range_add_finrank_ker (fibreAverage q).mulVecLin
  change (fibreAverage q).rank + Module.finrank ℝ (LinearMap.ker (fibreAverage q).mulVecLin) =
    Module.finrank ℝ (G → ℝ) at he
  rw [hr, Module.finrank_fintype_fun_eq_card] at he
  omega

theorem newWalkBlock_rank_le (label : A → G) (q : G →* H) (hq : Function.Surjective q) :
    (newWalkBlock label q).rank ≤ Fintype.card G - Fintype.card H := by
  have hr := Matrix.rank_add_rank_le_card_of_mul_eq_zero
    (newWalkBlock_mul_incidence label q hq)
  rw [incidenceReal_rank q hq] at hr
  omega

theorem fibreAverage_mul_newWalkBlock (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) :
    fibreAverage q * newWalkBlock label q = 0 := by
  have hp : newWalkBlock label q * fibreAverage q = 0 := by
    rw [newWalkBlock_eq_walk_mul_compl, Matrix.mul_assoc, sub_mul, one_mul,
      fibreAverage_idempotent q hq, sub_self, mul_zero]
  have ht := congrArg Matrix.transpose hp
  have hs := newWalkBlock_isHermitian label q inv hinv
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hs
  simpa only [Matrix.transpose_mul, fibreAverage_transpose, hs, Matrix.transpose_zero] using ht

/-- Nonzero eigenvalues of the masked matrix are actual eigenvalues on the
mean-zero-on-fibres space. The old block only introduces extra zeros. -/
theorem newWalkBlock_spectrum_bound_of_new_modes (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ∀ (a : ℝ) (v : G → ℝ), v ≠ 0 → fibreAverage q *ᵥ v = 0 →
      walkOperator label *ᵥ v = a • v → |a| ≤ ρ) :
    ∀ a ∈ spectrum ℝ (newWalkBlock label q), |a| ≤ ρ := by
  intro a ha
  by_cases hz : a = 0
  · simpa [hz] using hρ₀
  let h := newWalkBlock_isHermitian label q inv hinv
  rw [h.spectrum_real_eq_range_eigenvalues] at ha
  obtain ⟨i, rfl⟩ := ha
  let v := ⇑(h.eigenvectorBasis i)
  have hv : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (h.eigenvectorBasis.orthonormal.ne_zero i)
  have he : newWalkBlock label q *ᵥ v = h.eigenvalues i • v := h.mulVec_eigenvectorBasis i
  have hzero : h.eigenvalues i • (fibreAverage q *ᵥ v) = 0 := by
    rw [← Matrix.mulVec_smul, ← he, Matrix.mulVec_mulVec,
      fibreAverage_mul_newWalkBlock label q hq inv hinv, Matrix.zero_mulVec]
  have hmean := (smul_eq_zero.mp hzero).resolve_left hz
  apply hρ _ v hv hmean
  calc
    walkOperator label *ᵥ v = newWalkBlock label q *ᵥ v := by
      rw [newWalkBlock_eq_walk_mul_compl, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
        Matrix.one_mulVec, hmean, sub_zero]
    _ = _ := he

theorem card_source_real (q : G →* H) (hq : Function.Surjective q) :
    (Fintype.card G : ℝ) = (kernelSize q : ℝ) * (Fintype.card H : ℝ) := by
  let J := realMatrix (incidence q)
  have hdiag (x : G) : (J * Jᵀ) x x = 1 := by
    have hJ : J * Jᵀ = realMatrix (inflate q (1 : Matrix H H ℤ)) := by
      simp only [J, inflate_eq, Matrix.mul_one, realMatrix_mul, Matrix.transpose_map]
    rw [hJ]
    simp [realMatrix, inflate]
  calc
    _ = (J * Jᵀ).trace := by simp [Matrix.trace, hdiag]
    _ = (Jᵀ * J).trace := Matrix.trace_mul_comm J Jᵀ
    _ = _ := by rw [incidenceReal_gram q hq, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]

/-- The full-space mask has the new-block trace at every positive order. -/
theorem trace_newWalkBlock_pos (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (t : ℕ) (ht : 0 < t) :
    (newWalkBlock label q ^ t).trace =
      (Fintype.card H : ℝ) * (kernelSize q * count label t 1 1 -
        count (q ∘ label) t 1 1 : ℤ) / (Fintype.card A : ℝ) ^ t := by
  have hdiag (x : G) :
      residual label q t x x = kernelSize q * count label t 1 1 - count (q ∘ label) t 1 1 := by
    have hG := count_left label t x 1 1
    have hH := count_left (q ∘ label) t (q x) 1 1
    simp only [mul_one] at hG hH
    simp only [residual_apply, hG, hH]
  have htr : (realMatrix (residual label q t)).trace =
      (Fintype.card G : ℝ) * (kernelSize q * count label t 1 1 -
        count (q ∘ label) t 1 1 : ℤ) := by
    change (∑ x : G, (residual label q t x x : ℝ)) = _
    simp only [hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [newWalkBlock_pow label q hq inv hinv t ht, rawNewPower,
    Matrix.trace_smul, Matrix.trace_smul, htr, card_source_real q hq]
  simp only [smul_eq_mul, inv_pow, div_eq_mul_inv, ← mul_assoc]
  rw [mul_assoc ((↑(Fintype.card A) : ℝ) ^ t)⁻¹,
    inv_mul_cancel₀ (kernelSize_real_pos q).ne', mul_one]
  ring

theorem trace_newWalkBlock_even (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) (hs : 0 < s) :
    (newWalkBlock label q ^ (2 * s)).trace =
      (Fintype.card H : ℝ) * (returnDefect label q s : ℝ) / (Fintype.card A : ℝ) ^ (2 * s) :=
  trace_newWalkBlock_pos label q hq inv hinv (2 * s) (by omega)

theorem walkOperator_pow_apply {F : Type*} [Fintype F] [Group F] (label : A → F)
    (t : ℕ) (x y : F) :
    (walkOperator label ^ t) x y = (count label t x y : ℝ) / (Fintype.card A : ℝ) ^ t := by
  have hp : (realMatrix (adjacency label)) ^ t = realMatrix (adjacency label ^ t) :=
    (map_pow ((Int.castRingHom ℝ).mapMatrix) (adjacency label) t).symm
  rw [walkOperator, smul_pow, hp, Matrix.smul_apply, smul_eq_mul, inv_pow, div_eq_mul_inv, mul_comm]
  change ((adjacency label ^ t) x y : ℝ) * _ = _
  rw [pow_adjacency_apply]

theorem trace_walkOperator_pow {F : Type*} [Fintype F] [Group F] (label : A → F) (t : ℕ) :
    (walkOperator label ^ t).trace =
      (Fintype.card F : ℝ) * (count label t 1 1 : ℝ) / (Fintype.card A : ℝ) ^ t := by
  have hdiag (x : F) : count label t x x = count label t 1 1 := by
    simpa only [mul_one] using count_left label t x 1 1
  simp [Matrix.trace, walkOperator_pow_apply, hdiag, nsmul_eq_mul, mul_div_assoc]

private theorem trace_pow_eq_sum {I : Type*} [Fintype I]
    {C : Matrix I I ℝ} (hC : C.IsHermitian) (t : ℕ) :
    (C ^ t).trace = ∑ i, hC.eigenvalues i ^ t := by
  conv_lhs => rw [hC.spectral_theorem]
  rw [← map_pow, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle,
    Unitary.coe_star_mul_self, Matrix.one_mul, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

private theorem trace_even_le_rank {I : Type*} [Fintype I]
    {C : Matrix I I ℝ} (hC : C.IsHermitian) {ρ : ℝ}
    (hρ : ∀ a ∈ spectrum ℝ C, |a| ≤ ρ) (s : ℕ) (hs : 0 < s) :
    (C ^ (2 * s)).trace ≤ (C.rank : ℝ) * ρ ^ (2 * s) := by
  rw [trace_pow_eq_sum hC, hC.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  let S := Finset.univ.filter fun i => hC.eigenvalues i ≠ 0
  have hsum : (∑ i ∈ S, hC.eigenvalues i ^ (2 * s)) = ∑ i, hC.eigenvalues i ^ (2 * s) := by
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro i _ hi
    have hzero : hC.eigenvalues i = 0 := by simpa [S] using hi
    rw [hzero, zero_pow (by omega)]
  rw [← hsum]
  calc
    _ ≤ ∑ i ∈ S, ρ ^ (2 * s) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← pow_abs_two_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) (hρ _ (hC.eigenvalues_mem_spectrum_real i)) _
    _ = _ := by simp [S, nsmul_eq_mul]

theorem trace_newWalkBlock_le (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) {ρ : ℝ}
    (hρ : ∀ a ∈ spectrum ℝ (newWalkBlock label q), |a| ≤ ρ)
    (s : ℕ) (hs : 0 < s) :
    (newWalkBlock label q ^ (2 * s)).trace ≤
      ((Fintype.card G - Fintype.card H : ℕ) : ℝ) * ρ ^ (2 * s) :=
  (trace_even_le_rank (newWalkBlock_isHermitian label q inv hinv) hρ s hs).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast newWalkBlock_rank_le label q hq)
      (Even.pow_nonneg ⟨s, two_mul s⟩ _))

private theorem count_sum {F : Type*} [Fintype F] [Group F]
    (label : A → F) (s : ℕ) (x : F) :
    ∑ y, count label s x y = (Fintype.card A : ℤ) ^ s := by
  induction s generalizing x with
  | zero => simp [count_zero]
  | succ s ih =>
    simp only [count_succ]
    rw [Finset.sum_comm]
    simp [ih, pow_succ, mul_comm]

/-- Even quotient return has at least the contribution of the uniform mode.
The proof uses only counts and does not require the quotient to be connected. -/
theorem even_return_ge_uniform {F : Type*} [Fintype F] [Group F]
    (label : A → F) (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹)
    (s : ℕ) :
    (Fintype.card A : ℝ) ^ (2 * s) ≤ (Fintype.card F : ℝ) * (count label (2 * s) 1 1 : ℝ) := by
  have hsym : (adjacency label ^ s)ᵀ = adjacency label ^ s := by
    rw [Matrix.transpose_pow, adjacency_transpose label inv hinv]
  have hcount : (count label (2 * s) 1 1 : ℝ) =
      ∑ y : F, (count label s 1 y : ℝ) ^ 2 := by
    rw [← pow_adjacency_apply, two_mul, pow_add, Matrix.mul_apply, Int.cast_sum]
    apply Finset.sum_congr rfl
    intro y _
    have he := congrArg (fun C : Matrix F F ℤ => C 1 y) hsym
    simp only [Matrix.transpose_apply] at he
    simp only [he, pow_adjacency_apply, Int.cast_mul, pow_two]
  have hsum : (∑ y : F, (count label s 1 y : ℝ)) = (Fintype.card A : ℝ) ^ s := by
    exact_mod_cast count_sum label s 1
  have hc := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : F => (1 : ℝ))
    (fun y => (count label s 1 y : ℝ))
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    hsum, ← hcount, ← pow_mul, mul_comm s 2] using hc

/-- Decay of the new spectrum implies the strict integer-return certificate. -/
theorem even_return_certificate_of_spectral_bound [Nonempty A]
    (label : A → G) (q : G →* H) (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) {ρ : ℝ}
    (hρ : ∀ a ∈ spectrum ℝ (newWalkBlock label q), |a| ≤ ρ)
    (s : ℕ) (hs : 0 < s)
    (hdecay : ((Fintype.card G - Fintype.card H : ℕ) : ℝ) * ρ ^ (2 * s) < 1) :
    kernelSize q * count label (2 * s) 1 1 < 2 * count (q ∘ label) (2 * s) 1 1 := by
  have htrace := (trace_newWalkBlock_le label q hq inv hinv hρ s hs).trans_lt hdecay
  rw [trace_newWalkBlock_even label q hq inv hinv s hs] at htrace
  have hd : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
  have hp := (div_lt_iff₀ (pow_pos hd (2 * s))).mp htrace
  rw [one_mul] at hp
  have hu := even_return_ge_uniform (q ∘ label) inv (fun a => by simp [hinv]) s
  have hm : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos
  have hreal := lt_of_mul_lt_mul_left (hp.trans_le hu) (le_of_lt hm)
  have hint : returnDefect label q s < count (q ∘ label) (2 * s) 1 1 := by
    exact_mod_cast hreal
  unfold returnDefect at hint
  omega

theorem kernelRadius_le_of_spectral_bound [Nonempty A]
    (M : QMSG.GeneratingAlphabet A G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) {ρ : ℝ}
    (hρ : ∀ a ∈ spectrum ℝ (newWalkBlock M.letter q), |a| ≤ ρ)
    (s : ℕ) (hs : 0 < s)
    (hdecay : ((Fintype.card G - Fintype.card H : ℕ) : ℝ) * ρ ^ (2 * s) < 1) :
    M.kernelRadius q ≤ 2 * s :=
  kernelRadius_le_of_even_return M q hq inv hinv s
    (even_return_certificate_of_spectral_bound M.letter q hq inv hinv hρ s hs hdecay)

/-- The bound only asks for eigenvalue estimates on the invisible subspace. -/
theorem kernelRadius_le_of_new_modes [Nonempty A]
    (M : QMSG.GeneratingAlphabet A G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) {ρ : ℝ} (hρ₀ : 0 ≤ ρ)
    (hρ : ∀ (a : ℝ) (v : G → ℝ), v ≠ 0 → fibreAverage q *ᵥ v = 0 →
      walkOperator M.letter *ᵥ v = a • v → |a| ≤ ρ)
    (s : ℕ) (hs : 0 < s)
    (hdecay : ((Fintype.card G - Fintype.card H : ℕ) : ℝ) * ρ ^ (2 * s) < 1) :
    M.kernelRadius q ≤ 2 * s :=
  kernelRadius_le_of_spectral_bound M q hq inv hinv
    (newWalkBlock_spectrum_bound_of_new_modes M.letter q hq inv hinv hρ₀ hρ) s hs hdecay

end QMSG.MarkedWalk
