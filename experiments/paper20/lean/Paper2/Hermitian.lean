import RubikSpectralCert.Full
import RubikSpectralCert.EOGroupWalk

/-!
# Paper II v3.0 companion, base module 1: exact Hermiticity of `QT_all` and `HT_all`

Shared exact base for the joint-spectral analysis of the commuting Hermitian averaging pair
`(QT_all, HT_all)`. It proves that every face-turn matrix `rho g` is unitary
(`(rho g)ᴴ = rho (inverseMoveIndex g)`), that the quarter-turn and half-turn averages `QT` and `HT` are
Hermitian, and re-exports the Paper I v3.0 certificate `QT_HT_comm` as `QT_HT_commute`.

Provenance: this module was developed for the Paper IV v3.0 bridge (namespace `Paper4`).
For the Paper II v3.0 release it is hosted in namespace `Paper2` so that Paper II has no
dependency on any `Paper4` module. Downstream packages (Paper IV v3.0, Paper III v3.0,
Transport Coarse-Graining) should import `Paper2.Interface`.
-/

namespace Paper2
open Matrix RubikSpectralCert
open scoped Kronecker ComplexConjugate

theorem omega_sq_add : ω ^ 2 + ω + 1 = 0 := by
  have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [ω]
  ring_nf
  linear_combination ((Complex.I) ^ 2 / 4) * h3 + (3/4 : ℂ) * Complex.I_sq

theorem omega_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * omega_sq_add

theorem star_omega : star ω = ω ^ 2 := by
  rw [ω_eq_exp, ← Complex.exp_nat_mul, Complex.star_def, ← Complex.exp_conj, map_mul,
    Complex.conj_ofReal, Complex.conj_I]
  have hper : Complex.exp (↑(2 * Real.pi / 3) * -Complex.I + 2 * ↑Real.pi * Complex.I)
      = Complex.exp (↑(2 * Real.pi / 3) * -Complex.I) := by
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rw [← hper]
  congr 1
  push_cast
  ring

/-! ### Inverse data, transported from the repository tables -/

theorem move_inverse : ∀ g : Fin 18,
    (∀ i, (move g).cp ((move (inverseMoveIndex g)).cp i) = i ∧
      (move (inverseMoveIndex g)).cp ((move g).cp i) = i) ∧
    (∀ i, (move (inverseMoveIndex g)).co i + (move g).co ((move (inverseMoveIndex g)).cp i) = 0) ∧
    (∀ i, (move g).ep ((move (inverseMoveIndex g)).ep i) = i ∧
      (move (inverseMoveIndex g)).ep ((move g).ep i) = i) ∧
    (∀ i, (move (inverseMoveIndex g)).eo i + (move g).eo ((move (inverseMoveIndex g)).ep i) = 0) := by
  decide

theorem inverseMoveIndex_involutive : ∀ g : Fin 18, inverseMoveIndex (inverseMoveIndex g) = g := by
  decide

theorem inverseMoveIndex_bijective : Function.Bijective inverseMoveIndex :=
  Function.bijective_iff_has_inverse.mpr ⟨inverseMoveIndex, inverseMoveIndex_involutive,
    inverseMoveIndex_involutive⟩

theorem inverseMoveIndex_isQuarter : ∀ g : Fin 18,
    IsQuarter (inverseMoveIndex g) ↔ IsQuarter g := by decide

/-! ### Entrywise conjugate transpose -/

theorem permMat_conjTranspose {n : ℕ} (σ τ : Fin n → Fin n)
    (h1 : ∀ i, σ (τ i) = i) (h2 : ∀ i, τ (σ i) = i) :
    (permMat σ : Matrix (Fin n) (Fin n) ℂ)ᴴ = permMat τ := by
  ext i j
  simp only [conjTranspose_apply, permMat, Matrix.of_apply]
  by_cases h : σ i = j
  · have : τ j = i := by rw [← h, h2]
    simp [h, this]
  · have : ¬ τ j = i := by
      intro h'
      apply h
      rw [← h', h1]
    simp [h, this]


theorem zmod2_neg_eq (a : ZMod 2) : -a = a := by revert a; decide

theorem eoMat_conjTranspose (g : Fin 18) :
    (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ)ᴴ = eoMat (move (inverseMoveIndex g)) := by
  have hinv := move_inverse g
  -- inverse relations on edge positions
  have hgg : ∀ i, (move g).ep ((move (inverseMoveIndex g)).ep i) = i := fun i => (hinv.2.2.1 i).1
  ext i j
  simp only [conjTranspose_apply, eoMat, Matrix.of_apply]
  by_cases h : (move g).ep i = j
  · -- then (move g⁻¹).ep j = i
    have hj : (move (inverseMoveIndex g)).ep j = i := by rw [← h]; exact (hinv.2.2.1 i).2
    rw [h, hj]
    simp only [if_true]
    -- signs: eo(g,i) = - eo(g⁻¹, j)? relation: eo(g⁻¹,i) + eo(g, g⁻¹.ep i) = 0, with i replaced by j? 
    have hs := hinv.2.2.2 j
    -- hs : eo(g⁻¹, j) + eo(g, g⁻¹.ep j) = 0, and g⁻¹.ep j = i
    rw [hj] at hs
    have hsign : (move g).eo i = - (move (inverseMoveIndex g)).eo j := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
    by_cases hz : (move g).eo i = 0
    · have hz' : (move (inverseMoveIndex g)).eo j = 0 := by
        have := hsign; rw [hz] at this; exact (neg_eq_zero.mp this.symm)
      simp [hz, hz']
    · have hz' : ¬ (move (inverseMoveIndex g)).eo j = 0 := by
        intro h0; apply hz; rw [hsign, h0, neg_zero]
      simp [hz, hz']
  · have hj : ¬ (move (inverseMoveIndex g)).ep j = i := by
      intro h'
      apply h
      rw [← h', hgg]
    simp [h, hj]

theorem star_omega_pow (k : ZMod 3) : star (ω ^ k.val) = ω ^ (-k).val := by
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by revert k; decide
  rw [star_pow, star_omega]
  rcases hk with rfl | rfl | rfl
  · simp
  · have : ((-1 : ZMod 3)).val = 2 := by decide
    rw [show (1 : ZMod 3).val = 1 from rfl, this, pow_one]
  · have h2 : (2 : ZMod 3).val = 2 := by decide
    have : ((-2 : ZMod 3)).val = 1 := by decide
    rw [h2, this, pow_one, ← pow_mul, show 2 * 2 = 3 + 1 by norm_num, pow_succ, omega_cube, one_mul]

theorem coMat_conjTranspose (g : Fin 18) :
    (coMat (move g))ᴴ = coMat (move (inverseMoveIndex g)) := by
  have hinv := move_inverse g
  have hgg : ∀ i, (move g).cp ((move (inverseMoveIndex g)).cp i) = i := fun i => (hinv.1 i).1
  ext i j
  simp only [conjTranspose_apply, coMat, Matrix.of_apply]
  by_cases h : (move g).cp i = j
  · have hj : (move (inverseMoveIndex g)).cp j = i := by rw [← h]; exact (hinv.1 i).2
    rw [h, hj]
    simp only [if_true]
    have hs := hinv.2.1 j
    rw [hj] at hs
    have hsign : (move g).co i = - (move (inverseMoveIndex g)).co j := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact hs
    rw [hsign, star_omega_pow]
    simp
  · have hj : ¬ (move (inverseMoveIndex g)).cp j = i := by
      intro h'
      apply h
      rw [← h', hgg]
    simp [h, hj]


/-! ### Conjugate transpose of the representation -/ 

theorem blockDiag4_conjTranspose (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ) (Y : Matrix (Fin 8) (Fin 8) ℂ)
    (Z : Matrix (Fin 12) (Fin 12) ℂ) : (blockDiag4 W X Y Z)ᴴ = blockDiag4 Wᴴ Xᴴ Yᴴ Zᴴ := by
  simp [blockDiag4, fromBlocks_conjTranspose]

theorem rho_conjTranspose (g : Fin 18) : (rho g)ᴴ = rho (inverseMoveIndex g) := by
  have hinv := move_inverse g
  unfold rho
  rw [blockDiag4_conjTranspose, conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one, conjTranspose_one,
    permMat_conjTranspose (move g).cp (move (inverseMoveIndex g)).cp (fun i => (hinv.1 i).1)
      (fun i => (hinv.1 i).2),
    permMat_conjTranspose (move g).ep (move (inverseMoveIndex g)).ep (fun i => (hinv.2.2.1 i).1)
      (fun i => (hinv.2.2.1 i).2),
    coMat_conjTranspose, eoMat_conjTranspose]

theorem sum_rho_conjTranspose (S : Finset (Fin 18))
    (hS : ∀ g, inverseMoveIndex g ∈ S ↔ g ∈ S) : (∑ g ∈ S, rho g)ᴴ = ∑ g ∈ S, rho g := by
  rw [conjTranspose_sum]
  simp_rw [rho_conjTranspose]
  exact Finset.sum_equiv (Equiv.ofBijective inverseMoveIndex inverseMoveIndex_bijective)
    (fun g => by simp [hS]) (fun g _ => rfl)

/-- **R1 (Hermiticity of QT_all).** -/
theorem QT_isHermitian : QT.IsHermitian := by
  show QTᴴ = QT
  rw [QT, conjTranspose_smul, sum_rho_conjTranspose]
  · congr 1
    simp
  · intro g
    simp only [quarterG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact inverseMoveIndex_isQuarter g

/-- **R1 (Hermiticity of HT_all).** -/
theorem HT_isHermitian : HT.IsHermitian := by
  show HTᴴ = HT
  rw [HT, conjTranspose_smul, sum_rho_conjTranspose]
  · congr 1
    simp
  · intro g
    simp only [halfG, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_congr (inverseMoveIndex_isQuarter g)

/-- **R1 (commutativity), imported from the Paper I v3 certificate.** -/
theorem QT_HT_commute : QT * HT = HT * QT := QT_HT_comm

/-- **R1 combined.** -/ 
theorem R1_hermitian_commuting : QT.IsHermitian ∧ HT.IsHermitian ∧ QT * HT = HT * QT :=
  ⟨QT_isHermitian, HT_isHermitian, QT_HT_comm⟩

end Paper2
