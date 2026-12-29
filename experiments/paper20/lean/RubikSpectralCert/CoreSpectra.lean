import RubikSpectralCert.Certificates
import RubikSpectralCert.DiagLemma

/-!
# Exact spectra of the four block cores

For each block `b ∈ {cp, ep, co, eo}` we define, over a field `K` of characteristic zero
(over `ℂ` for `co`), the averaged cores
* `A_b = (1/18) Σ_{all g} core_b(g)`,
* `Q_b = (1/12) Σ_{quarter g} core_b(g)`, `H_b = (1/6) Σ_{half g} core_b(g)`,
and prove from the integral certificates of `Certificates.lean`:
eigenspace dimensions, characteristic polynomials, annihilating polynomials,
`Q_b H_b = H_b Q_b` and the joint `(Q_b, H_b)` eigenspace dimensions.
-/

namespace RubikSpectralCert
open Matrix Module Polynomial

/-! ### Casting the block cores -/

section Cast
variable {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)

theorem permMat_map {n : ℕ} (π : Fin n → Fin n) :
    (permMat π : Matrix (Fin n) (Fin n) R).map φ = permMat π := by
  ext i j; simp only [permMat, map_apply, of_apply]; split_ifs <;> simp

theorem eoMat_map (m : Move) : (eoMat m : Matrix (Fin 12) (Fin 12) R).map φ = eoMat m := by
  ext i j; simp only [eoMat, map_apply, of_apply]; split_ifs <;> simp

theorem matrix_map_sum {n : Type*} [Fintype n] [DecidableEq n] (s : Finset (Fin 18))
    (X : Fin 18 → Matrix n n R) : (∑ g ∈ s, X g).map φ = ∑ g ∈ s, (X g).map φ := by
  rw [← RingHom.mapMatrix_apply, map_sum]; rfl

theorem cpSumOver_map (s : Finset (Fin 18)) :
    (cpSumOver s : Matrix (Fin 8) (Fin 8) R).map φ = cpSumOver s := by
  simp only [cpSumOver, matrix_map_sum, permMat_map]
theorem epSumOver_map (s : Finset (Fin 18)) :
    (epSumOver s : Matrix (Fin 12) (Fin 12) R).map φ = epSumOver s := by
  simp only [epSumOver, matrix_map_sum, permMat_map]
theorem eoSumOver_map (s : Finset (Fin 18)) :
    (eoSumOver s : Matrix (Fin 12) (Fin 12) R).map φ = eoSumOver s := by
  simp only [eoSumOver, matrix_map_sum, eoMat_map]
end Cast

/-! ### The corner-orientation block over `ℂ` -/

/-- `ω = e^{2πi/3} = (-1 + √3 i)/2`. -/
noncomputable def ω : ℂ := (-1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

/-- `ω` is the repo's `np.exp(2j * np.pi / 3)`. -/
theorem ω_eq_exp : ω = Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
  have h : (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 := by ring
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, h, Real.cos_pi_sub,
    Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three, ω]
  push_cast; ring

theorem sqrt3_mul_I_sq :
    ((Real.sqrt 3 : ℂ) * Complex.I) * ((Real.sqrt 3 : ℂ) * Complex.I) = ((-3 : ℤ) : ℂ) := by
  have h3 : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  calc _ = ((Real.sqrt 3 : ℂ) * Real.sqrt 3) * (Complex.I * Complex.I) := by ring
    _ = _ := by rw [h3, Complex.I_mul_I]; norm_num

/-- The embedding `ℤ√(-3) → ℂ`, `√-3 ↦ √3 i`. -/
noncomputable def toC : ℤ√(-3) →+* ℂ := Zsqrtd.lift ⟨_, sqrt3_mul_I_sq⟩

theorem toC_apply (a b : ℤ) : toC ⟨a, b⟩ = a + b * ((Real.sqrt 3 : ℂ) * Complex.I) := rfl

theorem toC_twoOmegaPow (z : ZMod 3) : toC (twoOmegaPow z) = 2 * ω ^ z.val := by
  have h3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  match z with
  | 0 =>
    show toC ⟨2, 0⟩ = 2 * ω ^ 0
    rw [toC_apply]; norm_num
  | 1 =>
    show toC ⟨-1, 1⟩ = 2 * ω ^ 1
    rw [toC_apply, ω]; push_cast; ring
  | 2 =>
    show toC ⟨-1, -1⟩ = 2 * ω ^ 2
    rw [toC_apply, ω]
    push_cast
    ring_nf
    rw [Complex.I_sq, h3]
    ring

/-- The corner-orientation matrix `Co[σ_c j, j] = ω^{Δ_c j}` over `ℂ`. -/
noncomputable def coMat (m : Move) : Matrix (Fin 8) (Fin 8) ℂ :=
  Matrix.of fun i j => if m.cp j = i then ω ^ (m.co j).val else 0

noncomputable def coSumOver (s : Finset (Fin 18)) : Matrix (Fin 8) (Fin 8) ℂ :=
  ∑ g ∈ s, coMat (move g)

theorem coSumOver2_map (s : Finset (Fin 18)) :
    (coSumOver2 s).map toC = (2 : ℂ) • coSumOver s := by
  rw [coSumOver2, matrix_map_sum, coSumOver, Finset.smul_sum]
  refine Finset.sum_congr rfl fun g _ => ?_
  ext i j
  simp only [coMat2, coMat, map_apply, of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp [toC_twoOmegaPow]

theorem coSumOver_eq (s : Finset (Fin 18)) (c : ℂ) :
    c • coSumOver s = (c / 2) • (coSumOver2 s).map toC := by
  rw [coSumOver2_map, smul_smul]; congr 1; ring

/-! ### Splitting the generator set -/

theorem sum_all_split {M : Type*} [AddCommMonoid M] (f : Fin 18 → M) :
    ∑ g ∈ allG, f g = ∑ g ∈ quarterG, f g + ∑ g ∈ halfG, f g :=
  (Finset.sum_filter_add_sum_filter_not Finset.univ IsQuarter f).symm


/-! ### Block `cp` -/

section cp
variable (K : Type*) [Field K] [CharZero K]

/-- `A_cp = (1/18) Σ_g core(g)` -/
noncomputable def cpA : Matrix (Fin 8) (Fin 8) K := (1/18 : K) • cpSumOver allG
/-- `Q_cp = (1/12) Σ_quarter core(g)` -/
noncomputable def cpQ : Matrix (Fin 8) (Fin 8) K := (1/12 : K) • cpSumOver quarterG
/-- `H_cp = (1/6) Σ_half core(g)` -/
noncomputable def cpH : Matrix (Fin 8) (Fin 8) K := (1/6 : K) • cpSumOver halfG

omit [CharZero K] in
theorem cpA_eq : cpA K = (1/18 : K) •
    (cpSumOver quarterG + cpSumOver halfG : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom K) := by
  have h : (cpSumOver allG : Matrix (Fin 8) (Fin 8) K) = cpSumOver quarterG + cpSumOver halfG :=
    sum_all_split _
  rw [cpA, h, ← cpSumOver_map (Int.castRingHom K) quarterG,
    ← cpSumOver_map (Int.castRingHom K) halfG]
  congr 1; ext i j; simp
omit [CharZero K] in
theorem cpQ_eq : cpQ K = (1/12 : K) • (cpSumOver quarterG : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom K) := by
  rw [cpQ, cpSumOver_map]
omit [CharZero K] in
theorem cpH_eq : cpH K = (1/6 : K) • (cpSumOver halfG : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom K) := by
  rw [cpH, cpSumOver_map]

theorem cp_A_eig : (cpSumOver quarterG + cpSumOver halfG : Matrix (Fin 8) (Fin 8) ℤ) * cpB
    = cpB * diagonal (fun i => ((cpDQ i + cpDH i : ℤ) : ℤ)) :=
  add_cert _ _ _ _ _ cp_Q_eig cp_H_eig

/-- **Spectrum of `A_cp`**: eigenvalues 1, 5/9, 1/3 with multiplicities 1, 3, 4
(summing to 8, so this is the whole spectrum; `A_cp` is diagonalisable). -/
theorem cpA_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (cpA K - (1 : K) • 1))) = 1 ∧
    finrank K ↥(LinearMap.ker (toLin' (cpA K - (5/9 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (cpA K - (1/3 : K) • 1))) = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [cpA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ cpB cpC cpK (by decide) cp_inv _ cp_A_eig
      (1/18) (by norm_num) 18 (1) (by norm_num)).trans (by decide)
  · rw [cpA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ cpB cpC cpK (by decide) cp_inv _ cp_A_eig
      (1/18) (by norm_num) 10 (5/9) (by norm_num)).trans (by decide)
  · rw [cpA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ cpB cpC cpK (by decide) cp_inv _ cp_A_eig
      (1/18) (by norm_num) 6 (1/3) (by norm_num)).trans (by decide)

/-- **Characteristic polynomial of `A_cp`**. -/
theorem cpA_charpoly : (cpA K).charpoly = (X - C (1 : K)) ^ 1 * (X - C (5/9 : K)) ^ 3 * (X - C (1/3 : K)) ^ 4 := by
  rw [cpA_eq, charpoly_transport (Int.castRingHom K) _ cpB cpC cpK (by decide) cp_inv _ cp_A_eig]
  refine (prod_counts (fun i => cpDQ i + cpDH i) (fun z => X - C (1/18 * (z : K)))
    [(18, 1), (10, 3), (6, 4)] (by decide) (by decide) (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  ring

/-- **Annihilating polynomial identity for `A_cp`**: `∏_r (A_cp - r) = 0` over the displayed eigenvalues. -/
theorem cpA_annihilator :
    (([1, 5/9, 1/3] : List K).map fun r => cpA K - r • 1).prod = 0 := by
  rw [cpA_eq]
  exact annihilate_transport (Int.castRingHom K) _ (1/18) [18, 10, 6] (by decide) _
    (by norm_num)

/-- `Q_cp` and `H_cp` commute. -/
theorem cpQH_comm : cpQ K * cpH K = cpH K * cpQ K := by
  rw [cpQ_eq, cpH_eq]
  exact commute_transport (Int.castRingHom K) _ _ cpB cpC cpK (by decide) cp_inv _ _ cp_Q_eig cp_H_eig _ _

/-- **Joint `(Q_cp, H_cp)` spectrum**: (1,1)×1, (2/3,1/3)×3, (1/3,1/3)×3, (0,1)×1. -/
theorem cp_joint_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (cpQ K - (1 : K) • 1)) ⊓
        LinearMap.ker (toLin' (cpH K - (1 : K) • 1))) = 1 ∧
    finrank K ↥(LinearMap.ker (toLin' (cpQ K - (2/3 : K) • 1)) ⊓
        LinearMap.ker (toLin' (cpH K - (1/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (cpQ K - (1/3 : K) • 1)) ⊓
        LinearMap.ker (toLin' (cpH K - (1/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (cpQ K - (0 : K) • 1)) ⊓
        LinearMap.ker (toLin' (cpH K - (1 : K) • 1))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [cpQ_eq, cpH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ cpB cpC cpK (by decide) cp_inv _ _ cp_Q_eig
      cp_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 12 6 (1) (1)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [cpQ_eq, cpH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ cpB cpC cpK (by decide) cp_inv _ _ cp_Q_eig
      cp_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 8 2 (2/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [cpQ_eq, cpH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ cpB cpC cpK (by decide) cp_inv _ _ cp_Q_eig
      cp_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 4 2 (1/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [cpQ_eq, cpH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ cpB cpC cpK (by decide) cp_inv _ _ cp_Q_eig
      cp_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 0 6 (0) (1)
      (by norm_num) (by norm_num)).trans (by decide)

end cp

/-! ### Block `ep` -/

section ep
variable (K : Type*) [Field K] [CharZero K]

/-- `A_ep = (1/18) Σ_g core(g)` -/
noncomputable def epA : Matrix (Fin 12) (Fin 12) K := (1/18 : K) • epSumOver allG
/-- `Q_ep = (1/12) Σ_quarter core(g)` -/
noncomputable def epQ : Matrix (Fin 12) (Fin 12) K := (1/12 : K) • epSumOver quarterG
/-- `H_ep = (1/6) Σ_half core(g)` -/
noncomputable def epH : Matrix (Fin 12) (Fin 12) K := (1/6 : K) • epSumOver halfG

omit [CharZero K] in
theorem epA_eq : epA K = (1/18 : K) •
    (epSumOver quarterG + epSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  have h : (epSumOver allG : Matrix (Fin 12) (Fin 12) K) = epSumOver quarterG + epSumOver halfG :=
    sum_all_split _
  rw [epA, h, ← epSumOver_map (Int.castRingHom K) quarterG,
    ← epSumOver_map (Int.castRingHom K) halfG]
  congr 1; ext i j; simp
omit [CharZero K] in
theorem epQ_eq : epQ K = (1/12 : K) • (epSumOver quarterG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  rw [epQ, epSumOver_map]
omit [CharZero K] in
theorem epH_eq : epH K = (1/6 : K) • (epSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  rw [epH, epSumOver_map]

theorem ep_A_eig : (epSumOver quarterG + epSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ) * epB
    = epB * diagonal (fun i => ((epDQ i + epDH i : ℤ) : ℤ)) :=
  add_cert _ _ _ _ _ ep_Q_eig ep_H_eig

/-- **Spectrum of `A_ep`**: eigenvalues 1, 7/9, 2/3, 5/9 with multiplicities 1, 3, 2, 6
(summing to 12, so this is the whole spectrum; `A_ep` is diagonalisable). -/
theorem epA_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (epA K - (1 : K) • 1))) = 1 ∧
    finrank K ↥(LinearMap.ker (toLin' (epA K - (7/9 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (epA K - (2/3 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (epA K - (5/9 : K) • 1))) = 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [epA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ epB epC epK (by decide) ep_inv _ ep_A_eig
      (1/18) (by norm_num) 18 (1) (by norm_num)).trans (by decide)
  · rw [epA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ epB epC epK (by decide) ep_inv _ ep_A_eig
      (1/18) (by norm_num) 14 (7/9) (by norm_num)).trans (by decide)
  · rw [epA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ epB epC epK (by decide) ep_inv _ ep_A_eig
      (1/18) (by norm_num) 12 (2/3) (by norm_num)).trans (by decide)
  · rw [epA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ epB epC epK (by decide) ep_inv _ ep_A_eig
      (1/18) (by norm_num) 10 (5/9) (by norm_num)).trans (by decide)

/-- **Characteristic polynomial of `A_ep`**. -/
theorem epA_charpoly : (epA K).charpoly = (X - C (1 : K)) ^ 1 * (X - C (7/9 : K)) ^ 3 * (X - C (2/3 : K)) ^ 2 * (X - C (5/9 : K)) ^ 6 := by
  rw [epA_eq, charpoly_transport (Int.castRingHom K) _ epB epC epK (by decide) ep_inv _ ep_A_eig]
  refine (prod_counts (fun i => epDQ i + epDH i) (fun z => X - C (1/18 * (z : K)))
    [(18, 1), (14, 3), (12, 2), (10, 6)] (by decide) (by decide) (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  ring

/-- **Annihilating polynomial identity for `A_ep`**: `∏_r (A_ep - r) = 0` over the displayed eigenvalues. -/
theorem epA_annihilator :
    (([1, 7/9, 2/3, 5/9] : List K).map fun r => epA K - r • 1).prod = 0 := by
  rw [epA_eq]
  exact annihilate_transport (Int.castRingHom K) _ (1/18) [18, 14, 12, 10] (by decide) _
    (by norm_num)

/-- `Q_ep` and `H_ep` commute. -/
theorem epQH_comm : epQ K * epH K = epH K * epQ K := by
  rw [epQ_eq, epH_eq]
  exact commute_transport (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig ep_H_eig _ _

/-- **Joint `(Q_ep, H_ep)` spectrum**: (1,1)×1, (5/6,2/3)×3, (2/3,1/3)×3, (1/2,1)×2, (1/2,2/3)×3. -/
theorem ep_joint_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (epQ K - (1 : K) • 1)) ⊓
        LinearMap.ker (toLin' (epH K - (1 : K) • 1))) = 1 ∧
    finrank K ↥(LinearMap.ker (toLin' (epQ K - (5/6 : K) • 1)) ⊓
        LinearMap.ker (toLin' (epH K - (2/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (epQ K - (2/3 : K) • 1)) ⊓
        LinearMap.ker (toLin' (epH K - (1/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (epQ K - (1/2 : K) • 1)) ⊓
        LinearMap.ker (toLin' (epH K - (1 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (epQ K - (1/2 : K) • 1)) ⊓
        LinearMap.ker (toLin' (epH K - (2/3 : K) • 1))) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [epQ_eq, epH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig
      ep_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 12 6 (1) (1)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [epQ_eq, epH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig
      ep_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 10 4 (5/6) (2/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [epQ_eq, epH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig
      ep_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 8 2 (2/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [epQ_eq, epH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig
      ep_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 6 6 (1/2) (1)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [epQ_eq, epH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ epB epC epK (by decide) ep_inv _ _ ep_Q_eig
      ep_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 6 4 (1/2) (2/3)
      (by norm_num) (by norm_num)).trans (by decide)

end ep

/-! ### Block `eo` -/

section eo
variable (K : Type*) [Field K] [CharZero K]

/-- `A_eo = (1/18) Σ_g core(g)` -/
noncomputable def eoA : Matrix (Fin 12) (Fin 12) K := (1/18 : K) • eoSumOver allG
/-- `Q_eo = (1/12) Σ_quarter core(g)` -/
noncomputable def eoQ : Matrix (Fin 12) (Fin 12) K := (1/12 : K) • eoSumOver quarterG
/-- `H_eo = (1/6) Σ_half core(g)` -/
noncomputable def eoH : Matrix (Fin 12) (Fin 12) K := (1/6 : K) • eoSumOver halfG

omit [CharZero K] in
theorem eoA_eq : eoA K = (1/18 : K) •
    (eoSumOver quarterG + eoSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  have h : (eoSumOver allG : Matrix (Fin 12) (Fin 12) K) = eoSumOver quarterG + eoSumOver halfG :=
    sum_all_split _
  rw [eoA, h, ← eoSumOver_map (Int.castRingHom K) quarterG,
    ← eoSumOver_map (Int.castRingHom K) halfG]
  congr 1; ext i j; simp
omit [CharZero K] in
theorem eoQ_eq : eoQ K = (1/12 : K) • (eoSumOver quarterG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  rw [eoQ, eoSumOver_map]
omit [CharZero K] in
theorem eoH_eq : eoH K = (1/6 : K) • (eoSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom K) := by
  rw [eoH, eoSumOver_map]

theorem eo_A_eig : (eoSumOver quarterG + eoSumOver halfG : Matrix (Fin 12) (Fin 12) ℤ) * eoB
    = eoB * diagonal (fun i => ((eoDQ i + eoDH i : ℤ) : ℤ)) :=
  add_cert _ _ _ _ _ eo_Q_eig eo_H_eig

/-- **Spectrum of `A_eo`**: eigenvalues 8/9, 7/9, 5/9 with multiplicities 2, 3, 7
(summing to 12, so this is the whole spectrum; `A_eo` is diagonalisable). -/
theorem eoA_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (8/9 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (7/9 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (5/9 : K) • 1))) = 7 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [eoA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ eoB eoC eoK (by decide) eo_inv _ eo_A_eig
      (1/18) (by norm_num) 16 (8/9) (by norm_num)).trans (by decide)
  · rw [eoA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ eoB eoC eoK (by decide) eo_inv _ eo_A_eig
      (1/18) (by norm_num) 14 (7/9) (by norm_num)).trans (by decide)
  · rw [eoA_eq]
    exact (finrank_eig_transport' (Int.castRingHom K) _ eoB eoC eoK (by decide) eo_inv _ eo_A_eig
      (1/18) (by norm_num) 10 (5/9) (by norm_num)).trans (by decide)

/-- **Characteristic polynomial of `A_eo`**. -/
theorem eoA_charpoly : (eoA K).charpoly = (X - C (8/9 : K)) ^ 2 * (X - C (7/9 : K)) ^ 3 * (X - C (5/9 : K)) ^ 7 := by
  rw [eoA_eq, charpoly_transport (Int.castRingHom K) _ eoB eoC eoK (by decide) eo_inv _ eo_A_eig]
  refine (prod_counts (fun i => eoDQ i + eoDH i) (fun z => X - C (1/18 * (z : K)))
    [(16, 2), (14, 3), (10, 7)] (by decide) (by decide) (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  ring

/-- **Annihilating polynomial identity for `A_eo`**: `∏_r (A_eo - r) = 0` over the displayed eigenvalues. -/
theorem eoA_annihilator :
    (([8/9, 7/9, 5/9] : List K).map fun r => eoA K - r • 1).prod = 0 := by
  rw [eoA_eq]
  exact annihilate_transport (Int.castRingHom K) _ (1/18) [16, 14, 10] (by decide) _
    (by norm_num)

/-- `Q_eo` and `H_eo` commute. -/
theorem eoQH_comm : eoQ K * eoH K = eoH K * eoQ K := by
  rw [eoQ_eq, eoH_eq]
  exact commute_transport (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig eo_H_eig _ _

/-- **Joint `(Q_eo, H_eo)` spectrum**: (5/6,1)×2, (5/6,2/3)×3, (2/3,1/3)×3, (1/2,2/3)×3, (1/3,1)×1. -/
theorem eo_joint_spectrum :
    finrank K ↥(LinearMap.ker (toLin' (eoQ K - (5/6 : K) • 1)) ⊓
        LinearMap.ker (toLin' (eoH K - (1 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoQ K - (5/6 : K) • 1)) ⊓
        LinearMap.ker (toLin' (eoH K - (2/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoQ K - (2/3 : K) • 1)) ⊓
        LinearMap.ker (toLin' (eoH K - (1/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoQ K - (1/2 : K) • 1)) ⊓
        LinearMap.ker (toLin' (eoH K - (2/3 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoQ K - (1/3 : K) • 1)) ⊓
        LinearMap.ker (toLin' (eoH K - (1 : K) • 1))) = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eoQ_eq, eoH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig
      eo_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 10 6 (5/6) (1)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [eoQ_eq, eoH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig
      eo_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 10 4 (5/6) (2/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [eoQ_eq, eoH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig
      eo_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 8 2 (2/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [eoQ_eq, eoH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig
      eo_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 6 4 (1/2) (2/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [eoQ_eq, eoH_eq]
    exact (finrank_joint2_transport' (Int.castRingHom K) _ _ eoB eoC eoK (by decide) eo_inv _ _ eo_Q_eig
      eo_H_eig (1/12) (1/6) (by norm_num) (by norm_num) 4 6 (1/3) (1)
      (by norm_num) (by norm_num)).trans (by decide)

end eo

/-! ### Block `co` (over `ℂ`, via `ℤ√(-3)`) -/

noncomputable def coA : Matrix (Fin 8) (Fin 8) ℂ := (1/18 : ℂ) • coSumOver allG
noncomputable def coQ : Matrix (Fin 8) (Fin 8) ℂ := (1/12 : ℂ) • coSumOver quarterG
noncomputable def coH : Matrix (Fin 8) (Fin 8) ℂ := (1/6 : ℂ) • coSumOver halfG

theorem coA_eq : coA = (1/36 : ℂ) • (coSumOver2 quarterG + coSumOver2 halfG).map toC := by
  have h : coSumOver2 allG = coSumOver2 quarterG + coSumOver2 halfG := sum_all_split _
  rw [coA, coSumOver_eq, h]; norm_num
theorem coQ_eq : coQ = (1/24 : ℂ) • (coSumOver2 quarterG).map toC := by
  rw [coQ, coSumOver_eq]; norm_num
theorem coH_eq : coH = (1/12 : ℂ) • (coSumOver2 halfG).map toC := by
  rw [coH, coSumOver_eq]; norm_num

theorem co_A_eig : (coSumOver2 quarterG + coSumOver2 halfG : Matrix (Fin 8) (Fin 8) (ℤ√(-3))) * coB
    = coB * diagonal (fun i => ((coDQ i + coDH i : ℤ) : (ℤ√(-3)))) :=
  add_cert _ _ _ _ _ co_Q_eig co_H_eig

/-- **Spectrum of `A_co`**: eigenvalues 2/3, 5/9, 1/3 with multiplicities 2, 3, 3
(summing to 8, so this is the whole spectrum; `A_co` is diagonalisable). -/
theorem coA_spectrum :
    finrank ℂ ↥(LinearMap.ker (toLin' (coA - (2/3 : ℂ) • 1))) = 2 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (coA - (5/9 : ℂ) • 1))) = 3 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (coA - (1/3 : ℂ) • 1))) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coA_eq]
    exact (finrank_eig_transport' toC _ coB coC coK (by decide) co_inv _ co_A_eig
      (1/36) (by norm_num) 24 (2/3) (by norm_num)).trans (by decide)
  · rw [coA_eq]
    exact (finrank_eig_transport' toC _ coB coC coK (by decide) co_inv _ co_A_eig
      (1/36) (by norm_num) 20 (5/9) (by norm_num)).trans (by decide)
  · rw [coA_eq]
    exact (finrank_eig_transport' toC _ coB coC coK (by decide) co_inv _ co_A_eig
      (1/36) (by norm_num) 12 (1/3) (by norm_num)).trans (by decide)

/-- **Characteristic polynomial of `A_co`**. -/
theorem coA_charpoly : (coA).charpoly = (X - C (2/3 : ℂ)) ^ 2 * (X - C (5/9 : ℂ)) ^ 3 * (X - C (1/3 : ℂ)) ^ 3 := by
  rw [coA_eq, charpoly_transport toC _ coB coC coK (by decide) co_inv _ co_A_eig]
  refine (prod_counts (fun i => coDQ i + coDH i) (fun z => X - C (1/36 * (z : ℂ)))
    [(24, 2), (20, 3), (12, 3)] (by decide) (by decide) (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  ring

/-- **Annihilating polynomial identity for `A_co`**: `∏_r (A_co - r) = 0` over the displayed eigenvalues. -/
theorem coA_annihilator :
    (([2/3, 5/9, 1/3] : List ℂ).map fun r => coA - r • 1).prod = 0 := by
  rw [coA_eq]
  exact annihilate_transport toC _ (1/36) [24, 20, 12] (by decide) _
    (by norm_num)

/-- `Q_co` and `H_co` commute. -/
theorem coQH_comm : coQ * coH = coH * coQ := by
  rw [coQ_eq, coH_eq]
  exact commute_transport toC _ _ coB coC coK (by decide) co_inv _ _ co_Q_eig co_H_eig _ _

/-- **Joint `(Q_co, H_co)` spectrum**: (2/3,1/3)×3, (1/2,1)×2, (1/3,1/3)×3. -/
theorem co_joint_spectrum :
    finrank ℂ ↥(LinearMap.ker (toLin' (coQ - (2/3 : ℂ) • 1)) ⊓
        LinearMap.ker (toLin' (coH - (1/3 : ℂ) • 1))) = 3 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (coQ - (1/2 : ℂ) • 1)) ⊓
        LinearMap.ker (toLin' (coH - (1 : ℂ) • 1))) = 2 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (coQ - (1/3 : ℂ) • 1)) ⊓
        LinearMap.ker (toLin' (coH - (1/3 : ℂ) • 1))) = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [coQ_eq, coH_eq]
    exact (finrank_joint2_transport' toC _ _ coB coC coK (by decide) co_inv _ _ co_Q_eig
      co_H_eig (1/24) (1/12) (by norm_num) (by norm_num) 16 4 (2/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [coQ_eq, coH_eq]
    exact (finrank_joint2_transport' toC _ _ coB coC coK (by decide) co_inv _ _ co_Q_eig
      co_H_eig (1/24) (1/12) (by norm_num) (by norm_num) 12 12 (1/2) (1)
      (by norm_num) (by norm_num)).trans (by decide)
  · rw [coQ_eq, coH_eq]
    exact (finrank_joint2_transport' toC _ _ coB coC coK (by decide) co_inv _ _ co_Q_eig
      co_H_eig (1/24) (1/12) (by norm_num) (by norm_num) 8 4 (1/3) (1/3)
      (by norm_num) (by norm_num)).trans (by decide)

/-- The `eo_spectrum` statement (Paper I): `A_eo` has eigenvalues `8/9, 7/9, 5/9`
with multiplicities `2, 3, 7`. -/
theorem eo_spectrum (K : Type*) [Field K] [CharZero K] :
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (8/9 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (7/9 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (5/9 : K) • 1))) = 7 :=
  eoA_spectrum K

end RubikSpectralCert
