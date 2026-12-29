import Paper3.RubikObstructions
import RubikSpectralCert.EOGroupWalk

set_option linter.unusedSectionVars false

/-!
# Paper VII v3.0 companion, part 2: Skew-Hermitian Rubik generators and eigenbasis reduction

Defines the 18 skew-Hermitian generators `X g = (1/2) • (rho g - (rho g)ᴴ)` on the
228-dimensional cubie representation, proves `(rho g)ᴴ = rho (inverseMoveIndex g)`,
deduces exact vanishing of all 6 half-turn skew-Hermitian generators, sign antisymmetry
`X (inverseMoveIndex g) = - X g`, physical-block preservation `BlockPreserving PiB (X g)`,
and exact decidable iff criteria in the four small-block eigenbases (`cp` 8×8, `ep` 12×12,
`eo` 12×12 over `ℤ`; `co` 8×8 over `ℤ√(-3)`) for both 1-step factors `Q i * X g * Q k`
and 2-step routed products `Q i * X g * Q k * X h * Q j`.
-/

namespace Paper7
open Matrix Module RubikSpectralCert Paper2 Paper3
open scoped Kronecker ComplexConjugate

/-! ### Adjoint identity `(rho g)ᴴ = rho (inverseMoveIndex g)` -/

private theorem repo_inv_check : ∀ g : Fin 18,
    (∀ i : Fin 8, Repo.cp g (Repo.cp (inverseMoveIndex g) i) = i ∧
      Repo.cp (inverseMoveIndex g) (Repo.cp g i) = i ∧
      Repo.co (inverseMoveIndex g) (Repo.cp g i) + Repo.co g i = 0) ∧
    (∀ i : Fin 12, Repo.ep g (Repo.ep (inverseMoveIndex g) i) = i ∧
      Repo.ep (inverseMoveIndex g) (Repo.ep g i) = i ∧
      Repo.eo (inverseMoveIndex g) (Repo.ep g i) + Repo.eo g i = 0) := by
  decide

private theorem permMat_conjTranspose {n : ℕ} (π σ : Fin n → Fin n)
    (h1 : ∀ i, π (σ i) = i) (h2 : ∀ i, σ (π i) = i) :
    (permMat π : Matrix (Fin n) (Fin n) ℂ)ᴴ = permMat σ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, permMat, Matrix.of_apply]
  have hiff : π i = j ↔ σ j = i := by
    constructor
    · intro h; rw [← h, h2 i]
    · intro h; rw [← h, h1 j]
  by_cases h : π i = j
  · rw [if_pos h, if_pos (hiff.mp h), star_one]
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private theorem star_omega_pow (a b : ZMod 3) (h : b + a = 0) :
    star (ω ^ a.val) = ω ^ b.val := by
  have hb : b = -a := eq_neg_of_add_eq_zero_left h
  subst hb
  fin_cases a
  · change star (ω ^ 0) = ω ^ 0; simp
  · change star (ω ^ 1) = ω ^ 2
    rw [pow_one]
    simp only [ω, star_div₀, star_add, star_neg, star_one, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ring_nf
    rw [Complex.I_sq, hsq]
    ring
  · change star (ω ^ 2) = ω ^ 1
    rw [pow_one]
    simp only [ω, star_pow, star_div₀, star_add, star_neg, star_one, star_mul, Complex.star_def,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofNat]
    have hsq : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    ring_nf
    rw [Complex.I_sq, hsq]
    ring

private theorem eoMat_conjTranspose (g : Fin 18) :
    (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ)ᴴ = eoMat (move (inverseMoveIndex g)) := by
  obtain ⟨_, he⟩ := repo_inv_check g
  obtain ⟨_, _, hep, heo⟩ := move_eq_repo g
  obtain ⟨_, _, hep', heo'⟩ := move_eq_repo (inverseMoveIndex g)
  ext i j
  simp only [Matrix.conjTranspose_apply, eoMat, Matrix.of_apply]
  have hiff : (move g).ep i = j ↔ (move (inverseMoveIndex g)).ep j = i := by
    rw [hep, hep']
    constructor
    · intro h; rw [← h]; exact (he i).2.1
    · intro h; rw [← h]; exact (he j).1
  by_cases h : (move g).ep i = j
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hsum : (move (inverseMoveIndex g)).eo j + (move g).eo i = 0 := by
      rw [← h, heo', heo, hep]; exact (he i).2.2
    have heq : (move (inverseMoveIndex g)).eo j = (move g).eo i := by
      have : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      exact this _ _ hsum
    rw [heq]
    split_ifs <;> simp
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private theorem coMat_conjTranspose (g : Fin 18) :
    (coMat (move g))ᴴ = coMat (move (inverseMoveIndex g)) := by
  obtain ⟨hc, _⟩ := repo_inv_check g
  obtain ⟨hcp, hco, _, _⟩ := move_eq_repo g
  obtain ⟨hcp', hco', _, _⟩ := move_eq_repo (inverseMoveIndex g)
  ext i j
  simp only [Matrix.conjTranspose_apply, coMat, Matrix.of_apply]
  have hiff : (move g).cp i = j ↔ (move (inverseMoveIndex g)).cp j = i := by
    rw [hcp, hcp']
    constructor
    · intro h; rw [← h]; exact (hc i).2.1
    · intro h; rw [← h]; exact (hc j).1
  by_cases h : (move g).cp i = j
  · rw [if_pos h, if_pos (hiff.mp h)]
    have hsum : (move (inverseMoveIndex g)).co j + (move g).co i = 0 := by
      rw [← h, hco', hco, hcp]; exact (hc i).2.2
    exact star_omega_pow _ _ hsum
  · rw [if_neg h, if_neg (mt hiff.mpr h), star_zero]

private theorem blockDiag4_conjTranspose
    (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ)
    (Y : Matrix (Fin 8) (Fin 8) ℂ) (Z : Matrix (Fin 12) (Fin 12) ℂ) :
    (blockDiag4 W X Y Z)ᴴ = blockDiag4 Wᴴ Xᴴ Yᴴ Zᴴ := by
  ext i j
  rcases i with i | i | i | i <;> rcases j with j | j | j | j <;>
    simp [blockDiag4, Matrix.conjTranspose_apply]

private theorem kron_one_conjTranspose {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, star_mul']
  by_cases h : j₂ = i₂
  · rw [if_pos h, if_pos h.symm]; simp
  · rw [if_neg h, if_neg (Ne.symm h)]; simp

/-- Every face-turn representation matrix satisfies `(rho g)ᴴ = rho (inverseMoveIndex g)`. -/
theorem rho_conjTranspose (g : Fin 18) : (rho g)ᴴ = rho (inverseMoveIndex g) := by
  obtain ⟨hc, he⟩ := repo_inv_check g
  obtain ⟨hcp, _, hep, _⟩ := move_eq_repo g
  obtain ⟨hcp', _, hep', _⟩ := move_eq_repo (inverseMoveIndex g)
  simp only [rho, blockDiag4_conjTranspose, kron_one_conjTranspose, eoMat_conjTranspose,
    coMat_conjTranspose]
  congr 1
  · congr 1
    exact permMat_conjTranspose _ _ (fun i => by rw [hcp, hcp']; exact (hc i).1)
      (fun i => by rw [hcp, hcp']; exact (hc i).2.1)
  · congr 1
    exact permMat_conjTranspose _ _ (fun i => by rw [hep, hep']; exact (he i).1)
      (fun i => by rw [hep, hep']; exact (he i).2.1)

/-! ### Skew-Hermitian generators `X g = (rho g - (rho g)ᴴ) / 2` -/

/-- The 18 skew-Hermitian Rubik generators `X_g = (ρ(g) - ρ(g)∗) / 2`. -/
noncomputable def X (g : Fin 18) : Matrix ι ι ℂ :=
  ((2 : ℂ)⁻¹) • (rho g - (rho g)ᴴ)

theorem X_eq_sub_inv (g : Fin 18) :
    X g = ((2 : ℂ)⁻¹) • (rho g - rho (inverseMoveIndex g)) := by
  rw [X, rho_conjTranspose]

/-- All six half-turn generators (`g ∈ {2, 5, 8, 11, 14, 17}`) have `X_g = 0`. -/
theorem X_halfTurn_eq_zero {g : Fin 18} (hg : ¬ IsQuarter g) : X g = 0 := by
  have hinv : inverseMoveIndex g = g := by
    revert g hg; decide
  rw [X_eq_sub_inv, hinv, sub_self, smul_zero]

/-- Opposite quarter turns have negated skew-Hermitian generators. -/
theorem X_inv_eq_neg (g : Fin 18) : X (inverseMoveIndex g) = - X g := by
  have hinv : inverseMoveIndex (inverseMoveIndex g) = g := by
    revert g; decide
  rw [X_eq_sub_inv, X_eq_sub_inv, hinv, ← smul_neg, neg_sub]

/-- Every `X_g` preserves the four physical carriers `PiB`. -/
theorem X_blockPreserving (g : Fin 18) : Paper3.BlockPreserving Paper3.PiB (X g) := by
  rw [X_eq_sub_inv]
  intro b
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul,
    Paper3.rho_blockPreserving g b, Paper3.rho_blockPreserving (inverseMoveIndex g) b]

/-! ### Eigenbasis reduction for 1-step factors and 2-step routed products -/

noncomputable def Xcp (g : Fin 18) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((2 : ℂ)⁻¹) • ((permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ) -
    permMat (move (inverseMoveIndex g)).cp)

noncomputable def Xep (g : Fin 18) : Matrix (Fin 12) (Fin 12) ℂ :=
  ((2 : ℂ)⁻¹) • ((permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ) -
    permMat (move (inverseMoveIndex g)).ep)

noncomputable def Xco (g : Fin 18) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((2 : ℂ)⁻¹) • (coMat (move g) - coMat (move (inverseMoveIndex g)))

noncomputable def Xeo (g : Fin 18) : Matrix (Fin 12) (Fin 12) ℂ :=
  ((2 : ℂ)⁻¹) • ((eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) -
    eoMat (move (inverseMoveIndex g)))

private theorem blockDiag4_sub'
    (W W' : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X X' : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ)
    (Y Y' : Matrix (Fin 8) (Fin 8) ℂ) (Z Z' : Matrix (Fin 12) (Fin 12) ℂ) :
    blockDiag4 W X Y Z - blockDiag4 W' X' Y' Z' =
      blockDiag4 (W - W') (X - X') (Y - Y') (Z - Z') := by
  ext i j
  rcases i with i | i | i | i <;> rcases j with j | j | j | j <;> simp [blockDiag4]

private theorem kron_one_sub' {m k : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      (A - B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.sub_apply, kroneckerMap_apply]
  ring

theorem X_eq_blockDiag4 (g : Fin 18) :
    X g = blockDiag4
      (Xcp g ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
      (Xep g ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Xco g) (Xeo g) := by
  rw [X_eq_sub_inv, rho, rho, blockDiag4_sub', blockDiag4_smul,
    kron_one_sub', kron_one_sub', ← smul_kronecker, ← smul_kronecker]
  rfl

theorem Q_mul_X_mul_Q (i k : Fin 9) (g : Fin 18) :
    Q i * X g * Q k = blockDiag4
      ((Qcp i * Xcp g * Qcp k) ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
      ((Qep i * Xep g * Qep k) ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Qco i * Xco g * Qco k)
      (Qeo i * Xeo g * Qeo k) := by
  simp only [Q, X_eq_blockDiag4, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one]

theorem routed_eq_blockDiag4 (i k j : Fin 9) (g h : Fin 18) :
    Q i * X g * Q k * X h * Q j = blockDiag4
      ((Qcp i * Xcp g * Qcp k * Xcp h * Qcp j) ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
      ((Qep i * Xep g * Qep k * Xep h * Qep j) ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Qco i * Xco g * Qco k * Xco h * Qco j)
      (Qeo i * Xeo g * Qeo k * Xeo h * Qeo j) := by
  simp only [Q, X_eq_blockDiag4, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one]

/-! ### Exact integer / `ℤ√(-3)` eigenbasis entries for `X_g` -/

def cpSkewEig (g : Fin 18) (r c : Fin 8) : ℤ :=
  cpConj g r c - cpConj (inverseMoveIndex g) r c

def epSkewEig (g : Fin 18) (r c : Fin 12) : ℤ :=
  epConj g r c - epConj (inverseMoveIndex g) r c

def eoSkewEig (g : Fin 18) (r c : Fin 12) : ℤ :=
  eoConj g r c - eoConj (inverseMoveIndex g) r c

def coSkewEig (g : Fin 18) (r c : Fin 8) : ℤ√(-3) :=
  coConj g r c - coConj (inverseMoveIndex g) r c

private theorem permMat_mul_eq' {n : ℕ}
    (C B : Matrix (Fin n) (Fin n) ℂ) (π : Fin n → Fin n) (r c : Fin n) :
    (C * (permMat π : Matrix (Fin n) (Fin n) ℂ) * B) r c = ∑ m : Fin n, C r (π m) * B m c := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  conv_lhs => arg 2; ext m; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem sum8_eq_finset' {α : Type} [AddCommMonoid α] (f : Fin 8 → α) :
    sum8 f = ∑ m : Fin 8, f m := by
  simp [sum8, Fin.sum_univ_eight]

private theorem sum12_eq_finset' {α : Type} [AddCommMonoid α] (f : Fin 12 → α) :
    sum12 f = ∑ m : Fin 12, f m := by
  simp [sum12, Fin.sum_univ_succ, add_assoc]

private theorem Ccp_Xcp_Bcp (g : Fin 18) (r c : Fin 8) :
    (Ccp * Xcp g * Bcp) r c = (((2 : ℂ)⁻¹ * (cpK : ℂ)⁻¹)) * (cpSkewEig g r c : ℂ) := by
  have h1 : ∀ h : Fin 18, (Ccp * (permMat (move h).cp : Matrix (Fin 8) (Fin 8) ℂ) * Bcp) r c =
      ((cpK : ℂ)⁻¹) * (cpConj h r c : ℂ) := by
    intro h
    rw [permMat_mul_eq', (move_eq_repo h).1]
    simp only [Ccp, Bcp, cpConj, sum8_eq_finset', Matrix.smul_apply, Matrix.map_apply,
      Int.coe_castRingHom, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  unfold Xcp
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, h1 g, h1 (inverseMoveIndex g), cpSkewEig, Int.cast_sub]
  ring

private theorem Cep_Xep_Bep (g : Fin 18) (r c : Fin 12) :
    (Cep * Xep g * Bep) r c = (((2 : ℂ)⁻¹ * (epK : ℂ)⁻¹)) * (epSkewEig g r c : ℂ) := by
  have h1 : ∀ h : Fin 18, (Cep * (permMat (move h).ep : Matrix (Fin 12) (Fin 12) ℂ) * Bep) r c =
      ((epK : ℂ)⁻¹) * (epConj h r c : ℂ) := by
    intro h
    rw [permMat_mul_eq', (move_eq_repo h).2.2.1]
    simp only [Cep, Bep, epConj, sum12_eq_finset', Matrix.smul_apply, Matrix.map_apply,
      Int.coe_castRingHom, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  unfold Xep
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, h1 g, h1 (inverseMoveIndex g), epSkewEig, Int.cast_sub]
  ring

private theorem Ceo_Xeo_Beo (g : Fin 18) (r c : Fin 12) :
    (Ceo * Xeo g * Beo) r c = (((2 : ℂ)⁻¹ * (eoK : ℂ)⁻¹)) * (eoSkewEig g r c : ℂ) := by
  have h1 : ∀ h : Fin 18, (Ceo * (eoMat (move h) : Matrix (Fin 12) (Fin 12) ℂ) * Beo) r c =
      ((eoK : ℂ)⁻¹) * (eoConj h r c : ℂ) := by
    intro h
    simp only [Matrix.mul_apply, eoMat, Matrix.of_apply]
    conv_lhs => arg 2; ext m; rw [Finset.sum_mul]
    simp only [Ceo, Beo, eoConj, sum12_eq_finset', Matrix.smul_apply, Matrix.map_apply,
      Int.coe_castRingHom, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum : ∑ l : Fin 12, ((eoK : ℂ)⁻¹) * (eoC r l : ℂ) *
        (if (move h).ep m = l then (if (move h).eo m = 0 then (1 : ℂ) else -1) else 0) *
        (eoB m c : ℂ) =
        ((eoK : ℂ)⁻¹) * (eoC r ((move h).ep m) : ℂ) *
        (if (move h).eo m = 0 then (1 : ℂ) else -1) * (eoB m c : ℂ) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, (move_eq_repo h).2.2.1, (move_eq_repo h).2.2.2]
    split_ifs <;> push_cast <;> ring
  unfold Xeo
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, h1 g, h1 (inverseMoveIndex g), eoSkewEig, Int.cast_sub]
  ring

private theorem Cco_Xco_Bco (g : Fin 18) (r c : Fin 8) :
    (Cco * Xco g * Bco) r c = (((2 : ℂ)⁻¹ * ((coK : ℂ)⁻¹ * (1 / 2 : ℂ)))) * toC (coSkewEig g r c) := by
  have h1 : ∀ h : Fin 18, (Cco * coMat (move h) * Bco) r c =
      (((coK : ℂ)⁻¹ * (1 / 2 : ℂ))) * toC (coConj h r c) := by
    intro h
    simp only [Matrix.mul_apply, coMat, Matrix.of_apply]
    conv_lhs => arg 2; ext m; rw [Finset.sum_mul]
    simp only [Cco, Bco, coConj, sum8_eq_finset', Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsum : ∑ l : Fin 8, ((coK : ℂ)⁻¹) * toC (coC r l) *
        (if (move h).cp m = l then ω ^ ((move h).co m).val else 0) * toC (coB m c) =
        ((coK : ℂ)⁻¹) * toC (coC r ((move h).cp m)) * ω ^ ((move h).co m).val * toC (coB m c) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, (move_eq_repo h).1, (move_eq_repo h).2.1, toC_twoOmegaPow]
    ring
  unfold Xco
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_apply,
    Matrix.sub_apply, smul_eq_mul, h1 g, h1 (inverseMoveIndex g), coSkewEig, map_sub]
  ring

/-! ### Generic block-projector 1-step and 2-step vanishing lemmas -/

private theorem blockProj_sandwich_eq_zero_iff' {n : Type*} [Fintype n] [DecidableEq n]
    (B C M : Matrix n n ℂ) (hCB : C * B = 1) (mt ms : n → ℂ) :
    blockProj B C mt * M * blockProj B C ms = 0 ↔
      ∀ r c : n, mt r * (C * M * B) r c * ms c = 0 := by
  have heq : blockProj B C mt * M * blockProj B C ms =
      B * (diagonal mt * (C * M * B) * diagonal ms) * C := by
    simp only [blockProj, Matrix.mul_assoc]
  rw [heq]
  have hinv : B * (diagonal mt * (C * M * B) * diagonal ms) * C = 0 ↔
      diagonal mt * (C * M * B) * diagonal ms = 0 := by
    constructor
    · intro h
      have h1 := congrArg (fun X => C * X * B) h
      simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
      have h2 : C * (B * (diagonal mt * (C * M * B) * diagonal ms) * C) * B =
          diagonal mt * (C * M * B) * diagonal ms := by
        calc C * (B * (diagonal mt * (C * M * B) * diagonal ms) * C) * B
            = (C * B) * (diagonal mt * (C * M * B) * diagonal ms) * (C * B) := by
                simp only [Matrix.mul_assoc]
          _ = diagonal mt * (C * M * B) * diagonal ms := by rw [hCB, Matrix.one_mul, Matrix.mul_one]
      rwa [h2] at h1
    · intro h; simp [h]
  rw [hinv]
  constructor
  · intro h r c
    have hrc := congrFun (congrFun h r) c
    simpa [Matrix.mul_apply, diagonal_apply] using hrc
  · intro h; ext r c
    simpa [Matrix.mul_apply, diagonal_apply] using h r c

private theorem blockProj_twoStep_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B C M₁ M₂ : Matrix n n ℂ) (hCB : C * B = 1) (mi mk mj : n → ℂ) :
    blockProj B C mi * M₁ * blockProj B C mk * M₂ * blockProj B C mj = 0 ↔
      ∀ r c : n, mi r * (∑ m : n, (C * M₁ * B) r m * mk m * (C * M₂ * B) m c) * mj c = 0 := by
  have heq : blockProj B C mi * M₁ * blockProj B C mk * M₂ * blockProj B C mj =
      blockProj B C mi * (M₁ * blockProj B C mk * M₂) * blockProj B C mj := by
    simp only [Matrix.mul_assoc]
  rw [heq, blockProj_sandwich_eq_zero_iff' B C _ hCB mi mj]
  have hmid : C * (M₁ * blockProj B C mk * M₂) * B =
      (C * M₁ * B) * diagonal mk * (C * M₂ * B) := by
    simp only [blockProj, Matrix.mul_assoc]
  rw [hmid]
  have hentry : ∀ r c : n, ((C * M₁ * B) * diagonal mk * (C * M₂ * B)) r c =
      ∑ m : n, (C * M₁ * B) r m * mk m * (C * M₂ * B) m c := by
    intro r c
    simp only [Matrix.mul_apply, diagonal_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp only [hentry]

/-! ### Decidable 1-step factor and 2-step route predicates -/

def cpFactorZeroB (i k : Fin 9) (g : Fin 18) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCp i r == 1 && maskCp k c == 1) || cpSkewEig g r c == 0

def epFactorZeroB (i k : Fin 9) (g : Fin 18) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEp i r == 1 && maskEp k c == 1) || epSkewEig g r c == 0

def eoFactorZeroB (i k : Fin 9) (g : Fin 18) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEo i r == 1 && maskEo k c == 1) || eoSkewEig g r c == 0

def coFactorZeroB (i k : Fin 9) (g : Fin 18) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCo i r == 1 && maskCo k c == 1) || coSkewEig g r c == 0

def factorZeroB (i k : Fin 9) (g : Fin 18) : Bool :=
  cpFactorZeroB i k g && epFactorZeroB i k g && coFactorZeroB i k g && eoFactorZeroB i k g

def cpRouteEig (k : Fin 9) (g h : Fin 18) (r c : Fin 8) : ℤ :=
  sum8 fun m => if maskCp k m = 1 then cpSkewEig g r m * cpSkewEig h m c else 0

def epRouteEig (k : Fin 9) (g h : Fin 18) (r c : Fin 12) : ℤ :=
  sum12 fun m => if maskEp k m = 1 then epSkewEig g r m * epSkewEig h m c else 0

def eoRouteEig (k : Fin 9) (g h : Fin 18) (r c : Fin 12) : ℤ :=
  sum12 fun m => if maskEo k m = 1 then eoSkewEig g r m * eoSkewEig h m c else 0

def coRouteEig (k : Fin 9) (g h : Fin 18) (r c : Fin 8) : ℤ√(-3) :=
  sum8 fun m => if maskCo k m = 1 then coSkewEig g r m * coSkewEig h m c else 0

def cpRouteZeroB (i k j : Fin 9) (g h : Fin 18) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCp i r == 1 && maskCp j c == 1) || cpRouteEig k g h r c == 0

def epRouteZeroB (i k j : Fin 9) (g h : Fin 18) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEp i r == 1 && maskEp j c == 1) || epRouteEig k g h r c == 0

def eoRouteZeroB (i k j : Fin 9) (g h : Fin 18) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEo i r == 1 && maskEo j c == 1) || eoRouteEig k g h r c == 0

def coRouteZeroB (i k j : Fin 9) (g h : Fin 18) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCo i r == 1 && maskCo j c == 1) || coRouteEig k g h r c == 0

def routeZeroB (i k j : Fin 9) (g h : Fin 18) : Bool :=
  cpRouteZeroB i k j g h && epRouteZeroB i k j g h &&
  coRouteZeroB i k j g h && eoRouteZeroB i k j g h

/-! ### Exact iff proofs linking complex matrices to the decidable predicates -/

private theorem maskCp_eq_zero_or_one (s : Fin 9) (j : Fin 8) : maskCp s j = 0 ∨ maskCp s j = 1 := by
  unfold maskCp; split_ifs <;> simp

private theorem maskEp_eq_zero_or_one (s : Fin 9) (j : Fin 12) : maskEp s j = 0 ∨ maskEp s j = 1 := by
  unfold maskEp; split_ifs <;> simp

private theorem maskEo_eq_zero_or_one (s : Fin 9) (j : Fin 12) : maskEo s j = 0 ∨ maskEo s j = 1 := by
  unfold maskEo; split_ifs <;> simp

private theorem maskCo_eq_zero_or_one (s : Fin 9) (j : Fin 8) : maskCo s j = 0 ∨ maskCo s j = 1 := by
  unfold maskCo; split_ifs <;> simp

private theorem cp_factor_zero_iff (i k : Fin 9) (g : Fin 18) :
    Qcp i * Xcp g * Qcp k = 0 ↔ cpFactorZeroB i k g = true := by
  rw [Qcp, Qcp, blockProj_sandwich_eq_zero_iff' Bcp Ccp _ cp_invC']
  have hk : ((2 : ℂ)⁻¹ * (cpK : ℂ)⁻¹) ≠ 0 := by norm_num [cpK]
  simp only [Ccp_Xcp_Bcp, cpFactorZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h r c
    by_cases hr : maskCp i r = 1
    · by_cases hc : maskCp k c = 1
      · right
        have h0 := h r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro h r c
    rcases maskCp_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskCp_eq_zero_or_one k c with hc | hc
      · simp [hc]
      · rcases h r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem ep_factor_zero_iff (i k : Fin 9) (g : Fin 18) :
    Qep i * Xep g * Qep k = 0 ↔ epFactorZeroB i k g = true := by
  rw [Qep, Qep, blockProj_sandwich_eq_zero_iff' Bep Cep _ ep_invC']
  have hk : ((2 : ℂ)⁻¹ * (epK : ℂ)⁻¹) ≠ 0 := by norm_num [epK]
  simp only [Cep_Xep_Bep, epFactorZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h r c
    by_cases hr : maskEp i r = 1
    · by_cases hc : maskEp k c = 1
      · right
        have h0 := h r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro h r c
    rcases maskEp_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskEp_eq_zero_or_one k c with hc | hc
      · simp [hc]
      · rcases h r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem eo_factor_zero_iff (i k : Fin 9) (g : Fin 18) :
    Qeo i * Xeo g * Qeo k = 0 ↔ eoFactorZeroB i k g = true := by
  rw [Qeo, Qeo, blockProj_sandwich_eq_zero_iff' Beo Ceo _ eo_invC']
  have hk : ((2 : ℂ)⁻¹ * (eoK : ℂ)⁻¹) ≠ 0 := by norm_num [eoK]
  simp only [Ceo_Xeo_Beo, eoFactorZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h r c
    by_cases hr : maskEo i r = 1
    · by_cases hc : maskEo k c = 1
      · right
        have h0 := h r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro h r c
    rcases maskEo_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskEo_eq_zero_or_one k c with hc | hc
      · simp [hc]
      · rcases h r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem co_factor_zero_iff (i k : Fin 9) (g : Fin 18) :
    Qco i * Xco g * Qco k = 0 ↔ coFactorZeroB i k g = true := by
  rw [Qco, Qco, blockProj_sandwich_eq_zero_iff' Bco Cco _ co_invC']
  have hk : ((2 : ℂ)⁻¹ * ((coK : ℂ)⁻¹ * (1 / 2 : ℂ))) ≠ 0 := by norm_num [coK]
  simp only [Cco_Xco_Bco, coFactorZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro h r c
    by_cases hr : maskCo i r = 1
    · by_cases hc : maskCo k c = 1
      · right
        have h0 := h r c
        rw [hr, hc] at h0
        simp only [map_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact toC_injective (by simpa using h0)
      · left; right; exact hc
    · left; left; exact hr
  · intro h r c
    rcases maskCo_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskCo_eq_zero_or_one k c with hc | hc
      · simp [hc]
      · rcases h r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

/-- Exact decidable 1-step factor vanishing criterion for `Q i * X g * Q k`. -/
theorem factor_eq_zero_iff (i k : Fin 9) (g : Fin 18) :
    Q i * X g * Q k = 0 ↔ factorZeroB i k g = true := by
  rw [Q_mul_X_mul_Q, Paper2.blockDiag4_eq_zero_iff, Paper2.kron_one_eq_zero_iff,
    Paper2.kron_one_eq_zero_iff, cp_factor_zero_iff, ep_factor_zero_iff,
    co_factor_zero_iff, eo_factor_zero_iff]
  simp [factorZeroB, and_assoc]

/-! ### 2-step route vanishing iff -/

private theorem cp_route_zero_iff (i k j : Fin 9) (g h : Fin 18) :
    Qcp i * Xcp g * Qcp k * Xcp h * Qcp j = 0 ↔ cpRouteZeroB i k j g h = true := by
  rw [Qcp, Qcp, Qcp, blockProj_twoStep_eq_zero_iff Bcp Ccp _ _ cp_invC']
  have hk : ((2 : ℂ)⁻¹ * (cpK : ℂ)⁻¹) ^ 2 ≠ 0 := by norm_num [cpK]
  have hsum : ∀ r c : Fin 8,
      (∑ m : Fin 8, (Ccp * Xcp g * Bcp) r m * (maskCp k m : ℂ) * (Ccp * Xcp h * Bcp) m c) =
      ((2 : ℂ)⁻¹ * (cpK : ℂ)⁻¹) ^ 2 * (cpRouteEig k g h r c : ℂ) := by
    intro r c
    simp only [Ccp_Xcp_Bcp, cpRouteEig, sum8_eq_finset', Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases maskCp_eq_zero_or_one k m with hm | hm
    · simp [hm]
    · simp [hm]; ring
  simp only [hsum, cpRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro H r c
    by_cases hr : maskCp i r = 1
    · by_cases hc : maskCp j c = 1
      · right
        have h0 := H r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro H r c
    rcases maskCp_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskCp_eq_zero_or_one j c with hc | hc
      · simp [hc]
      · rcases H r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem ep_route_zero_iff (i k j : Fin 9) (g h : Fin 18) :
    Qep i * Xep g * Qep k * Xep h * Qep j = 0 ↔ epRouteZeroB i k j g h = true := by
  rw [Qep, Qep, Qep, blockProj_twoStep_eq_zero_iff Bep Cep _ _ ep_invC']
  have hk : ((2 : ℂ)⁻¹ * (epK : ℂ)⁻¹) ^ 2 ≠ 0 := by norm_num [epK]
  have hsum : ∀ r c : Fin 12,
      (∑ m : Fin 12, (Cep * Xep g * Bep) r m * (maskEp k m : ℂ) * (Cep * Xep h * Bep) m c) =
      ((2 : ℂ)⁻¹ * (epK : ℂ)⁻¹) ^ 2 * (epRouteEig k g h r c : ℂ) := by
    intro r c
    simp only [Cep_Xep_Bep, epRouteEig, sum12_eq_finset', Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases maskEp_eq_zero_or_one k m with hm | hm
    · simp [hm]
    · simp [hm]; ring
  simp only [hsum, epRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro H r c
    by_cases hr : maskEp i r = 1
    · by_cases hc : maskEp j c = 1
      · right
        have h0 := H r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro H r c
    rcases maskEp_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskEp_eq_zero_or_one j c with hc | hc
      · simp [hc]
      · rcases H r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem eo_route_zero_iff (i k j : Fin 9) (g h : Fin 18) :
    Qeo i * Xeo g * Qeo k * Xeo h * Qeo j = 0 ↔ eoRouteZeroB i k j g h = true := by
  rw [Qeo, Qeo, Qeo, blockProj_twoStep_eq_zero_iff Beo Ceo _ _ eo_invC']
  have hk : ((2 : ℂ)⁻¹ * (eoK : ℂ)⁻¹) ^ 2 ≠ 0 := by norm_num [eoK]
  have hsum : ∀ r c : Fin 12,
      (∑ m : Fin 12, (Ceo * Xeo g * Beo) r m * (maskEo k m : ℂ) * (Ceo * Xeo h * Beo) m c) =
      ((2 : ℂ)⁻¹ * (eoK : ℂ)⁻¹) ^ 2 * (eoRouteEig k g h r c : ℂ) := by
    intro r c
    simp only [Ceo_Xeo_Beo, eoRouteEig, sum12_eq_finset', Int.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases maskEo_eq_zero_or_one k m with hm | hm
    · simp [hm]
    · simp [hm]; ring
  simp only [hsum, eoRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro H r c
    by_cases hr : maskEo i r = 1
    · by_cases hc : maskEo j c = 1
      · right
        have h0 := H r c
        rw [hr, hc] at h0
        simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact_mod_cast h0
      · left; right; exact hc
    · left; left; exact hr
  · intro H r c
    rcases maskEo_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskEo_eq_zero_or_one j c with hc | hc
      · simp [hc]
      · rcases H r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

private theorem co_route_zero_iff (i k j : Fin 9) (g h : Fin 18) :
    Qco i * Xco g * Qco k * Xco h * Qco j = 0 ↔ coRouteZeroB i k j g h = true := by
  rw [Qco, Qco, Qco, blockProj_twoStep_eq_zero_iff Bco Cco _ _ co_invC']
  have hk : ((2 : ℂ)⁻¹ * ((coK : ℂ)⁻¹ * (1 / 2 : ℂ))) ^ 2 ≠ 0 := by norm_num [coK]
  have hsum : ∀ r c : Fin 8,
      (∑ m : Fin 8, (Cco * Xco g * Bco) r m * toC (maskCo k m) * (Cco * Xco h * Bco) m c) =
      ((2 : ℂ)⁻¹ * ((coK : ℂ)⁻¹ * (1 / 2 : ℂ))) ^ 2 * toC (coRouteEig k g h r c) := by
    intro r c
    simp only [Cco_Xco_Bco, coRouteEig, sum8_eq_finset', map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rcases maskCo_eq_zero_or_one k m with hm | hm
    · simp [hm]
    · simp [hm]; ring
  simp only [hsum, coRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq]
  constructor
  · intro H r c
    by_cases hr : maskCo i r = 1
    · by_cases hc : maskCo j c = 1
      · right
        have h0 := H r c
        rw [hr, hc] at h0
        simp only [map_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
        exact toC_injective (by simpa using h0)
      · left; right; exact hc
    · left; left; exact hr
  · intro H r c
    rcases maskCo_eq_zero_or_one i r with hr | hr
    · simp [hr]
    · rcases maskCo_eq_zero_or_one j c with hc | hc
      · simp [hc]
      · rcases H r c with (h1 | h1) | h0
        · exact absurd hr h1
        · exact absurd hc h1
        · simp [h0]

/-- Exact decidable 2-step routed product vanishing criterion for
`Q i * X g * Q k * X h * Q j`. -/
theorem routed_product_eq_zero_iff (i k j : Fin 9) (g h : Fin 18) :
    Q i * X g * Q k * X h * Q j = 0 ↔ routeZeroB i k j g h = true := by
  rw [routed_eq_blockDiag4, Paper2.blockDiag4_eq_zero_iff, Paper2.kron_one_eq_zero_iff,
    Paper2.kron_one_eq_zero_iff, cp_route_zero_iff, ep_route_zero_iff,
    co_route_zero_iff, eo_route_zero_iff]
  simp [routeZeroB, and_assoc]

end Paper7
