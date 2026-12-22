import Paper2.Joint

/-!
# Paper II v3.0 companion, part 1: Exact QH spectral projectors and Proposition 5.1

We construct the nine exact orthogonal projectors `Q 0 … Q 8` onto the nine `P₉` joint
eigenspaces `E 0 … E 8` directly from the four small-block integer / `ℤ√(-3)` certificates
in `RubikSpectralCert.Certificates`, and lift them to the 228-dimensional space `ι`.
We then prove **Proposition 5.1** unconditionally: `Q 0 … Q 8` are the primitive spectral
idempotents of the commutative algebra `B_QH = Algebra.adjoin ℂ {QT, HT}`.
-/

namespace Paper2
open Matrix Module RubikSpectralCert
open scoped Kronecker ComplexConjugate InnerProductSpace

/-! ### Integer sector labels `(6q, 3h)` matching the `Certificates` eigen-tables -/

def p9QInt : Fin 9 → ℤ := ![6, 5, 5, 3, 2, 3, 4, 0, 2]
def p9HInt : Fin 9 → ℤ := ![3, 3, 2, 3, 3, 2, 1, 3, 1]

theorem p9_fst_eq (s : Fin 9) : (p9 s).1 = (1 / 6 : ℂ) * (p9QInt s : ℂ) := by
  fin_cases s <;> simp [p9, p9QInt] <;> norm_num

theorem p9_snd_eq (s : Fin 9) : (p9 s).2 = (1 / 3 : ℂ) * (p9HInt s : ℂ) := by
  fin_cases s <;> simp [p9, p9HInt] <;> norm_num

theorem p9Int_injective : ∀ s t : Fin 9, p9QInt s = p9QInt t → p9HInt s = p9HInt t → s = t := by
  decide

theorem toC_injective : Function.Injective toC := by
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
  simp only [toC_apply, Complex.ext_iff, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, zero_add, zero_mul] at h
  have ha : a₁ = a₂ := by exact_mod_cast h.1
  have hsqrt : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hbR : (b₁ : ℝ) = (b₂ : ℝ) := mul_right_cancel₀ hsqrt h.2
  have hb : b₁ = b₂ := by exact_mod_cast hbR
  rw [ha, hb]

/-! ### Generic block-projector algebra from `B * C = 1` and `C * B = 1` -/

section BlockProj
variable {n : Type*} [Fintype n] [DecidableEq n]

noncomputable def blockProj (B C : Matrix n n ℂ) (m : n → ℂ) : Matrix n n ℂ :=
  B * diagonal m * C

theorem blockProj_mul (B C : Matrix n n ℂ) (hCB : C * B = 1) (m₁ m₂ : n → ℂ) :
    blockProj B C m₁ * blockProj B C m₂ = blockProj B C (fun j => m₁ j * m₂ j) := by
  unfold blockProj
  calc B * diagonal m₁ * C * (B * diagonal m₂ * C)
      = B * diagonal m₁ * (C * B) * diagonal m₂ * C := by simp only [Matrix.mul_assoc]
    _ = B * (diagonal m₁ * diagonal m₂) * C := by rw [hCB, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = B * diagonal (fun j => m₁ j * m₂ j) * C := by rw [diagonal_mul_diagonal]

theorem blockProj_sum (B C : Matrix n n ℂ) (hBC : B * C = 1) (m : Fin 9 → n → ℂ)
    (hm : ∀ j, ∑ s : Fin 9, m s j = 1) :
    (∑ s : Fin 9, blockProj B C (m s)) = 1 := by
  unfold blockProj
  simp only [← Finset.sum_mul, ← Finset.mul_sum]
  have hdiag : (∑ s : Fin 9, diagonal (m s)) = (1 : Matrix n n ℂ) := by
    ext i j
    simp only [Matrix.sum_apply, diagonal_apply, one_apply]
    split_ifs with h
    · exact hm i
    · simp
  rw [hdiag, Matrix.mul_one, hBC]

theorem blockProj_eig (N B C : Matrix n n ℂ) (d : n → ℂ) (hN : N * B = B * diagonal d)
    (m : n → ℂ) (c : ℂ) (hcm : ∀ j, d j * m j = c * m j) :
    N * blockProj B C m = c • blockProj B C m := by
  unfold blockProj
  calc N * (B * diagonal m * C)
      = (N * B) * diagonal m * C := by simp only [Matrix.mul_assoc]
    _ = B * (diagonal d * diagonal m) * C := by rw [hN]; simp only [Matrix.mul_assoc]
    _ = B * diagonal (fun j => c * m j) * C := by
        rw [diagonal_mul_diagonal]; congr 2; congr 1; funext j; exact hcm j
    _ = B * (c • diagonal m) * C := by
        congr 2; ext i j; simp only [diagonal_apply, Matrix.smul_apply, smul_eq_mul]; split_ifs <;> simp
    _ = c • (B * diagonal m * C) := by simp

end BlockProj

/-! ### Scaled exact block projectors over `ℤ` and `ℤ√(-3)` -/

def maskCp (s : Fin 9) (j : Fin 8) : ℤ :=
  if cpDQ j / 2 = p9QInt s ∧ cpDH j / 2 = p9HInt s then 1 else 0
def maskEp (s : Fin 9) (j : Fin 12) : ℤ :=
  if epDQ j / 2 = p9QInt s ∧ epDH j / 2 = p9HInt s then 1 else 0
def maskEo (s : Fin 9) (j : Fin 12) : ℤ :=
  if eoDQ j / 2 = p9QInt s ∧ eoDH j / 2 = p9HInt s then 1 else 0
def maskCo (s : Fin 9) (j : Fin 8) : ℤ√(-3) :=
  if coDQ j / 4 = p9QInt s ∧ coDH j / 4 = p9HInt s then 1 else 0

/-- Scaled integer / `ℤ√(-3)` block projectors: `Pcp s = 8 • Qcp s`, `Pep s = 24 • Qep s`,
`Peo s = 24 • Qeo s`, `Pco s = 32 • Qco s`. -/
def Pcp (s : Fin 9) : Matrix (Fin 8) (Fin 8) ℤ := cpB * diagonal (maskCp s) * cpC
def Pep (s : Fin 9) : Matrix (Fin 12) (Fin 12) ℤ := epB * diagonal (maskEp s) * epC
def Peo (s : Fin 9) : Matrix (Fin 12) (Fin 12) ℤ := eoB * diagonal (maskEo s) * eoC
def Pco (s : Fin 9) : Matrix (Fin 8) (Fin 8) (ℤ√(-3)) := coB * diagonal (maskCo s) * coC

theorem maskCp_sum : ∀ j : Fin 8, ∑ s : Fin 9, maskCp s j = 1 := by decide
theorem maskEp_sum : ∀ j : Fin 12, ∑ s : Fin 9, maskEp s j = 1 := by decide
theorem maskEo_sum : ∀ j : Fin 12, ∑ s : Fin 9, maskEo s j = 1 := by decide
theorem maskCo_sum : ∀ j : Fin 8, ∑ s : Fin 9, maskCo s j = 1 := by decide

theorem cp_inv_rev : cpC * cpB = cpK • (1 : Matrix (Fin 8) (Fin 8) ℤ) := by decide
theorem ep_inv_rev : epC * epB = epK • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
theorem eo_inv_rev : eoC * eoB = eoK • (1 : Matrix (Fin 12) (Fin 12) ℤ) := by decide
theorem co_inv_rev : coC * coB = ((coK : ℤ) : ℤ√(-3)) • (1 : Matrix (Fin 8) (Fin 8) (ℤ√(-3))) := by decide

/-! ### Complex block projectors and the full 228×228 projectors `Q s` -/

noncomputable def Qcp (s : Fin 9) : Matrix (Fin 8) (Fin 8) ℂ :=
  blockProj Bcp Ccp (fun j => (maskCp s j : ℂ))
noncomputable def Qep (s : Fin 9) : Matrix (Fin 12) (Fin 12) ℂ :=
  blockProj Bep Cep (fun j => (maskEp s j : ℂ))
noncomputable def Qeo (s : Fin 9) : Matrix (Fin 12) (Fin 12) ℂ :=
  blockProj Beo Ceo (fun j => (maskEo s j : ℂ))
noncomputable def Qco (s : Fin 9) : Matrix (Fin 8) (Fin 8) ℂ :=
  blockProj Bco Cco (fun j => toC (maskCo s j))

private theorem diag_map_int {n : Type*} [DecidableEq n] (f : n → ℤ) :
    (diagonal f).map (Int.castRingHom ℂ) = diagonal (fun j => (f j : ℂ)) := by
  ext i j; simp only [Matrix.map_apply, diagonal_apply]; split_ifs <;> simp

private theorem diag_map_z3 {n : Type*} [DecidableEq n] (f : n → ℤ√(-3)) :
    (diagonal f).map toC = diagonal (fun j => toC (f j)) := by
  ext i j; simp only [Matrix.map_apply, diagonal_apply]; split_ifs <;> simp

theorem Qcp_eq_Pcp (s : Fin 9) : Qcp s = ((cpK : ℂ))⁻¹ • (Pcp s).map (Int.castRingHom ℂ) := by
  simp only [Qcp, Pcp, blockProj, Bcp, Ccp, Matrix.mul_smul, Matrix.map_mul, diag_map_int]

theorem Qep_eq_Pep (s : Fin 9) : Qep s = ((epK : ℂ))⁻¹ • (Pep s).map (Int.castRingHom ℂ) := by
  simp only [Qep, Pep, blockProj, Bep, Cep, Matrix.mul_smul, Matrix.map_mul, diag_map_int]

theorem Qeo_eq_Peo (s : Fin 9) : Qeo s = ((eoK : ℂ))⁻¹ • (Peo s).map (Int.castRingHom ℂ) := by
  simp only [Qeo, Peo, blockProj, Beo, Ceo, Matrix.mul_smul, Matrix.map_mul, diag_map_int]

theorem Qco_eq_Pco (s : Fin 9) : Qco s = ((coK : ℂ))⁻¹ • (Pco s).map toC := by
  simp only [Qco, Pco, blockProj, Bco, Cco, Matrix.mul_smul, Matrix.map_mul, diag_map_z3]

/-- The nine exact QH spectral projectors on the 228-dimensional space `ι`. -/
noncomputable def Q (s : Fin 9) : Matrix ι ι ℂ :=
  blockDiag4 (Qcp s ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
    (Qep s ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ)) (Qco s) (Qeo s)

theorem cp_invC' : Ccp * Bcp = 1 := by
  have h := cert_inv_transport (Int.castRingHom ℂ) cpC cpB cpK (by decide) cp_inv_rev
  simpa only [Ccp, Bcp, Matrix.smul_mul, Matrix.mul_smul] using h
theorem ep_invC' : Cep * Bep = 1 := by
  have h := cert_inv_transport (Int.castRingHom ℂ) epC epB epK (by decide) ep_inv_rev
  simpa only [Cep, Bep, Matrix.smul_mul, Matrix.mul_smul] using h
theorem eo_invC' : Ceo * Beo = 1 := by
  have h := cert_inv_transport (Int.castRingHom ℂ) eoC eoB eoK (by decide) eo_inv_rev
  simpa only [Ceo, Beo, Matrix.smul_mul, Matrix.mul_smul] using h
theorem co_invC' : Cco * Bco = 1 := by
  have h := cert_inv_transport toC coC coB coK (by decide) co_inv_rev
  simpa only [Cco, Bco, Matrix.smul_mul, Matrix.mul_smul] using h

private theorem mask_mul_self_int {P : Prop} [Decidable P] :
    ((if P then (1 : ℤ) else 0 : ℤ) : ℂ) * ((if P then (1 : ℤ) else 0 : ℤ) : ℂ) =
      ((if P then (1 : ℤ) else 0 : ℤ) : ℂ) := by
  split_ifs <;> simp

private theorem mask_mul_self_z3 {P : Prop} [Decidable P] :
    toC (if P then (1 : ℤ√(-3)) else 0) * toC (if P then (1 : ℤ√(-3)) else 0) =
      toC (if P then (1 : ℤ√(-3)) else 0) := by
  split_ifs <;> simp

/-- Idempotence of the nine QH projectors: `Q s * Q s = Q s`. -/
theorem Q_mul_self (s : Fin 9) : Q s * Q s = Q s := by
  simp only [Q, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one]
  congr 1
  · congr 1
    rw [Qcp, blockProj_mul Bcp Ccp cp_invC']
    congr 1; funext j; exact mask_mul_self_int
  · congr 1
    rw [Qep, blockProj_mul Bep Cep ep_invC']
    congr 1; funext j; exact mask_mul_self_int
  · rw [Qco, blockProj_mul Bco Cco co_invC']
    congr 1; funext j; exact mask_mul_self_z3
  · rw [Qeo, blockProj_mul Beo Ceo eo_invC']
    congr 1; funext j; exact mask_mul_self_int

/-- Mutual orthogonality (algebraic): `s ≠ t → Q s * Q t = 0`. -/
theorem Q_mul_ne {s t : Fin 9} (h : s ≠ t) : Q s * Q t = 0 := by
  have hzero : ∀ (q h' : ℤ),
      ((if q = p9QInt s ∧ h' = p9HInt s then (1 : ℤ) else 0 : ℤ) : ℂ) *
        ((if q = p9QInt t ∧ h' = p9HInt t then (1 : ℤ) else 0 : ℤ) : ℂ) = 0 := by
    intro q h'
    split_ifs with h1 h2
    · exact absurd (p9Int_injective s t (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) h
    · simp
    · simp
    · simp
  have hzero3 : ∀ (q h' : ℤ),
      toC (if q = p9QInt s ∧ h' = p9HInt s then (1 : ℤ√(-3)) else 0) *
        toC (if q = p9QInt t ∧ h' = p9HInt t then (1 : ℤ√(-3)) else 0) = 0 := by
    intro q h'
    split_ifs with h1 h2
    · exact absurd (p9Int_injective s t (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2)) h
    · simp
    · simp
    · simp
  have hcp0 : Qcp s * Qcp t = 0 := by
    rw [Qcp, Qcp, blockProj_mul Bcp Ccp cp_invC']
    have : (fun j => (maskCp s j : ℂ) * (maskCp t j : ℂ)) = 0 := by funext j; exact hzero _ _
    simp [blockProj, this]
  have hep0 : Qep s * Qep t = 0 := by
    rw [Qep, Qep, blockProj_mul Bep Cep ep_invC']
    have : (fun j => (maskEp s j : ℂ) * (maskEp t j : ℂ)) = 0 := by funext j; exact hzero _ _
    simp [blockProj, this]
  have hco0 : Qco s * Qco t = 0 := by
    rw [Qco, Qco, blockProj_mul Bco Cco co_invC']
    have : (fun j => toC (maskCo s j) * toC (maskCo t j)) = 0 := by funext j; exact hzero3 _ _
    simp [blockProj, this]
  have heo0 : Qeo s * Qeo t = 0 := by
    rw [Qeo, Qeo, blockProj_mul Beo Ceo eo_invC']
    have : (fun j => (maskEo s j : ℂ) * (maskEo t j : ℂ)) = 0 := by funext j; exact hzero _ _
    simp [blockProj, this]
  simp only [Q, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one, hcp0, hep0, hco0, heo0,
    zero_kronecker, blockDiag4_zero]

/-- Completeness of the nine QH projectors: `∑ s, Q s = 1`. -/
theorem Q_sum : (∑ s : Fin 9, Q s) = 1 := by
  have hsum4 : ∀ (s : Finset (Fin 9))
      (W : Fin 9 → Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
      (X : Fin 9 → Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ)
      (Y : Fin 9 → Matrix (Fin 8) (Fin 8) ℂ) (Z : Fin 9 → Matrix (Fin 12) (Fin 12) ℂ),
      ∑ i ∈ s, (blockDiag4 (W i) (X i) (Y i) (Z i) : Matrix ι ι ℂ) =
        blockDiag4 (∑ i ∈ s, W i) (∑ i ∈ s, X i) (∑ i ∈ s, Y i) (∑ i ∈ s, Z i) := by
    intro s W X Y Z
    classical
    induction s using Finset.induction_on with
    | empty => simp [blockDiag4_zero]
    | insert a s ha ih => simp only [Finset.sum_insert ha, ih, blockDiag4_add]
  have hkron : ∀ {m k : Type} [Fintype k] [DecidableEq k] (s : Finset (Fin 9))
      (P : Fin 9 → Matrix m m ℂ),
      ∑ i ∈ s, (P i ⊗ₖ (1 : Matrix k k ℂ)) = (∑ i ∈ s, P i) ⊗ₖ (1 : Matrix k k ℂ) := by
    intro m k _ _ s P
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp only [Finset.sum_insert ha, ih, add_kronecker]
  have hcp1 : (∑ s : Fin 9, Qcp s) = 1 :=
    blockProj_sum Bcp Ccp cp_invC (fun s j => (maskCp s j : ℂ)) fun j => by
      exact_mod_cast maskCp_sum j
  have hep1 : (∑ s : Fin 9, Qep s) = 1 :=
    blockProj_sum Bep Cep ep_invC (fun s j => (maskEp s j : ℂ)) fun j => by
      exact_mod_cast maskEp_sum j
  have hco1 : (∑ s : Fin 9, Qco s) = 1 :=
    blockProj_sum Bco Cco co_invC (fun s j => toC (maskCo s j)) fun j => by
      rw [← map_sum, maskCo_sum j, map_one]
  have heo1 : (∑ s : Fin 9, Qeo s) = 1 :=
    blockProj_sum Beo Ceo eo_invC (fun s j => (maskEo s j : ℂ)) fun j => by
      exact_mod_cast maskEo_sum j
  simp only [Q]
  rw [hsum4, hkron, hkron, hcp1, hep1, hco1, heo1, one_kronecker_one, one_kronecker_one,
    blockDiag4_one]

/-- `QT_all * Q s = q_s • Q s`. -/
theorem QT_mul_Q (s : Fin 9) : QT * Q s = (p9 s).1 • Q s := by
  rw [QT_eq, Q, blockDiag4_mul, blockDiag4_smul, p9_fst_eq]
  congr 1
  · rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker]
    congr 1
    exact blockProj_eig (cpQ ℂ) Bcp Ccp _ cpQ_certC _ _ fun j => by
      dsimp only [maskCp]; split_ifs with h
      · simp [h.1]
      · simp
  · rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker]
    congr 1
    exact blockProj_eig (epQ ℂ) Bep Cep _ epQ_certC _ _ fun j => by
      dsimp only [maskEp]; split_ifs with h
      · simp [h.1]
      · simp
  · exact blockProj_eig coQ Bco Cco _ coQ_certC _ _ fun j => by
      dsimp only [maskCo]; split_ifs with h
      · simp [h.1]
      · simp
  · exact blockProj_eig (eoQ ℂ) Beo Ceo _ eoQ_certC _ _ fun j => by
      dsimp only [maskEo]; split_ifs with h
      · simp [h.1]
      · simp

/-- `HT_all * Q s = h_s • Q s`. -/
theorem HT_mul_Q (s : Fin 9) : HT * Q s = (p9 s).2 • Q s := by
  rw [HT_eq, Q, blockDiag4_mul, blockDiag4_smul, p9_snd_eq]
  congr 1
  · rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker]
    congr 1
    exact blockProj_eig (cpH ℂ) Bcp Ccp _ cpH_certC _ _ fun j => by
      dsimp only [maskCp]; split_ifs with h
      · simp [h.2]
      · simp
  · rw [← mul_kronecker_mul, Matrix.mul_one, ← smul_kronecker]
    congr 1
    exact blockProj_eig (epH ℂ) Bep Cep _ epH_certC _ _ fun j => by
      dsimp only [maskEp]; split_ifs with h
      · simp [h.2]
      · simp
  · exact blockProj_eig coH Bco Cco _ coH_certC _ _ fun j => by
      dsimp only [maskCo]; split_ifs with h
      · simp [h.2]
      · simp
  · exact blockProj_eig (eoH ℂ) Beo Ceo _ eoH_certC _ _ fun j => by
      dsimp only [maskEo]; split_ifs with h
      · simp [h.2]
      · simp

/-! ### Range = `E s`, Hermiticity, and non-vanishing -/

noncomputable def Qop_proj (s : Fin 9) : V →ₗ[ℂ] V := Matrix.toEuclideanLin (Q s)

private theorem toEuclideanLin_mul_apply (A B : Matrix ι ι ℂ) (v : V) :
    Matrix.toEuclideanLin (A * B) v = Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) := by
  apply WithLp.ofLp_injective
  show (A * B) *ᵥ v.ofLp = A *ᵥ (B *ᵥ v.ofLp)
  exact (Matrix.mulVec_mulVec v.ofLp A B).symm

theorem Qop_proj_mem_E (s : Fin 9) (v : V) : Qop_proj s v ∈ E s := by
  rw [E, mem_jointSpace]
  constructor
  · show Matrix.toEuclideanLin QT (Matrix.toEuclideanLin (Q s) v) = (p9 s).1 • Matrix.toEuclideanLin (Q s) v
    rw [← toEuclideanLin_mul_apply, QT_mul_Q, map_smul]; rfl
  · show Matrix.toEuclideanLin HT (Matrix.toEuclideanLin (Q s) v) = (p9 s).2 • Matrix.toEuclideanLin (Q s) v
    rw [← toEuclideanLin_mul_apply, HT_mul_Q, map_smul]; rfl

theorem Qop_proj_sum (v : V) : (∑ s : Fin 9, Qop_proj s v) = v := by
  apply WithLp.ofLp_injective
  have h : (∑ s : Fin 9, Qop_proj s v).ofLp = ((∑ s : Fin 9, Q s) *ᵥ v.ofLp) := by
    rw [Matrix.sum_mulVec]
    show (∑ s : Fin 9, Qop_proj s v).ofLp = ∑ s : Fin 9, (Q s) *ᵥ v.ofLp
    simp only [Qop_proj]
    rfl
  rw [h, Q_sum, Matrix.one_mulVec]

theorem Qop_proj_eq_self_of_mem_E {s : Fin 9} {v : V} (hv : v ∈ E s) : Qop_proj s v = v := by
  have hsum := Qop_proj_sum v
  have hzero : ∀ t : Fin 9, t ≠ s → Qop_proj t v = 0 := by
    intro t hts
    have hdiff : ∑ r : Fin 9, (if r = s then Qop_proj s v - v else Qop_proj r v) = 0 := by
      have h1 : (∑ r : Fin 9, if r = s then Qop_proj s v - v else Qop_proj r v) =
          (∑ r : Fin 9, Qop_proj r v) - v := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s),
          ← Finset.add_sum_erase _ (fun r => Qop_proj r v) (Finset.mem_univ s)]
        rw [if_pos rfl]
        have : ∑ r ∈ Finset.univ.erase s, (if r = s then Qop_proj s v - v else Qop_proj r v) =
            ∑ r ∈ Finset.univ.erase s, Qop_proj r v := by
          refine Finset.sum_congr rfl fun r hr => ?_
          rw [if_neg (Finset.mem_erase.mp hr).1]
        rw [this]; abel
      rw [h1, hsum, sub_self]
    have hmem : ∀ r : Fin 9, (if r = s then Qop_proj s v - v else Qop_proj r v) ∈ E r := by
      intro r; split_ifs with hr
      · subst hr; exact Submodule.sub_mem _ (Qop_proj_mem_E r v) hv
      · exact Qop_proj_mem_E r v
    have hind := E_iSupIndep
    have ht0 : (if t = s then Qop_proj s v - v else Qop_proj t v) = 0 := by
      rw [iSupIndep_def] at hind
      have hbot := hind t
      have hmem1 : (if t = s then Qop_proj s v - v else Qop_proj t v) ∈ E t := hmem t
      have hmem2 : (if t = s then Qop_proj s v - v else Qop_proj t v) ∈
          ⨆ r, ⨆ (_ : r ≠ t), E r := by
        have heq : (if t = s then Qop_proj s v - v else Qop_proj t v) =
            - ∑ r ∈ Finset.univ.erase t, (if r = s then Qop_proj s v - v else Qop_proj r v) := by
          have := Finset.add_sum_erase Finset.univ
            (fun r => if r = s then Qop_proj s v - v else Qop_proj r v) (Finset.mem_univ t)
          rw [hdiff] at this
          exact eq_neg_of_add_eq_zero_left this
        rw [heq]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ fun r hr => ?_)
        exact Submodule.mem_iSup_of_mem r (Submodule.mem_iSup_of_mem (Finset.mem_erase.mp hr).1 (hmem r))
      have hinf : (if t = s then Qop_proj s v - v else Qop_proj t v) ∈
          E t ⊓ ⨆ r, ⨆ (_ : r ≠ t), E r := ⟨hmem1, hmem2⟩
      rw [disjoint_iff.mp hbot] at hinf
      simpa using hinf
    rwa [if_neg hts] at ht0
  conv_rhs => rw [← hsum, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  have : ∑ t ∈ Finset.univ.erase s, Qop_proj t v = 0 :=
    Finset.sum_eq_zero fun t ht => hzero t (Finset.mem_erase.mp ht).1
  rw [this, add_zero]

/-- The range of `Q s` is exactly the joint eigenspace `E s`. -/
theorem Q_range_eq_E (s : Fin 9) : LinearMap.range (Qop_proj s) = E s := by
  apply le_antisymm
  · rintro _ ⟨v, rfl⟩; exact Qop_proj_mem_E s v
  · intro v hv; exact ⟨v, Qop_proj_eq_self_of_mem_E hv⟩

/-- Hermiticity of the nine QH projectors: `(Q s)ᴴ = Q s`. -/
theorem Q_isHermitian (s : Fin 9) : (Q s).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff]
  intro v w
  have hv : v = ∑ t : Fin 9, Qop_proj t v := (Qop_proj_sum v).symm
  have hw : w = ∑ t : Fin 9, Qop_proj t w := (Qop_proj_sum w).symm
  have horth : ∀ t : Fin 9, t ≠ s → ⟪Qop_proj s v, Qop_proj t w⟫_ℂ = 0 := fun t hts =>
    Submodule.isOrtho_iff_inner_eq.mp (E_orthogonal s t hts.symm) _ (Qop_proj_mem_E s v) _ (Qop_proj_mem_E t w)
  have horth' : ∀ t : Fin 9, t ≠ s → ⟪Qop_proj t v, Qop_proj s w⟫_ℂ = 0 := fun t hts =>
    Submodule.isOrtho_iff_inner_eq.mp (E_orthogonal t s hts) _ (Qop_proj_mem_E t v) _ (Qop_proj_mem_E s w)
  calc ⟪Qop_proj s v, w⟫_ℂ
      = ⟪Qop_proj s v, ∑ t : Fin 9, Qop_proj t w⟫_ℂ := by conv_lhs => rw [hw]
    _ = ∑ t : Fin 9, ⟪Qop_proj s v, Qop_proj t w⟫_ℂ := inner_sum _ _ _
    _ = ⟪Qop_proj s v, Qop_proj s w⟫_ℂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have : ∑ t ∈ Finset.univ.erase s, ⟪Qop_proj s v, Qop_proj t w⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun t ht => horth t (Finset.mem_erase.mp ht).1
        rw [this, add_zero]
    _ = ∑ t : Fin 9, ⟪Qop_proj t v, Qop_proj s w⟫_ℂ := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have : ∑ t ∈ Finset.univ.erase s, ⟪Qop_proj t v, Qop_proj s w⟫_ℂ = 0 :=
          Finset.sum_eq_zero fun t ht => horth' t (Finset.mem_erase.mp ht).1
        rw [this, add_zero]
    _ = ⟪∑ t : Fin 9, Qop_proj t v, Qop_proj s w⟫_ℂ := (sum_inner _ _ _).symm
    _ = ⟪v, Qop_proj s w⟫_ℂ := by conv_rhs => rw [hv]

/-- Every QH projector is nonzero (since `dim E s = p9dim s ≥ 1`). -/
theorem Q_ne_zero (s : Fin 9) : Q s ≠ 0 := by
  intro h
  have hbot : E s = ⊥ := by
    rw [← Q_range_eq_E, Qop_proj, h, map_zero, LinearMap.range_zero]
  have hdim := finrank_E s
  rw [hbot, finrank_bot] at hdim
  have hpos : 0 < p9dim s := by fin_cases s <;> decide
  omega

/-! ### Proposition 5.1 (unconditional): Primitive spectral idempotents of `B_QH` -/

/-- The commutative algebra `B_QH = alg(QT_all, HT_all)` generated by `QT` and `HT`. -/
def B_QH : Subalgebra ℂ (Matrix ι ι ℂ) := Algebra.adjoin ℂ ({QT, HT} : Set (Matrix ι ι ℂ))

/-- Each `Q s` lies in `B_QH`, via Lagrange interpolation in `(QT, HT)`. -/
theorem Q_mem_BQH (s : Fin 9) : Q s ∈ B_QH := by
  classical
  let fac : Fin 9 → Matrix ι ι ℂ := fun t =>
    if (p9 t).1 ≠ (p9 s).1 then
      ((p9 s).1 - (p9 t).1)⁻¹ • (QT - (p9 t).1 • 1)
    else
      ((p9 s).2 - (p9 t).2)⁻¹ • (HT - (p9 t).2 • 1)
  let scalar : Fin 9 → Fin 9 → ℂ := fun t r =>
    if (p9 t).1 ≠ (p9 s).1 then ((p9 s).1 - (p9 t).1)⁻¹ * ((p9 r).1 - (p9 t).1)
    else ((p9 s).2 - (p9 t).2)⁻¹ * ((p9 r).2 - (p9 t).2)
  have hfac_mem : ∀ t : Fin 9, fac t ∈ B_QH := by
    intro t; dsimp only [fac]; split_ifs
    · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (by simp))
        (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _
    · exact Subalgebra.smul_mem _ (Subalgebra.sub_mem _ (Algebra.subset_adjoin (by simp))
        (Subalgebra.smul_mem _ (Subalgebra.one_mem _) _)) _
  have hlist_mem : ∀ l : List (Fin 9), (l.map fac).prod ∈ B_QH := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons]
      exact Subalgebra.mul_mem _ (hfac_mem a) ih
  have hfac_Q : ∀ t r : Fin 9, fac t * Q r = scalar t r • Q r := by
    intro t r; dsimp only [fac, scalar]; split_ifs
    · rw [Matrix.smul_mul, Matrix.sub_mul, QT_mul_Q, Matrix.smul_mul, Matrix.one_mul,
        ← sub_smul, smul_smul]
    · rw [Matrix.smul_mul, Matrix.sub_mul, HT_mul_Q, Matrix.smul_mul, Matrix.one_mul,
        ← sub_smul, smul_smul]
  have hlist_Q : ∀ (l : List (Fin 9)) (r : Fin 9),
      (l.map fac).prod * Q r = (l.map (fun t => scalar t r)).prod • Q r := by
    intro l r
    induction l with
    | nil => simp
    | cons a l ih =>
      simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, Matrix.mul_smul,
        hfac_Q, smul_smul, mul_comm]
  let L : List (Fin 9) := (List.finRange 9).filter (fun t => decide (t ≠ s))
  let prod : Matrix ι ι ℂ := (L.map fac).prod
  have hprod_mem : prod ∈ B_QH := hlist_mem L
  have hprod_eq : prod = Q s := by
    calc prod = prod * 1 := (Matrix.mul_one _).symm
      _ = prod * ∑ r : Fin 9, Q r := by rw [Q_sum]
      _ = ∑ r : Fin 9, prod * Q r := Matrix.mul_sum _ _ _
      _ = Q s := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
        have hs : prod * Q s = Q s := by
          rw [hlist_Q]
          have h1 : (L.map (fun t => scalar t s)).prod = 1 := by
            refine List.prod_eq_one fun x hx => ?_
            rw [List.mem_map] at hx
            rcases hx with ⟨t, ht, rfl⟩
            have hts : t ≠ s := by
              have := (List.mem_filter.mp ht).2
              simpa using this
            dsimp only [scalar]
            split_ifs with h1
            · exact inv_mul_cancel₀ (sub_ne_zero.mpr h1.symm)
            · push Not at h1
              have h2 : (p9 s).2 ≠ (p9 t).2 := fun he => hts (p9_injective (Prod.ext h1 he.symm))
              exact inv_mul_cancel₀ (sub_ne_zero.mpr h2)
          rw [h1, one_smul]
        have hne : ∑ r ∈ Finset.univ.erase s, prod * Q r = 0 := by
          refine Finset.sum_eq_zero fun r hr => ?_
          rw [hlist_Q]
          have hrs : r ≠ s := (Finset.mem_erase.mp hr).1
          have hrL : r ∈ L := List.mem_filter.mpr ⟨List.mem_finRange r, by simpa using hrs⟩
          have h0 : (0 : ℂ) ∈ L.map (fun t => scalar t r) := by
            refine List.mem_map.mpr ⟨r, hrL, ?_⟩
            dsimp only [scalar]; split_ifs <;> simp
          rw [List.prod_eq_zero h0, zero_smul]
        rw [hs, hne, add_zero]
  rwa [← hprod_eq]

/-- Every element of `B_QH` acts by a scalar on each joint sector `Q s`. -/
theorem BQH_mul_Q {X : Matrix ι ι ℂ} (hX : X ∈ B_QH) (s : Fin 9) : ∃ c : ℂ, X * Q s = c • Q s := by
  induction hX using Algebra.adjoin_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨(p9 s).1, QT_mul_Q s⟩
    · exact ⟨(p9 s).2, HT_mul_Q s⟩
  | algebraMap c =>
    refine ⟨c, ?_⟩
    simp [Algebra.algebraMap_eq_smul_one]
  | add x y _ _ ihx ihy =>
    rcases ihx with ⟨cx, hcx⟩; rcases ihy with ⟨cy, hcy⟩
    exact ⟨cx + cy, by rw [Matrix.add_mul, hcx, hcy, add_smul]⟩
  | mul x y _ _ ihx ihy =>
    rcases ihx with ⟨cx, hcx⟩; rcases ihy with ⟨cy, hcy⟩
    exact ⟨cx * cy, by rw [Matrix.mul_assoc, hcy, Matrix.mul_smul, hcx, smul_smul, mul_comm]⟩

/-- **Proposition 5.1 (unconditional).** `Q 0 … Q 8` are the primitive spectral idempotents of
`B_QH = alg(QT_all, HT_all)`: each `Q s` is a nonzero Hermitian idempotent in `B_QH`, and every
idempotent `P ∈ B_QH` satisfies `P * Q s = 0 ∨ P * Q s = Q s` for every `s`, and equals the sum
of the `Q s` with `P * Q s ≠ 0`. -/
theorem prop_5_1_primitive_idempotents :
    (∀ s : Fin 9, Q s ∈ B_QH ∧ Q s ≠ 0 ∧ Q s * Q s = Q s ∧ (Q s).IsHermitian) ∧
    (∀ s t : Fin 9, s ≠ t → Q s * Q t = 0) ∧
    (∑ s : Fin 9, Q s) = 1 ∧
    (∀ P ∈ B_QH, P * P = P →
      (∀ s : Fin 9, P * Q s = 0 ∨ P * Q s = Q s) ∧
      P = ∑ s ∈ Finset.univ.filter (fun s => P * Q s ≠ 0), Q s) := by
  classical
  refine ⟨fun s => ⟨Q_mem_BQH s, Q_ne_zero s, Q_mul_self s, Q_isHermitian s⟩,
    fun _ _ h => Q_mul_ne h, Q_sum, ?_⟩
  intro P hP hPP
  have h01 : ∀ s : Fin 9, P * Q s = 0 ∨ P * Q s = Q s := by
    intro s
    obtain ⟨c, hc⟩ := BQH_mul_Q hP s
    have hsq : (c * c - c) • Q s = 0 := by
      rw [sub_smul, ← smul_smul, ← hc, ← Matrix.mul_smul, ← hc, ← Matrix.mul_assoc, hPP, sub_self]
    rcases smul_eq_zero.mp hsq with hcc | hq0
    · have : c * (c - 1) = 0 := by linear_combination hcc
      rcases mul_eq_zero.mp this with rfl | hc1
      · left; simpa using hc
      · right; rw [sub_eq_zero.mp hc1, one_smul] at hc; exact hc
    · exact absurd hq0 (Q_ne_zero s)
  refine ⟨h01, ?_⟩
  calc P = P * 1 := (Matrix.mul_one _).symm
    _ = P * ∑ s : Fin 9, Q s := by rw [Q_sum]
    _ = ∑ s : Fin 9, P * Q s := Matrix.mul_sum _ _ _
    _ = ∑ s ∈ Finset.univ.filter (fun s => P * Q s ≠ 0), P * Q s := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun s _ => ?_
        split_ifs with h <;> simp_all
    _ = ∑ s ∈ Finset.univ.filter (fun s => P * Q s ≠ 0), Q s := by
        refine Finset.sum_congr rfl fun s hs => ?_
        have hne : P * Q s ≠ 0 := (Finset.mem_filter.mp hs).2
        exact (h01 s).resolve_left hne

end Paper2
