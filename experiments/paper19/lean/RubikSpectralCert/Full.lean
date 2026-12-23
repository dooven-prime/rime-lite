import RubikSpectralCert.CoreSpectra

/-!
# The full 228-dimensional representation

`ρ(g) = (P(σ_c) ⊗ I₈) ⊕ (P(σ_e) ⊗ I₁₂) ⊕ Co(g) ⊕ Eo(g)` on
`ι = (Fin 8 × Fin 8) ⊕ (Fin 12 × Fin 12) ⊕ Fin 8 ⊕ Fin 12` (`64 + 144 + 8 + 12 = 228`),
exactly as in `rime/cubie.py`. We define
`A = (1/18) Σ_g ρ(g)`, `QT_all = (1/12) Σ_quarter ρ(g)`, `HT_all = (1/6) Σ_half ρ(g)`,
assemble a global exact eigenbasis from the four block certificates, and derive the
six-layer census, the missing layer `k = 5`, `[QT_all, HT_all] = 0`, the 9-sector joint
spectrum, and the characteristic polynomial of `A`.
-/

namespace RubikSpectralCert
open Matrix Module Polynomial
open scoped Kronecker

/-! ### Block-diagonal plumbing -/

abbrev ι := (Fin 8 × Fin 8) ⊕ ((Fin 12 × Fin 12) ⊕ (Fin 8 ⊕ Fin 12))

section Plumbing
variable {α : Type*}

/-- `W ⊕ X ⊕ Y ⊕ Z` as a block-diagonal matrix on `ι`. -/
def blockDiag4 [Zero α] (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) α)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) α) (Y : Matrix (Fin 8) (Fin 8) α)
    (Z : Matrix (Fin 12) (Fin 12) α) : Matrix ι ι α :=
  fromBlocks W 0 0 (fromBlocks X 0 0 (fromBlocks Y 0 0 Z))

variable [CommRing α]

theorem blockDiag4_mul (W W' X X' Y Y' Z Z') :
    (blockDiag4 W X Y Z : Matrix ι ι α) * blockDiag4 W' X' Y' Z'
      = blockDiag4 (W * W') (X * X') (Y * Y') (Z * Z') := by
  simp [blockDiag4, fromBlocks_multiply]

theorem blockDiag4_add (W W' X X' Y Y' Z Z') :
    (blockDiag4 W X Y Z : Matrix ι ι α) + blockDiag4 W' X' Y' Z'
      = blockDiag4 (W + W') (X + X') (Y + Y') (Z + Z') := by
  simp [blockDiag4, fromBlocks_add]

theorem blockDiag4_smul (c : α) (W X Y Z) :
    c • (blockDiag4 W X Y Z : Matrix ι ι α) = blockDiag4 (c • W) (c • X) (c • Y) (c • Z) := by
  simp [blockDiag4, fromBlocks_smul]

theorem blockDiag4_zero : (blockDiag4 0 0 0 0 : Matrix ι ι α) = 0 := by
  simp [blockDiag4, fromBlocks_zero]

theorem blockDiag4_one : (blockDiag4 1 1 1 1 : Matrix ι ι α) = 1 := by
  simp [blockDiag4, fromBlocks_one]

theorem blockDiag4_diagonal (a b c d) :
    (blockDiag4 (diagonal a) (diagonal b) (diagonal c) (diagonal d) : Matrix ι ι α)
      = diagonal (Sum.elim a (Sum.elim b (Sum.elim c d))) := by
  simp [blockDiag4, fromBlocks_diagonal]

theorem blockDiag4_sum (s : Finset (Fin 18)) (W X Y Z : Fin 18 → Matrix _ _ α) :
    ∑ g ∈ s, (blockDiag4 (W g) (X g) (Y g) (Z g) : Matrix ι ι α)
      = blockDiag4 (∑ g ∈ s, W g) (∑ g ∈ s, X g) (∑ g ∈ s, Y g) (∑ g ∈ s, Z g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [blockDiag4_zero]
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, blockDiag4_add]

theorem sum_kron_one {m k : Type*} [Fintype k] [DecidableEq k] (s : Finset (Fin 18))
    (P : Fin 18 → Matrix m m α) :
    ∑ g ∈ s, (P g ⊗ₖ (1 : Matrix k k α)) = (∑ g ∈ s, P g) ⊗ₖ (1 : Matrix k k α) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp only [Finset.sum_insert ha, ih, add_kronecker]

theorem kron_one_cert {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (N B : Matrix m m α) (d : m → α) (h : N * B = B * diagonal d) :
    (N ⊗ₖ (1 : Matrix k k α)) * (B ⊗ₖ 1) = (B ⊗ₖ 1) * diagonal (fun p : m × k => d p.1) := by
  calc (N ⊗ₖ (1 : Matrix k k α)) * (B ⊗ₖ 1) = (N * B) ⊗ₖ ((1 : Matrix k k α) * 1) :=
        (mul_kronecker_mul _ _ _ _).symm
    _ = (B * diagonal d) ⊗ₖ ((1 : Matrix k k α) * 1) := by rw [h]
    _ = (B ⊗ₖ 1) * (diagonal d ⊗ₖ (1 : Matrix k k α)) := mul_kronecker_mul _ _ _ _
    _ = _ := by
      congr 1
      rw [← diagonal_one, diagonal_kronecker_diagonal]
      simp

theorem kron_one_inv {m k : Type*} [Fintype m] [Fintype k] [DecidableEq m] [DecidableEq k]
    (B C : Matrix m m α) (h : B * C = 1) :
    (B ⊗ₖ (1 : Matrix k k α)) * (C ⊗ₖ 1) = 1 := by
  rw [← mul_kronecker_mul, h, Matrix.mul_one, one_kronecker_one]

end Plumbing

/-! ### Integer-labelled diagonalisation over a field -/

section IntLabels
variable {K : Type*} [Field K] [CharZero K] {n : Type*} [Fintype n] [DecidableEq n]

theorem finrank_eig_int (N B C : Matrix n n K) (hBC : B * C = 1) (l : n → ℤ) (a : K)
    (ha : a ≠ 0) (hN : N * B = B * diagonal (fun i => a * (l i : K))) (z : ℤ) (r : K)
    (hr : a * (z : K) = r) :
    finrank K ↥(LinearMap.ker (toLin' (N - r • (1 : Matrix n n K))))
      = Fintype.card {i // l i = z} := by
  have := finrank_joint_eigenspace (fun _ : Unit => N) B C hBC (fun _ i => a * (l i : K))
    (fun _ => hN) (fun _ => r) (fun i => l i = z)
    (fun i => by simp [← hr, mul_right_inj' ha])
  rwa [iInf_const] at this

theorem finrank_joint2_int (N M B C : Matrix n n K) (hBC : B * C = 1) (l l' : n → ℤ) (a a' : K)
    (ha : a ≠ 0) (ha' : a' ≠ 0) (hN : N * B = B * diagonal (fun i => a * (l i : K)))
    (hM : M * B = B * diagonal (fun i => a' * (l' i : K))) (z z' : ℤ) (r r' : K)
    (hr : a * (z : K) = r) (hr' : a' * (z' : K) = r') :
    finrank K ↥(LinearMap.ker (toLin' (N - r • (1 : Matrix n n K))) ⊓
        LinearMap.ker (toLin' (M - r' • (1 : Matrix n n K))))
      = Fintype.card {i // l i = z ∧ l' i = z'} := by
  have := finrank_joint_eigenspace (fun b : Bool => if b then N else M) B C hBC
    (fun b i => if b then a * (l i : K) else a' * (l' i : K))
    (fun b => by cases b <;> simp [hN, hM]) (fun b => if b then r else r')
    (fun i => l i = z ∧ l' i = z')
    (fun i => by simp [Bool.forall_bool, ← hr, ← hr', mul_right_inj' ha, mul_right_inj' ha',
      and_comm])
  rw [iInf_bool_eq] at this
  exact this

end IntLabels

/-- Relabel a transported certificate: if `d i = k * (d i / k)` and `c * k = e`, the eigenvalue
`c * d i` equals `e * (d i / k)`. -/
theorem label_cert {n : Type*} [Fintype n] [DecidableEq n] {R : Type*} [CommRing R]
    (φ : R →+* ℂ) (N B : Matrix n n R) (d : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R))) (c : ℂ) (k : ℤ) (e : ℂ)
    (hdiv : ∀ i, d i = k * (d i / k)) (hce : c * (k : ℂ) = e) :
    (c • N.map φ) * B.map φ = B.map φ * diagonal (fun i => e * ((d i / k : ℤ) : ℂ)) := by
  rw [cert_eig_transport φ N B d hN c]
  congr 2; funext i
  conv_lhs => rw [hdiv i]
  push_cast; rw [← hce]; ring

/-! ### Block eigenbases over `ℂ` -/

noncomputable def Bcp : Matrix (Fin 8) (Fin 8) ℂ := cpB.map (Int.castRingHom ℂ)
noncomputable def Ccp : Matrix (Fin 8) (Fin 8) ℂ := ((cpK : ℂ))⁻¹ • cpC.map (Int.castRingHom ℂ)
noncomputable def Bep : Matrix (Fin 12) (Fin 12) ℂ := epB.map (Int.castRingHom ℂ)
noncomputable def Cep : Matrix (Fin 12) (Fin 12) ℂ := ((epK : ℂ))⁻¹ • epC.map (Int.castRingHom ℂ)
noncomputable def Beo : Matrix (Fin 12) (Fin 12) ℂ := eoB.map (Int.castRingHom ℂ)
noncomputable def Ceo : Matrix (Fin 12) (Fin 12) ℂ := ((eoK : ℂ))⁻¹ • eoC.map (Int.castRingHom ℂ)
noncomputable def Bco : Matrix (Fin 8) (Fin 8) ℂ := coB.map toC
noncomputable def Cco : Matrix (Fin 8) (Fin 8) ℂ := ((coK : ℂ))⁻¹ • coC.map toC

theorem cp_invC : Bcp * Ccp = 1 := cert_inv_transport _ cpB cpC cpK (by decide) cp_inv
theorem ep_invC : Bep * Cep = 1 := cert_inv_transport _ epB epC epK (by decide) ep_inv
theorem eo_invC : Beo * Ceo = 1 := cert_inv_transport _ eoB eoC eoK (by decide) eo_inv
theorem co_invC : Bco * Cco = 1 := cert_inv_transport _ coB coC coK (by decide) co_inv

theorem cpQ_certC : cpQ ℂ * Bcp = Bcp * diagonal (fun i => (1/6 : ℂ) * ((cpDQ i / 2 : ℤ) : ℂ)) := by
  rw [cpQ_eq]; exact label_cert _ _ _ _ cp_Q_eig _ 2 _ (by decide) (by norm_num)
theorem cpH_certC : cpH ℂ * Bcp = Bcp * diagonal (fun i => (1/3 : ℂ) * ((cpDH i / 2 : ℤ) : ℂ)) := by
  rw [cpH_eq]; exact label_cert _ _ _ _ cp_H_eig _ 2 _ (by decide) (by norm_num)
theorem epQ_certC : epQ ℂ * Bep = Bep * diagonal (fun i => (1/6 : ℂ) * ((epDQ i / 2 : ℤ) : ℂ)) := by
  rw [epQ_eq]; exact label_cert _ _ _ _ ep_Q_eig _ 2 _ (by decide) (by norm_num)
theorem epH_certC : epH ℂ * Bep = Bep * diagonal (fun i => (1/3 : ℂ) * ((epDH i / 2 : ℤ) : ℂ)) := by
  rw [epH_eq]; exact label_cert _ _ _ _ ep_H_eig _ 2 _ (by decide) (by norm_num)
theorem eoQ_certC : eoQ ℂ * Beo = Beo * diagonal (fun i => (1/6 : ℂ) * ((eoDQ i / 2 : ℤ) : ℂ)) := by
  rw [eoQ_eq]; exact label_cert _ _ _ _ eo_Q_eig _ 2 _ (by decide) (by norm_num)
theorem eoH_certC : eoH ℂ * Beo = Beo * diagonal (fun i => (1/3 : ℂ) * ((eoDH i / 2 : ℤ) : ℂ)) := by
  rw [eoH_eq]; exact label_cert _ _ _ _ eo_H_eig _ 2 _ (by decide) (by norm_num)
theorem coQ_certC : coQ * Bco = Bco * diagonal (fun i => (1/6 : ℂ) * ((coDQ i / 4 : ℤ) : ℂ)) := by
  rw [coQ_eq]; exact label_cert _ _ _ _ co_Q_eig _ 4 _ (by decide) (by norm_num)
theorem coH_certC : coH * Bco = Bco * diagonal (fun i => (1/3 : ℂ) * ((coDH i / 4 : ℤ) : ℂ)) := by
  rw [coH_eq]; exact label_cert _ _ _ _ co_H_eig _ 4 _ (by decide) (by norm_num)

/-! ### The representation and its averages -/

/-- `ρ(g) = (P(σ_c) ⊗ I₈) ⊕ (P(σ_e) ⊗ I₁₂) ⊕ Co(g) ⊕ Eo(g)`, a `228 × 228` complex matrix. -/
noncomputable def rho (g : Fin 18) : Matrix ι ι ℂ :=
  blockDiag4 (permMat (move g).cp ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
    (permMat (move g).ep ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ)) (coMat (move g)) (eoMat (move g))

/-- `A = (1/18) Σ_{g ∈ all 18} ρ(g)`. -/
noncomputable def Aall : Matrix ι ι ℂ := (1/18 : ℂ) • ∑ g ∈ allG, rho g
/-- `QT_all = (1/12) Σ_{12 quarter turns} ρ(g)`. -/
noncomputable def QT : Matrix ι ι ℂ := (1/12 : ℂ) • ∑ g ∈ quarterG, rho g
/-- `HT_all = (1/6) Σ_{6 half turns} ρ(g)`. -/
noncomputable def HT : Matrix ι ι ℂ := (1/6 : ℂ) • ∑ g ∈ halfG, rho g

theorem QT_eq : QT = blockDiag4 (cpQ ℂ ⊗ₖ 1) (epQ ℂ ⊗ₖ 1) coQ (eoQ ℂ) := by
  simp only [QT, rho, blockDiag4_sum, sum_kron_one, blockDiag4_smul, smul_kronecker, cpQ, epQ,
    coQ, eoQ, cpSumOver, epSumOver, coSumOver, eoSumOver]

theorem HT_eq : HT = blockDiag4 (cpH ℂ ⊗ₖ 1) (epH ℂ ⊗ₖ 1) coH (eoH ℂ) := by
  simp only [HT, rho, blockDiag4_sum, sum_kron_one, blockDiag4_smul, smul_kronecker, cpH, epH,
    coH, eoH, cpSumOver, epSumOver, coSumOver, eoSumOver]

/-- `A = (2·QT_all + HT_all)/3`. -/
theorem Aall_eq : Aall = (2/3 : ℂ) • QT + (1/3 : ℂ) • HT := by
  rw [Aall, QT, HT, sum_all_split, smul_add, smul_smul, smul_smul]
  norm_num

/-! ### The global exact eigenbasis -/

noncomputable def Bfull : Matrix ι ι ℂ := blockDiag4 (Bcp ⊗ₖ 1) (Bep ⊗ₖ 1) Bco Beo
noncomputable def Cfull : Matrix ι ι ℂ := blockDiag4 (Ccp ⊗ₖ 1) (Cep ⊗ₖ 1) Cco Ceo

theorem full_inv : Bfull * Cfull = 1 := by
  rw [Bfull, Cfull, blockDiag4_mul, kron_one_inv _ _ cp_invC, kron_one_inv _ _ ep_invC, co_invC,
    eo_invC, blockDiag4_one]

/-- Integer label `6q` of the `QT_all`-eigenvalue `q` on each global basis vector. -/
def LQ : ι → ℤ := Sum.elim (fun p => cpDQ p.1 / 2)
  (Sum.elim (fun p => epDQ p.1 / 2) (Sum.elim (fun i => coDQ i / 4) (fun i => eoDQ i / 2)))
/-- Integer label `3h` of the `HT_all`-eigenvalue `h` on each global basis vector. -/
def LH : ι → ℤ := Sum.elim (fun p => cpDH p.1 / 2)
  (Sum.elim (fun p => epDH p.1 / 2) (Sum.elim (fun i => coDH i / 4) (fun i => eoDH i / 2)))

theorem QT_cert : QT * Bfull = Bfull * diagonal (fun i => (1/6 : ℂ) * (LQ i : ℂ)) := by
  rw [QT_eq, Bfull, blockDiag4_mul, kron_one_cert _ _ _ cpQ_certC, kron_one_cert _ _ _ epQ_certC,
    coQ_certC, eoQ_certC, ← blockDiag4_mul, blockDiag4_diagonal]
  congr 2; funext i; rcases i with p | p | i | i <;> rfl

theorem HT_cert : HT * Bfull = Bfull * diagonal (fun i => (1/3 : ℂ) * (LH i : ℂ)) := by
  rw [HT_eq, Bfull, blockDiag4_mul, kron_one_cert _ _ _ cpH_certC, kron_one_cert _ _ _ epH_certC,
    coH_certC, eoH_certC, ← blockDiag4_mul, blockDiag4_diagonal]
  congr 2; funext i; rcases i with p | p | i | i <;> rfl

theorem Aall_cert :
    Aall * Bfull = Bfull * diagonal (fun i => (1/9 : ℂ) * ((LQ i + LH i : ℤ) : ℂ)) := by
  rw [Aall_eq, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, QT_cert, HT_cert,
    ← Matrix.mul_smul, ← Matrix.mul_smul, ← Matrix.mul_add]
  congr 1
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

/-! ### Main theorems -/

/-- **`[QT_all, HT_all] = 0`.** -/
theorem QT_HT_comm : QT * HT = HT * QT :=
  commute_of_cert _ _ _ _ full_inv _ _ QT_cert HT_cert

/-- **Six-layer census.** The eigenvalues of `A` are `1 - k/9` for `k ∈ {0,1,2,3,4,6}`
with multiplicities `20, 2, 39, 26, 106, 35` (summing to 228). -/
theorem census :
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (1 : ℂ) • 1))) = 20 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (8/9 : ℂ) • 1))) = 2 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (7/9 : ℂ) • 1))) = 39 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (2/3 : ℂ) • 1))) = 26 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (5/9 : ℂ) • 1))) = 106 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (1/3 : ℂ) • 1))) = 35 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 9 (1) (by norm_num)).trans
      (by decide)
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 8 (8/9) (by norm_num)).trans
      (by decide)
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 7 (7/9) (by norm_num)).trans
      (by decide)
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 6 (2/3) (by norm_num)).trans
      (by decide)
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 5 (5/9) (by norm_num)).trans
      (by decide)
  · exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 3 (1/3) (by norm_num)).trans
      (by decide)

/-- **The missing layer `k = 5`:** `4/9 = 1 - 5/9` is not an eigenvalue of `A`. -/
theorem missing_k5 : LinearMap.ker (toLin' (Aall - (4/9 : ℂ) • 1)) = ⊥ := by
  rw [← Submodule.finrank_eq_zero]
  exact (finrank_eig_int _ _ _ full_inv _ _ (by norm_num) Aall_cert 4 (4/9) (by norm_num)).trans
    (by decide)

/-- **Nine-sector joint spectrum of `(QT_all, HT_all)`** (Table C3): dimensions of the joint
eigenspaces `ker(QT_all - q) ∩ ker(HT_all - h)`; they sum to 228, so `ℂ^228` is their direct sum. -/
theorem joint_spectrum :
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (1 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1 : ℂ) • 1))) = 20 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (5/6 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1 : ℂ) • 1))) = 2 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (5/6 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (2/3 : ℂ) • 1))) = 39 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (1/2 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1 : ℂ) • 1))) = 26 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (1/3 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1 : ℂ) • 1))) = 1 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (1/2 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (2/3 : ℂ) • 1))) = 39 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (2/3 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1/3 : ℂ) • 1))) = 66 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (0 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1 : ℂ) • 1))) = 8 ∧
    finrank ℂ ↥(LinearMap.ker (toLin' (QT - (1/3 : ℂ) • 1)) ⊓
      LinearMap.ker (toLin' (HT - (1/3 : ℂ) • 1))) = 27 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      6 3 (1) (1) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      5 3 (5/6) (1) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      5 2 (5/6) (2/3) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      3 3 (1/2) (1) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      2 3 (1/3) (1) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      3 2 (1/2) (2/3) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      4 1 (2/3) (1/3) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      0 3 (0) (1) (by norm_num) (by norm_num)).trans (by decide)
  · exact (finrank_joint2_int _ _ _ _ full_inv _ _ _ _ (by norm_num) (by norm_num) QT_cert HT_cert
      2 1 (1/3) (1/3) (by norm_num) (by norm_num)).trans (by decide)

set_option maxRecDepth 20000 in
/-- **Spectrum of `A` is exactly `{1, 8/9, 7/9, 2/3, 5/9, 1/3}`**: any `r` with a nonzero
eigenvector is one of these. -/
theorem Aall_eigenvalues (r : ℂ) (hr : LinearMap.ker (toLin' (Aall - r • 1)) ≠ ⊥) :
    r = 1 ∨ r = 8/9 ∨ r = 7/9 ∨ r = 2/3 ∨ r = 5/9 ∨ r = 1/3 := by
  classical
  by_contra h
  simp only [not_or] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  apply hr
  rw [← Submodule.finrank_eq_zero]
  have := finrank_joint_eigenspace (fun _ : Unit => Aall) Bfull Cfull full_inv
    (fun _ i => (1/9 : ℂ) * ((LQ i + LH i : ℤ) : ℂ)) (fun _ => Aall_cert) (fun _ => r)
    (fun i => (1/9 : ℂ) * ((LQ i + LH i : ℤ) : ℂ) = r) (fun i => by simp)
  rw [iInf_const] at this
  rw [this, Fintype.card_eq_zero_iff]
  constructor
  rintro ⟨i, hi⟩
  have hl : ∀ i, LQ i + LH i = 9 ∨ LQ i + LH i = 8 ∨ LQ i + LH i = 7 ∨ LQ i + LH i = 6 ∨
      LQ i + LH i = 5 ∨ LQ i + LH i = 3 := by decide
  rcases hl i with e | e | e | e | e | e <;> rw [e] at hi <;> norm_num at hi <;> subst hi <;>
    norm_num at *

theorem X_sub_C_ninth (z : ℤ) (q : ℂ) (h : (1/9 : ℂ) * (z : ℂ) = q) :
    (X - C ((1/9 : ℂ) * (z : ℂ)) : ℂ[X]) = X - C q := by rw [h]

set_option maxRecDepth 20000 in
/-- **Characteristic polynomial of the 228-dimensional `A`.** -/
theorem Aall_charpoly : Aall.charpoly =
    (X - C 1) ^ 20 * ((X - C (8/9)) ^ 2 * ((X - C (7/9)) ^ 39 * ((X - C (2/3)) ^ 26 *
      ((X - C (5/9)) ^ 106 * (X - C (1/3)) ^ 35)))) := by
  rw [charpoly_of_cert _ _ _ full_inv _ Aall_cert]
  refine (prod_counts (fun i => LQ i + LH i) (fun z => X - C ((1/9 : ℂ) * (z : ℂ)))
    [(9, 20), (8, 2), (7, 39), (6, 26), (5, 106), (3, 35)] (by decide) (by decide)
    (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  rw [X_sub_C_ninth 9 1 (by norm_num), X_sub_C_ninth 8 (8/9) (by norm_num),
    X_sub_C_ninth 7 (7/9) (by norm_num), X_sub_C_ninth 6 (2/3) (by norm_num),
    X_sub_C_ninth 5 (5/9) (by norm_num), X_sub_C_ninth 3 (1/3) (by norm_num)]

end RubikSpectralCert
