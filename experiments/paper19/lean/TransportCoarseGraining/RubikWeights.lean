import Paper2.DirectGraph
import TransportCoarseGraining.Abstract

/-!
# Exact Rational Rubik Transport Matrix `W_{ij}`

Directly on the certified 228-dimensional Rubik projectors `Paper2.Q : Fin 9 → Matrix ι ι ℂ`
and the 18 face-turn generators `RubikSpectralCert.rho : Fin 18 → Matrix ι ι ℂ`, we define
the exact transport weight matrix
  `W i j = ∑ g : Fin 18, frobSq (Q j * rho g * Q i)`
and prove its exact closed-form rational values (both total and per-block `cp, ep, co, eo`),
symmetry `W i j = W j i`, row-sum conservation `∑ j, W i j = 18 * p9dim i`, and exact
support equivalence `i ≠ j → (W i j ≠ 0 ↔ DirectEdge i j)`.
-/

namespace TransportCoarseGraining
open Matrix RubikSpectralCert Paper2
open scoped BigOperators Kronecker ComplexConjugate

/-! ### The 9 Rubik QH projectors form an `OrthogonalProjectorFamily` -/

theorem rubikProjectors : OrthogonalProjectorFamily Paper2.Q where
  sum_eq_one := Paper2.Q_sum
  mul_self := Paper2.Q_mul_self
  mul_ne := fun h => Paper2.Q_mul_ne h
  isHermitian := Paper2.Q_isHermitian

/-! ### Block-diagonal and Kronecker squared Frobenius norms -/

theorem frobSq_blockDiag4
    (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ)
    (Y : Matrix (Fin 8) (Fin 8) ℂ)
    (Z : Matrix (Fin 12) (Fin 12) ℂ) :
    frobSq (blockDiag4 W X Y Z) = frobSq W + frobSq X + frobSq Y + frobSq Z := by
  simp [frobSq, Fintype.sum_sum_type, blockDiag4]
  ring

theorem frobSq_kronecker_one {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    frobSq (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ)) = (k : ℝ) * frobSq A := by
  simp only [frobSq, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]
  have hinner : ∀ r₁ c₁ : Fin m,
      ∑ r₂ : Fin k, ∑ c₂ : Fin k, ‖if r₂ = c₂ then A r₁ c₁ else 0‖ ^ 2 =
        (k : ℝ) * ‖A r₁ c₁‖ ^ 2 := by
    intro r₁ c₁
    have hrow : ∀ r₂ : Fin k,
        ∑ c₂ : Fin k, ‖if r₂ = c₂ then A r₁ c₁ else 0‖ ^ 2 = ‖A r₁ c₁‖ ^ 2 := by
      intro r₂
      rw [Finset.sum_eq_single r₂]
      · simp
      · intro c₂ _ hc; simp [Ne.symm hc]
      · intro h; exact absurd (Finset.mem_univ r₂) h
    simp only [hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  calc ∑ r₁ : Fin m, ∑ r₂ : Fin k, ∑ c₁ : Fin m, ∑ c₂ : Fin k,
          ‖if r₂ = c₂ then A r₁ c₁ else 0‖ ^ 2
      = ∑ r₁ : Fin m, ∑ c₁ : Fin m, ∑ r₂ : Fin k, ∑ c₂ : Fin k,
          ‖if r₂ = c₂ then A r₁ c₁ else 0‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_comm
    _ = ∑ r₁ : Fin m, ∑ c₁ : Fin m, (k : ℝ) * ‖A r₁ c₁‖ ^ 2 := by
          refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun c₁ _ => hinner r₁ c₁
    _ = (k : ℝ) * ∑ r₁ : Fin m, ∑ c₁ : Fin m, ‖A r₁ c₁‖ ^ 2 := by
          simp only [Finset.mul_sum]

/-! ### Eigenbasis trace formula for `frobSq (Q_j * U * Q_i)` -/

theorem frobSq_proj_mul_proj {n : Type*} [Fintype n] [DecidableEq n]
    {Qi Qj U : Matrix n n ℂ}
    (hiH : Qi.IsHermitian) (hjH : Qj.IsHermitian)
    (hiId : Qi * Qi = Qi) (hjId : Qj * Qj = Qj) :
    frobSq (Qj * U * Qi) = (Matrix.trace (Qj * U * Qi * Uᴴ)).re := by
  rw [frobSq_eq_trace_re]
  congr 1
  simp only [Matrix.conjTranspose_mul, hiH.eq, hjH.eq, Matrix.mul_assoc]
  have h1 : Qi * (Uᴴ * (Qj * (Qj * (U * Qi)))) = Qi * (Uᴴ * (Qj * (U * Qi))) := by
    rw [← Matrix.mul_assoc Qj Qj (U * Qi), hjId]
  rw [h1]
  have h2 : Matrix.trace (Qi * (Uᴴ * (Qj * (U * Qi)))) =
      Matrix.trace ((Qj * (U * Qi)) * (Qi * Uᴴ)) := by
    have hsplit : Qi * (Uᴴ * (Qj * (U * Qi))) = (Qi * Uᴴ) * (Qj * (U * Qi)) := by
      simp only [Matrix.mul_assoc]
    rw [hsplit, Matrix.trace_mul_comm]
  rw [h2]
  have h3 : (Qj * (U * Qi)) * (Qi * Uᴴ) = Qj * (U * (Qi * Uᴴ)) := by
    calc (Qj * (U * Qi)) * (Qi * Uᴴ)
        = Qj * (U * ((Qi * Qi) * Uᴴ)) := by simp only [Matrix.mul_assoc]
      _ = Qj * (U * (Qi * Uᴴ)) := by rw [hiId]
  rw [h3]

theorem trace_blockProj_sandwich {n : Type*} [Fintype n] [DecidableEq n]
    (B C U V : Matrix n n ℂ) (mj mi : n → ℂ) :
    Matrix.trace (blockProj B C mj * U * blockProj B C mi * V) =
      ∑ a : n, ∑ b : n, mj a * mi b * (C * U * B) a b * (C * V * B) b a := by
  have hcyc : Matrix.trace (blockProj B C mj * U * blockProj B C mi * V) =
      Matrix.trace (diagonal mj * (C * U * B) * diagonal mi * (C * V * B)) := by
    simp only [blockProj]
    have hl : B * diagonal mj * C * U * (B * diagonal mi * C) * V =
        B * (diagonal mj * (C * U * B) * diagonal mi * (C * V)) := by
      simp only [Matrix.mul_assoc]
    rw [hl, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc, Matrix.trace]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, diagonal_apply, ite_mul, zero_mul,
    mul_ite, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  refine Finset.sum_congr rfl fun b _ => ?_
  ring

/-! ### Small-block Hermiticity and idempotence (extracted from `Paper2.Q`) -/

private theorem kron_one_eq_iff {m k : ℕ} [NeZero k] (A B : Matrix (Fin m) (Fin m) ℂ) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ↔ A = B := by
  constructor
  · intro h; ext i j
    have h0 := congrFun (congrFun h (i, (0 : Fin k))) (j, (0 : Fin k))
    simpa [kroneckerMap_apply] using h0
  · rintro rfl; rfl

private theorem blockDiag4_inj
    {W₁ W₂ : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ}
    {X₁ X₂ : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ}
    {Y₁ Y₂ : Matrix (Fin 8) (Fin 8) ℂ}
    {Z₁ Z₂ : Matrix (Fin 12) (Fin 12) ℂ}
    (h : blockDiag4 W₁ X₁ Y₁ Z₁ = blockDiag4 W₂ X₂ Y₂ Z₂) :
    W₁ = W₂ ∧ X₁ = X₂ ∧ Y₁ = Y₂ ∧ Z₁ = Z₂ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
  · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j))
  · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inr (Sum.inl i)))) (Sum.inr (Sum.inr (Sum.inl j)))
  · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inr (Sum.inr i)))) (Sum.inr (Sum.inr (Sum.inr j)))

private theorem kron_one_conjTranspose {m k : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    (A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ))ᴴ = Aᴴ ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp only [Matrix.conjTranspose_apply, kroneckerMap_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, eq_comm]
  by_cases h : i₂ = j₂ <;> simp [h]

theorem Qcp_isHermitian (s : Fin 9) : (Qcp s).IsHermitian := by
  have h := (Paper2.Q_isHermitian s).eq
  rw [Q, blockDiag4_conjTranspose, kron_one_conjTranspose, kron_one_conjTranspose] at h
  exact (kron_one_eq_iff _ _).mp (blockDiag4_inj h).1

theorem Qep_isHermitian (s : Fin 9) : (Qep s).IsHermitian := by
  have h := (Paper2.Q_isHermitian s).eq
  rw [Q, blockDiag4_conjTranspose, kron_one_conjTranspose, kron_one_conjTranspose] at h
  exact (kron_one_eq_iff _ _).mp (blockDiag4_inj h).2.1

theorem Qco_isHermitian (s : Fin 9) : (Qco s).IsHermitian := by
  have h := (Paper2.Q_isHermitian s).eq
  rw [Q, blockDiag4_conjTranspose] at h
  exact (blockDiag4_inj h).2.2.1

theorem Qeo_isHermitian (s : Fin 9) : (Qeo s).IsHermitian := by
  have h := (Paper2.Q_isHermitian s).eq
  rw [Q, blockDiag4_conjTranspose] at h
  exact (blockDiag4_inj h).2.2.2

theorem Qcp_mul_self (s : Fin 9) : Qcp s * Qcp s = Qcp s := by
  have h := Paper2.Q_mul_self s
  simp only [Q, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one] at h
  exact (kron_one_eq_iff _ _).mp (blockDiag4_inj h).1

theorem Qep_mul_self (s : Fin 9) : Qep s * Qep s = Qep s := by
  have h := Paper2.Q_mul_self s
  simp only [Q, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one] at h
  exact (kron_one_eq_iff _ _).mp (blockDiag4_inj h).2.1

theorem Qco_mul_self (s : Fin 9) : Qco s * Qco s = Qco s := by
  have h := Paper2.Q_mul_self s
  simp only [Q, blockDiag4_mul] at h
  exact (blockDiag4_inj h).2.2.1

theorem Qeo_mul_self (s : Fin 9) : Qeo s * Qeo s = Qeo s := by
  have h := Paper2.Q_mul_self s
  simp only [Q, blockDiag4_mul] at h
  exact (blockDiag4_inj h).2.2.2

/-! ### Exact eigenbasis generator-pair matrices `Mcp, Mep, Meo, Mco` -/

def sum18 {α : Type} [Add α] (f : Fin 18 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 +
  f 9 + f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17

private theorem sum18_eq_sum {α : Type} [AddCommMonoid α] (f : Fin 18 → α) :
    sum18 f = ∑ g : Fin 18, f g := by
  simp [sum18, Fin.sum_univ_succ, add_assoc]

def Mcp : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => sum18 fun g => cpConj g a b * cpConj (inverseMoveIndex g) b a

def Mep : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun a b => sum18 fun g => epConj g a b * epConj (inverseMoveIndex g) b a

def Meo : Matrix (Fin 12) (Fin 12) ℤ :=
  Matrix.of fun a b => sum18 fun g => eoConj g a b * eoConj (inverseMoveIndex g) b a

def Mco : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of fun a b => sum18 fun g => (coConj g a b * coConj (inverseMoveIndex g) b a).re

def McpLit : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1152, 0, 0, 0, 0, 0, 0, 0;
     0, 384, 128, 128, 320, 96, 96, 0;
     0, 128, 384, 128, 96, 320, 96, 0;
     0, 128, 128, 384, 96, 96, 320, 0;
     0, 320, 96, 96, 128, 128, 128, 256;
     0, 96, 320, 96, 128, 128, 128, 256;
     0, 96, 96, 320, 128, 128, 128, 256;
     0, 0, 0, 0, 256, 256, 256, 384]

def MepLit : Matrix (Fin 12) (Fin 12) ℤ :=
  !![10368, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0;
     0, 6336, 216, 360, 720, 720, 864, 0, 0, 648, 216, 288;
     0, 216, 6480, 216, 864, 864, 576, 0, 0, 216, 720, 216;
     0, 360, 216, 6336, 720, 720, 864, 0, 0, 288, 216, 648;
     0, 720, 864, 720, 4608, 576, 576, 0, 0, 720, 864, 720;
     0, 720, 864, 720, 576, 4608, 576, 0, 0, 720, 864, 720;
     0, 864, 576, 864, 576, 576, 4608, 0, 0, 864, 576, 864;
     0, 0, 0, 0, 0, 0, 0, 6336, 576, 576, 2304, 576;
     0, 0, 0, 0, 0, 0, 0, 576, 6336, 1728, 0, 1728;
     0, 648, 216, 288, 720, 720, 864, 576, 1728, 3456, 216, 936;
     0, 216, 720, 216, 864, 864, 576, 2304, 0, 216, 4176, 216;
     0, 288, 216, 648, 720, 720, 864, 576, 1728, 936, 216, 3456]

def MeoLit : Matrix (Fin 12) (Fin 12) ℤ :=
  !![8384, 64, 0, 0, 0, 0, 0, 0, 576, 0, 576, 768;
     64, 8384, 0, 0, 0, 0, 0, 0, 192, 768, 192, 768;
     0, 0, 6336, 216, 360, 720, 720, 864, 648, 216, 288, 0;
     0, 0, 216, 6480, 216, 864, 864, 576, 216, 720, 216, 0;
     0, 0, 360, 216, 6336, 720, 720, 864, 288, 216, 648, 0;
     0, 0, 720, 864, 720, 4608, 576, 576, 720, 864, 720, 0;
     0, 0, 720, 864, 720, 576, 4608, 576, 720, 864, 720, 0;
     0, 0, 864, 576, 864, 576, 576, 4608, 864, 576, 864, 0;
     576, 192, 648, 216, 288, 720, 720, 864, 3456, 216, 936, 1536;
     0, 768, 216, 720, 216, 864, 864, 576, 216, 4176, 216, 1536;
     576, 192, 288, 216, 648, 720, 720, 864, 936, 216, 3456, 1536;
     768, 768, 0, 0, 0, 0, 0, 0, 1536, 1536, 1536, 4224]

def McoLit : Matrix (Fin 8) (Fin 8) ℤ :=
  !![44544, 22016, -1024, 0, 0, 512, 1536, 6144;
     22016, 21504, 22016, 0, 0, 1536, 5120, 1536;
     -1024, 22016, 44544, 0, 0, 6144, 1536, 512;
     0, 0, 0, 36864, 12288, 8192, 8192, 8192;
     0, 0, 0, 12288, 36864, 8192, 8192, 8192;
     512, 1536, 6144, 8192, 8192, 28160, 22016, -1024;
     1536, 5120, 1536, 8192, 8192, 22016, 5120, 22016;
     6144, 1536, 512, 8192, 8192, -1024, 22016, 28160]

theorem Mcp_eq_lit : Mcp = McpLit := by decide
theorem Mep_eq_lit : Mep = MepLit := by decide
theorem Meo_eq_lit : Meo = MeoLit := by decide
theorem Mco_eq_lit : Mco = McoLit := by decide

/-! ### Exact entry formulas for `C_b * U_b g * B_b` -/

private theorem permMat_mul_eq_w {n : ℕ}
    (C B : Matrix (Fin n) (Fin n) ℂ) (π : Fin n → Fin n) (a b : Fin n) :
    (C * (permMat π : Matrix (Fin n) (Fin n) ℂ) * B) a b = ∑ k : Fin n, C a (π k) * B k b := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private theorem Ccp_mul_perm_mul_Bcp (g : Fin 18) (a b : Fin 8) :
    (Ccp * (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ) * Bcp) a b =
      ((cpK : ℂ))⁻¹ * (cpConj g a b : ℂ) := by
  rw [permMat_mul_eq_w, (move_eq_repo g).1]
  have hsum : sum8 (fun k => cpC a (Repo.cp g k) * cpB k b) =
      ∑ k : Fin 8, cpC a (Repo.cp g k) * cpB k b := by
    simp [sum8, Fin.sum_univ_eight]
  simp only [Ccp, Bcp, cpConj, hsum, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]

private theorem Cep_mul_perm_mul_Bep (g : Fin 18) (a b : Fin 12) :
    (Cep * (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ) * Bep) a b =
      ((epK : ℂ))⁻¹ * (epConj g a b : ℂ) := by
  rw [permMat_mul_eq_w, (move_eq_repo g).2.2.1]
  have hsum : sum12 (fun k => epC a (Repo.ep g k) * epB k b) =
      ∑ k : Fin 12, epC a (Repo.ep g k) * epB k b := by
    simp [sum12, Fin.sum_univ_succ, add_assoc]
  simp only [Cep, Bep, epConj, hsum, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]

private theorem Ceo_mul_eoMat_mul_Beo (g : Fin 18) (a b : Fin 12) :
    (Ceo * (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) * Beo) a b =
      ((eoK : ℂ))⁻¹ * (eoConj g a b : ℂ) := by
  have hmul : (Ceo * (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) * Beo) a b =
      ∑ k : Fin 12, Ceo a ((move g).ep k) *
        (if (move g).eo k = 0 then (1 : ℂ) else -1) * Beo k b := by
    simp only [Matrix.mul_apply, eoMat, Matrix.of_apply]
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul, (move_eq_repo g).2.2.1, (move_eq_repo g).2.2.2]
  have hsum : sum12 (fun k => (if Repo.eo g k = 0 then (1 : ℤ) else -1) * eoC a (Repo.ep g k) * eoB k b) =
      ∑ k : Fin 12, (if Repo.eo g k = 0 then (1 : ℤ) else -1) * eoC a (Repo.ep g k) * eoB k b := by
    simp [sum12, Fin.sum_univ_succ, add_assoc]
  simp only [Ceo, Beo, eoConj, hsum, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
    smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> push_cast <;> ring

private theorem Cco_mul_coMat_mul_Bco (g : Fin 18) (a b : Fin 8) :
    (Cco * coMat (move g) * Bco) a b =
      ((2 : ℂ) * (coK : ℂ))⁻¹ * toC (coConj g a b) := by
  have hmul : (Cco * coMat (move g) * Bco) a b =
      ∑ k : Fin 8, Cco a ((move g).cp k) * ω ^ ((move g).co k).val * Bco k b := by
    simp only [Matrix.mul_apply, coMat, Matrix.of_apply]
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hmul, (move_eq_repo g).1, (move_eq_repo g).2.1]
  have hsum : sum8 (fun k => coC a (Repo.cp g k) * twoOmegaPow (Repo.co g k) * coB k b) =
      ∑ k : Fin 8, coC a (Repo.cp g k) * twoOmegaPow (Repo.co g k) * coB k b := by
    simp [sum8, Fin.sum_univ_eight]
  simp only [Cco, Bco, coConj, hsum, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htwo : toC (twoOmegaPow (Repo.co g k)) = 2 * ω ^ (Repo.co g k).val :=
    toC_twoOmegaPow (Repo.co g k)
  rw [htwo]
  ring

/-! ### Exact per-block and total transport weights `W_cp, W_ep, W_co, W_eo, W` -/

noncomputable def Wcp (i j : Fin 9) : ℝ :=
  ∑ g : Fin 18, (8 : ℝ) * frobSq (Qcp j * permMat (move g).cp * Qcp i)

noncomputable def Wep (i j : Fin 9) : ℝ :=
  ∑ g : Fin 18, (12 : ℝ) * frobSq (Qep j * permMat (move g).ep * Qep i)

noncomputable def Wco (i j : Fin 9) : ℝ :=
  ∑ g : Fin 18, frobSq (Qco j * coMat (move g) * Qco i)

noncomputable def Weo (i j : Fin 9) : ℝ :=
  ∑ g : Fin 18, frobSq (Qeo j * eoMat (move g) * Qeo i)

/-- Exact Rubik transport weight matrix `W_{ij} = ∑_{g ∈ S} ‖Q_j ρ(g) Q_i‖_F²`. -/
noncomputable def W (i j : Fin 9) : ℝ :=
  ∑ g : Fin 18, frobSq (Paper2.Q j * rho g * Paper2.Q i)

theorem W_eq_sum_blocks (i j : Fin 9) :
    W i j = Wcp i j + Wep i j + Wco i j + Weo i j := by
  simp only [W, Wcp, Wep, Wco, Weo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Paper2.Q_mul_rho_mul_Q, frobSq_blockDiag4, frobSq_kronecker_one, frobSq_kronecker_one]
  norm_num

/-! ### Reduction of each block weight to exact integer sums -/

def wCpInt (i j : Fin 9) : ℤ :=
  ∑ a : Fin 8, ∑ b : Fin 8, maskCp j a * maskCp i b * McpLit a b

def wEpInt (i j : Fin 9) : ℤ :=
  ∑ a : Fin 12, ∑ b : Fin 12, maskEp j a * maskEp i b * MepLit a b

def wEoInt (i j : Fin 9) : ℤ :=
  ∑ a : Fin 12, ∑ b : Fin 12, maskEo j a * maskEo i b * MeoLit a b

def wCoInt (i j : Fin 9) : ℤ :=
  ∑ a : Fin 8, ∑ b : Fin 8, (maskCo j a).re * (maskCo i b).re * McoLit a b

private theorem toC_re (z : ℤ√(-3)) : (toC z).re = (z.re : ℝ) := by
  rcases z with ⟨a, b⟩
  simp [toC_apply]

private theorem zsqrtd_re_sum {α : Type*} (s : Finset α) (f : α → ℤ√(-3)) :
    (∑ x ∈ s, f x).re = ∑ x ∈ s, (f x).re := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem Wcp_eq_int (i j : Fin 9) : Wcp i j = ((wCpInt i j : ℝ) / 8) := by
  have hterm : ∀ g : Fin 18,
      frobSq (Qcp j * permMat (move g).cp * Qcp i) =
        ((∑ a : Fin 8, ∑ b : Fin 8,
            maskCp j a * maskCp i b * (cpConj g a b * cpConj (inverseMoveIndex g) b a) : ℤ) : ℝ) / 64 := by
    intro g
    rw [frobSq_proj_mul_proj (Qcp_isHermitian i) (Qcp_isHermitian j) (Qcp_mul_self i) (Qcp_mul_self j)]
    have hinv := (move_inverse g).1
    have hconj : (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ)ᴴ =
        permMat (move (inverseMoveIndex g)).cp :=
      permMat_conjTranspose _ _ (fun k => (hinv k).1) (fun k => (hinv k).2)
    rw [hconj, Qcp, Qcp, trace_blockProj_sandwich]
    simp_rw [Ccp_mul_perm_mul_Bcp]
    have hrew : (∑ a : Fin 8, ∑ b : Fin 8,
          ((maskCp j a : ℤ) : ℂ) * ((maskCp i b : ℤ) : ℂ) *
            (((cpK : ℂ))⁻¹ * (cpConj g a b : ℂ)) *
            (((cpK : ℂ))⁻¹ * (cpConj (inverseMoveIndex g) b a : ℂ))) =
        (((∑ a : Fin 8, ∑ b : Fin 8,
            maskCp j a * maskCp i b * (cpConj g a b * cpConj (inverseMoveIndex g) b a) : ℤ) : ℂ)) / 64 := by
      simp only [cpK, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hrew]
    have hre : ∀ z : ℤ, ((z : ℂ) / 64).re = (z : ℝ) / 64 := fun z => by
      have : (z : ℂ) / 64 = (((z : ℝ) / 64 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    exact hre _
  simp only [Wcp, hterm, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum]
  have hsum : (∑ g : Fin 18, ∑ a : Fin 8, ∑ b : Fin 8,
        maskCp j a * maskCp i b * (cpConj g a b * cpConj (inverseMoveIndex g) b a)) = wCpInt i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← sum18_eq_sum]
    change maskCp j a * maskCp i b * Mcp a b = maskCp j a * maskCp i b * McpLit a b
    rw [Mcp_eq_lit]
  rw [hsum]
  ring

theorem Wep_eq_int (i j : Fin 9) : Wep i j = ((wEpInt i j : ℝ) / 48) := by
  have hterm : ∀ g : Fin 18,
      frobSq (Qep j * permMat (move g).ep * Qep i) =
        ((∑ a : Fin 12, ∑ b : Fin 12,
            maskEp j a * maskEp i b * (epConj g a b * epConj (inverseMoveIndex g) b a) : ℤ) : ℝ) / 576 := by
    intro g
    rw [frobSq_proj_mul_proj (Qep_isHermitian i) (Qep_isHermitian j) (Qep_mul_self i) (Qep_mul_self j)]
    have hinv := (move_inverse g).2.2.1
    have hconj : (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ)ᴴ =
        permMat (move (inverseMoveIndex g)).ep :=
      permMat_conjTranspose _ _ (fun k => (hinv k).1) (fun k => (hinv k).2)
    rw [hconj, Qep, Qep, trace_blockProj_sandwich]
    simp_rw [Cep_mul_perm_mul_Bep]
    have hrew : (∑ a : Fin 12, ∑ b : Fin 12,
          ((maskEp j a : ℤ) : ℂ) * ((maskEp i b : ℤ) : ℂ) *
            (((epK : ℂ))⁻¹ * (epConj g a b : ℂ)) *
            (((epK : ℂ))⁻¹ * (epConj (inverseMoveIndex g) b a : ℂ))) =
        (((∑ a : Fin 12, ∑ b : Fin 12,
            maskEp j a * maskEp i b * (epConj g a b * epConj (inverseMoveIndex g) b a) : ℤ) : ℂ)) / 576 := by
      simp only [epK, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hrew]
    have hre : ∀ z : ℤ, ((z : ℂ) / 576).re = (z : ℝ) / 576 := fun z => by
      have : (z : ℂ) / 576 = (((z : ℝ) / 576 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    exact hre _
  simp only [Wep, hterm, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum]
  have hsum : (∑ g : Fin 18, ∑ a : Fin 12, ∑ b : Fin 12,
        maskEp j a * maskEp i b * (epConj g a b * epConj (inverseMoveIndex g) b a)) = wEpInt i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← sum18_eq_sum]
    change maskEp j a * maskEp i b * Mep a b = maskEp j a * maskEp i b * MepLit a b
    rw [Mep_eq_lit]
  rw [hsum]
  ring

theorem Weo_eq_int (i j : Fin 9) : Weo i j = ((wEoInt i j : ℝ) / 576) := by
  have hterm : ∀ g : Fin 18,
      frobSq (Qeo j * eoMat (move g) * Qeo i) =
        ((∑ a : Fin 12, ∑ b : Fin 12,
            maskEo j a * maskEo i b * (eoConj g a b * eoConj (inverseMoveIndex g) b a) : ℤ) : ℝ) / 576 := by
    intro g
    rw [frobSq_proj_mul_proj (Qeo_isHermitian i) (Qeo_isHermitian j) (Qeo_mul_self i) (Qeo_mul_self j)]
    rw [eoMat_conjTranspose, Qeo, Qeo, trace_blockProj_sandwich]
    simp_rw [Ceo_mul_eoMat_mul_Beo]
    have hrew : (∑ a : Fin 12, ∑ b : Fin 12,
          ((maskEo j a : ℤ) : ℂ) * ((maskEo i b : ℤ) : ℂ) *
            (((eoK : ℂ))⁻¹ * (eoConj g a b : ℂ)) *
            (((eoK : ℂ))⁻¹ * (eoConj (inverseMoveIndex g) b a : ℂ))) =
        (((∑ a : Fin 12, ∑ b : Fin 12,
            maskEo j a * maskEo i b * (eoConj g a b * eoConj (inverseMoveIndex g) b a) : ℤ) : ℂ)) / 576 := by
      simp only [eoK, Int.cast_sum, Int.cast_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hrew]
    have hre : ∀ z : ℤ, ((z : ℂ) / 576).re = (z : ℝ) / 576 := fun z => by
      have : (z : ℂ) / 576 = (((z : ℝ) / 576 : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.ofReal_re]
    exact hre _
  simp only [Weo, hterm, ← Finset.sum_div, ← Int.cast_sum]
  have hsum : (∑ g : Fin 18, ∑ a : Fin 12, ∑ b : Fin 12,
        maskEo j a * maskEo i b * (eoConj g a b * eoConj (inverseMoveIndex g) b a)) = wEoInt i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← sum18_eq_sum]
    change maskEo j a * maskEo i b * Meo a b = maskEo j a * maskEo i b * MeoLit a b
    rw [Meo_eq_lit]
  rw [hsum]

theorem Wco_eq_int (i j : Fin 9) : Wco i j = ((wCoInt i j : ℝ) / 4096) := by
  have hmask_im : ∀ s : Fin 9, ∀ a : Fin 8, (maskCo s a).im = 0 := by decide
  have hterm : ∀ g : Fin 18,
      frobSq (Qco j * coMat (move g) * Qco i) =
        ((∑ a : Fin 8, ∑ b : Fin 8,
            (maskCo j a).re * (maskCo i b).re *
              (coConj g a b * coConj (inverseMoveIndex g) b a).re : ℤ) : ℝ) / 4096 := by
    intro g
    rw [frobSq_proj_mul_proj (Qco_isHermitian i) (Qco_isHermitian j) (Qco_mul_self i) (Qco_mul_self j)]
    rw [coMat_conjTranspose, Qco, Qco, trace_blockProj_sandwich]
    simp_rw [Cco_mul_coMat_mul_Bco]
    have hrew : (∑ a : Fin 8, ∑ b : Fin 8,
          toC (maskCo j a) * toC (maskCo i b) *
            (((2 : ℂ) * (coK : ℂ))⁻¹ * toC (coConj g a b)) *
            (((2 : ℂ) * (coK : ℂ))⁻¹ * toC (coConj (inverseMoveIndex g) b a))) =
        toC (∑ a : Fin 8, ∑ b : Fin 8,
            maskCo j a * maskCo i b * (coConj g a b * coConj (inverseMoveIndex g) b a)) / 4096 := by
      simp only [coK, map_sum, map_mul, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hrew]
    have hdiv_re : ∀ z : ℂ, (z / (4096 : ℂ)).re = z.re / 4096 := fun z => by
      have : (4096 : ℂ) = ((4096 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.div_ofReal_re]
    rw [hdiv_re, toC_re]
    congr 1
    norm_cast
    simp only [zsqrtd_re_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have hj0 := hmask_im j a
    have hi0 := hmask_im i b
    generalize maskCo j a = x at hj0 ⊢
    generalize maskCo i b = y at hi0 ⊢
    generalize coConj g a b * coConj (inverseMoveIndex g) b a = z
    rcases x with ⟨aj, bj⟩
    rcases y with ⟨ai, bi⟩
    rcases z with ⟨cr, ci⟩
    cases hj0; cases hi0
    change (aj * ai + (-3) * 0 * 0) * cr + (-3) * (aj * 0 + 0 * ai) * ci = aj * ai * cr
    ring
  simp only [Wco, hterm, ← Finset.sum_div, ← Int.cast_sum]
  have hsum : (∑ g : Fin 18, ∑ a : Fin 8, ∑ b : Fin 8,
        (maskCo j a).re * (maskCo i b).re *
          (coConj g a b * coConj (inverseMoveIndex g) b a).re) = wCoInt i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.mul_sum, ← sum18_eq_sum]
    change (maskCo j a).re * (maskCo i b).re * Mco a b = (maskCo j a).re * (maskCo i b).re * McoLit a b
    rw [Mco_eq_lit]
  rw [hsum]

/-! ### Exact closed-form rational matrix `exactW3 / 3` -/

/-- Exact table of `3 * W_{ij}` (all entries are nonnegative integers). -/
def exactW3 : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1080, 0,    0,    0,    0,    0,    0,    0,    0;
     0,    88,   0,    0,    8,    12,   0,    0,    0;
     0,    0,    1404, 0,    0,    234,  468,  0,    0;
     0,    0,    0,    936,  0,    432,  0,    0,    36;
     0,    8,    0,    0,    22,   24,   0,    0,    0;
     0,    12,   234,  432,  24,   936,  468,  0,    0;
     0,    0,    468,  0,    0,    468,  2034, 0,    594;
     0,    0,    0,    0,    0,    0,    0,    144,  288;
     0,    0,    0,    36,   0,    0,    594,  288,  540]

/-- Exact rational transport weight `W_{ij} ∈ ℚ`. -/
def exactW (i j : Fin 9) : ℚ := (exactW3 i j : ℚ) / 3

private theorem combined_int_eq_exactW3 :
    ∀ i j : Fin 9,
      4608 * wCpInt i j + 768 * wEpInt i j + 9 * wCoInt i j + 64 * wEoInt i j =
        12288 * (exactW3 i j : ℤ) := by
  decide

/-- **Exact Closed-Form Transport Weight Theorem:**
Every entry of `W_{ij} = ∑_{g ∈ S} ‖Q_j ρ(g) Q_i‖_F²` equals `(exactW i j : ℝ)`. -/
theorem W_eq_exact (i j : Fin 9) : W i j = (exactW i j : ℝ) := by
  rw [W_eq_sum_blocks, Wcp_eq_int, Wep_eq_int, Wco_eq_int, Weo_eq_int]
  have hZ : (4608 * wCpInt i j + 768 * wEpInt i j + 9 * wCoInt i j + 64 * wEoInt i j : ℝ) =
      (12288 * (exactW3 i j : ℤ) : ℝ) := by
    exact_mod_cast combined_int_eq_exactW3 i j
  simp only [exactW, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat]
  linarith

theorem W_symm (i j : Fin 9) : W i j = W j i := by
  rw [W_eq_exact, W_eq_exact]
  have h : exactW3 = exactW3ᵀ := by decide
  have hij := congrFun (congrFun h i) j; simp [exactW, hij]

theorem W_nonneg (i j : Fin 9) : 0 ≤ W i j := by
  exact Finset.sum_nonneg fun _ _ => frobSq_nonneg _

theorem W_row_sum (i : Fin 9) : ∑ j : Fin 9, W i j = 18 * (p9dim i : ℝ) := by
  simp_rw [W_eq_exact, exactW, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat, ← Finset.sum_div,
    ← Int.cast_sum]
  have h : ∀ i : Fin 9, ∑ j : Fin 9, exactW3 i j = 54 * (p9dim i : ℤ) := by decide
  rw [h i]
  push_cast
  ring

theorem W_total_sum : ∑ i : Fin 9, ∑ j : Fin 9, W i j = 4104 := by
  simp_rw [W_row_sum, ← Finset.mul_sum, ← Nat.cast_sum]
  have h : ∑ i : Fin 9, p9dim i = 228 := by decide
  rw [h]
  norm_num

/-- **Exact Support Equivalence:** For `i ≠ j`, `W_{ij} ≠ 0 ↔ DirectEdge i j`. -/
theorem W_ne_zero_iff_directEdge {i j : Fin 9} (hij : i ≠ j) :
    W i j ≠ 0 ↔ DirectEdge i j := by
  rw [W_eq_exact, directEdge_iff_anyBlockEdge]
  have h1 : (exactW i j : ℝ) ≠ 0 ↔ exactW3 i j ≠ 0 := by
    simp [exactW]
  rw [h1]
  rw [anyBlockEdge_symm_canonical]
  have h2 : ∀ i j : Fin 9, i ≠ j →
      (decide (exactW3 i j ≠ 0) = (isCanonicalEdge i j || isCanonicalEdge j i)) := by decide
  have h2' := h2 i j hij; simp [← h2']

/-- Headline certification of the 10 exact off-diagonal transport weights (all 9 integers + `8/3`). -/
theorem exact_10_edge_weights :
    W 1 4 = 8 / 3 ∧ W 1 5 = 4 ∧ W 2 5 = 78 ∧ W 2 6 = 156 ∧ W 3 5 = 144 ∧
    W 3 8 = 12 ∧ W 4 5 = 8 ∧ W 5 6 = 156 ∧ W 6 8 = 198 ∧ W 7 8 = 96 := by
  simp only [W_eq_exact, exactW, exactW3, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Headline certification of the 9 exact diagonal transport weights `W_{ii}`. -/
theorem exact_9_diagonal_weights :
    W 0 0 = 360 ∧ W 1 1 = 88 / 3 ∧ W 2 2 = 468 ∧ W 3 3 = 312 ∧ W 4 4 = 22 / 3 ∧
    W 5 5 = 312 ∧ W 6 6 = 678 ∧ W 7 7 = 48 ∧ W 8 8 = 180 := by
  simp only [W_eq_exact, exactW, exactW3, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- Exact per-block breakdown of the 10 edges (`cp, ep, co, eo`). -/
theorem exact_edge_block_weights :
    (Weo 1 4 = 8 / 3 ∧ Weo 1 5 = 4 ∧ Wep 2 5 = 72 ∧ Weo 2 5 = 6 ∧
     Wep 2 6 = 144 ∧ Weo 2 6 = 12 ∧ Wep 3 5 = 144 ∧ Wco 3 8 = 12 ∧
     Weo 4 5 = 8 ∧ Wep 5 6 = 144 ∧ Weo 5 6 = 12 ∧ Wcp 6 8 = 192 ∧
     Wco 6 8 = 6 ∧ Wcp 7 8 = 96) := by
  have h :
      wEoInt 1 4 = 1536 ∧ wEoInt 1 5 = 2304 ∧ wEpInt 2 5 = 3456 ∧ wEoInt 2 5 = 3456 ∧
      wEpInt 2 6 = 6912 ∧ wEoInt 2 6 = 6912 ∧ wEpInt 3 5 = 6912 ∧ wCoInt 3 8 = 49152 ∧
      wEoInt 4 5 = 4608 ∧ wEpInt 5 6 = 6912 ∧ wEoInt 5 6 = 6912 ∧ wCpInt 6 8 = 1536 ∧
      wCoInt 6 8 = 24576 ∧ wCpInt 7 8 = 768 := by decide
  simp only [Wcp_eq_int, Wep_eq_int, Wco_eq_int, Weo_eq_int,
    h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.2.2.2.2.2.2.2.2.2.2.2.2.2]
  norm_num

end TransportCoarseGraining
