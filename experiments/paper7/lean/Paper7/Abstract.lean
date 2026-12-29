import Mathlib
import Paper3.Abstract
import Paper3.LinearMapKernel

set_option linter.unusedSectionVars false

/-!
# Paper VII v3.0 companion, part 1: Abstract incidence geometry theorems

Formalizes Track A of Paper VII (*Incidence Geometry of Projected Operator
Composition*, v3.0):

* **Theorem 3.1**: Image--Kernel Criterion (via `Paper3.linearMap_comp_eq_zero_iff_range_le_ker`).
* **Theorem 4.1, 4.2 & Corollary 4.3, 4.4**: Rank-stratified dimension and codimension
  arithmetic on `ℕ`, including the square-block minimum `⌈3d²/4⌉`. These declarations
  check the displayed natural-number identities. They do not construct the algebraic
  varieties `I_r` or `I_{r,s}`, and they do not prove that the geometric dimensions of
  those varieties equal `dimIr` or `dimIrs`.
* **Theorem 5.1**: Left and right rank protection (kernel/image and `finrank` forms).
* **Theorem 6.2, 6.3, 6.4 & Corollary 6.5**: Carrier product decomposition, disjoint-carrier
  vanishing, structured carrier-rank dimension/codimension sums, diagonal-ambient
  codimension `d`, and the complementary-support pullback codimension-0 counterexample.
  The structured dimension formulae are likewise arithmetic identities on the declared
  natural-number expressions.
* **Proposition 7.1**: Unitary conjugation covariance of routed products, vanishing,
  and squared Frobenius norms.
* **Endogenous / Cross-Frame Layer** (incorporated from `incidence_profiles/`):
  Projection overlap mass law (row/column marginals, nonnegativity, unitary invariance),
  refinement aggregation, and the 2×2 converse counterexample.
* **Five Exact Integer Worked Examples** realizing all five rank-protection audit classes.
-/

namespace Paper7
open Matrix Module Paper3
open scoped BigOperators ComplexConjugate

/-! ### Theorem 3.1: Image--Kernel Criterion -/

/-- **Theorem 3.1** (Image--Kernel Criterion for matrices): `A * B = 0` iff
`im(B) ⊆ ker(A)`. -/
theorem image_kernel_criterion {R : Type*} [CommSemiring R]
    {m n p : Type*} [Fintype m] [Fintype n] [Fintype p] [DecidableEq n] [DecidableEq p]
    (A : Matrix m n R) (B : Matrix n p R) :
    A * B = 0 ↔ LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [← Paper3.linearMap_comp_eq_zero_iff_range_le_ker]
  rw [← Matrix.mulVecLin_mul]
  constructor
  · intro h; simp [h]
  · intro h
    ext i j
    have hv := congrFun (LinearMap.congr_fun h (Pi.single j 1)) i
    simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single, Matrix.mul_apply, Matrix.mulVec, dotProduct] using hv

/-! ### Theorems 4.1–4.2 and Corollaries 4.3–4.4: Rank-Stratified Dimension Arithmetic -/

/-- Dimension of the fixed-`A`-rank incidence stratum `I_r`. -/
def dimIr (m n p r : ℕ) : ℕ := r * (m + n - r) + p * (n - r)

/-- Codimension of `I_r` inside `Mat_{m×n} × Mat_{n×p}`. -/
def codimIr (m n p r : ℕ) : ℕ := (m - r) * (n - r) + p * r

/-- **Theorem 4.1**: `dim I_r + codim I_r = m*n + n*p` for `r ≤ m` and `r ≤ n`. -/
theorem dim_add_codim_I_r {m n p r : ℕ} (hrm : r ≤ m) (hrn : r ≤ n) :
    dimIr m n p r + codimIr m n p r = m * n + n * p := by
  unfold dimIr codimIr
  zify [hrm, hrn, show r ≤ m + n by omega]
  ring

/-- Dimension of the fixed double-rank incidence stratum `I_{r,s}`. -/
def dimIrs (m n p r s : ℕ) : ℕ := r * (m + n - r) + s * (n - r + p - s)

/-- Dimension of the ambient rank-`(r, s)` matrix-pair stratum. -/
def dimAmbientRs (m n p r s : ℕ) : ℕ := r * (m + n - r) + s * (n + p - s)

/-- **Theorem 4.2 & Corollary 4.3**: Relative codimension of `I_{r,s}` inside the
ambient rank-`(r, s)` matrix-pair stratum is `r * s`. -/
theorem dim_I_rs_add_relCodim {m n p r s : ℕ}
    (hrn : r ≤ n) (hs : s ≤ n - r) :
    dimIrs m n p r s + r * s = dimAmbientRs m n p r s := by
  unfold dimIrs dimAmbientRs
  have h1 : s ≤ n - r + p := by omega
  have h2 : s ≤ n + p := by omega
  have h3 : r ≤ m + n := by omega
  zify [hrn, h1, h2, h3]
  ring

/-- **Corollary 4.4 (formula)**: For square blocks `m = n = p = d`,
`codim I_r = (d - r)² + d * r`. -/
theorem square_codim_I_r (d r : ℕ) :
    codimIr d d d r = (d - r) ^ 2 + d * r := by
  unfold codimIr
  ring

/-- **Corollary 4.4 (lower bound)**: For `r ≤ d`,
`codim I_r ≥ ⌈3d²/4⌉ = (3 * d² + 3) / 4`. -/
theorem square_codim_min {d r : ℕ} (hr : r ≤ d) :
    (3 * d ^ 2 + 3) / 4 ≤ codimIr d d d r := by
  rw [square_codim_I_r]
  have h4 : 3 * d ^ 2 + 3 ≤ 4 * ((d - r) ^ 2 + d * r) + 3 := by
    have hsq : 3 * d ^ 2 ≤ 4 * ((d - r) ^ 2 + d * r) := by
      zify [hr]
      nlinarith [sq_nonneg ((d : ℤ) - 2 * r)]
    omega
  omega

/-- **Corollary 4.4 (attainment)**: The lower bound `⌈3d²/4⌉` is attained at `r = d / 2`. -/
theorem square_codim_min_attained (d : ℕ) :
    codimIr d d d (d / 2) = (3 * d ^ 2 + 3) / 4 := by
  rw [square_codim_I_r]
  rcases Nat.even_or_odd' d with ⟨k, rfl | rfl⟩
  · have h1 : 2 * k / 2 = k := by omega
    rw [h1]
    have h2 : 2 * k - k = k := by omega
    rw [h2]
    have h3 : k ^ 2 + 2 * k * k = 3 * k ^ 2 := by ring
    have h4 : 3 * (2 * k) ^ 2 + 3 = 4 * (3 * k ^ 2) + 3 := by ring
    omega
  · have h1 : (2 * k + 1) / 2 = k := by omega
    rw [h1]
    have h2 : 2 * k + 1 - k = k + 1 := by omega
    rw [h2]
    have h3 : (k + 1) ^ 2 + (2 * k + 1) * k = 3 * k ^ 2 + 3 * k + 1 := by ring
    have h4 : 3 * (2 * k + 1) ^ 2 + 3 = 4 * (3 * k ^ 2 + 3 * k + 1) + 2 := by ring
    omega

/-! ### Theorem 5.1: Rank Protection -/

/-- **Theorem 5.1 (left protection, kernel form)**: If `ker A = 0` and `B ≠ 0`,
then `A * B ≠ 0`. -/
theorem left_rank_protection_ker {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ)
    (hker : LinearMap.ker A.mulVecLin = ⊥) (hB : B ≠ 0) :
    A * B ≠ 0 := by
  intro hAB
  have hle := (image_kernel_criterion A B).mp hAB
  rw [hker, le_bot_iff] at hle
  apply hB
  ext i j
  have hmem : B.mulVecLin (Pi.single j 1) ∈ LinearMap.range B.mulVecLin :=
    LinearMap.mem_range_self _ _
  rw [hle] at hmem
  have hzero : B.mulVecLin (Pi.single j 1) = 0 := by simpa using hmem
  have hv := congrFun hzero i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv

/-- **Theorem 5.1 (left protection, `finrank` form)**: If `rank A = n` and `B ≠ 0`,
then `A * B ≠ 0`. -/
theorem left_rank_protection {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ)
    (hrank : Module.finrank ℂ (LinearMap.range A.mulVecLin) = n) (hB : B ≠ 0) :
    A * B ≠ 0 := by
  apply left_rank_protection_ker A B _ hB
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hrank, Module.finrank_fin_fun] at hrn
  have hker0 : Module.finrank ℂ (LinearMap.ker A.mulVecLin) = 0 := by omega
  exact Submodule.finrank_eq_zero.mp hker0

/-- **Theorem 5.1 (right protection, range form)**: If `im B = ℂⁿ` and `A ≠ 0`,
then `A * B ≠ 0`. -/
theorem right_rank_protection_range {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ)
    (hrange : LinearMap.range B.mulVecLin = ⊤) (hA : A ≠ 0) :
    A * B ≠ 0 := by
  intro hAB
  have hle := (image_kernel_criterion A B).mp hAB
  rw [hrange, top_le_iff] at hle
  apply hA
  ext i j
  have hmem : (Pi.single j 1 : Fin n → ℂ) ∈ LinearMap.ker A.mulVecLin := by
    rw [hle]; trivial
  have hv := congrFun (LinearMap.mem_ker.mp hmem) i
  simpa [Matrix.mulVecLin_apply, Matrix.mulVec_single] using hv

/-- **Theorem 5.1 (right protection, `finrank` form)**: If `rank B = n` and `A ≠ 0`,
then `A * B ≠ 0`. -/
theorem right_rank_protection {m n p : ℕ}
    (A : Matrix (Fin m) (Fin n) ℂ) (B : Matrix (Fin n) (Fin p) ℂ)
    (hrank : Module.finrank ℂ (LinearMap.range B.mulVecLin) = n) (hA : A ≠ 0) :
    A * B ≠ 0 := by
  apply right_rank_protection_range A B _ hA
  apply Submodule.eq_top_of_finrank_eq
  rw [hrank, Module.finrank_fin_fun]

/-! ### Theorems 6.2–6.4 and Corollary 6.5: Carrier-Structured Incidence -/

private lemma carrier_block_mul {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β]
    (C : β → Matrix ι ι ℂ) (hC : Paper3.BlockDecomposition C)
    (A B : Matrix ι ι ℂ) (hA : Paper3.BlockPreserving C A) (hB : Paper3.BlockPreserving C B)
    (b : β) :
    (C b * A * C b) * (C b * B * C b) = C b * (A * B) := by
  calc (C b * A * C b) * (C b * B * C b)
      = C b * A * (C b * C b) * (B * C b) := by simp only [Matrix.mul_assoc]
    _ = C b * A * C b * (C b * B) := by rw [hC.mul_self b, ← hB b]
    _ = C b * A * (C b * C b) * B := by simp only [Matrix.mul_assoc]
    _ = C b * (A * C b) * B := by rw [hC.mul_self b]; simp only [Matrix.mul_assoc]
    _ = C b * (C b * A) * B := by rw [← hA b]
    _ = (C b * C b) * (A * B) := by simp only [Matrix.mul_assoc]
    _ = C b * (A * B) := by rw [hC.mul_self b]

/-- **Theorem 6.2 (carrier product decomposition)**: Under a common carrier
decomposition `C`, block-preserving `A, B` satisfy `A * B = 0` iff every
carrier block product `(C b * A * C b) * (C b * B * C b) = 0`. -/
theorem carrier_product_decomposition {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β]
    (C : β → Matrix ι ι ℂ) (hC : Paper3.BlockDecomposition C)
    (A B : Matrix ι ι ℂ) (hA : Paper3.BlockPreserving C A) (hB : Paper3.BlockPreserving C B) :
    A * B = 0 ↔ ∀ b : β, (C b * A * C b) * (C b * B * C b) = 0 := by
  have hsum : A * B = ∑ b : β, (C b * A * C b) * (C b * B * C b) := by
    calc A * B = 1 * (A * B) := (Matrix.one_mul _).symm
      _ = (∑ b : β, C b) * (A * B) := by rw [hC.sum_eq_one]
      _ = ∑ b : β, C b * (A * B) := Finset.sum_mul _ _ _
      _ = ∑ b : β, (C b * A * C b) * (C b * B * C b) :=
          Finset.sum_congr rfl fun b _ => (carrier_block_mul C hC A B hA hB b).symm
  constructor
  · intro hAB b
    rw [carrier_block_mul C hC A B hA hB b, hAB, Matrix.mul_zero]
  · intro hall
    rw [hsum]
    exact Finset.sum_eq_zero fun b _ => hall b

/-- **Theorem 6.2 (disjoint-carrier clause)**: If `A` and `B` have disjoint carrier
supports, then `A * B = 0`. -/
theorem carrier_disjoint_vanishing {ι β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β]
    (C : β → Matrix ι ι ℂ) (hC : Paper3.BlockDecomposition C)
    (A B : Matrix ι ι ℂ) (hA : Paper3.BlockPreserving C A) (hB : Paper3.BlockPreserving C B)
    (hdisj : ∀ b : β, C b * A * C b = 0 ∨ C b * B * C b = 0) :
    A * B = 0 := by
  rw [carrier_product_decomposition C hC A B hA hB]
  intro b
  rcases hdisj b with h | h <;> simp [h]

/-- **Theorem 6.3**: Structured fixed-carrier-rank dimension plus codimension equals
the structured ambient dimension. -/
theorem structured_dim_add_codim_r {β : Type*} [Fintype β]
    (m n p r : β → ℕ) (hrm : ∀ b, r b ≤ m b) (hrn : ∀ b, r b ≤ n b) :
    (∑ b : β, dimIr (m b) (n b) (p b) (r b)) +
    (∑ b : β, codimIr (m b) (n b) (p b) (r b)) =
    ∑ b : β, (m b * n b + n b * p b) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => dim_add_codim_I_r (hrm b) (hrn b)

/-- **Theorem 6.4**: Structured fixed-double-carrier-rank relative codimension is
`∑ b, r b * s b`. -/
theorem structured_dim_add_relCodim_rs {β : Type*} [Fintype β]
    (m n p r s : β → ℕ)
    (hrn : ∀ b, r b ≤ n b) (hs : ∀ b, s b ≤ n b - r b) :
    (∑ b : β, dimIrs (m b) (n b) (p b) (r b) (s b)) +
    (∑ b : β, r b * s b) =
    ∑ b : β, dimAmbientRs (m b) (n b) (p b) (r b) (s b) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun b _ => dim_I_rs_add_relCodim (hrn b) (hs b)

/-- **Corollary 6.5 (diagonal ambient)**: `diag(a) * diag(b) = 0 ↔ ∀ i, a i * b i = 0`. -/
theorem diagonal_mul_eq_zero_iff {d : ℕ} (a b : Fin d → ℂ) :
    diagonal a * diagonal b = 0 ↔ ∀ i : Fin d, a i * b i = 0 := by
  rw [diagonal_mul_diagonal]
  constructor
  · intro h i
    have hi := congrFun (congrFun h i) i
    simpa [diagonal_apply] using hi
  · intro h
    ext i j
    simp only [diagonal_apply, Matrix.zero_apply]
    split_ifs with hij
    · exact h i
    · rfl

/-- **Corollary 6.5 (diagonal codimension `d`)**: For `d` scalar carrier blocks
(`m_b = n_b = p_b = 1`) and any binary rank vector `r : Fin d → ℕ` with `r b ≤ 1`,
the structured codimension of each coordinate linear stratum is `d`. -/
theorem diagonal_ambient_codim (d : ℕ) (r : Fin d → ℕ) (hr : ∀ b, r b ≤ 1) :
    (∑ b : Fin d, codimIr 1 1 1 (r b)) = d := by
  have h1 : ∀ b : Fin d, codimIr 1 1 1 (r b) = 1 := by
    intro b
    have := hr b
    interval_cases (r b) <;> simp [codimIr]
  simp [h1]

/-- **Corollary 6.5 (pullback codimension 0 counterexample)**: The map
`Φ(u, v) = (diag(u, 0), diag(0, v))` lies identically inside `Z_B`, while both factors
are nonzero whenever `u ≠ 0 ∧ v ≠ 0`. -/
theorem pullback_codim_zero_counterexample (u v : ℂ) :
    diagonal ![u, (0 : ℂ)] * diagonal ![(0 : ℂ), v] = 0 ∧
    (u ≠ 0 → diagonal ![u, (0 : ℂ)] ≠ 0) ∧
    (v ≠ 0 → diagonal ![(0 : ℂ), v] ≠ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [diagonal_mul_eq_zero_iff]
    intro i; fin_cases i <;> simp
  · intro hu h0
    have := congrFun (congrFun h0 0) 0
    simp at this
    exact hu this
  · intro hv h0
    have := congrFun (congrFun h0 1) 1
    simp at this
    exact hv this

/-! ### Proposition 7.1: Unitary Conjugation Covariance -/

/-- **Proposition 7.1 (routed product conjugation)**: Unitary transport `M ↦ U * M * Uᴴ`
conjugates every routed product. -/
theorem unitary_conjugation_routed_product {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U Q_i Q_k Q_j X Y : Matrix ι ι ℂ) (hU : Uᴴ * U = 1) :
    (U * Q_i * Uᴴ) * (U * X * Uᴴ) * (U * Q_k * Uᴴ) * (U * Y * Uᴴ) * (U * Q_j * Uᴴ) =
      U * (Q_i * X * Q_k * Y * Q_j) * Uᴴ := by
  calc (U * Q_i * Uᴴ) * (U * X * Uᴴ) * (U * Q_k * Uᴴ) * (U * Y * Uᴴ) * (U * Q_j * Uᴴ)
      = U * Q_i * (Uᴴ * U) * X * (Uᴴ * U) * Q_k * (Uᴴ * U) * Y * (Uᴴ * U) * Q_j * Uᴴ := by
          simp only [Matrix.mul_assoc]
    _ = U * (Q_i * X * Q_k * Y * Q_j) * Uᴴ := by
          rw [hU]; simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- **Proposition 7.1 (vanishing covariance)**: Unitary conjugation preserves vanishing. -/
theorem unitary_conjugation_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U M : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) :
    U * M * Uᴴ = 0 ↔ M = 0 := by
  constructor
  · intro h
    have h1 := congrArg (fun X => Uᴴ * X * U) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at h1
    have h2 : Uᴴ * (U * M * Uᴴ) * U = M := by
      calc Uᴴ * (U * M * Uᴴ) * U = (Uᴴ * U) * M * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
        _ = M := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
    rwa [h2] at h1
  · rintro rfl; simp

/-- **Proposition 7.1 (Frobenius norm covariance)**: Unitary conjugation preserves
`frobSq`. -/
theorem unitary_conjugation_frobSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U M : Matrix ι ι ℂ) (hU1 : Uᴴ * U = 1) :
    Paper3.frobSq (U * M * Uᴴ) = Paper3.frobSq M := by
  rw [Paper3.frobSq_eq_trace_re, Paper3.frobSq_eq_trace_re]
  have hconj : (U * M * Uᴴ)ᴴ = U * Mᴴ * Uᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hconj]
  have hprod : (U * Mᴴ * Uᴴ) * (U * M * Uᴴ) = U * (Mᴴ * M) * Uᴴ := by
    calc (U * Mᴴ * Uᴴ) * (U * M * Uᴴ)
        = U * Mᴴ * (Uᴴ * U) * M * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (Mᴴ * M) * Uᴴ := by rw [hU1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hprod, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]

/-! ### Endogenous / Cross-Frame Alignment and Refinement Layer -/

/-- Projection overlap mass `M_{ij} = Re(tr(P_i R_j))` between two orthogonal
projector families. -/
noncomputable def overlapMass {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ) (i : α) (j : β) : ℝ :=
  (Matrix.trace (P i * R j)).re

/-- **Projection Overlap Mass Law (row marginal)**: `∑_j M_{ij} = Re(tr(P_i))`. -/
theorem overlap_row_sum {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype β] [DecidableEq β]
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ)
    (hR : Paper3.OrthogonalProjectorFamily R) (i : α) :
    ∑ j : β, overlapMass P R i j = (Matrix.trace (P i)).re := by
  unfold overlapMass
  rw [← Complex.re_sum]; congr 1; simp only [Matrix.trace, Matrix.diag_apply]; rw [Finset.sum_comm]; simp only [← Matrix.sum_apply, ← Finset.mul_sum, hR.sum_eq_one, Matrix.mul_one]

/-- **Projection Overlap Mass Law (column marginal)**: `∑_i M_{ij} = Re(tr(R_j))`. -/
theorem overlap_col_sum {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α]
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ)
    (hP : Paper3.OrthogonalProjectorFamily P) (j : β) :
    ∑ i : α, overlapMass P R i j = (Matrix.trace (R j)).re := by
  unfold overlapMass
  rw [← Complex.re_sum]; congr 1; simp only [Matrix.trace, Matrix.diag_apply]; rw [Finset.sum_comm]; simp only [← Matrix.sum_apply, ← Finset.sum_mul, hP.sum_eq_one, Matrix.one_mul]

/-- **Projection Overlap Mass Law (Frobenius identity & nonnegativity)**:
`M_{ij} = ‖P_i R_j‖_F² ≥ 0`. -/
theorem overlap_eq_frobSq {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ)
    (hP : Paper3.OrthogonalProjectorFamily P) (hR : Paper3.OrthogonalProjectorFamily R)
    (i : α) (j : β) :
    overlapMass P R i j = Paper3.frobSq (P i * R j) := by
  unfold overlapMass
  rw [Paper3.frobSq_eq_trace_re]
  congr 1
  have h1 : (P i * R j)ᴴ * (P i * R j) = R j * P i * R j := by
    rw [Matrix.conjTranspose_mul, (hP.isHermitian i).eq, (hR.isHermitian j).eq]
    calc R j * P i * (P i * R j)
        = R j * (P i * P i) * R j := by simp only [Matrix.mul_assoc]
      _ = R j * P i * R j := by rw [hP.mul_self i]
  rw [h1]
  calc Matrix.trace (P i * R j)
      = Matrix.trace (P i * (R j * R j)) := by rw [hR.mul_self j]
    _ = Matrix.trace (P i * R j * R j) := by rw [Matrix.mul_assoc]
    _ = Matrix.trace (R j * P i * R j) := by rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]

theorem overlap_nonneg {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ)
    (hP : Paper3.OrthogonalProjectorFamily P) (hR : Paper3.OrthogonalProjectorFamily R)
    (i : α) (j : β) :
    0 ≤ overlapMass P R i j := by
  rw [overlap_eq_frobSq P R hP hR i j]
  exact Paper3.frobSq_nonneg _

/-- **Projection Overlap Mass Law (unitary invariance)**: Common unitary conjugation
preserves every entry of the overlap mass table. -/
theorem overlap_unitary_invariant {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix ι ι ℂ) (hU : Uᴴ * U = 1)
    (P : α → Matrix ι ι ℂ) (R : β → Matrix ι ι ℂ) (i : α) (j : β) :
    overlapMass (fun a => U * P a * Uᴴ) (fun b => U * R b * Uᴴ) i j =
      overlapMass P R i j := by
  unfold overlapMass
  congr 1
  have h1 : (U * P i * Uᴴ) * (U * R j * Uᴴ) = U * (P i * R j) * Uᴴ := by
    calc (U * P i * Uᴴ) * (U * R j * Uᴴ)
        = U * P i * (Uᴴ * U) * R j * Uᴴ := by simp only [Matrix.mul_assoc]
      _ = U * (P i * R j) * Uᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_cycle, hU, Matrix.one_mul]

/-- **Refinement Aggregation**: If each coarse projector decomposes as a sum of
refined projectors, the coarse routed product is the triple sum of refined routed
products. -/
theorem refinement_aggregation {ι α β γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Fintype γ]
    (Pi Pk Pj X Y : Matrix ι ι ℂ)
    (Ri : α → Matrix ι ι ℂ) (Rk : β → Matrix ι ι ℂ) (Rj : γ → Matrix ι ι ℂ)
    (hi : Pi = ∑ a : α, Ri a) (hk : Pk = ∑ b : β, Rk b) (hj : Pj = ∑ c : γ, Rj c) :
    Pi * X * Pk * Y * Pj =
      ∑ a : α, ∑ b : β, ∑ c : γ, Ri a * X * Rk b * Y * Rj c := by
  rw [hi, hk, hj]
  calc (∑ a : α, Ri a) * X * (∑ b : β, Rk b) * Y * (∑ c : γ, Rj c)
      = (∑ a : α, Ri a) * (X * ((∑ b : β, Rk b) * (Y * ∑ c : γ, Rj c))) := by
          simp only [Matrix.mul_assoc]
    _ = ∑ a : α, Ri a * (X * ((∑ b : β, Rk b) * (Y * ∑ c : γ, Rj c))) := by
          rw [Finset.sum_mul]
    _ = ∑ a : α, ∑ b : β, ∑ c : γ, Ri a * X * Rk b * Y * Rj c := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => ?_
          simp only [Matrix.mul_assoc]

/-- **Refinement Aggregation (forward vanishing)**: If every refined routed product
vanishes, the coarse routed product vanishes. -/
theorem refinement_all_zero_imp_coarse_zero {ι α β γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype α] [Fintype β] [Fintype γ]
    (Pi Pk Pj X Y : Matrix ι ι ℂ)
    (Ri : α → Matrix ι ι ℂ) (Rk : β → Matrix ι ι ℂ) (Rj : γ → Matrix ι ι ℂ)
    (hi : Pi = ∑ a : α, Ri a) (hk : Pk = ∑ b : β, Rk b) (hj : Pj = ∑ c : γ, Rj c)
    (hall : ∀ a b c, Ri a * X * Rk b * Y * Rj c = 0) :
    Pi * X * Pk * Y * Pj = 0 := by
  rw [refinement_aggregation Pi Pk Pj X Y Ri Rk Rj hi hk hj]
  exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ =>
    Finset.sum_eq_zero fun c _ => hall a b c

/-- **Refinement Converse Counterexample (2×2)**: Coarse `P = I₂ = R₀ + R₁` with
`P * X * P * Y * P = 0`, yet the refined routes `R₀ X R₀ Y R₀` and `R₀ X R₁ Y R₀`
are both nonzero (cancelling in the sum). -/
theorem refinement_converse_counterexample :
    let R0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let R1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let P  : Matrix (Fin 2) (Fin 2) ℂ := 1
    let X  : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    let Y  : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; -1, 0]
    P = R0 + R1 ∧ R0 * R0 = R0 ∧ R1 * R1 = R1 ∧ R0 * R1 = 0 ∧
    P * X * P * Y * P = 0 ∧
    R0 * X * R0 * Y * R0 ≠ 0 ∧
    R0 * X * R1 * Y * R0 ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00

/-! ### Five Exact Integer Worked Examples (Paper VII §"Exact integer examples") -/

private lemma finrank_range_eq_of_ker_bot {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (hker : LinearMap.ker A.mulVecLin = ⊥) :
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [hker, finrank_bot, add_zero, Module.finrank_fin_fun] at hrn
  exact hrn

/-- **Worked Example 1 (both protected)**: `(m,n,p) = (2,2,2)`, `(r_A, r_B) = (2,2)`, `A*B ≠ 0`. -/
theorem example1_both_protected :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 2; 3, 4]
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2 ∧
    Module.finrank ℂ (LinearMap.range B.mulVecLin) = 2 ∧
    A * B ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply finrank_range_eq_of_ker_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    ext i; fin_cases i
    · have := congrFun hv 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun hv 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  · apply finrank_range_eq_of_ker_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 0
    have h1 := congrFun hv 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
    ext i; fin_cases i
    · have : -v 0 = 0 := by linear_combination 2 * h0 - h1
      simpa using this
    · have : (2 : ℂ) * v 1 = 0 := by linear_combination 3 * h0 - h1
      simpa using this
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **Worked Example 2 (left-only protected)**: `(m,n,p) = (3,2,1)`, `(r_A, r_B) = (2,1)`, `A*B ≠ 0`. -/
theorem example2_left_only :
    let A : Matrix (Fin 3) (Fin 2) ℂ := !![1, 0; 0, 1; 1, 1]
    let B : Matrix (Fin 2) (Fin 1) ℂ := !![1; 2]
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = 2 ∧
    Module.finrank ℂ (LinearMap.range B.mulVecLin) = 1 ∧
    A * B ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply finrank_range_eq_of_ker_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    ext i; fin_cases i
    · have := congrFun hv 0; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
    · have := congrFun hv 1; simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using this
  · apply finrank_range_eq_of_ker_bot
    rw [Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    ext i; fin_cases i
    have := congrFun hv 0; simpa [Matrix.mulVec, dotProduct] using this
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **Worked Example 3 (right-only protected)**: `(m,n,p) = (1,2,3)`, `(r_A, r_B) = (1,2)`, `A*B ≠ 0`. -/
theorem example3_right_only :
    let A : Matrix (Fin 1) (Fin 2) ℂ := !![1, 2]
    let B : Matrix (Fin 2) (Fin 3) ℂ := !![1, 0, 1; 0, 1, 1]
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.range B.mulVecLin) = 2 ∧
    A * B ≠ 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · have htop : LinearMap.range (!![(1 : ℂ), 2]).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨![y 0, 0], ?_⟩
      ext i; fin_cases i
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · have htop : LinearMap.range (!![(1 : ℂ), 0, 1; 0, 1, 1]).mulVecLin = ⊤ := by
      rw [Submodule.eq_top_iff']
      intro y
      refine ⟨![y 0, y 1, 0], ?_⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    rw [htop, finrank_top, Module.finrank_fin_fun]
  · intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this

private lemma finrank_range_diag10 :
    Module.finrank ℂ (LinearMap.range (!![(1 : ℂ), 0; 0, 0]).mulVecLin) = 1 := by
  have hker : LinearMap.ker (!![(1 : ℂ), 0; 0, 0]).mulVecLin =
      Submodule.span ℂ {![(0 : ℂ), 1]} := by
    ext v
    simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
    constructor
    · intro hv
      have h0 := congrFun hv 0
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0
      refine ⟨v 1, ?_⟩
      ext i; fin_cases i <;> simp [h0]
    · rintro ⟨c, rfl⟩
      ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hne : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := by
    intro h; have := congrFun h 1; simp at this
  have hker_dim : Module.finrank ℂ (LinearMap.ker (!![(1 : ℂ), 0; 0, 0]).mulVecLin) = 1 := by
    rw [hker, finrank_span_singleton hne]
  have hrn := LinearMap.finrank_range_add_finrank_ker (!![(1 : ℂ), 0; 0, 0]).mulVecLin
  rw [hker_dim, Module.finrank_fin_fun] at hrn
  omega

/-- **Worked Example 4 (unprotected, nonzero)**: `(m,n,p) = (2,2,2)`, `(r_A, r_B) = (1,1)`, `A*B ≠ 0`. -/
theorem example4_unprotected_nonzero :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.range B.mulVecLin) = 1 ∧
    A * B ≠ 0 := by
  dsimp only
  refine ⟨finrank_range_diag10, finrank_range_diag10, ?_⟩
  intro h
  have := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- **Worked Example 5 (unprotected, zero)**: `(m,n,p) = (2,2,2)`, `(r_A, r_B) = (1,1)`, `A*B = 0`. -/
theorem example5_unprotected_zero :
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    Module.finrank ℂ (LinearMap.range A.mulVecLin) = 1 ∧
    Module.finrank ℂ (LinearMap.range B.mulVecLin) = 1 ∧
    A * B = 0 := by
  dsimp only
  refine ⟨finrank_range_diag10, ?_, ?_⟩
  · have hker : LinearMap.ker (!![(0 : ℂ), 0; 1, 0]).mulVecLin =
        Submodule.span ℂ {![(0 : ℂ), 1]} := by
      ext v
      simp only [LinearMap.mem_ker, Submodule.mem_span_singleton]
      constructor
      · intro hv
        have h1 := congrFun hv 1
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h1
        refine ⟨v 1, ?_⟩
        ext i; fin_cases i <;> simp [h1]
      · rintro ⟨c, rfl⟩
        ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have hne : (![(0 : ℂ), 1] : Fin 2 → ℂ) ≠ 0 := by
      intro h; have := congrFun h 1; simp at this
    have hker_dim : Module.finrank ℂ (LinearMap.ker (!![(0 : ℂ), 0; 1, 0]).mulVecLin) = 1 := by
      rw [hker, finrank_span_singleton hne]
    have hrn := LinearMap.finrank_range_add_finrank_ker (!![(0 : ℂ), 0; 1, 0]).mulVecLin
    rw [hker_dim, Module.finrank_fin_fun] at hrn
    omega
  · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

end Paper7
