import Mathlib

/-!
# General Finite-Dimensional Transport Coarse-Graining and Noncommutative Energy

For any finite-dimensional complex matrix algebra `Matrix ι ι ℂ` equipped with a complete
orthogonal family of Hermitian idempotents `Q : σ → Matrix ι ι ℂ` (`∑ i, Q i = 1`,
`Q i * Q j = if i = j then Q i else 0`, `(Q i)ᴴ = Q i`), we prove four general theorems:

1. **Coarse-Graining Frobenius Mass Identity**:
   `frobSq (P_D * U * P_C) = ∑ i ∈ C, ∑ j ∈ D, frobSq (Q j * U * Q i)`.
2. **Unitary Sector Leakage Identity (Paper II link)**:
   `(1 / 2) * frobSq (U * Q i - Q i * U) = ∑ j ∈ Finset.univ.erase i, frobSq (Q j * U * Q i)`.
3. **Spectral Commutator Energy Identity (Paper II + Paper IV bridge)**:
   For `A lam = ∑ i, (lam i : ℂ) • Q i`,
   `Q j * (A lam * U - U * A lam) * Q i = ((lam j - lam i : ℝ) : ℂ) • (Q j * U * Q i)` and
   `frobSq (A lam * U - U * A lam) = ∑ i, ∑ j, (lam i - lam j) ^ 2 * frobSq (Q j * U * Q i)`.
4. **Affine Interpolation Quadratic Energy & Unique Minimizer**:
   For affine spectral branches `lam α i = α * q i + (1 - α) * h i`, the total noncommutative
   energy `T(α) = ∑ i, ∑ j, W i j * (lam α i - lam α j) ^ 2` is a convex quadratic
   `a * α ^ 2 + 2 * b * α + c` with `a ≥ 0`, and when `a > 0` its unique global minimizer
   is `α_min = -b / a`.
-/

namespace TransportCoarseGraining
open Matrix
open scoped BigOperators ComplexConjugate

/-! ### Squared Frobenius norm and Hilbert-Schmidt orthogonality -/

section Frobenius
variable {ι : Type*} [Fintype ι]

/-- Squared Frobenius norm `‖M‖_F² = ∑ r, ∑ c, ‖M r c‖²`. -/
noncomputable def frobSq (M : Matrix ι ι ℂ) : ℝ :=
  ∑ r : ι, ∑ c : ι, ‖M r c‖ ^ 2

theorem frobSq_nonneg (M : Matrix ι ι ℂ) : 0 ≤ frobSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobSq_zero : frobSq (0 : Matrix ι ι ℂ) = 0 := by
  simp [frobSq]

theorem frobSq_neg (M : Matrix ι ι ℂ) : frobSq (-M) = frobSq M := by
  simp [frobSq]

theorem frobSq_smul (c : ℂ) (M : Matrix ι ι ℂ) :
    frobSq (c • M) = ‖c‖ ^ 2 * frobSq M := by
  simp only [frobSq, Matrix.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

theorem frobSq_real_smul (r : ℝ) (M : Matrix ι ι ℂ) :
    frobSq ((r : ℂ) • M) = r ^ 2 * frobSq M := by
  rw [frobSq_smul, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem frobSq_eq_trace_re (M : Matrix ι ι ℂ) :
    frobSq M = (Matrix.trace (Mᴴ * M)).re := by
  rw [frobSq, Matrix.trace, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h : (star (M r c) * M r c).re = ‖M r c‖ ^ 2 := by
    rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  exact h.symm

theorem frobSq_eq_zero_iff (M : Matrix ι ι ℂ) : frobSq M = 0 ↔ M = 0 := by
  constructor
  · intro h
    ext r c
    have hr : ∑ c' : ι, ‖M r c'‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ =>
        Finset.sum_nonneg fun c' _ => sq_nonneg _)).mp h r (Finset.mem_univ r)
    have hrc : ‖M r c‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun c' _ => sq_nonneg _)).mp hr c (Finset.mem_univ c)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hrc)
  · rintro rfl
    exact frobSq_zero

theorem frobSq_mul_unitary_left [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : Uᴴ * U = 1) (M : Matrix ι ι ℂ) :
    frobSq (U * M) = frobSq M := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, Matrix.conjTranspose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc Uᴴ U M, hU, Matrix.one_mul]

theorem frobSq_mul_unitary_right [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U * Uᴴ = 1) (M : Matrix ι ι ℂ) :
    frobSq (M * U) = frobSq M := by
  rw [frobSq_eq_trace_re, frobSq_eq_trace_re, Matrix.conjTranspose_mul,
    Matrix.trace_mul_cycle, Matrix.mul_assoc M U Uᴴ, hU, Matrix.mul_one,
    Matrix.trace_mul_comm]

theorem frobSq_sum_of_trace_orth {α : Type*} (s : Finset α) (M : α → Matrix ι ι ℂ)
    (horth : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Matrix.trace ((M a)ᴴ * M b) = 0) :
    frobSq (∑ a ∈ s, M a) = ∑ a ∈ s, frobSq (M a) := by
  simp only [frobSq_eq_trace_re, ← Complex.re_sum]
  congr 1
  rw [Matrix.conjTranspose_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [Finset.sum_eq_single a]
  · intro b hb hba
    exact horth a ha b hb hba.symm
  · intro ha'
    exact absurd ha ha'

end Frobenius

/-! ### Complete orthogonal projector families -/

/-- A complete orthogonal family of Hermitian idempotents on `Matrix ι ι ℂ`. -/
structure OrthogonalProjectorFamily {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype σ] [DecidableEq σ] (Q : σ → Matrix ι ι ℂ) : Prop where
  sum_eq_one : (∑ i : σ, Q i) = 1
  mul_self : ∀ i : σ, Q i * Q i = Q i
  mul_ne : ∀ {i j : σ}, i ≠ j → Q i * Q j = 0
  isHermitian : ∀ i : σ, (Q i).IsHermitian

namespace OrthogonalProjectorFamily
variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
variable {Q : σ → Matrix ι ι ℂ} (hQ : OrthogonalProjectorFamily Q)

include hQ

theorem conjTranspose_eq (i : σ) : (Q i)ᴴ = Q i :=
  (hQ.isHermitian i).eq

theorem block_trace_orth (M : σ × σ → Matrix ι ι ℂ)
    {p q : σ × σ} (hpq : p ≠ q) :
    Matrix.trace ((Q p.2 * M p * Q p.1)ᴴ * (Q q.2 * M q * Q q.1)) = 0 := by
  simp only [Matrix.conjTranspose_mul, hQ.conjTranspose_eq, Matrix.mul_assoc]
  by_cases h2 : p.2 = q.2
  · have h1 : p.1 ≠ q.1 := fun h1 => hpq (Prod.ext h1 h2)
    calc Matrix.trace (Q p.1 * ((M p)ᴴ * (Q p.2 * (Q q.2 * (M q * Q q.1)))))
        = Matrix.trace ((Q q.1 * Q p.1) * ((M p)ᴴ * (Q p.2 * (Q q.2 * M q)))) := by
            have hassoc : Q p.1 * ((M p)ᴴ * (Q p.2 * (Q q.2 * (M q * Q q.1)))) =
                (Q p.1 * ((M p)ᴴ * (Q p.2 * (Q q.2 * M q)))) * Q q.1 := by
              simp only [Matrix.mul_assoc]
            rw [hassoc, Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ.mul_ne h1.symm, Matrix.zero_mul, Matrix.trace_zero]
  · calc Matrix.trace (Q p.1 * ((M p)ᴴ * (Q p.2 * (Q q.2 * (M q * Q q.1)))))
        = Matrix.trace (Q p.1 * ((M p)ᴴ * ((Q p.2 * Q q.2) * (M q * Q q.1)))) := by
            simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hQ.mul_ne h2, Matrix.zero_mul, Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero]

/-- **Theorem 1 (Coarse-Graining Frobenius Mass Identity):**
For any sector subsets `C, D : Finset σ` with coarse projectors `P_C = ∑ i ∈ C, Q i` and
`P_D = ∑ j ∈ D, Q j`, `‖P_D U P_C‖_F² = ∑ i ∈ C, ∑ j ∈ D, ‖Q_j U Q_i‖_F²`. -/
theorem frobSq_coarse_block (C D : Finset σ) (U : Matrix ι ι ℂ) :
    frobSq ((∑ j ∈ D, Q j) * U * (∑ i ∈ C, Q i)) =
      ∑ i ∈ C, ∑ j ∈ D, frobSq (Q j * U * Q i) := by
  have hdecomp : (∑ j ∈ D, Q j) * U * (∑ i ∈ C, Q i) =
      ∑ p ∈ C ×ˢ D, Q p.2 * U * Q p.1 := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
  rw [hdecomp, frobSq_sum_of_trace_orth]
  · rw [Finset.sum_product]
  · intro p _ q _ hpq
    exact hQ.block_trace_orth (fun _ => U) hpq

/-- Full block-Pythagorean decomposition of any matrix `M`. -/
theorem frobSq_eq_sum_blocks (M : Matrix ι ι ℂ) :
    frobSq M = ∑ i : σ, ∑ j : σ, frobSq (Q j * M * Q i) := by
  have h := hQ.frobSq_coarse_block Finset.univ Finset.univ M
  simpa only [hQ.sum_eq_one, Matrix.one_mul, Matrix.mul_one] using h

/-- Column-sum decomposition `∑ j, ‖Q_j U Q_i‖_F² = ‖U Q_i‖_F²`. -/
theorem sum_frobSq_left (U : Matrix ι ι ℂ) (i : σ) :
    ∑ j : σ, frobSq (Q j * U * Q i) = frobSq (U * Q i) := by
  have h := hQ.frobSq_coarse_block {i} Finset.univ U
  simpa only [hQ.sum_eq_one, Matrix.one_mul, Finset.sum_singleton] using h.symm

/-- Row-sum decomposition `∑ j, ‖Q_i U Q_j‖_F² = ‖Q_i U‖_F²`. -/
theorem sum_frobSq_right (U : Matrix ι ι ℂ) (i : σ) :
    ∑ j : σ, frobSq (Q i * U * Q j) = frobSq (Q i * U) := by
  have h := hQ.frobSq_coarse_block Finset.univ {i} U
  simpa only [hQ.sum_eq_one, Matrix.mul_one, Finset.sum_singleton] using h.symm

/-- **Theorem 2 (Unitary Sector Leakage Identity, Paper II link):**
For any unitary `U` (`Uᴴ * U = 1` and `U * Uᴴ = 1`) and any sector `i`,
`(1 / 2) * ‖[U, Q_i]‖_F² = ∑ j ≠ i, ‖Q_j U Q_i‖_F²`. -/
theorem unitary_sector_leakage {U : Matrix ι ι ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (i : σ) :
    (1 / 2 : ℝ) * frobSq (U * Q i - Q i * U) =
      ∑ j ∈ Finset.univ.erase i, frobSq (Q j * U * Q i) := by
  have hblock : ∀ k l : σ,
      frobSq (Q l * (U * Q i - Q i * U) * Q k) =
        (if k = i ∧ l ≠ i then frobSq (Q l * U * Q i) else 0) +
        (if l = i ∧ k ≠ i then frobSq (Q i * U * Q k) else 0) := by
    intro k l
    have hmul : Q l * (U * Q i - Q i * U) * Q k =
        Q l * U * (Q i * Q k) - (Q l * Q i) * U * Q k := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmul]
    by_cases hk : k = i <;> by_cases hl : l = i
    · subst hk; subst hl
      simp [hQ.mul_self, frobSq_zero]
    · subst hk
      rw [hQ.mul_self, hQ.mul_ne hl, Matrix.zero_mul, Matrix.zero_mul, sub_zero]
      simp [hl]
    · subst hl
      rw [hQ.mul_self, hQ.mul_ne (Ne.symm hk), Matrix.mul_zero, zero_sub, frobSq_neg]
      simp [hk]
    · rw [hQ.mul_ne (Ne.symm hk), hQ.mul_ne hl, Matrix.mul_zero, Matrix.zero_mul,
        Matrix.zero_mul, sub_zero, frobSq_zero]
      simp [hk, hl]
  have hcomm : frobSq (U * Q i - Q i * U) =
      (∑ l ∈ Finset.univ.erase i, frobSq (Q l * U * Q i)) +
      (∑ k ∈ Finset.univ.erase i, frobSq (Q i * U * Q k)) := by
    rw [hQ.frobSq_eq_sum_blocks (U * Q i - Q i * U)]
    simp_rw [hblock, Finset.sum_add_distrib]
    congr 1
    · trans (∑ l : σ, if l ≠ i then frobSq (Q l * U * Q i) else 0)
      · rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun l _ => by simp
        · intro k _ hk
          exact Finset.sum_eq_zero fun l _ => if_neg (fun h => hk h.1)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [← Finset.sum_filter]
        congr 1
        ext l
        simp [Finset.mem_erase]
    · trans (∑ k : σ, if k ≠ i then frobSq (Q i * U * Q k) else 0)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro l _ hl; exact if_neg (fun h => hl h.1)
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · rw [← Finset.sum_filter]
        congr 1
        ext k
        simp [Finset.mem_erase]
  have hbal : ∑ k ∈ Finset.univ.erase i, frobSq (Q i * U * Q k) =
      ∑ l ∈ Finset.univ.erase i, frobSq (Q l * U * Q i) := by
    have hL : ∑ l : σ, frobSq (Q l * U * Q i) = frobSq (Q i) := by
      rw [hQ.sum_frobSq_left, frobSq_mul_unitary_left hUl]
    have hR : ∑ k : σ, frobSq (Q i * U * Q k) = frobSq (Q i) := by
      rw [hQ.sum_frobSq_right, frobSq_mul_unitary_right hUr]
    have hL' : frobSq (Q i * U * Q i) + ∑ l ∈ Finset.univ.erase i, frobSq (Q l * U * Q i) =
        frobSq (Q i) := by
      rw [Finset.add_sum_erase Finset.univ (fun l => frobSq (Q l * U * Q i)) (Finset.mem_univ i), hL]
    have hR' : frobSq (Q i * U * Q i) + ∑ k ∈ Finset.univ.erase i, frobSq (Q i * U * Q k) =
        frobSq (Q i) := by
      rw [Finset.add_sum_erase Finset.univ (fun k => frobSq (Q i * U * Q k)) (Finset.mem_univ i), hR]
    linarith
  rw [hcomm, hbal]
  ring

/-- Spectral operator `A(λ) = ∑ i, λ_i Q_i`. -/
noncomputable def spectralOp (Q : σ → Matrix ι ι ℂ) (lam : σ → ℝ) : Matrix ι ι ℂ :=
  ∑ i : σ, (lam i : ℂ) • Q i

theorem spectralOp_mul_Q (lam : σ → ℝ) (i : σ) :
    spectralOp Q lam * Q i = (lam i : ℂ) • Q i := by
  rw [spectralOp, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [Matrix.smul_mul, hQ.mul_self]
  · intro k _ hk
    rw [Matrix.smul_mul, hQ.mul_ne hk, smul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

theorem Q_mul_spectralOp (lam : σ → ℝ) (j : σ) :
    Q j * spectralOp Q lam = (lam j : ℂ) • Q j := by
  rw [spectralOp, Finset.mul_sum, Finset.sum_eq_single j]
  · rw [Matrix.mul_smul, hQ.mul_self]
  · intro k _ hk
    rw [Matrix.mul_smul, hQ.mul_ne hk.symm, smul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- **Theorem 3a (Commutator Block Identity):**
`Q_j [A(λ), U] Q_i = (λ_j - λ_i) Q_j U Q_i`. -/
theorem Q_mul_commutator_mul_Q (lam : σ → ℝ) (U : Matrix ι ι ℂ) (i j : σ) :
    Q j * (spectralOp Q lam * U - U * spectralOp Q lam) * Q i =
      ((lam j - lam i : ℝ) : ℂ) • (Q j * U * Q i) := by
  calc Q j * (spectralOp Q lam * U - U * spectralOp Q lam) * Q i
      = (Q j * spectralOp Q lam) * U * Q i - Q j * U * (spectralOp Q lam * Q i) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = ((lam j : ℂ) • Q j) * U * Q i - Q j * U * ((lam i : ℂ) • Q i) := by
          rw [hQ.Q_mul_spectralOp, hQ.spectralOp_mul_Q]
    _ = (lam j : ℂ) • (Q j * U * Q i) - (lam i : ℂ) • (Q j * U * Q i) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul]
    _ = ((lam j - lam i : ℝ) : ℂ) • (Q j * U * Q i) := by
          rw [← sub_smul]; push_cast; rfl

/-- **Theorem 3b (Total Commutator Energy Identity):**
`‖[A(λ), U]‖_F² = ∑ i, ∑ j, (λ_i - λ_j)² ‖Q_j U Q_i‖_F²`. -/
theorem frobSq_commutator_spectralOp (lam : σ → ℝ) (U : Matrix ι ι ℂ) :
    frobSq (spectralOp Q lam * U - U * spectralOp Q lam) =
      ∑ i : σ, ∑ j : σ, (lam i - lam j) ^ 2 * frobSq (Q j * U * Q i) := by
  rw [hQ.frobSq_eq_sum_blocks]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hQ.Q_mul_commutator_mul_Q, frobSq_real_smul]
  have hsq : (lam j - lam i) ^ 2 = (lam i - lam j) ^ 2 := by ring
  rw [hsq]

end OrthogonalProjectorFamily

/-! ### Theorem 4: Affine interpolation quadratic energy and unique minimizer -/

section AffineEnergy
variable {σ : Type*} [Fintype σ]

/-- Affine spectral branch `λ_i(α) = α q_i + (1 - α) h_i`. -/
def affineBranch (q h : σ → ℝ) (α : ℝ) (i : σ) : ℝ :=
  α * q i + (1 - α) * h i

/-- Total noncommutative energy `T(α) = ∑ i, ∑ j, W_{ij} (λ_i(α) - λ_j(α))²`. -/
def energyT (W : σ → σ → ℝ) (q h : σ → ℝ) (α : ℝ) : ℝ :=
  ∑ i : σ, ∑ j : σ, W i j * (affineBranch q h α i - affineBranch q h α j) ^ 2

def quadA (W : σ → σ → ℝ) (q h : σ → ℝ) : ℝ :=
  ∑ i : σ, ∑ j : σ, W i j * ((q i - h i) - (q j - h j)) ^ 2

def quadB (W : σ → σ → ℝ) (q h : σ → ℝ) : ℝ :=
  ∑ i : σ, ∑ j : σ, W i j * ((q i - h i) - (q j - h j)) * (h i - h j)

def quadC (W : σ → σ → ℝ) (h : σ → ℝ) : ℝ :=
  ∑ i : σ, ∑ j : σ, W i j * (h i - h j) ^ 2

/-- **Theorem 4a (Quadratic Form):**
`T(α) = a α² + 2 b α + c` with explicit coefficients `a, b, c`. -/
theorem energyT_eq_quad (W : σ → σ → ℝ) (q h : σ → ℝ) (α : ℝ) :
    energyT W q h α = quadA W q h * α ^ 2 + 2 * quadB W q h * α + quadC W h := by
  simp only [energyT, quadA, quadB, quadC, affineBranch, Finset.sum_mul, Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Theorem 4b (Convexity):** Nonnegative weights imply `a ≥ 0`. -/
theorem quadA_nonneg {W : σ → σ → ℝ} (hW : ∀ i j, 0 ≤ W i j) (q h : σ → ℝ) :
    0 ≤ quadA W q h :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (hW i j) (sq_nonneg ((q i - h i) - (q j - h j)))

/-- **Theorem 4c (Completing the Square & Unique Global Minimizer):**
When `a > 0`, `α_min = -b / a` satisfies `T(α) = T(α_min) + a (α - α_min)²`, so it is the
unique global minimizer of `T` on `ℝ`. -/
theorem energyT_complete_square {W : σ → σ → ℝ} {q h : σ → ℝ}
    (ha : quadA W q h ≠ 0) (α : ℝ) :
    energyT W q h α =
      energyT W q h (-quadB W q h / quadA W q h) +
        quadA W q h * (α - (-quadB W q h / quadA W q h)) ^ 2 := by
  rw [energyT_eq_quad, energyT_eq_quad]
  field_simp [ha]
  ring

theorem energyT_unique_minimizer {W : σ → σ → ℝ} {q h : σ → ℝ}
    (ha : 0 < quadA W q h) (α : ℝ) :
    energyT W q h (-quadB W q h / quadA W q h) ≤ energyT W q h α ∧
      (energyT W q h α = energyT W q h (-quadB W q h / quadA W q h) ↔
        α = -quadB W q h / quadA W q h) := by
  have hsq := energyT_complete_square (ne_of_gt ha) α
  constructor
  · linarith [mul_nonneg (le_of_lt ha) (sq_nonneg (α - (-quadB W q h / quadA W q h)))]
  · constructor
    · intro heq
      have h0 : quadA W q h * (α - (-quadB W q h / quadA W q h)) ^ 2 = 0 := by linarith
      have h1 : (α - (-quadB W q h / quadA W q h)) ^ 2 = 0 :=
        (mul_eq_zero.mp h0).resolve_left (ne_of_gt ha)
      linarith [sq_eq_zero_iff.mp h1]
    · rintro rfl; rfl

end AffineEnergy

end TransportCoarseGraining
