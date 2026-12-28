import Mathlib
import Paper3.LinearMapKernel
set_option linter.unusedSectionVars false

/-!
# Paper III v3.0 companion, part 1: general finite-dimensional theorems

General theorems of Paper III, *Support-Graph Reachability and Matrix-Composition
Obstructions*, Sections 2--4, over an arbitrary finite index type `ι`.

* **Theorem 2.2** (Transport--Non-Invariance Identity) and **Corollary 2.3**.
* **Theorem 3.3** (Composition-to-Path Inclusion).
* **Theorem 4.1** (Image--Kernel Criterion) and **Proposition 4.5** (Exact local promotion criterion).
* **Theorem 4.2** (Disjoint Endpoint Block-Support Obstruction), **Corollary 4.3**
  (block-diagonal maps do not switch blocks) and **Corollary 4.4** (all-length obstruction),
  formulated for a finite physical-block decomposition `Pi : β → Matrix ι ι ℂ`.
-/ 

namespace Paper3
open Matrix
open scoped BigOperators ComplexConjugate

/-! ### Squared Frobenius norm -/ 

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

theorem frobSq_eq_sum_blocks (M : Matrix ι ι ℂ) :
    frobSq M = ∑ i : σ, ∑ j : σ, frobSq (Q j * M * Q i) := by
  have h := hQ.frobSq_coarse_block Finset.univ Finset.univ M
  simpa only [hQ.sum_eq_one, Matrix.one_mul, Matrix.mul_one] using h

theorem sum_frobSq_left (U : Matrix ι ι ℂ) (i : σ) :
    ∑ j : σ, frobSq (Q j * U * Q i) = frobSq (U * Q i) := by
  have h := hQ.frobSq_coarse_block {i} Finset.univ U
  simpa only [hQ.sum_eq_one, Matrix.one_mul, Finset.sum_singleton] using h.symm

theorem sum_frobSq_right (U : Matrix ι ι ℂ) (i : σ) :
    ∑ j : σ, frobSq (Q i * U * Q j) = frobSq (Q i * U) := by
  have h := hQ.frobSq_coarse_block Finset.univ {i} U
  simpa only [hQ.sum_eq_one, Matrix.mul_one, Finset.sum_singleton] using h.symm

/-- The outgoing off-diagonal part `(I - Q_j) U Q_j` of `U` from sector `j`. -/ 
theorem one_sub_mul_mul (U : Matrix ι ι ℂ) (j : σ) :
    (1 - Q j) * U * Q j = ∑ i ∈ Finset.univ.erase j, Q i * U * Q j := by
  have h1 : (1 : Matrix ι ι ℂ) - Q j = ∑ i ∈ Finset.univ.erase j, Q i := by
    rw [← hQ.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    abel
  rw [h1, Finset.sum_mul, Finset.sum_mul]

/-- Pythagorean decomposition of the outgoing leakage:
`‖(I - Q_j) U Q_j‖_F² = ∑_{i ≠ j} ‖Q_i U Q_j‖_F²`. -/ 
theorem frobSq_outgoing (U : Matrix ι ι ℂ) (j : σ) :
    frobSq ((1 - Q j) * U * Q j) =
      ∑ i ∈ Finset.univ.erase j, frobSq (Q i * U * Q j) := by
  have h := hQ.frobSq_coarse_block {j} (Finset.univ.erase j) U
  simp only [Finset.sum_singleton] at h
  rw [← h]
  congr 2
  rw [← hQ.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  abel_nf

/-- **Theorem 2.2 (Transport--Non-Invariance Identity).** For a unitary `U` and a sector `j`,
`∑_{i ≠ j} ‖Q_i U Q_j‖_F² = ‖(I - Q_j) U Q_j‖_F² = (1/2) ‖[U, Q_j]‖_F²`. -/ 
theorem transport_noninvariance {U : Matrix ι ι ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (j : σ) :
    ∑ i ∈ Finset.univ.erase j, frobSq (Q i * U * Q j) = frobSq ((1 - Q j) * U * Q j) ∧
    frobSq ((1 - Q j) * U * Q j) = (1 / 2 : ℝ) * frobSq (U * Q j - Q j * U) := by
  refine ⟨(hQ.frobSq_outgoing U j).symm, ?_⟩
  have hblock : ∀ k l : σ,
      frobSq (Q l * (U * Q j - Q j * U) * Q k) =
        (if k = j ∧ l ≠ j then frobSq (Q l * U * Q j) else 0) +
        (if l = j ∧ k ≠ j then frobSq (Q j * U * Q k) else 0) := by
    intro k l
    have hmul : Q l * (U * Q j - Q j * U) * Q k =
        Q l * U * (Q j * Q k) - (Q l * Q j) * U * Q k := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hmul]
    by_cases hk : k = j <;> by_cases hl : l = j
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
  have hcomm : frobSq (U * Q j - Q j * U) =
      (∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j)) +
      (∑ k ∈ Finset.univ.erase j, frobSq (Q j * U * Q k)) := by
    rw [hQ.frobSq_eq_sum_blocks (U * Q j - Q j * U)]
    simp_rw [hblock, Finset.sum_add_distrib]
    congr 1
    · trans (∑ l : σ, if l ≠ j then frobSq (Q l * U * Q j) else 0)
      · rw [Finset.sum_eq_single j]
        · refine Finset.sum_congr rfl fun l _ => by simp
        · intro k _ hk
          exact Finset.sum_eq_zero fun l _ => if_neg (fun h => hk h.1)
        · intro hi; exact absurd (Finset.mem_univ j) hi
      · rw [← Finset.sum_filter]
        congr 1
        ext l
        simp [Finset.mem_erase]
    · trans (∑ k : σ, if k ≠ j then frobSq (Q j * U * Q k) else 0)
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_eq_single j]
        · simp
        · intro l _ hl; exact if_neg (fun h => hl h.1)
        · intro hi; exact absurd (Finset.mem_univ j) hi
      · rw [← Finset.sum_filter]
        congr 1
        ext k
        simp [Finset.mem_erase]
  have hbal : ∑ k ∈ Finset.univ.erase j, frobSq (Q j * U * Q k) =
      ∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j) := by
    have hL : ∑ l : σ, frobSq (Q l * U * Q j) = frobSq (Q j) := by
      rw [hQ.sum_frobSq_left, frobSq_mul_unitary_left hUl]
    have hR : ∑ k : σ, frobSq (Q j * U * Q k) = frobSq (Q j) := by
      rw [hQ.sum_frobSq_right, frobSq_mul_unitary_right hUr]
    have hL' : frobSq (Q j * U * Q j) + ∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j) =
        ∑ l : σ, frobSq (Q l * U * Q j) :=
      Finset.add_sum_erase Finset.univ (fun x => frobSq (Q x * U * Q j)) (Finset.mem_univ j)
    have hR' : frobSq (Q j * U * Q j) + ∑ k ∈ Finset.univ.erase j, frobSq (Q j * U * Q k) =
        ∑ k : σ, frobSq (Q j * U * Q k) :=
      Finset.add_sum_erase Finset.univ (fun x => frobSq (Q j * U * Q x)) (Finset.mem_univ j)
    linarith
  rw [hQ.frobSq_outgoing, hcomm, hbal]
  ring

/-- **Theorem 2.2**, squared-commutator form: `‖[U, Q_j]‖_F² = 2 ∑_{i ≠ j} ‖Q_i U Q_j‖_F²`. -/ 
theorem frobSq_commutator_eq_two_mul_outgoing {U : Matrix ι ι ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (j : σ) :
    frobSq (U * Q j - Q j * U) =
      2 * ∑ i ∈ Finset.univ.erase j, frobSq (Q i * U * Q j) := by
  obtain ⟨h1, h2⟩ := hQ.transport_noninvariance hUl hUr j
  rw [h1, h2]; ring

/-- Incoming and outgoing leakage carry equal Frobenius mass for unitary `U`. -/ 
theorem incoming_eq_outgoing {U : Matrix ι ι ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (j : σ) :
    ∑ k ∈ Finset.univ.erase j, frobSq (Q j * U * Q k) =
      ∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j) := by
  have hL : ∑ l : σ, frobSq (Q l * U * Q j) = frobSq (Q j) := by
    rw [hQ.sum_frobSq_left, frobSq_mul_unitary_left hUl]
  have hR : ∑ k : σ, frobSq (Q j * U * Q k) = frobSq (Q j) := by
    rw [hQ.sum_frobSq_right, frobSq_mul_unitary_right hUr]
  have hL' : frobSq (Q j * U * Q j) + ∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j) =
      ∑ l : σ, frobSq (Q l * U * Q j) :=
    Finset.add_sum_erase Finset.univ (fun x => frobSq (Q x * U * Q j)) (Finset.mem_univ j)
  have hR' : frobSq (Q j * U * Q j) + ∑ k ∈ Finset.univ.erase j, frobSq (Q j * U * Q k) =
      ∑ k : σ, frobSq (Q j * U * Q k) :=
    Finset.add_sum_erase Finset.univ (fun x => frobSq (Q j * U * Q x)) (Finset.mem_univ j)
  linarith

/-- **Corollary 2.3.** For unitary `U`, sector `j` has no outgoing off-diagonal edge
(`Q_i U Q_j = 0` for all `i ≠ j`) if and only if `U` commutes with `Q_j`. -/ 
theorem no_outgoing_edge_iff_commute {U : Matrix ι ι ℂ}
    (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1) (j : σ) :
    (∀ i : σ, i ≠ j → Q i * U * Q j = 0) ↔ U * Q j = Q j * U := by
  constructor
  · intro h
    have hout : ∑ l ∈ Finset.univ.erase j, frobSq (Q l * U * Q j) = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [h i (Finset.mem_erase.mp hi).1, frobSq_zero]
    have hin := hQ.incoming_eq_outgoing hUl hUr j
    rw [hout] at hin
    have hin0 : ∀ k : σ, k ≠ j → Q j * U * Q k = 0 := by
      intro k hk
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        exact frobSq_nonneg _)).mp hin k (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
      exact (frobSq_eq_zero_iff _).mp this
    have hres : (1 - Q j) * U * Q j = 0 := by
      rw [hQ.one_sub_mul_mul]
      exact Finset.sum_eq_zero fun i hi => h i (Finset.mem_erase.mp hi).1
    have hres' : Q j * U * (1 - Q j) = 0 := by
      have h1 : (1 : Matrix ι ι ℂ) - Q j = ∑ i ∈ Finset.univ.erase j, Q i := by
        rw [← hQ.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        abel
      rw [h1, Finset.mul_sum]
      exact Finset.sum_eq_zero fun k hk => hin0 k (Finset.mem_erase.mp hk).1
    have e1 : U * Q j = Q j * U * Q j := by
      have : (1 - Q j) * U * Q j = U * Q j - Q j * U * Q j := by
        simp only [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc]
      rw [this] at hres
      exact sub_eq_zero.mp hres
    have e2 : Q j * U = Q j * U * Q j := by
      have : Q j * U * (1 - Q j) = Q j * U - Q j * U * Q j := by
        rw [Matrix.mul_sub, Matrix.mul_one]
      rw [this] at hres'
      exact sub_eq_zero.mp hres'
    rw [e1, ← e2]
  · intro h i hi
    calc Q i * U * Q j = Q i * (U * Q j) := by rw [Matrix.mul_assoc]
      _ = Q i * (Q j * U) := by rw [h]
      _ = (Q i * Q j) * U := by rw [Matrix.mul_assoc]
      _ = 0 := by rw [hQ.mul_ne hi, Matrix.zero_mul]

end OrthogonalProjectorFamily

/-! ### Theorem 3.3: Composition-to-Path Inclusion -/ 

section Composition
variable {ι : Type*} [Fintype ι]

/-- **Theorem 3.3 (Composition-to-Path Inclusion), factor form.**
If `Q_i U₂ Q_k U₁ Q_j ≠ 0`, then both adjacent blocks are nonzero. -/ 
theorem composition_ne_zero_imp_factors (Qi Qk Qj U1 U2 : Matrix ι ι ℂ)
    (h : Qi * U2 * Qk * U1 * Qj ≠ 0) :
    Qk * U1 * Qj ≠ 0 ∧ Qi * U2 * Qk ≠ 0 := by
  constructor
  · intro hB; apply h; rw [show Qi * U2 * Qk * U1 * Qj = Qi * U2 * (Qk * U1 * Qj) by
      simp only [Matrix.mul_assoc], hB, Matrix.mul_zero]
  · intro hA; apply h; rw [show Qi * U2 * Qk * U1 * Qj = (Qi * U2 * Qk) * U1 * Qj by
      simp only [Matrix.mul_assoc], hA, Matrix.zero_mul, Matrix.zero_mul]

/-- The two-step support relation: `j → k` and `k → i` for some declared generators. -/ 
def TwoStepSupport {γ : Type*} (T : γ → Matrix ι ι ℂ) (Q : σ → Matrix ι ι ℂ) (j k i : σ) : Prop :=
  (∃ g1, Q k * T g1 * Q j ≠ 0) ∧ (∃ g2, Q i * T g2 * Q k ≠ 0)

/-- The two-step composition relation through `k`: some ordered generator pair has
`Q_i T g₂ Q_k T g₁ Q_j ≠ 0`. -/ 
def TwoStepComposition {γ : Type*} (T : γ → Matrix ι ι ℂ) (Q : σ → Matrix ι ι ℂ) (j k i : σ) : Prop :=
  ∃ g1 g2, Q i * T g2 * Q k * T g1 * Q j ≠ 0

/-- **Theorem 3.3.** A composition-active triple `(j, k, i)` is a two-step support path. -/ 
theorem twoStepComposition_imp_twoStepSupport {σ γ : Type*} (T : γ → Matrix ι ι ℂ)
    (Q : σ → Matrix ι ι ℂ) (j k i : σ) :
    TwoStepComposition T Q j k i → TwoStepSupport T Q j k i := by
  rintro ⟨g1, g2, h⟩
  obtain ⟨h1, h2⟩ := composition_ne_zero_imp_factors (Q i) (Q k) (Q j) (T g1) (T g2) h
  exact ⟨⟨g1, h1⟩, ⟨g2, h2⟩⟩

/-- **Theorem 3.3, graph form.** `j ⇒ i` in the two-step composition graph implies
`j ⇝ i` in the square of the support graph. -/ 
theorem compositionGraph_subset_supportGraphSq {σ γ : Type*} (T : γ → Matrix ι ι ℂ)
    (Q : σ → Matrix ι ι ℂ) (j i : σ) :
    (∃ k, TwoStepComposition T Q j k i) → (∃ k, TwoStepSupport T Q j k i) := by
  rintro ⟨k, hk⟩
  exact ⟨k, twoStepComposition_imp_twoStepSupport T Q j k i hk⟩

/-- A path-level obstruction triple (Definition 3.5): a two-step support path whose every
declared two-step product vanishes. -/ 
def PathObstruction {σ γ : Type*} (T : γ → Matrix ι ι ℂ) (Q : σ → Matrix ι ι ℂ) (j k i : σ) : Prop :=
  TwoStepSupport T Q j k i ∧ ∀ g1 g2, Q i * T g2 * Q k * T g1 * Q j = 0

end Composition

/-! ### Theorem 4.1 and Proposition 4.5: the Image--Kernel Criterion -/ 

section ImageKernel
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem toLin'_mul_apply (A B : Matrix ι ι ℂ) (v : ι → ℂ) :
    Matrix.toLin' (A * B) v = Matrix.toLin' A (Matrix.toLin' B v) := by
  rw [Matrix.toLin'_mul]; rfl

/-- **Theorem 4.1 (Image--Kernel Criterion).** For matrices `A`, `B`,
`A B = 0 ↔ im B ⊆ ker A`. -/ 
theorem image_kernel_criterion (A B : Matrix ι ι ℂ) :
    A * B = 0 ↔ LinearMap.range (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A) := by
  calc
    A * B = 0 ↔ (Matrix.toLin' A).comp (Matrix.toLin' B) = 0 := by
      constructor
      · intro h
        apply LinearMap.ext
        intro v
        have hv : Matrix.toLin' (A * B) v = 0 := by
          rw [h]
          simp
        simpa [LinearMap.comp_apply] using hv
      · intro h
        apply Matrix.toLin'.injective
        rw [Matrix.toLin'_mul]
        simpa using h
    _ ↔ LinearMap.range (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A) :=
      linearMap_comp_eq_zero_iff_range_le_ker (Matrix.toLin' A) (Matrix.toLin' B)

/-- **Theorem 4.1**, vector form: `A B = 0 ↔ ∀ v, A (B v) = 0`. -/ 
theorem mul_eq_zero_iff_forall_mulVec (A B : Matrix ι ι ℂ) :
    A * B = 0 ↔ ∀ v, A.mulVec (B.mulVec v) = 0 := by
  rw [image_kernel_criterion]
  constructor
  · intro h v
    have := h (show Matrix.toLin' B v ∈ LinearMap.range (Matrix.toLin' B) from ⟨v, rfl⟩)
    simpa [LinearMap.mem_ker, Matrix.toLin'_apply] using this
  · rintro h w ⟨v, rfl⟩
    rw [LinearMap.mem_ker]
    simpa [Matrix.toLin'_apply] using h v

/-- **Theorem 4.1**, nonzero form: `A B ≠ 0 ↔ ¬ (im B ⊆ ker A)`. -/ 
theorem mul_ne_zero_iff_not_range_le_ker (A B : Matrix ι ι ℂ) :
    A * B ≠ 0 ↔ ¬ LinearMap.range (Matrix.toLin' B) ≤ LinearMap.ker (Matrix.toLin' A) :=
  not_congr (image_kernel_criterion A B)

theorem matrix_mul_ne_zero_iff_toLin_comp_ne_zero (A B : Matrix ι ι ℂ) :
    A * B ≠ 0 ↔ (Matrix.toLin' A).comp (Matrix.toLin' B) ≠ 0 := by
  constructor
  · intro h hc
    apply h
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul]
    simpa using hc
  · intro h hab
    apply h
    have hz : Matrix.toLin' (A * B) = 0 := by
      rw [hab]
      simp
    simpa only [Matrix.toLin'_mul] using hz

/-- **Proposition 4.5 (Exact local promotion criterion).**
`A B ≠ 0 ↔ ∃ v ∈ im B, A v ≠ 0`. -/ 
theorem promotion_criterion (A B : Matrix ι ι ℂ) :
    A * B ≠ 0 ↔ ∃ v ∈ LinearMap.range (Matrix.toLin' B), Matrix.toLin' A v ≠ 0 := by
  rw [matrix_mul_ne_zero_iff_toLin_comp_ne_zero]
  exact linearMap_comp_ne_zero_iff_exists_range (Matrix.toLin' A) (Matrix.toLin' B)

/-- **Proposition 4.5 (1).** If `B ≠ 0` and `A` is injective on `im B`, then `A B ≠ 0`. -/ 
theorem promotion_of_injective_on_range (A B : Matrix ι ι ℂ) (hB : B ≠ 0)
    (hinj : ∀ v ∈ LinearMap.range (Matrix.toLin' B), Matrix.toLin' A v = 0 → v = 0) :
    A * B ≠ 0 := by
  rw [matrix_mul_ne_zero_iff_toLin_comp_ne_zero]
  apply linearMap_comp_ne_zero_of_injective_on_range (Matrix.toLin' A) (Matrix.toLin' B)
  · intro h
    apply hB
    apply Matrix.toLin'.injective
    simpa using h
  · exact hinj

/-- **Proposition 4.5 (2).** If `im B = im Q` and `A = A₀ Q` is nonzero... stated as:
if `im B = im Qk` and `A` does not vanish on `im Qk`, then `A B ≠ 0`. -/ 
theorem promotion_of_range_eq (A B Qk : Matrix ι ι ℂ)
    (hrange : LinearMap.range (Matrix.toLin' B) = LinearMap.range (Matrix.toLin' Qk))
    (hA : ∃ v ∈ LinearMap.range (Matrix.toLin' Qk), Matrix.toLin' A v ≠ 0) :
    A * B ≠ 0 := by
  rw [matrix_mul_ne_zero_iff_toLin_comp_ne_zero]
  exact linearMap_comp_ne_zero_of_range_eq (Matrix.toLin' A) (Matrix.toLin' B) (Matrix.toLin' Qk)
    hrange hA

end ImageKernel

/-! ### Theorem 4.2, Corollary 4.3, Corollary 4.4: block-support obstructions -/

section Blocks
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {β : Type*} [Fintype β]

/-- A finite orthogonal decomposition of the identity into physical-block projectors `Pi b`. -/
structure BlockDecomposition (Pi : β → Matrix ι ι ℂ) : Prop where
  sum_eq_one : (∑ b : β, Pi b) = 1
  mul_self : ∀ b : β, Pi b * Pi b = Pi b
  mul_ne : ∀ {b c : β}, b ≠ c → Pi b * Pi c = 0

/-- `M` preserves the physical blocks: `[M, Pi b] = 0` for every `b`. -/
def BlockPreserving (Pi : β → Matrix ι ι ℂ) (M : Matrix ι ι ℂ) : Prop :=
  ∀ b, M * Pi b = Pi b * M

/-- Physical-block support `BlockSupp(P) = {b : Pi b * P ≠ 0}` (as a predicate). -/
def BlockSupported (Pi : β → Matrix ι ι ℂ) (P : Matrix ι ι ℂ) (b : β) : Prop := Pi b * P ≠ 0

/-- Disjoint endpoint block support: for every block `b`, `Pi b Q_i = 0` or `Pi b Q_j = 0`. -/
def DisjointBlockSupport (Pi : β → Matrix ι ι ℂ) (Qi Qj : Matrix ι ι ℂ) : Prop :=
  ∀ b, Pi b * Qi = 0 ∨ Pi b * Qj = 0

variable {Pi : β → Matrix ι ι ℂ}

theorem BlockPreserving.mul {M N : Matrix ι ι ℂ} (hM : BlockPreserving Pi M)
    (hN : BlockPreserving Pi N) : BlockPreserving Pi (M * N) := by
  intro b
  rw [Matrix.mul_assoc, hN b, ← Matrix.mul_assoc, hM b, Matrix.mul_assoc]

theorem BlockPreserving.one : BlockPreserving Pi (1 : Matrix ι ι ℂ) := by
  intro b; rw [Matrix.one_mul, Matrix.mul_one]

theorem block_component_eq_zero (hPi : BlockDecomposition Pi) {M : Matrix ι ι ℂ}
    (hM : BlockPreserving Pi M) (h : ∀ b, Pi b * M * Pi b = 0) : M = 0 := by
  have hdiag : ∀ b, Pi b * M = Pi b * M * Pi b := by
    intro b
    have hb := congrArg (fun X => Pi b * X) (hM b)
    simp only [← Matrix.mul_assoc, hPi.mul_self] at hb
    exact hb.symm
  calc M = (∑ b : β, Pi b) * M := by rw [hPi.sum_eq_one, Matrix.one_mul]
    _ = ∑ b : β, Pi b * M := by rw [Finset.sum_mul]
    _ = ∑ b : β, Pi b * M * Pi b := Finset.sum_congr rfl fun b _ => hdiag b
    _ = 0 := Finset.sum_eq_zero fun b _ => h b

/-- **Corollary 4.3 (Hybrid sectors do not switch blocks), operator form.**
A block-preserving matrix has no component between distinct physical blocks:
`Pi a * M * Pi b = 0` for `a ≠ b`. -/
theorem no_block_switching (hPi : BlockDecomposition Pi) {M : Matrix ι ι ℂ}
    (hM : BlockPreserving Pi M) {a b : β} (hab : a ≠ b) : Pi a * M * Pi b = 0 := by
  have hb := hM b
  calc Pi a * M * Pi b = Pi a * (M * Pi b) := by rw [Matrix.mul_assoc]
    _ = Pi a * (Pi b * M) := by rw [← hb]
    _ = (Pi a * Pi b) * M := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hPi.mul_ne hab, Matrix.zero_mul]

/-- A **routed step** `(U, P)` applies the transport map `U` and then reinserts the sector
projector `P`. -/
abbrev Step (ι : Type*) := Matrix ι ι ℂ × Matrix ι ι ℂ

/-- The projected composition `Q_i (∏ (U_r Q_{k_r})) U_0 Q_j` along a list of routed steps,
with `U₀` the first transport map. Length `L = steps.length + 1 ≥ 1`. -/
def routedComposition (Qi Qj U0 : Matrix ι ι ℂ) (steps : List (Step ι)) : Matrix ι ι ℂ :=
  Qi * (steps.map (fun s => s.1 * s.2)).prod * U0 * Qj

theorem routedComposition_nil (Qi Qj U0 : Matrix ι ι ℂ) :
    routedComposition Qi Qj U0 [] = Qi * U0 * Qj := by
  simp [routedComposition]

theorem routedComposition_cons (Qi Qj U0 : Matrix ι ι ℂ) (s : Step ι) (steps : List (Step ι)) :
    routedComposition Qi Qj U0 (s :: steps) =
      Qi * s.1 * s.2 * (steps.map (fun s => s.1 * s.2)).prod * U0 * Qj := by
  simp only [routedComposition, List.map_cons, List.prod_cons, Matrix.mul_assoc]

variable {steps : List (Step ι)}

theorem routed_blockPreserving (hstep : ∀ s ∈ steps, BlockPreserving Pi s.1 ∧ BlockPreserving Pi s.2) :
    BlockPreserving Pi ((steps.map (fun s : Step ι => s.1 * s.2)).prod) := by
  induction steps with
  | nil => simpa using BlockPreserving.one (Pi := Pi)
  | cons s t ih =>
    simp only [List.map_cons, List.prod_cons]
    exact BlockPreserving.mul
      (BlockPreserving.mul (hstep s (by simp)).1 (hstep s (by simp)).2)
      (ih fun u hu => hstep u (by simp [hu]))

/-- **Theorem 4.2 / Corollary 4.4 (Disjoint Endpoint Block-Support Obstruction, all lengths).**
If the physical-block projectors decompose the identity, every transport map and every sector
projector preserves the blocks, and the endpoint projectors `Q_i`, `Q_j` have disjoint block
support, then every routed projected composition of any finite length `L ≥ 1` vanishes:
`Q_i (∏_r U_r Q_{k_r}) U_0 Q_j = 0`. -/
theorem all_length_block_obstruction (hPi : BlockDecomposition Pi)
    {Qi Qj U0 : Matrix ι ι ℂ} {steps : List (Step ι)}
    (hQi : BlockPreserving Pi Qi) (hQj : BlockPreserving Pi Qj) (hU0 : BlockPreserving Pi U0)
    (hsteps : ∀ s ∈ steps, BlockPreserving Pi s.1 ∧ BlockPreserving Pi s.2)
    (hdisj : DisjointBlockSupport Pi Qi Qj) :
    routedComposition Qi Qj U0 steps = 0 := by
  have hP := routed_blockPreserving (Pi := Pi) hsteps
  have hAll : BlockPreserving Pi (routedComposition Qi Qj U0 steps) :=
    BlockPreserving.mul (BlockPreserving.mul (BlockPreserving.mul hQi hP) hU0) hQj
  apply block_component_eq_zero hPi hAll
  intro b
  -- move `Pi b` next to the endpoint projectors
  have hcommR : ∀ M : Matrix ι ι ℂ, BlockPreserving Pi M → M * Pi b = Pi b * M := fun M hM => hM b
  have key : Pi b * routedComposition Qi Qj U0 steps * Pi b =
      (Pi b * Qi) * ((steps.map (fun s : Step ι => s.1 * s.2)).prod * U0) * (Qj * Pi b) := by
    unfold routedComposition
    simp only [Matrix.mul_assoc]
  rw [key]
  have hQjb : Qj * Pi b = Pi b * Qj := hQj b
  rcases hdisj b with h | h
  · rw [h, Matrix.zero_mul, Matrix.zero_mul]
  · rw [hQjb, h, Matrix.mul_zero]

/-- **Theorem 4.2**, direct (length-one) form: `Q_i U Q_j = 0`. -/
theorem direct_block_obstruction (hPi : BlockDecomposition Pi)
    {Qi Qj U : Matrix ι ι ℂ}
    (hQi : BlockPreserving Pi Qi) (hQj : BlockPreserving Pi Qj) (hU : BlockPreserving Pi U)
    (hdisj : DisjointBlockSupport Pi Qi Qj) :
    Qi * U * Qj = 0 := by
  have := all_length_block_obstruction hPi (steps := []) hQi hQj hU (by simp) hdisj
  rwa [routedComposition_nil] at this

/-- **Theorem 4.2**, two-step form: `Q_i U₂ Q_k U₁ Q_j = 0` for every intermediate sector
projector `Q_k` and all transport maps `U₁`, `U₂`. -/
theorem two_step_block_obstruction (hPi : BlockDecomposition Pi)
    {Qi Qj Qk U1 U2 : Matrix ι ι ℂ}
    (hQi : BlockPreserving Pi Qi) (hQj : BlockPreserving Pi Qj) (hQk : BlockPreserving Pi Qk)
    (hU1 : BlockPreserving Pi U1) (hU2 : BlockPreserving Pi U2)
    (hdisj : DisjointBlockSupport Pi Qi Qj) :
    Qi * U2 * Qk * U1 * Qj = 0 := by
  have := all_length_block_obstruction hPi (steps := [(U2, Qk)]) hQi hQj hU1
    (by intro s hs; simp only [List.mem_singleton] at hs; subst hs; exact ⟨hU2, hQk⟩) hdisj
  simpa [routedComposition, Matrix.mul_assoc] using this

end Blocks

end Paper3
