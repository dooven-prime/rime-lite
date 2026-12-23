import TransportCoarseGraining.RubikEnergy
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Scalar Transport Markov Chain, Dirichlet Energy, and the Dynamical Coarse-Graining Defect

This module formalizes the three-layer spectral coarse-graining hierarchy
(**mass conservation -> energy fidelity -> dynamical mismatch**) over exact rationals.
-/

namespace TransportCoarseGraining
open scoped BigOperators

section AbstractMarkov

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- Weighted inner product. -/
def wInner (π u v : ι → ℚ) : ℚ := ∑ i, π i * u i * v i

/-- Action of a kernel on a function. -/
def applyK (K : ι → ι → ℚ) (u : ι → ℚ) (i : ι) : ℚ := ∑ j, K i j * u j

/-- Dirichlet form. -/
def dirichletEnergy (π : ι → ℚ) (K : ι → ι → ℚ) (f : ι → ℚ) : ℚ :=
  (1 / 2) * ∑ i, ∑ j, π i * K i j * (f i - f j) ^ 2

/-- Lifting J. -/
def lift (q : ι → κ) (g : κ → ℚ) (i : ι) : ℚ := g (q i)

/-- Coarse mass. -/
def coarseMass (π : ι → ℚ) (q : ι → κ) (C : κ) : ℚ := ∑ i, if q i = C then π i else 0

/-- Conditional expectation R. -/
def condExp (π : ι → ℚ) (q : ι → κ) (f : ι → ℚ) (C : κ) : ℚ :=
  (coarseMass π q C)⁻¹ * ∑ i, if q i = C then π i * f i else 0

/-- Conditional projection P = J ∘ R. -/
def proj (π : ι → ℚ) (q : ι → κ) (f : ι → ℚ) : ι → ℚ := lift q (condExp π q f)

/-- Coarse-grained kernel as an operator. -/
def coarseOp (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (g : κ → ℚ) : κ → ℚ :=
  condExp π q (applyK K (lift q g))

/-- Matrix entries of the coarse kernel. -/
def coarseKernel (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (C D : κ) : ℚ :=
  condExp π q (fun i => ∑ j, if q j = D then K i j else 0) C

/-- Strong lumpability. -/
def StronglyLumpable (K : ι → ι → ℚ) (q : ι → κ) : Prop :=
  ∀ i i' : ι, q i = q i' → ∀ D : κ,
    (∑ j, if q j = D then K i j else 0) = ∑ j, if q j = D then K i' j else 0

/-- Matrix of the two-step defect operator. -/
def twoStepDefect (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (C D : κ) : ℚ :=
  condExp π q (applyK K (applyK K (lift q (fun D' => if D' = D then 1 else 0)))) C -
    applyK (coarseKernel π q K)
      (applyK (coarseKernel π q K) (fun D' => if D' = D then 1 else 0)) C

/-- Weighted Hilbert-Schmidt closure defect. -/
def closureDefect (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) : ℚ :=
  ∑ i, ∑ D, π i *
    (applyK K (lift q (fun D' => if D' = D then 1 else 0)) i -
      proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) i) ^ 2 /
    coarseMass π q D

theorem wInner_comm (π u v : ι → ℚ) : wInner π u v = wInner π v u := by
  unfold wInner
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wInner_sub_left (π u v w : ι → ℚ) :
    wInner π (fun i => u i - v i) w = wInner π u w - wInner π v w := by
  unfold wInner
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem wInner_sub_right (π u v w : ι → ℚ) :
    wInner π u (fun i => v i - w i) = wInner π u v - wInner π u w := by
  unfold wInner
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_fiber_ite (q : ι → κ) (F : ι → κ → ℚ) :
    ∑ C, ∑ i, (if q i = C then F i C else 0) = ∑ i, F i (q i) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp

omit [Fintype κ] in
theorem coarseMass_pos {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (C : κ) : 0 < coarseMass π q C := by
  obtain ⟨i₀, hi₀⟩ := hq C
  unfold coarseMass
  refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ _, ?_⟩
  · split_ifs
    · exact (hπ i).le
    · exact le_rfl
  · simp [hi₀, hπ i₀]

omit [Fintype κ] in
/-- R (J g) = g. -/
theorem R_comp_J {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (g : κ → ℚ) : condExp π q (lift q g) = g := by
  funext C
  have hpos := (coarseMass_pos hπ hq C).ne'
  unfold condExp lift
  have h : ∑ i, (if q i = C then π i * g (q i) else 0) = coarseMass π q C * g C := by
    unfold coarseMass
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rw [h]
    · ring
  rw [h, ← mul_assoc, inv_mul_cancel₀ hpos, one_mul]

omit [Fintype κ] in
/-- P is idempotent. -/
theorem P_idempotent {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (f : ι → ℚ) : proj π q (proj π q f) = proj π q f := by
  unfold proj
  rw [R_comp_J hπ hq]

omit [Fintype κ] in
/-- P fixes lifted functions. -/
theorem P_lift {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (g : κ → ℚ) : proj π q (lift q g) = lift q g := by
  unfold proj
  rw [R_comp_J hπ hq]

/-- Adjointness: R = J*. -/
theorem R_adjoint_J (π : ι → ℚ) {q : ι → κ} (hm : ∀ C, coarseMass π q C ≠ 0)
    (f : ι → ℚ) (g : κ → ℚ) :
    wInner (coarseMass π q) (condExp π q f) g = wInner π f (lift q g) := by
  unfold wInner condExp lift
  have hL : ∀ C, coarseMass π q C * ((coarseMass π q C)⁻¹ *
      ∑ i, (if q i = C then π i * f i else 0)) * g C =
      ∑ i, (if q i = C then π i * f i * g C else 0) := by
    intro C
    rw [← mul_assoc, mul_inv_cancel₀ (hm C), one_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  simp_rw [hL]
  rw [sum_fiber_ite q (fun i C => π i * f i * g C)]

/-- P is self-adjoint. -/
theorem P_selfAdjoint (π : ι → ℚ) {q : ι → κ} (hm : ∀ C, coarseMass π q C ≠ 0)
    (u v : ι → ℚ) : wInner π (proj π q u) v = wInner π u (proj π q v) := by
  unfold proj
  calc wInner π (lift q (condExp π q u)) v
      = wInner π v (lift q (condExp π q u)) := wInner_comm _ _ _
    _ = wInner (coarseMass π q) (condExp π q v) (condExp π q u) :=
        (R_adjoint_J π hm v _).symm
    _ = wInner (coarseMass π q) (condExp π q u) (condExp π q v) := wInner_comm _ _ _
    _ = wInner π u (lift q (condExp π q v)) := R_adjoint_J π hm u _

/-- Detailed balance implies that K is self-adjoint. -/
theorem K_selfAdjoint (π : ι → ℚ) {K : ι → ι → ℚ}
    (hdb : ∀ i j, π i * K i j = π j * K j i) (u v : ι → ℚ) :
    wInner π (applyK K u) v = wInner π u (applyK K v) := by
  unfold wInner applyK
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  linear_combination (u i * v j) * hdb j i

/-- I - P is self-adjoint. -/
theorem oneSubP_selfAdjoint (π : ι → ℚ) {q : ι → κ} (hm : ∀ C, coarseMass π q C ≠ 0)
    (u v : ι → ℚ) :
    wInner π (fun i => u i - proj π q u i) v = wInner π u (fun i => v i - proj π q v i) := by
  rw [wInner_sub_left, wInner_sub_right, P_selfAdjoint π hm]

omit [Fintype κ] in
theorem oneSubP_proj {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (u : ι → ℚ) (i : ι) :
    proj π q u i - proj π q (proj π q u) i = 0 := by
  rw [P_idempotent hπ hq, sub_self]

/-- <(I - P) u, v> = <(I - P) u, (I - P) v>. -/
theorem oneSubP_inner_absorb (π : ι → ℚ) {q : ι → κ} (hm : ∀ C, coarseMass π q C ≠ 0)
    {hπ : ∀ i, 0 < π i} (hq : Function.Surjective q) (u v : ι → ℚ) :
    wInner π (fun i => u i - proj π q u i) v =
      wInner π (fun i => u i - proj π q u i) (fun i => v i - proj π q v i) := by
  rw [wInner_sub_right]
  have h := oneSubP_selfAdjoint π hm u (proj π q v)
  have h0 : wInner π (fun i => u i - proj π q u i) (proj π q v) = 0 := by
    rw [h]
    unfold wInner
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [show (fun i => proj π q v i - proj π q (proj π q v) i) i = 0 from oneSubP_proj hπ hq v i, mul_zero]
  rw [h0, sub_zero]

/-! ### The coarse kernel as a matrix -/

theorem coarseKernel_fun_eq (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (g : κ → ℚ) :
    applyK (coarseKernel π q K) g = coarseOp π q K g := by
  funext C
  simp only [applyK, coarseKernel, coarseOp, condExp, lift]
  -- pull constants out
  have hL : ∑ D, ((coarseMass π q C)⁻¹ *
        ∑ i, if q i = C then π i * (∑ j, if q j = D then K i j else 0) else 0) * g D =
      (coarseMass π q C)⁻¹ * ∑ i, if q i = C then
        π i * ∑ D, (∑ j, if q j = D then K i j else 0) * g D else 0 := by
    -- expand everything into triple sums
    have lhs : ∑ D, ((coarseMass π q C)⁻¹ *
          ∑ i, if q i = C then π i * (∑ j, if q j = D then K i j else 0) else 0) * g D =
        ∑ D, ∑ i, ∑ j, (coarseMass π q C)⁻¹ *
          (if q i = C then (if q j = D then π i * K i j * g D else 0) else 0) := by
      refine Finset.sum_congr rfl fun D _ => ?_
      rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q i = C
      · simp only [hi, ↓reduceIte]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · simp [hi]
    have rhs : (coarseMass π q C)⁻¹ * ∑ i, (if q i = C then
          π i * ∑ D, (∑ j, if q j = D then K i j else 0) * g D else 0) =
        ∑ i, ∑ D, ∑ j, (coarseMass π q C)⁻¹ *
          (if q i = C then (if q j = D then π i * K i j * g D else 0) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q i = C
      · simp only [hi, ↓reduceIte]
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        split_ifs <;> ring
      · simp [hi]
    rw [lhs, rhs]
    exact Finset.sum_comm
  rw [hL]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : q i = C
  · simp only [hi, ↓reduceIte]
    congr 1
    -- ∑ D, (∑ j, if q j = D then K i j else 0) * g D = ∑ j, K i j * g (q j)
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have ht : ∀ D, (if q j = D then K i j else 0) * g D =
        if q j = D then K i j * g (q j) else 0 := by
      intro D
      split_ifs with hD
      · rw [hD]
      · ring
    simp_rw [ht]
    simp
  · simp [hi]

theorem twoStepDefect_eq (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (C D : κ) :
    twoStepDefect π q K C D =
      condExp π q (applyK K (applyK K (lift q (fun D' => if D' = D then 1 else 0)))) C -
        coarseOp π q K (coarseOp π q K (fun D' => if D' = D then 1 else 0)) C := by
  unfold twoStepDefect
  rw [coarseKernel_fun_eq, coarseKernel_fun_eq]

/-! ### The two-step Gram defect identity -/

omit [Fintype κ] in
theorem R_K_P_K_J (π : ι → ℚ) (q : ι → κ) (K : ι → ι → ℚ) (g : κ → ℚ) :
    condExp π q (applyK K (proj π q (applyK K (lift q g)))) =
      coarseOp π q K (coarseOp π q K g) := by
  rfl

/-- Two-step Gram defect identity (bilinear form). -/
theorem twoStep_gram_defect {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) {K : ι → ι → ℚ}
    (hdb : ∀ i j, π i * K i j = π j * K j i) (g h : κ → ℚ) :
    wInner (coarseMass π q)
        (fun C => condExp π q (applyK K (applyK K (lift q g))) C -
          coarseOp π q K (coarseOp π q K g) C) h =
      wInner π (fun i => applyK K (lift q g) i - proj π q (applyK K (lift q g)) i)
        (fun i => applyK K (lift q h) i - proj π q (applyK K (lift q h)) i) := by
  have hm : ∀ C, coarseMass π q C ≠ 0 := fun C => (coarseMass_pos hπ hq C).ne'
  rw [wInner_sub_left]
  have h1 : wInner (coarseMass π q) (condExp π q (applyK K (applyK K (lift q g)))) h =
      wInner π (applyK K (lift q g)) (applyK K (lift q h)) := by
    rw [R_adjoint_J π hm, K_selfAdjoint π hdb]
  have h2 : wInner (coarseMass π q) (coarseOp π q K (coarseOp π q K g)) h =
      wInner π (proj π q (applyK K (lift q g))) (applyK K (lift q h)) := by
    rw [← R_K_P_K_J, R_adjoint_J π hm, K_selfAdjoint π hdb]
  rw [h1, h2, ← wInner_sub_left]
  exact oneSubP_inner_absorb π hm (hπ := hπ) hq _ _

/-- Two-step Gram defect: positive semidefiniteness. -/
theorem twoStep_gram_defect_nonneg {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) {K : ι → ι → ℚ}
    (hdb : ∀ i j, π i * K i j = π j * K j i) (g : κ → ℚ) :
    0 ≤ wInner (coarseMass π q)
        (fun C => condExp π q (applyK K (applyK K (lift q g))) C -
          coarseOp π q K (coarseOp π q K g) C) g ∧
    wInner (coarseMass π q)
        (fun C => condExp π q (applyK K (applyK K (lift q g))) C -
          coarseOp π q K (coarseOp π q K g) C) g =
      wInner π (fun i => applyK K (lift q g) i - proj π q (applyK K (lift q g)) i)
        (fun i => applyK K (lift q g) i - proj π q (applyK K (lift q g)) i) := by
  have heq := twoStep_gram_defect hπ hq hdb g g
  refine ⟨?_, heq⟩
  rw [heq]
  unfold wInner
  refine Finset.sum_nonneg fun i _ => ?_
  have hp := (hπ i).le
  nlinarith [sq_nonneg (applyK K (lift q g) i - proj π q (applyK K (lift q g)) i)]

/-! ### Zero defect iff strong lumpability -/

theorem applyK_lift_eq_blocks (q : ι → κ) (K : ι → ι → ℚ) (g : κ → ℚ) (i : ι) :
    applyK K (lift q g) i = ∑ D, (∑ j, if q j = D then K i j else 0) * g D := by
  unfold applyK lift
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : ∀ D, (if q j = D then K i j else 0) * g D =
      if q j = D then K i j * g (q j) else 0 := by
    intro D
    split_ifs with h
    · rw [h]
    · ring
  simp_rw [hterm]
  simp

omit [Fintype κ] in
/-- If u is constant on fibers then P u = u. -/
theorem proj_eq_self_of_fiber_const {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) {u : ι → ℚ} (hu : ∀ i i', q i = q i' → u i = u i') :
    proj π q u = u := by
  funext i
  have hrepr : u = lift q (fun C => u (Function.surjInv hq C)) := by
    funext i'
    simp only [lift]
    exact (hu _ _ (Function.surjInv_eq hq (q i'))).symm
  rw [hrepr, P_lift hπ hq]

/-- Strong lumpability iff K maps fiber-constant functions to fiber-constant functions. -/
theorem stronglyLumpable_iff_KJ_fiber_const (K : ι → ι → ℚ) (q : ι → κ) :
    StronglyLumpable K q ↔
      ∀ g : κ → ℚ, ∀ i i', q i = q i' → applyK K (lift q g) i = applyK K (lift q g) i' := by
  constructor
  · intro h g i i' hii'
    rw [applyK_lift_eq_blocks, applyK_lift_eq_blocks]
    refine Finset.sum_congr rfl fun D _ => ?_
    rw [h i i' hii' D]
  · intro h i i' hii' D
    have hD := h (fun D' => if D' = D then 1 else 0) i i' hii'
    rw [applyK_lift_eq_blocks, applyK_lift_eq_blocks] at hD
    simpa using hD

omit [Fintype κ] in
/-- (I - P) u = 0 iff u is constant on fibers. -/
theorem oneSubP_eq_zero_iff {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ}
    (hq : Function.Surjective q) (u : ι → ℚ) :
    (fun i => u i - proj π q u i) = 0 ↔ ∀ i i', q i = q i' → u i = u i' := by
  constructor
  · intro h i i' hii'
    have hu : ∀ k, u k = proj π q u k := by
      intro k
      have hk := congrFun h k
      simp only [Pi.zero_apply] at hk
      linarith
    rw [hu i, hu i']
    simp only [proj, lift, hii']
  · intro hu
    have hfix := proj_eq_self_of_fiber_const hπ hq hu
    funext i
    simp only [Pi.zero_apply, hfix, sub_self]

theorem wInner_self_eq_zero_iff {π : ι → ℚ} (hπ : ∀ i, 0 < π i) (u : ι → ℚ) :
    wInner π u u = 0 ↔ u = 0 := by
  constructor
  · intro h
    funext i
    unfold wInner at h
    have hnn : ∀ k ∈ Finset.univ, 0 ≤ π k * u k * u k := fun k _ => by
      have hk := (hπ k).le
      nlinarith [sq_nonneg (u k)]
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h i (Finset.mem_univ i)
    have hpi := hπ i
    simp only [Pi.zero_apply]
    rcases mul_eq_zero.mp hi with h' | h'
    · rcases mul_eq_zero.mp h' with h'' | h''
      · exact absurd h'' hpi.ne'
      · exact h''
    · exact h'
  · rintro rfl
    simp [wInner]

/-- Zero two-step defect iff strong lumpability. -/
theorem twoStep_defect_zero_iff_stronglyLumpable {π : ι → ℚ} (hπ : ∀ i, 0 < π i)
    {q : ι → κ} (hq : Function.Surjective q) {K : ι → ι → ℚ}
    (hdb : ∀ i j, π i * K i j = π j * K j i) :
    ((∀ g : κ → ℚ, condExp π q (applyK K (applyK K (lift q g))) =
        coarseOp π q K (coarseOp π q K g)) ↔
      (∀ g : κ → ℚ, (fun i => applyK K (lift q g) i -
        proj π q (applyK K (lift q g)) i) = 0)) ∧
    ((∀ g : κ → ℚ, (fun i => applyK K (lift q g) i -
        proj π q (applyK K (lift q g)) i) = 0) ↔ StronglyLumpable K q) := by
  have hB : (∀ g : κ → ℚ, (fun i => applyK K (lift q g) i -
      proj π q (applyK K (lift q g)) i) = 0) ↔ StronglyLumpable K q := by
    rw [stronglyLumpable_iff_KJ_fiber_const]
    exact forall_congr' fun g => oneSubP_eq_zero_iff hπ hq _
  refine ⟨⟨?_, ?_⟩, hB⟩
  · intro hA g
    have hq0 := (twoStep_gram_defect_nonneg hπ hq hdb g).2
    have hz : wInner π (fun i => applyK K (lift q g) i - proj π q (applyK K (lift q g)) i)
        (fun i => applyK K (lift q g) i - proj π q (applyK K (lift q g)) i) = 0 := by
      rw [← hq0, hA g]
      simp [wInner]
    exact (wInner_self_eq_zero_iff hπ _).mp hz
  · intro hB' g
    funext C
    have hg := hB' g
    have hfix : proj π q (applyK K (lift q g)) = applyK K (lift q g) := by
      funext i
      have hi := congrFun hg i
      simp only [Pi.zero_apply] at hi
      linarith
    have hrw : coarseOp π q K (coarseOp π q K g) =
        condExp π q (applyK K (proj π q (applyK K (lift q g)))) := rfl
    rw [hrw, hfix]

/-! ### The closure defect -/

/-- The closure defect equals the trace of the two-step defect matrix. -/
theorem closureDefect_eq_trace_twoStepDefect {π : ι → ℚ} (hπ : ∀ i, 0 < π i)
    {q : ι → κ} (hq : Function.Surjective q) {K : ι → ι → ℚ}
    (hdb : ∀ i j, π i * K i j = π j * K j i) :
    closureDefect π q K = ∑ C, twoStepDefect π q K C C := by
  have hm : ∀ C, coarseMass π q C ≠ 0 := fun C => (coarseMass_pos hπ hq C).ne'
  have hrhs : ∑ C, twoStepDefect π q K C C =
      ∑ D, wInner π
        (fun i => applyK K (lift q (fun D' => if D' = D then 1 else 0)) i -
          proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) i)
        (fun i => applyK K (lift q (fun D' => if D' = D then 1 else 0)) i -
          proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) i) /
        coarseMass π q D := by
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [twoStepDefect_eq]
    set e : κ → ℚ := fun D' => if D' = C then 1 else 0 with he
    have hg := twoStep_gram_defect hπ hq hdb e e
    have hdiag : wInner (coarseMass π q)
        (fun C' => condExp π q (applyK K (applyK K (lift q e))) C' -
          coarseOp π q K (coarseOp π q K e) C') e =
        coarseMass π q C * (condExp π q (applyK K (applyK K (lift q e))) C -
          coarseOp π q K (coarseOp π q K e) C) := by
      unfold wInner
      rw [Finset.sum_eq_single C]
      · simp [he]
      · intro C' _ hC'
        simp [he, hC']
      · intro hC
        exact absurd (Finset.mem_univ C) hC
    rw [hdiag] at hg
    rw [← hg, mul_div_cancel_left₀ _ (hm C)]
  rw [hrhs]
  unfold closureDefect
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ => ?_
  unfold wInner
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem closureDefect_nonneg {π : ι → ℚ} (hπ : ∀ i, 0 < π i)
    {q : ι → κ} (hq : Function.Surjective q) (K : ι → ι → ℚ) :
    0 ≤ closureDefect π q K := by
  unfold closureDefect
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun D _ => ?_
  apply div_nonneg
  · exact mul_nonneg (hπ i).le (sq_nonneg _)
  · exact (coarseMass_pos hπ hq D).le

/-- The closure defect vanishes iff the quotient is strongly lumpable. -/
theorem closureDefect_eq_zero_iff_stronglyLumpable {π : ι → ℚ} (hπ : ∀ i, 0 < π i)
    {q : ι → κ} (hq : Function.Surjective q) (K : ι → ι → ℚ) :
    closureDefect π q K = 0 ↔ StronglyLumpable K q := by
  rw [stronglyLumpable_iff_KJ_fiber_const]
  constructor
  · intro h g i i' hii'
    have hnn : ∀ i ∈ Finset.univ, 0 ≤ ∑ D, π i *
        (applyK K (lift q (fun D' => if D' = D then 1 else 0)) i -
          proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) i) ^ 2 /
        coarseMass π q D := by
      intro i _
      refine Finset.sum_nonneg fun D _ => ?_
      exact div_nonneg (mul_nonneg (hπ i).le (sq_nonneg _)) (coarseMass_pos hπ hq D).le
    unfold closureDefect at h
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
    have hzero : ∀ D k, applyK K (lift q (fun D' => if D' = D then 1 else 0)) k -
        proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) k = 0 := by
      intro D k
      have hk := hall k (Finset.mem_univ k)
      have hnn2 : ∀ D ∈ Finset.univ, 0 ≤ π k *
          (applyK K (lift q (fun D' => if D' = D then 1 else 0)) k -
            proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) k) ^ 2 /
          coarseMass π q D := fun D _ =>
        div_nonneg (mul_nonneg (hπ k).le (sq_nonneg _)) (coarseMass_pos hπ hq D).le
      have hD := (Finset.sum_eq_zero_iff_of_nonneg hnn2).mp hk D (Finset.mem_univ D)
      have hmD := coarseMass_pos hπ hq D
      have hpk := hπ k
      rcases div_eq_zero_iff.mp hD with h' | h'
      · rcases mul_eq_zero.mp h' with h'' | h''
        · exact absurd h'' hpk.ne'
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h''
      · exact absurd h' hmD.ne'
    have hconst : ∀ D, ∀ k k', q k = q k' →
        applyK K (lift q (fun D' => if D' = D then 1 else 0)) k =
        applyK K (lift q (fun D' => if D' = D then 1 else 0)) k' := by
      intro D k k' hkk'
      have h1 := hzero D k
      have h2 := hzero D k'
      have hp : proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) k =
          proj π q (applyK K (lift q (fun D' => if D' = D then 1 else 0))) k' := by
        simp only [proj, lift, hkk']
      linarith
    rw [applyK_lift_eq_blocks, applyK_lift_eq_blocks]
    refine Finset.sum_congr rfl fun D _ => ?_
    have hD := hconst D i i' hii'
    rw [applyK_lift_eq_blocks, applyK_lift_eq_blocks] at hD
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hD
    rw [hD]
  · intro h
    unfold closureDefect
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun D _ => ?_
    have hc : ∀ k k', q k = q k' →
        applyK K (lift q (fun D' => if D' = D then 1 else 0)) k =
        applyK K (lift q (fun D' => if D' = D then 1 else 0)) k' := h _
    have hfix := proj_eq_self_of_fiber_const hπ hq hc
    rw [hfix]
    simp

/-! ### Collision-quotient invariance of the Dirichlet / commutator energy -/

/-- Coarse weight for a general partition map. -/
def coarseWeight (W : ι → ι → ℚ) (q : ι → κ) (C D : κ) : ℚ :=
  ∑ i, ∑ j, if q i = C ∧ q j = D then W i j else 0

/-- Collision-quotient Dirichlet/commutator energy invariance (general). -/
theorem collision_energy_invariance (W : ι → ι → ℚ) (q : ι → κ) (fbar : κ → ℚ) :
    ∑ i, ∑ j, W i j * (fbar (q i) - fbar (q j)) ^ 2 =
      ∑ C, ∑ D, coarseWeight W q C D * (fbar C - fbar D) ^ 2 := by
  symm
  unfold coarseWeight
  have h1 : ∀ C D, (∑ i, ∑ j, if q i = C ∧ q j = D then W i j else 0) *
        (fbar C - fbar D) ^ 2 =
      ∑ i, ∑ j, if q i = C then
        (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0 := by
    intro C D
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : q i = C <;> by_cases hj : q j = D <;> simp [hi, hj]
  simp_rw [h1]
  symm
  have hswap : ∑ C, ∑ D, ∑ i, ∑ j, (if q i = C then
        (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) =
      ∑ i, ∑ j, ∑ C, ∑ D, (if q i = C then
        (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) := by
    calc ∑ C, ∑ D, ∑ i, ∑ j, (if q i = C then
            (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0)
        = ∑ C, ∑ i, ∑ D, ∑ j, (if q i = C then
            (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) := by
          refine Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ C, ∑ D, ∑ j, (if q i = C then
            (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) := by
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ C, ∑ j, ∑ D, (if q i = C then
            (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun C _ => ?_
          rw [Finset.sum_comm]
      _ = ∑ i, ∑ j, ∑ C, ∑ D, (if q i = C then
            (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_comm]
  rw [hswap]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hD : ∀ C, ∑ D, (if q i = C then
      (if q j = D then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0) else 0) =
      if q i = C then W i j * (fbar (q i) - fbar (q j)) ^ 2 else 0 := by
    intro C
    by_cases hi : q i = C
    · simp only [hi, ↓reduceIte]
      simp
    · simp [hi]
  simp_rw [hD]
  simp

end AbstractMarkov

/-! ## Part B. Rubik 9-sector data over exact rationals -/

section RubikData

open RubikSpectralCert Paper2

/-- Sector dimensions `d_i = dim S_i`. -/
def rubikDim (i : Fin 9) : ℚ := (p9dim i : ℚ)

/-- Rational QT spectral coordinate. -/
def rubikQQ (i : Fin 9) : ℚ := (p9QInt i : ℚ) / 6

/-- Rational HT spectral coordinate. -/
def rubikHQ (i : Fin 9) : ℚ := (p9HInt i : ℚ) / 3

/-- Rational affine spectral branch `λ_i(α) = α q_i + (1 - α) h_i`. -/
def rubikLamQ (α : ℚ) (i : Fin 9) : ℚ := α * rubikQQ i + (1 - α) * rubikHQ i

/-- Slope `λ_i' = q_i - h_i`. -/
def rubikSlopeQ (i : Fin 9) : ℚ := rubikQQ i - rubikHQ i

/-- Layer map `q : Fin 9 → Fin 6` of the collision quotient at `α = 2/3`:
`L₁ = {S₁}`, `L₂ = {S₂}`, `L₃ = {S₃}`, `L₄ = {S₄}`, `L₅ = {S₅, S₆, S₇}`, `L₆ = {S₈, S₉}`. -/
def rubikLayerOf : Fin 9 → Fin 6 := ![0, 1, 2, 3, 4, 4, 4, 5, 5]

/-- Layer dimensions. -/
def rubikLayerDim (C : Fin 6) : ℚ := (layerDim C : ℚ)

/-- Normalized transport Markov matrix `K_{ij} = W_{ij} / (18 d_i)` (scalar transport model). -/
def rubikK (i j : Fin 9) : ℚ := exactW i j / (18 * rubikDim i)

/-- Stationary distribution `π_i = d_i / 228`. -/
def rubikPi (i : Fin 9) : ℚ := rubikDim i / 228

/-- Coarse transport mass `W^(6)_{CD} = ∑_{i ∈ C} ∑_{j ∈ D} W_{ij}` over `ℚ`. -/
def rubikW6 (C D : Fin 6) : ℚ := ∑ i, ∑ j, if rubikLayerOf i = C ∧ rubikLayerOf j = D then exactW i j else 0

/-- Six-layer normalized transport matrix `K̄_{CD} = W^(6)_{CD} / (18 d_C)`. -/
def rubikK6 (C D : Fin 6) : ℚ := exactW6 C D / (18 * rubikLayerDim C)

/-- Six-layer stationary distribution `π̄_C = d_C / 228`. -/
def rubikPi6 (C : Fin 6) : ℚ := rubikLayerDim C / 228

theorem rubikLayerOf_surjective : Function.Surjective rubikLayerOf := by
  intro C
  fin_cases C
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨3, rfl⟩
  · exact ⟨4, rfl⟩
  · exact ⟨7, rfl⟩

theorem rubikW6_eq_exactW6 (C D : Fin 6) : rubikW6 C D = exactW6 C D := by
  fin_cases C <;> fin_cases D <;>
    simp [rubikW6, exactW6, exactW6_3, exactW, exactW3, rubikLayerOf, Fin.sum_univ_succ] <;> norm_num

theorem rubikW6_eq_coarseWeight (C D : Fin 6) : rubikW6 C D = coarseWeight exactW rubikLayerOf C D := rfl

set_option maxHeartbeats 4000000 in
theorem rubikK6_eq_coarseKernel (C D : Fin 6) :
    rubikK6 C D = coarseKernel rubikPi rubikLayerOf rubikK C D := by
  fin_cases C <;> fin_cases D <;>
    simp only [coarseKernel, condExp, coarseMass] <;>
    simp [rubikK6, exactW6, exactW6_3, rubikLayerDim, layerDim,
      rubikPi, rubikK, rubikDim, p9dim, exactW, exactW3, rubikLayerOf, Fin.sum_univ_succ] <;> norm_num

theorem rubikPi6_eq_coarseMass (C : Fin 6) : rubikPi6 C = coarseMass rubikPi rubikLayerOf C := by
  fin_cases C <;>
    simp [rubikPi6, rubikLayerDim, layerDim, coarseMass, rubikPi, rubikDim, p9dim,
      rubikLayerOf, Fin.sum_univ_succ] <;> norm_num

/-! ### Mass layer: hidden transport mass ratios -/

/-- Off-diagonal directed transport mass `∑_{i ≠ j} W_{ij} = 5128/3`. -/
theorem rubik_offdiag_mass :
    ∑ i : Fin 9, ∑ j : Fin 9, (if i = j then 0 else exactW i j) = 5128 / 3 := by
  simp [exactW, exactW3, Fin.sum_univ_succ]; norm_num

/-- Total transport mass `∑_{i,j} W_{ij} = 4104` and diagonal mass `7184/3`. -/
theorem rubik_total_mass :
    (∑ i : Fin 9, ∑ j : Fin 9, exactW i j) = 4104 ∧
    (∑ i : Fin 9, exactW i i) = 7184 / 3 := by
  simp [exactW, exactW3, Fin.sum_univ_succ]; norm_num

/-- Directed mass of the three hidden edges `S₅--S₆`, `S₆--S₇`, `S₈--S₉` at `α = 2/3`. -/
theorem rubik_hidden_directed_mass : 2 * (exactW 4 5 + exactW 5 6 + exactW 7 8) = 520 := by
  simp [exactW, exactW3]; norm_num

/-- The hidden directed mass is exactly the mass moved into coarse diagonal blocks beyond the
fine diagonal masses: `∑_C W^(6)_{CC} − ∑_i W_{ii} = 520`. -/
theorem rubik_hidden_mass_eq_diagonal_gain :
    (∑ C : Fin 6, exactW6 C C) - (∑ i : Fin 9, exactW i i) = 520 := by
  simp [exactW, exactW3, exactW6, exactW6_3, Fin.sum_univ_succ]; norm_num

/-- Hidden cross-sector transport mass ratio `520 / (5128/3) = 195/641`. -/
theorem rubik_hidden_cross_sector_ratio :
    (2 * (exactW 4 5 + exactW 5 6 + exactW 7 8)) /
      (∑ i : Fin 9, ∑ j : Fin 9, (if i = j then 0 else exactW i j)) = 195 / 641 := by
  simp [exactW, exactW3, Fin.sum_univ_succ]; norm_num

/-- Total-mass internalization ratio `520 / 4104 = 65/513`. -/
theorem rubik_internalization_ratio :
    (2 * (exactW 4 5 + exactW 5 6 + exactW 7 8)) / (∑ i : Fin 9, ∑ j : Fin 9, exactW i j) =
      65 / 513 := by
  simp [exactW, exactW3, Fin.sum_univ_succ]; norm_num

end RubikData

/-! ## Part C. The Rubik scalar transport Markov chain -/

section RubikMarkov

open RubikSpectralCert Paper2

theorem rubikDim_pos (i : Fin 9) : 0 < rubikDim i := by
  fin_cases i <;> norm_num [rubikDim, p9dim]

theorem rubikPi_pos (i : Fin 9) : 0 < rubikPi i := by
  unfold rubikPi
  exact div_pos (rubikDim_pos i) (by norm_num)

theorem rubikPi_sum : ∑ i : Fin 9, rubikPi i = 1 := by
  simp [rubikPi, rubikDim, p9dim, Fin.sum_univ_succ]; norm_num

theorem exactW_nonneg (i j : Fin 9) : 0 ≤ exactW i j := by
  fin_cases i <;> fin_cases j <;> norm_num [exactW, exactW3]

theorem exactW_symm (i j : Fin 9) : exactW i j = exactW j i := by
  fin_cases i <;> fin_cases j <;> norm_num [exactW, exactW3]

theorem exactW_row_sum (i : Fin 9) : ∑ j : Fin 9, exactW i j = 18 * rubikDim i := by
  fin_cases i <;> (simp [exactW, exactW3, rubikDim, p9dim, Fin.sum_univ_succ]; norm_num)

theorem rubikK_nonneg (i j : Fin 9) : 0 ≤ rubikK i j := by
  unfold rubikK
  exact div_nonneg (exactW_nonneg i j) (by have := rubikDim_pos i; positivity)

theorem rubikK_row_sum (i : Fin 9) : ∑ j : Fin 9, rubikK i j = 1 := by
  unfold rubikK
  rw [← Finset.sum_div, exactW_row_sum]
  have := rubikDim_pos i
  field_simp

/-- Detailed balance: `π_i K_{ij} = W_{ij} / 4104 = π_j K_{ji}`. -/
theorem rubikK_detailed_balance (i j : Fin 9) :
    rubikPi i * rubikK i j = exactW i j / 4104 ∧ exactW i j / 4104 = rubikPi j * rubikK j i := by
  have hi := (rubikDim_pos i).ne'
  have hj := (rubikDim_pos j).ne'
  unfold rubikPi rubikK
  constructor
  · field_simp
    ring
  · rw [exactW_symm i j]
    field_simp
    ring

theorem rubikK_detailed_balance' (i j : Fin 9) : rubikPi i * rubikK i j = rubikPi j * rubikK j i :=
  (rubikK_detailed_balance i j).1.trans (rubikK_detailed_balance i j).2

/-- `π` is stationary for `K`. -/
theorem rubikK_stationary (j : Fin 9) : ∑ i : Fin 9, rubikPi i * rubikK i j = rubikPi j := by
  have h : ∀ i, rubikPi i * rubikK i j = rubikPi j * rubikK j i := fun i => rubikK_detailed_balance' i j
  simp_rw [h]
  rw [← Finset.mul_sum, rubikK_row_sum, mul_one]

/-! ### Dirichlet energy -/

/-- Rational commutator transport energy `T(α) = ∑_{i,j} W_{ij} (λ_i(α) − λ_j(α))²`. -/
def rubikTQ (α : ℚ) : ℚ :=
  ∑ i : Fin 9, ∑ j : Fin 9, exactW i j * (rubikLamQ α i - rubikLamQ α j) ^ 2

theorem rubikTQ_eq_cast (α : ℚ) : ((rubikTQ α : ℚ) : ℝ) = rubikT (α : ℝ) := by
  rw [rubikT_eq_energyT]
  unfold rubikTQ energyT
  push_cast
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [W_eq_exact]
  simp only [affineBranch, rubikLamQ, rubikQQ, rubikHQ, rubikQ, rubikH]
  push_cast
  ring

/-- Dirichlet form of `K` in terms of `W`: `D_K(f) = (1/8208) ∑_{i,j} W_{ij} (f_i − f_j)²`. -/
theorem dirichlet_rubikK_eq (f : Fin 9 → ℚ) :
    dirichletEnergy rubikPi rubikK f =
      (1 / 8208) * ∑ i : Fin 9, ∑ j : Fin 9, exactW i j * (f i - f j) ^ 2 := by
  unfold dirichletEnergy
  have h : ∀ i j, rubikPi i * rubikK i j * (f i - f j) ^ 2 =
      (1 / 4104) * (exactW i j * (f i - f j) ^ 2) := by
    intro i j
    rw [(rubikK_detailed_balance i j).1]
    ring
  simp_rw [h, ← Finset.mul_sum]
  ring

/-- **The commutator energy is the Dirichlet energy of the scalar transport chain:**
`T(α) = 8208 · D_K(λ(α))`. -/
theorem T_eq_8208_dirichlet (α : ℚ) :
    rubikTQ α = 8208 * dirichletEnergy rubikPi rubikK (rubikLamQ α) := by
  rw [dirichlet_rubikK_eq]
  unfold rubikTQ
  ring

/-! ### Collision-quotient energy invariance at `α = 2/3` -/

/-- Layer eigenvalues of `A(2/3)` over `ℚ`. -/
def rubikLayerEigQ : Fin 6 → ℚ := ![1, 8 / 9, 7 / 9, 2 / 3, 5 / 9, 1 / 3]

theorem rubikLamQ_two_thirds_eq_layer (i : Fin 9) :
    rubikLamQ (2 / 3) i = rubikLayerEigQ (rubikLayerOf i) := by
  fin_cases i <;>
    simp [rubikLamQ, rubikQQ, rubikHQ, rubikLayerOf, rubikLayerEigQ, p9QInt, p9HInt] <;> norm_num

/-- Six-layer commutator energy `∑_{C,D} W^(6)_{CD} (λ_C − λ_D)²`. -/
def rubikT6Q : ℚ :=
  ∑ C : Fin 6, ∑ D : Fin 6, rubikW6 C D * (rubikLayerEigQ C - rubikLayerEigQ D) ^ 2

/-- **Collision-quotient Dirichlet/commutator energy invariance on the Rubik quotient:**
at `α = 2/3`, the fine energy equals the six-layer coarse energy, both equal to `1360/27`. -/
theorem rubik_collision_energy_preserved :
    rubikTQ (2 / 3) = rubikT6Q ∧ rubikT6Q = 1360 / 27 := by
  have hfine : rubikTQ (2 / 3) =
      ∑ C : Fin 6, ∑ D : Fin 6,
        coarseWeight exactW rubikLayerOf C D * (rubikLayerEigQ C - rubikLayerEigQ D) ^ 2 := by
    unfold rubikTQ
    simp_rw [rubikLamQ_two_thirds_eq_layer]
    exact collision_energy_invariance exactW rubikLayerOf rubikLayerEigQ
  have heq : rubikTQ (2 / 3) = rubikT6Q := by
    rw [hfine]
    unfold rubikT6Q
    simp_rw [← rubikW6_eq_coarseWeight]
  refine ⟨heq, ?_⟩
  rw [← heq]
  simp [rubikTQ, exactW, exactW3, rubikLamQ, rubikQQ, rubikHQ, p9QInt, p9HInt, Fin.sum_univ_succ]
  norm_num

theorem rubik_collision_energy_preserved_real : rubikT (2 / 3) = 1360 / 27 :=
  rubikT_key_values.2.2.1

end RubikMarkov

/-! ## Part D. Per-edge derivative competition at `α = 2/3` -/

section EdgeDerivatives

open RubikSpectralCert Paper2

/-- Contribution of the unordered pair `{i, j}` to the total energy:
`2 W_{ij} (λ_i(α) − λ_j(α))²` (both ordered terms together, using `W_{ij} = W_{ji}`). -/
noncomputable def edgeEnergyTerm (i j : Fin 9) (α : ℝ) : ℝ :=
  2 * W i j * (rubikLam α i - rubikLam α j) ^ 2

/-- Algebraic derivative of `edgeEnergyTerm i j`:
`4 W_{ij} (λ_i(α) − λ_j(α)) (λ_i' − λ_j')`. -/
noncomputable def edgeDeriv (i j : Fin 9) (α : ℝ) : ℝ :=
  4 * W i j * (rubikLam α i - rubikLam α j) * ((rubikQ i - rubikH i) - (rubikQ j - rubikH j))

theorem hasDerivAt_rubikLam (i : Fin 9) (α : ℝ) :
    HasDerivAt (fun β => rubikLam β i) (rubikQ i - rubikH i) α := by
  have h : (fun β => rubikLam β i) = fun β => rubikH i + β * (rubikQ i - rubikH i) := by
    funext β
    simp only [rubikLam, affineBranch]
    ring
  rw [h]
  simpa using ((hasDerivAt_id α).mul_const (rubikQ i - rubikH i)).const_add (rubikH i)

/-- `edgeDeriv i j` is the derivative of the pair energy term. -/
theorem hasDerivAt_edgeEnergyTerm (i j : Fin 9) (α : ℝ) :
    HasDerivAt (edgeEnergyTerm i j) (edgeDeriv i j α) α := by
  have hd := ((hasDerivAt_rubikLam i α).sub (hasDerivAt_rubikLam j α)).pow 2
  have := hd.const_mul (2 * W i j)
  have hfun : edgeEnergyTerm i j =
      fun y => 2 * W i j * (((fun β => rubikLam β i) - fun β => rubikLam β j) ^ 2) y := by
    funext y
    simp [edgeEnergyTerm]
  rw [hfun]
  refine this.congr_deriv ?_
  unfold edgeDeriv
  simp only [Pi.sub_apply]
  ring

/-- The ten direct edges of the Rubik transport graph (`0`-based indices). -/
def rubikDirectEdges : List (Fin 9 × Fin 9) :=
  [(1, 4), (1, 5), (2, 5), (2, 6), (3, 5), (3, 8), (4, 5), (5, 6), (6, 8), (7, 8)]

/-- The total energy is the sum of the ten pair energy terms. -/
theorem rubikT_eq_sum_edgeEnergyTerm (α : ℝ) :
    rubikT α = (rubikDirectEdges.map (fun e => edgeEnergyTerm e.1 e.2 α)).sum := by
  rw [rubikT_eq_energyT]
  simp [energyT, rubikDirectEdges, edgeEnergyTerm, Fin.sum_univ_succ, W_eq_exact, exactW, exactW3,
    affineBranch, rubikLam, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- The derivative of the total energy is the sum of the ten per-edge derivatives. -/
theorem hasDerivAt_rubikT (α : ℝ) :
    HasDerivAt rubikT ((rubikDirectEdges.map (fun e => edgeDeriv e.1 e.2 α)).sum) α := by
  have hfun : rubikT = fun β => (rubikDirectEdges.map (fun e => edgeEnergyTerm e.1 e.2 β)).sum := by
    funext β
    exact rubikT_eq_sum_edgeEnergyTerm β
  rw [hfun]
  simp only [rubikDirectEdges, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  have h := (((((((((hasDerivAt_edgeEnergyTerm 1 4 α).add (hasDerivAt_edgeEnergyTerm 1 5 α)).add
    (hasDerivAt_edgeEnergyTerm 2 5 α)).add (hasDerivAt_edgeEnergyTerm 2 6 α)).add
    (hasDerivAt_edgeEnergyTerm 3 5 α)).add (hasDerivAt_edgeEnergyTerm 3 8 α)).add
    (hasDerivAt_edgeEnergyTerm 4 5 α)).add (hasDerivAt_edgeEnergyTerm 5 6 α)).add
    (hasDerivAt_edgeEnergyTerm 6 8 α)).add (hasDerivAt_edgeEnergyTerm 7 8 α)
  have hfun2 : (fun β =>
      edgeEnergyTerm 1 4 β +
        (edgeEnergyTerm 1 5 β +
          (edgeEnergyTerm 2 5 β +
            (edgeEnergyTerm 2 6 β +
              (edgeEnergyTerm 3 5 β +
                (edgeEnergyTerm 3 8 β +
                  (edgeEnergyTerm 4 5 β +
                    (edgeEnergyTerm 5 6 β + (edgeEnergyTerm 6 8 β + (edgeEnergyTerm 7 8 β + 0))))))))))
      = edgeEnergyTerm 1 4 + edgeEnergyTerm 1 5 + edgeEnergyTerm 2 5 + edgeEnergyTerm 2 6 +
        edgeEnergyTerm 3 5 + edgeEnergyTerm 3 8 + edgeEnergyTerm 4 5 + edgeEnergyTerm 5 6 +
        edgeEnergyTerm 6 8 + edgeEnergyTerm 7 8 := by
    funext β
    simp only [Pi.add_apply]
    ring
  rw [hfun2]
  refine h.congr_deriv ?_
  ring

theorem rubikT_deriv (α : ℝ) : deriv rubikT α = (1150 / 3 : ℝ) * 2 * α - 480 := by
  have h : HasDerivAt rubikT ((1150 / 3 : ℝ) * 2 * α - 480) α := by
    have hfun : rubikT = fun β => (1150 / 3 : ℝ) * β ^ 2 - 480 * β + 200 := by
      funext β
      exact rubikT_eq β
    rw [hfun]
    have h1 := ((hasDerivAt_pow 2 α).const_mul (1150 / 3 : ℝ))
    have h2 := (hasDerivAt_id α).const_mul (480 : ℝ)
    have := (h1.sub h2).add_const 200
    refine this.congr_deriv ?_
    ring
  exact h.deriv

theorem rubikT_deriv_two_thirds : deriv rubikT (2 / 3) = 280 / 9 := by
  rw [rubikT_deriv]
  norm_num

/-- Exact per-edge contributions to `T'(2/3)`. -/
theorem edgeDeriv_two_thirds_values :
    edgeDeriv 1 4 (2 / 3) = 16 / 9 ∧
    edgeDeriv 1 5 (2 / 3) = 0 ∧
    edgeDeriv 2 5 (2 / 3) = 208 / 9 ∧
    edgeDeriv 2 6 (2 / 3) = -208 / 9 ∧
    edgeDeriv 3 5 (2 / 3) = -64 / 3 ∧
    edgeDeriv 3 8 (2 / 3) = -8 ∧
    edgeDeriv 4 5 (2 / 3) = 0 ∧
    edgeDeriv 5 6 (2 / 3) = 0 ∧
    edgeDeriv 6 8 (2 / 3) = 176 / 3 ∧
    edgeDeriv 7 8 (2 / 3) = 0 := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9, w10⟩ := exact_10_edge_weights
  simp only [edgeDeriv, rubikLam, affineBranch, rubikQ, rubikH, w1, w2, w3, w4, w5, w6, w7, w8,
    w9, w10]
  simp only [p9QInt, p9HInt, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  norm_num

/-- Exact cancellation `T'_{36}(2/3) + T'_{37}(2/3) = 0` between `S₃--S₆` and `S₃--S₇`. -/
theorem edgeDeriv_36_add_37_eq_zero : edgeDeriv 2 5 (2 / 3) + edgeDeriv 2 6 (2 / 3) = 0 := by
  have h := edgeDeriv_two_thirds_values
  rw [h.2.2.1, h.2.2.2.1]
  norm_num

/-- The three edges `S₃--S₇`, `S₄--S₆`, `S₄--S₉` resist the leftward shift (negative
contributions), while `S₇--S₉` (`176/3`) dominates it. -/
theorem edgeDeriv_competition_signs :
    edgeDeriv 2 6 (2 / 3) < 0 ∧ edgeDeriv 3 5 (2 / 3) < 0 ∧ edgeDeriv 3 8 (2 / 3) < 0 ∧
    edgeDeriv 1 4 (2 / 3) > 0 ∧ edgeDeriv 2 5 (2 / 3) > 0 ∧
    edgeDeriv 6 8 (2 / 3) > 0 ∧
    edgeDeriv 6 8 (2 / 3) +
      (edgeDeriv 2 6 (2 / 3) + edgeDeriv 3 5 (2 / 3) + edgeDeriv 3 8 (2 / 3)) = 56 / 9 ∧
    edgeDeriv 2 6 (2 / 3) + edgeDeriv 3 5 (2 / 3) + edgeDeriv 3 8 (2 / 3) = -472 / 9 ∧
    edgeDeriv 1 4 (2 / 3) + edgeDeriv 2 5 (2 / 3) = 224 / 9 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := edgeDeriv_two_thirds_values
  simp only [gt_iff_lt, h1, h3, h4, h5, h6, h9]
  norm_num

/-- The sum of all ten per-edge derivatives at `α = 2/3` is `T'(2/3) = 280/9 > 0`. -/
theorem sum_edgeDeriv_two_thirds :
    (rubikDirectEdges.map (fun e => edgeDeriv e.1 e.2 (2 / 3))).sum = 280 / 9 ∧
    (0 : ℝ) < 280 / 9 := by
  refine ⟨?_, by norm_num⟩
  have h := (hasDerivAt_rubikT (2 / 3)).deriv
  rw [← h, rubikT_deriv_two_thirds]

end EdgeDerivatives

/-! ## Part E. Dynamical layer: strong lumpability failure, two-step mismatch, closure defect -/

section RubikDynamics

open RubikSpectralCert Paper2

/-- Probability of moving from fine sector `i` into layer `D` in one step. -/
def rubikBlockProb (i : Fin 9) (D : Fin 6) : ℚ :=
  ∑ j, if rubikLayerOf j = D then rubikK i j else 0

/-- Two-step transition entries `(K²)_{ij}`. -/
def rubikK2 (i j : Fin 9) : ℚ := ∑ k, rubikK i k * rubikK k j

/-- Two-step transition entries `(K̄²)_{CD}`. -/
def rubikK6sq (C D : Fin 6) : ℚ := ∑ E, rubikK6 C E * rubikK6 E D

/-- **Strong lumpability fails** for the standard six-layer collision quotient:
from `S₅, S₆, S₇ ∈ L₅` the probabilities into `L₂ = {S₂}` are `4/27`, `2/351`, `0`. -/
theorem rubikK_block_probs_L5_to_L2 :
    rubikBlockProb 4 1 = 4 / 27 ∧ rubikBlockProb 5 1 = 2 / 351 ∧ rubikBlockProb 6 1 = 0 := by
  simp [rubikBlockProb, rubikK, exactW, exactW3, rubikDim, p9dim, rubikLayerOf, Fin.sum_univ_succ]
  norm_num

theorem rubikK_not_strongly_lumpable : ¬ StronglyLumpable rubikK rubikLayerOf := by
  intro h
  obtain ⟨h5, h6, -⟩ := rubikK_block_probs_L5_to_L2
  have heq := h 4 5 rfl 1
  unfold rubikBlockProb at h5 h6
  rw [h5, h6] at heq
  norm_num at heq

/-- Fine two-step probability of returning to `S₂` (equivalently to the singleton layer `L₂`). -/
theorem rubik_two_step_L2_fine : rubikK2 1 1 = 2134 / 3159 := by
  simp [rubikK2, rubikK, exactW, exactW3, rubikDim, p9dim, Fin.sum_univ_succ]
  norm_num

/-- Coarse two-step probability of returning to `L₂`. -/
theorem rubik_two_step_L2_coarse : rubikK6sq 1 1 = 317 / 477 := by
  simp [rubikK6sq, rubikK6, exactW6, exactW6_3, rubikLayerDim, layerDim, Fin.sum_univ_succ]
  norm_num

/-- **Exact two-step return mismatch** from the singleton layer `L₂ = {S₂}`:
`(K²)_{22} − (K̄²)_{L₂L₂} = 1835/167427 > 0`. -/
theorem rubik_two_step_L2_defect :
    rubikK2 1 1 - rubikK6sq 1 1 = 1835 / 167427 ∧ 0 < rubikK2 1 1 - rubikK6sq 1 1 := by
  rw [rubik_two_step_L2_fine, rubik_two_step_L2_coarse]
  norm_num

/-- The fine two-step return to `S₂` agrees with the layer-observed fine two-step return
`(R K² J)_{L₂L₂}`, since `L₂ = {S₂}` is a singleton. -/
theorem rubik_two_step_L2_fine_eq_layer_observed :
    condExp rubikPi rubikLayerOf
      (applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = 1 then 1 else 0)))) 1 =
      rubikK2 1 1 := by
  simp [condExp, coarseMass, applyK, lift, rubikK2, rubikK, rubikPi, exactW, exactW3, rubikDim,
    p9dim, rubikLayerOf, Fin.sum_univ_succ]
  norm_num

set_option maxHeartbeats 8000000 in
/-- **Exact Hilbert–Schmidt closure defect** of the Rubik six-layer quotient:
`L(P, K) = 2902418293/25378584660 > 0`. -/
theorem rubik_closureDefect_eq :
    closureDefect rubikPi rubikLayerOf rubikK = 2902418293 / 25378584660 := by
  simp [closureDefect, proj, condExp, coarseMass, applyK, lift, rubikPi, rubikK, rubikDim,
    exactW, exactW3, p9dim, rubikLayerOf, Fin.sum_univ_succ]
  norm_num

theorem rubik_closureDefect_pos : 0 < closureDefect rubikPi rubikLayerOf rubikK := by
  rw [rubik_closureDefect_eq]
  norm_num

/-- The closure defect equals the trace of the two-step defect matrix `R K² J − K̄²`. -/
theorem rubik_closureDefect_eq_trace :
    closureDefect rubikPi rubikLayerOf rubikK =
      ∑ C, twoStepDefect rubikPi rubikLayerOf rubikK C C :=
  closureDefect_eq_trace_twoStepDefect rubikPi_pos rubikLayerOf_surjective
    rubikK_detailed_balance'

/-- Instantiation of the general criterion: the closure defect vanishes iff strong lumpability. -/
theorem rubik_closureDefect_eq_zero_iff :
    closureDefect rubikPi rubikLayerOf rubikK = 0 ↔ StronglyLumpable rubikK rubikLayerOf :=
  closureDefect_eq_zero_iff_stronglyLumpable rubikPi_pos rubikLayerOf_surjective rubikK

/-- The general two-step Gram defect identity, instantiated on the Rubik quotient. -/
theorem rubik_twoStep_gram_defect (g h : Fin 6 → ℚ) :
    wInner (coarseMass rubikPi rubikLayerOf)
        (fun C => condExp rubikPi rubikLayerOf
            (applyK rubikK (applyK rubikK (lift rubikLayerOf g))) C -
          coarseOp rubikPi rubikLayerOf rubikK
            (coarseOp rubikPi rubikLayerOf rubikK g) C) h =
      wInner rubikPi
        (fun i => applyK rubikK (lift rubikLayerOf g) i -
          proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)) i)
        (fun i => applyK rubikK (lift rubikLayerOf h) i -
          proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf h)) i) :=
  twoStep_gram_defect rubikPi_pos rubikLayerOf_surjective rubikK_detailed_balance' g h


/-- Row-sum vanishing of the two-step defect matrix for any row-stochastic Markov kernel:
`∑ D, twoStepDefect π q K C D = 0`. -/
theorem twoStepDefect_row_sum {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    {π : ι → ℚ} (hπ : ∀ i, 0 < π i) {q : ι → κ} (hq : Function.Surjective q)
    {K : ι → ι → ℚ} (hrow : ∀ i, ∑ j, K i j = 1) (C : κ) :
    ∑ D, twoStepDefect π q K C D = 0 := by
  have hm : ∀ D, 0 < coarseMass π q D := fun D => by
    obtain ⟨i, rfl⟩ := hq D
    unfold coarseMass
    refine lt_of_lt_of_le (hπ i) ?_
    calc π i = (if q i = q i then π i else 0) := by simp
      _ ≤ ∑ j, if q j = q i then π j else 0 :=
        Finset.single_le_sum (f := fun j => if q j = q i then π j else 0)
          (fun j _ => by split_ifs <;> linarith [hπ j]) (Finset.mem_univ i)
  have h1 : ∀ i, ∑ D, lift q (fun D' => if D' = D then (1 : ℚ) else 0) i = 1 := by
    intro i; simp [lift]
  have hR1 : ∀ C', condExp π q (fun _ => 1) C' = 1 := fun C' => by
    simp only [condExp, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt (hm C'))
  have hKbar1 : ∀ C', ∑ D, coarseKernel π q K C' D = 1 := by
    intro C'
    have hsum : ∑ D, coarseKernel π q K C' D =
        (coarseMass π q C')⁻¹ * ∑ i, if q i = C' then π i * (∑ j, K i j) else 0 := by
      unfold coarseKernel condExp
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q i = C'
      · simp only [hi, ↓reduceIte, ← Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => by simp
      · simp [hi]
    rw [hsum]
    simp only [hrow, mul_one]
    exact inv_mul_cancel₀ (ne_of_gt (hm C'))
  have hfine : ∑ D, condExp π q
      (applyK K (applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0)))) C = 1 := by
    have hswap : ∑ D, condExp π q
        (applyK K (applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0)))) C =
        condExp π q (fun i => ∑ D, applyK K (applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0))) i) C := by
      simp only [condExp]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : q i = C
      · simp only [hi, ↓reduceIte, Finset.mul_sum]
      · simp [hi]
    rw [hswap]
    have hinner : (fun i => ∑ D, applyK K (applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0))) i) =
        fun _ => (1 : ℚ) := by
      funext i
      calc ∑ D, applyK K (applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0))) i
          = ∑ k, K i k * ∑ D, applyK K (lift q (fun D' => if D' = D then (1 : ℚ) else 0)) k := by
              simp only [applyK]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun k _ => by rw [Finset.mul_sum]
        _ = ∑ k, K i k * ∑ j, K k j * ∑ D, lift q (fun D' => if D' = D then (1 : ℚ) else 0) j := by
              refine Finset.sum_congr rfl fun k _ => ?_
              congr 1
              simp only [applyK]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
        _ = 1 := by simp [h1, hrow]
    rw [hinner, hR1]
  have hcoarse : ∑ D, applyK (coarseKernel π q K)
      (applyK (coarseKernel π q K) (fun D' => if D' = D then (1 : ℚ) else 0)) C = 1 := by
    calc ∑ D, applyK (coarseKernel π q K)
            (applyK (coarseKernel π q K) (fun D' => if D' = D then (1 : ℚ) else 0)) C
        = ∑ E, coarseKernel π q K C E *
            ∑ D, applyK (coarseKernel π q K) (fun D' => if D' = D then (1 : ℚ) else 0) E := by
            simp only [applyK]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun E _ => by rw [Finset.mul_sum]
      _ = ∑ E, coarseKernel π q K C E * ∑ D, coarseKernel π q K E D := by
            refine Finset.sum_congr rfl fun E _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun D _ => by simp [applyK]
      _ = 1 := by simp [hKbar1]
  simp only [twoStepDefect, Finset.sum_sub_distrib, hfine, hcoarse, sub_self]

/-- **All six row sums of the Rubik two-step defect matrix vanish**:
`∑ D, D_{CD} = 0` for every coarse layer `C ∈ Fin 6`. -/
theorem rubik_twoStepDefect_row_sum (C : Fin 6) :
    ∑ D, twoStepDefect rubikPi rubikLayerOf rubikK C D = 0 :=
  twoStepDefect_row_sum rubikPi_pos rubikLayerOf_surjective rubikK_row_sum C

set_option maxHeartbeats 2000000 in
/-- **Table 7.6 exact diagonal values of the Rubik two-step defect matrix `D = R K² J − K̄²`**:
`D_{LL}` for `L₁, L₂, L₃, L₄, L₅, L₆`. -/
theorem rubik_twoStepDefect_diagonal_values :
    twoStepDefect rubikPi rubikLayerOf rubikK 0 0 = 0 ∧
    twoStepDefect rubikPi rubikLayerOf rubikK 1 1 = 1835 / 167427 ∧
    twoStepDefect rubikPi rubikLayerOf rubikK 2 2 = 61 / 94446 ∧
    twoStepDefect rubikPi rubikLayerOf rubikK 3 3 = 3050144 / 76179285 ∧
    twoStepDefect rubikPi rubikLayerOf rubikK 4 4 = 137087921 / 13665391740 ∧
    twoStepDefect rubikPi rubikLayerOf rubikK 5 5 = 4750 / 90153 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · simp [twoStepDefect, condExp, coarseMass, coarseKernel, applyK, lift,
      rubikPi, rubikK, rubikDim, exactW, exactW3, p9dim, rubikLayerOf, Fin.sum_univ_succ]
    norm_num

/-! ### Corollary to Theorem 7.6: Maximal-rank two-step dynamical closure defect (`rank D = rank E = 3`) -/

/-- Matrix of the one-step hidden-subspace leakage operator `E = (I − P) K J : ℚ⁶ → ℚ⁹`. -/
def rubikE : Matrix (Fin 9) (Fin 6) ℚ := fun i D =>
  applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then 1 else 0)) i -
    proj rubikPi rubikLayerOf
      (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then 1 else 0))) i

/-- Matrix of the two-step dynamical closure defect `D = R K² J − K̄² : ℚ⁶ → ℚ⁶`. -/
def rubikD : Matrix (Fin 6) (Fin 6) ℚ := fun C D =>
  twoStepDefect rubikPi rubikLayerOf rubikK C D

/-- The 3×3 minor of `E = (I − P) K J` on fine sectors `S₅, S₆, S₈` (`4, 5, 7`) and
coarse layers `L₂, L₃, L₄` (`1, 2, 3`). -/
def rubikEMinor : Matrix (Fin 3) (Fin 3) ℚ :=
  rubikE.submatrix ![4, 5, 7] ![1, 2, 3]

/-- Exact rational entries of the 3×3 minor `E_minor`. -/
theorem rubikEMinor_eq :
    rubikEMinor =
      !![23 / 159, -13 / 106, -4 / 53;
         41 / 18603, -11 / 954, 268 / 2067;
         0, 0, -2 / 105] := by
  ext r c
  fin_cases r <;> fin_cases c <;>
  · simp [rubikEMinor, rubikE, proj, condExp, coarseMass, applyK, lift,
      rubikPi, rubikK, rubikDim, exactW, exactW3, p9dim, rubikLayerOf, Fin.sum_univ_succ]
    try norm_num

/-- Exact determinant of `E_minor`: `det E_minor = 4 / 150255 ≠ 0`. -/
theorem rubikEMinor_det : rubikEMinor.det = 4 / 150255 := by
  rw [rubikEMinor_eq, Matrix.det_fin_three]
  simp
  norm_num

/-- Linear-map form of the conditional expectation projection `P = J R : ℚ⁹ → ℚ⁹`. -/
def rubikPLin : (Fin 9 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ) where
  toFun := proj rubikPi rubikLayerOf
  map_add' u v := by
    funext i
    simp [proj, lift, condExp, mul_add, ite_add_zero, Finset.sum_add_distrib]
  map_smul' c u := by
    funext i
    simp only [proj, lift, condExp, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : (∑ j, if rubikLayerOf j = rubikLayerOf i then rubikPi j * (c * u j) else 0) =
        c * ∑ j, if rubikLayerOf j = rubikLayerOf i then rubikPi j * u j else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
    rw [hsum]; ring

/-- Linear-map form of the lifting operator `J : ℚ⁶ → ℚ⁹`. -/
def rubikJLin : (Fin 6 → ℚ) →ₗ[ℚ] (Fin 9 → ℚ) where
  toFun := lift rubikLayerOf
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem rubikE_mulVec_eq (g : Fin 6 → ℚ) :
    rubikE.mulVec g =
      fun i => applyK rubikK (lift rubikLayerOf g) i -
        proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)) i := by
  funext i
  have hKJ : ∀ k, applyK rubikK (lift rubikLayerOf g) k =
      ∑ D, applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k * g D := by
    intro k
    simp only [applyK, lift, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (rubikLayerOf j)]
    · simp
    · intro D _ hD; simp [Ne.symm hD]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hP : proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)) i =
      ∑ D, proj rubikPi rubikLayerOf
        (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0))) i * g D := by
    simp only [proj, lift, condExp]
    have h1 : (∑ k, if rubikLayerOf k = rubikLayerOf i
        then rubikPi k * applyK rubikK (lift rubikLayerOf g) k else 0) =
        ∑ D, (∑ k, if rubikLayerOf k = rubikLayerOf i
          then rubikPi k * applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k
          else 0) * g D := by
      simp_rw [hKJ]
      have hite : ∀ k : Fin 9,
          (if rubikLayerOf k = rubikLayerOf i
            then rubikPi k * ∑ D, applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k * g D
            else 0) =
          ∑ D, (if rubikLayerOf k = rubikLayerOf i
            then rubikPi k * applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k
            else 0) * g D := by
        intro k
        by_cases hk : rubikLayerOf k = rubikLayerOf i
        · simp only [hk, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => by ring
        · simp [hk]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => by rw [Finset.sum_mul]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => by ring
  simp only [Matrix.mulVec, dotProduct, rubikE, sub_mul, Finset.sum_sub_distrib]
  rw [hKJ i, hP]

private theorem rubikD_mulVec_eq (g : Fin 6 → ℚ) :
    rubikD.mulVec g =
      fun C => condExp rubikPi rubikLayerOf
          (applyK rubikK (applyK rubikK (lift rubikLayerOf g))) C -
        coarseOp rubikPi rubikLayerOf rubikK
          (coarseOp rubikPi rubikLayerOf rubikK g) C := by
  funext C
  have h1 : ∀ k, applyK rubikK (lift rubikLayerOf g) k =
      ∑ D, applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k * g D := by
    intro k
    simp only [applyK, lift, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
    rw [Finset.sum_eq_single (rubikLayerOf j)]
    · simp
    · intro D _ hD; simp [Ne.symm hD]
    · intro h; exact absurd (Finset.mem_univ _) h
  have h2 : ∀ i, applyK rubikK (applyK rubikK (lift rubikLayerOf g)) i =
      ∑ D, applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0))) i * g D := by
    intro i
    simp only [applyK]
    have hexp : ∀ k, rubikK i k * (∑ j, rubikK k j * lift rubikLayerOf g j) =
        ∑ D, (rubikK i k * applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)) k) * g D := by
      intro k
      change rubikK i k * applyK rubikK (lift rubikLayerOf g) k = _
      rw [h1 k, Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => by ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => by
      simp only [applyK, Finset.sum_mul]
  have hfine : condExp rubikPi rubikLayerOf
      (applyK rubikK (applyK rubikK (lift rubikLayerOf g))) C =
      ∑ D, condExp rubikPi rubikLayerOf
        (applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0)))) C * g D := by
    simp only [condExp]
    have hsum : (∑ i, if rubikLayerOf i = C
        then rubikPi i * applyK rubikK (applyK rubikK (lift rubikLayerOf g)) i else 0) =
        ∑ D, (∑ i, if rubikLayerOf i = C
          then rubikPi i * applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0))) i
          else 0) * g D := by
      simp_rw [h2]
      have hite : ∀ i : Fin 9,
          (if rubikLayerOf i = C
            then rubikPi i * ∑ D, applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0))) i * g D
            else 0) =
          ∑ D, (if rubikLayerOf i = C
            then rubikPi i * applyK rubikK (applyK rubikK (lift rubikLayerOf (fun D' => if D' = D then (1 : ℚ) else 0))) i
            else 0) * g D := by
        intro i
        by_cases hi : rubikLayerOf i = C
        · simp only [hi, ↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun D _ => by ring
        · simp [hi]
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun D _ => by rw [Finset.sum_mul]
    rw [hsum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun D _ => by ring
  have hcoarse : coarseOp rubikPi rubikLayerOf rubikK
      (coarseOp rubikPi rubikLayerOf rubikK g) C =
      ∑ D, applyK (coarseKernel rubikPi rubikLayerOf rubikK)
        (applyK (coarseKernel rubikPi rubikLayerOf rubikK)
          (fun D' => if D' = D then (1 : ℚ) else 0)) C * g D := by
    have hco : ∀ u, coarseOp rubikPi rubikLayerOf rubikK u =
        applyK (coarseKernel rubikPi rubikLayerOf rubikK) u :=
      fun u => (coarseKernel_fun_eq rubikPi rubikLayerOf rubikK u).symm
    rw [hco, hco]
    simp only [applyK]
    have hs : ∀ E, coarseKernel rubikPi rubikLayerOf rubikK C E *
        (∑ D', coarseKernel rubikPi rubikLayerOf rubikK E D' * g D') =
        ∑ D, (coarseKernel rubikPi rubikLayerOf rubikK C E *
          ∑ D', coarseKernel rubikPi rubikLayerOf rubikK E D' *
            (if D' = D then (1 : ℚ) else 0)) * g D := by
      intro E
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun D _ => ?_
      have hdelta : (∑ D', coarseKernel rubikPi rubikLayerOf rubikK E D' *
          (if D' = D then (1 : ℚ) else 0)) = coarseKernel rubikPi rubikLayerOf rubikK E D := by
        simp only [mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single D]
        · simp
        · intro D' _ hD'; simp [hD']
        · intro h; exact absurd (Finset.mem_univ D) h
      rw [hdelta]; ring
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun D _ => by rw [Finset.sum_mul]
  simp only [Matrix.mulVec, dotProduct, rubikD, twoStepDefect, sub_mul, Finset.sum_sub_distrib]
  rw [hfine, hcoarse]

/-- `im E ⊆ ker P`: every vector in the image of `E = (I − P) K J` lies in `ker P`. -/
theorem rubikE_range_le_ker_P :
    LinearMap.range rubikE.mulVecLin ≤ LinearMap.ker rubikPLin := by
  rintro _ ⟨g, rfl⟩
  rw [LinearMap.mem_ker]
  change proj rubikPi rubikLayerOf (rubikE.mulVec g) = 0
  rw [rubikE_mulVec_eq]
  funext i
  have hsub : proj rubikPi rubikLayerOf
      (fun k => applyK rubikK (lift rubikLayerOf g) k -
        proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)) k) =
      fun k => proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)) k -
        proj rubikPi rubikLayerOf (proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g))) k :=
    rubikPLin.map_sub (applyK rubikK (lift rubikLayerOf g))
      (proj rubikPi rubikLayerOf (applyK rubikK (lift rubikLayerOf g)))
  rw [hsub]
  have hidem := P_idempotent rubikPi_pos rubikLayerOf_surjective
    (applyK rubikK (lift rubikLayerOf g))
  simp [hidem]

/-- The hidden subspace `ker P ⊆ ℚ⁹` has dimension `9 − 6 = 3`. -/
theorem rubikP_ker_finrank : Module.finrank ℚ (LinearMap.ker rubikPLin) = 3 := by
  have hrange : LinearMap.range rubikPLin = LinearMap.range rubikJLin := by
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      exact ⟨condExp rubikPi rubikLayerOf u, rfl⟩
    · rintro _ ⟨g, rfl⟩
      exact ⟨lift rubikLayerOf g, P_lift rubikPi_pos rubikLayerOf_surjective g⟩
  have hJinj : Function.Injective rubikJLin := by
    intro g₁ g₂ h
    change lift rubikLayerOf g₁ = lift rubikLayerOf g₂ at h
    have := congrArg (condExp rubikPi rubikLayerOf) h
    simpa [R_comp_J rubikPi_pos rubikLayerOf_surjective] using this
  have hJrank : Module.finrank ℚ (LinearMap.range rubikJLin) = 6 := by
    rw [LinearMap.finrank_range_of_inj hJinj, Module.finrank_fin_fun]
  have hrn := LinearMap.finrank_range_add_finrank_ker rubikPLin
  rw [hrange, hJrank, Module.finrank_fin_fun] at hrn
  omega

/-- Gram kernel equality: `ker D = ker E`, hence `rank D = rank E`. -/
theorem rubikD_rank_eq_rubikE_rank : rubikD.rank = rubikE.rank := by
  have hker : LinearMap.ker rubikD.mulVecLin = LinearMap.ker rubikE.mulVecLin := by
    ext g
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    constructor
    · intro hD
      have hgram := rubik_twoStep_gram_defect g g
      rw [← rubikD_mulVec_eq g, ← rubikE_mulVec_eq g, hD] at hgram
      have hzero : wInner rubikPi (rubikE.mulVec g) (rubikE.mulVec g) = 0 := by
        rw [← hgram]; simp [wInner]
      funext i
      have hnonneg : ∀ j ∈ Finset.univ, 0 ≤ rubikPi j * rubikE.mulVec g j * rubikE.mulVec g j := by
        intro j _
        have : rubikPi j * rubikE.mulVec g j * rubikE.mulVec g j =
            rubikPi j * (rubikE.mulVec g j) ^ 2 := by ring
        rw [this]
        exact mul_nonneg (le_of_lt (rubikPi_pos j)) (sq_nonneg _)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero i (Finset.mem_univ i)
      have hsq : rubikPi i * (rubikE.mulVec g i) ^ 2 = 0 := by linarith
      have : (rubikE.mulVec g i) ^ 2 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left (ne_of_gt (rubikPi_pos i))
      exact sq_eq_zero_iff.mp this
    · intro hE
      have hgram := rubik_twoStep_gram_defect g (rubikD.mulVec g)
      rw [← rubikD_mulVec_eq g, ← rubikE_mulVec_eq g, hE] at hgram
      have hzero : wInner (coarseMass rubikPi rubikLayerOf) (rubikD.mulVec g) (rubikD.mulVec g) = 0 := by
        rw [hgram]; simp [wInner]
      have hm : ∀ C, 0 < coarseMass rubikPi rubikLayerOf C := fun C => by
        rw [← rubikPi6_eq_coarseMass]
        fin_cases C <;> simp [rubikPi6, rubikLayerDim, layerDim]
      funext C
      have hnonneg : ∀ C' ∈ Finset.univ,
          0 ≤ coarseMass rubikPi rubikLayerOf C' * rubikD.mulVec g C' * rubikD.mulVec g C' := by
        intro C' _
        have : coarseMass rubikPi rubikLayerOf C' * rubikD.mulVec g C' * rubikD.mulVec g C' =
            coarseMass rubikPi rubikLayerOf C' * (rubikD.mulVec g C') ^ 2 := by ring
        rw [this]
        exact mul_nonneg (le_of_lt (hm C')) (sq_nonneg _)
      have hC := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero C (Finset.mem_univ C)
      have hsq : coarseMass rubikPi rubikLayerOf C * (rubikD.mulVec g C) ^ 2 = 0 := by linarith
      have : (rubikD.mulVec g C) ^ 2 = 0 :=
        (mul_eq_zero.mp hsq).resolve_left (ne_of_gt (hm C))
      exact sq_eq_zero_iff.mp this
  have h1 := LinearMap.finrank_range_add_finrank_ker rubikD.mulVecLin
  have h2 := LinearMap.finrank_range_add_finrank_ker rubikE.mulVecLin
  rw [hker] at h1
  change Module.finrank ℚ (LinearMap.range rubikD.mulVecLin) =
    Module.finrank ℚ (LinearMap.range rubikE.mulVecLin)
  omega

/-- **Maximal rank of `E = (I − P) K J`**: `rank E = 3 = 9 − 6`. -/
theorem rubikE_rank_eq_three : rubikE.rank = 3 := by
  have hle : rubikE.rank ≤ 3 := by
    calc rubikE.rank = Module.finrank ℚ (LinearMap.range rubikE.mulVecLin) := rfl
      _ ≤ Module.finrank ℚ (LinearMap.ker rubikPLin) := Submodule.finrank_mono rubikE_range_le_ker_P
      _ = 3 := rubikP_ker_finrank
  have hge : 3 ≤ rubikE.rank := by
    have hdet : rubikEMinor.det ≠ 0 := by rw [rubikEMinor_det]; norm_num
    have hminor_rank : rubikEMinor.rank = 3 := by
      have hinj : Function.Injective rubikEMinor.mulVecLin := by
        intro u v huv
        have hunit : IsUnit rubikEMinor.det := isUnit_iff_ne_zero.mpr hdet
        have h1 : rubikEMinor.mulVec (u - v) = 0 := by
          change rubikEMinor.mulVecLin (u - v) = 0
          rw [map_sub, huv, sub_self]
        have h2 : rubikEMinor⁻¹.mulVec (rubikEMinor.mulVec (u - v)) = 0 := by
          rw [h1, Matrix.mulVec_zero]
        rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec] at h2
        exact sub_eq_zero.mp h2
      change Module.finrank ℚ (LinearMap.range rubikEMinor.mulVecLin) = 3
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
    have hsub : rubikEMinor.rank ≤ rubikE.rank := by
      let liftCols : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 6 → ℚ) :=
        { toFun := fun v D => ∑ c : Fin 3, if (![1, 2, 3] : Fin 3 → Fin 6) c = D then v c else 0
          map_add' := fun u v => by
            funext D; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
          map_smul' := fun a u => by
            funext D; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by split_ifs <;> ring }
      let projRows : (Fin 9 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
        { toFun := fun w r => w ((![4, 5, 7] : Fin 3 → Fin 9) r)
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hfac : rubikEMinor.mulVecLin = projRows.comp (rubikE.mulVecLin.comp liftCols) := by
        apply LinearMap.ext
        intro v
        funext r
        simp only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
          rubikEMinor, Matrix.submatrix_apply, projRows, liftCols, LinearMap.coe_mk, AddHom.coe_mk,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [mul_ite, mul_zero]
        rw [Finset.sum_eq_single ((![1, 2, 3] : Fin 3 → Fin 6) c)]
        · simp
        · intro D _ hD; simp [Ne.symm hD]
        · intro h; exact absurd (Finset.mem_univ _) h
      change Module.finrank ℚ (LinearMap.range rubikEMinor.mulVecLin) ≤
        Module.finrank ℚ (LinearMap.range rubikE.mulVecLin)
      rw [hfac]
      calc Module.finrank ℚ (LinearMap.range (projRows.comp (rubikE.mulVecLin.comp liftCols)))
          ≤ Module.finrank ℚ (LinearMap.range (rubikE.mulVecLin.comp liftCols)) := by
            rw [LinearMap.range_comp]
            exact Submodule.finrank_map_le _ _
        _ ≤ Module.finrank ℚ (LinearMap.range rubikE.mulVecLin) :=
            Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    omega
  omega

/-- **Corollary to Theorem 7.6 (Maximal-rank dynamical closure defect)**:
The six-layer spectral collision quotient exhibits maximal-rank two-step dynamical closure defect:
`rank D = rank E = 3 = 9 − 6`. -/
theorem rubikD_rank_eq_three : rubikD.rank = 3 := by
  rw [rubikD_rank_eq_rubikE_rank, rubikE_rank_eq_three]

end RubikDynamics

/-! ## Part F. Table 2: four-block diagonal weights -/

section BlockDiagonals

open RubikSpectralCert Paper2

/-- **Table 2, four-block diagonal weights** `(W_cp, W_ep, W_co, W_eo)` of the nine sectors. -/
theorem exact_diagonal_block_weights :
    (Wcp 0 0 = 144 ∧ Wep 0 0 = 216 ∧ Wco 0 0 = 0 ∧ Weo 0 0 = 0) ∧
    (Wcp 1 1 = 0 ∧ Wep 1 1 = 0 ∧ Wco 1 1 = 0 ∧ Weo 1 1 = 88 / 3) ∧
    (Wcp 2 2 = 0 ∧ Wep 2 2 = 432 ∧ Wco 2 2 = 0 ∧ Weo 2 2 = 36) ∧
    (Wcp 3 3 = 0 ∧ Wep 3 3 = 288 ∧ Wco 3 3 = 24 ∧ Weo 3 3 = 0) ∧
    (Wcp 4 4 = 0 ∧ Wep 4 4 = 0 ∧ Wco 4 4 = 0 ∧ Weo 4 4 = 22 / 3) ∧
    (Wcp 5 5 = 0 ∧ Wep 5 5 = 288 ∧ Wco 5 5 = 0 ∧ Weo 5 5 = 24) ∧
    (Wcp 6 6 = 240 ∧ Wep 6 6 = 360 ∧ Wco 6 6 = 48 ∧ Weo 6 6 = 30) ∧
    (Wcp 7 7 = 48 ∧ Wep 7 7 = 0 ∧ Wco 7 7 = 0 ∧ Weo 7 7 = 0) ∧
    (Wcp 8 8 = 144 ∧ Wep 8 8 = 0 ∧ Wco 8 8 = 36 ∧ Weo 8 8 = 0) := by
  have hcp : wCpInt 0 0 = 1152 ∧ wCpInt 1 1 = 0 ∧ wCpInt 2 2 = 0 ∧ wCpInt 3 3 = 0 ∧
      wCpInt 4 4 = 0 ∧ wCpInt 5 5 = 0 ∧ wCpInt 6 6 = 1920 ∧ wCpInt 7 7 = 384 ∧
      wCpInt 8 8 = 1152 := by decide
  have hep : wEpInt 0 0 = 10368 ∧ wEpInt 1 1 = 0 ∧ wEpInt 2 2 = 20736 ∧ wEpInt 3 3 = 13824 ∧
      wEpInt 4 4 = 0 ∧ wEpInt 5 5 = 13824 ∧ wEpInt 6 6 = 17280 ∧ wEpInt 7 7 = 0 ∧
      wEpInt 8 8 = 0 := by decide
  have hco : wCoInt 0 0 = 0 ∧ wCoInt 1 1 = 0 ∧ wCoInt 2 2 = 0 ∧ wCoInt 3 3 = 98304 ∧
      wCoInt 4 4 = 0 ∧ wCoInt 5 5 = 0 ∧ wCoInt 6 6 = 196608 ∧ wCoInt 7 7 = 0 ∧
      wCoInt 8 8 = 147456 := by decide
  have heo : wEoInt 0 0 = 0 ∧ wEoInt 1 1 = 16896 ∧ wEoInt 2 2 = 20736 ∧ wEoInt 3 3 = 0 ∧
      wEoInt 4 4 = 4224 ∧ wEoInt 5 5 = 13824 ∧ wEoInt 6 6 = 17280 ∧ wEoInt 7 7 = 0 ∧
      wEoInt 8 8 = 0 := by decide
  simp only [Wcp_eq_int, Wep_eq_int, Wco_eq_int, Weo_eq_int,
    hcp.1, hcp.2.1, hcp.2.2.1, hcp.2.2.2.1, hcp.2.2.2.2.1, hcp.2.2.2.2.2.1, hcp.2.2.2.2.2.2.1,
    hcp.2.2.2.2.2.2.2.1, hcp.2.2.2.2.2.2.2.2,
    hep.1, hep.2.1, hep.2.2.1, hep.2.2.2.1, hep.2.2.2.2.1, hep.2.2.2.2.2.1, hep.2.2.2.2.2.2.1,
    hep.2.2.2.2.2.2.2.1, hep.2.2.2.2.2.2.2.2,
    hco.1, hco.2.1, hco.2.2.1, hco.2.2.2.1, hco.2.2.2.2.1, hco.2.2.2.2.2.1, hco.2.2.2.2.2.2.1,
    hco.2.2.2.2.2.2.2.1, hco.2.2.2.2.2.2.2.2,
    heo.1, heo.2.1, heo.2.2.1, heo.2.2.2.1, heo.2.2.2.2.1, heo.2.2.2.2.2.1, heo.2.2.2.2.2.2.1,
    heo.2.2.2.2.2.2.2.1, heo.2.2.2.2.2.2.2.2]
  norm_num

/-- **Table 2, block-sum check:** for every sector, `W_{ii} = W_cp + W_ep + W_co + W_eo`. -/
theorem diagonal_eq_sum_blocks (i : Fin 9) :
    W i i = Wcp i i + Wep i i + Wco i i + Weo i i :=
  W_eq_sum_blocks i i

end BlockDiagonals

end TransportCoarseGraining
