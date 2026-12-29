import Paper2.DirectGraph

/-!
# Paper II v3.0 companion, part 3: Per-axis commutator support and Type I / Type II classification

Defines the three per-axis quarter-turn averages `QT_axis a` (`a : Fin 3`),
proves exact vanishing of `[QT_axis a, QT_axis c]` on `cp` and exact non-vanishing
on `ep`, `co`, `eo` for every `a ≠ c`, proves the exact sector-restricted
noncommutative support `suppNc s` (`b ∈ suppNc s ↔ ∃ a c, Π_b [QT^a, QT^c] Π_b Q_s ≠ 0`)
for all 9 sectors, proves the exact 15-pair overlap decomposition (9 Type I edges +
6 false-positive non-edges), and proves that `S8--S9` is the unique Type II edge
(carried solely on the commutative `cp` block).
-/

namespace Paper2
open Matrix Module RubikSpectralCert
open scoped Kronecker

/-- The four core blocks of the 228-dimensional cubie representation. -/
inductive CoreBlock where
  | cp | ep | co | eo
  deriving DecidableEq, Repr

instance : Fintype CoreBlock where
  elems := {.cp, .ep, .co, .eo}
  complete := fun b => by cases b <;> simp

/-- Quarter-turn move indices for each axis `a : Fin 3`.
Matches `RubikSpectralCert.genAxis` and `IsQuarter`:
- Axis 0: `0, 1, 3, 4`
- Axis 1: `6, 7, 9, 10`
- Axis 2: `12, 13, 15, 16` -/
def axisQuarterMoves : Fin 3 → List (Fin 18)
  | 0 => [0, 1, 3, 4]
  | 1 => [6, 7, 9, 10]
  | 2 => [12, 13, 15, 16]

theorem axisQuarterMoves_spec (a : Fin 3) (g : Fin 18) :
    g ∈ axisQuarterMoves a ↔ genAxis g = a ∧ IsQuarter g := by
  fin_cases a <;> fin_cases g <;> decide

private theorem kron_one_sub {m k : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) - B ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) =
      (A - B) ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) := by
  ext ⟨i, i'⟩ ⟨j, j'⟩
  simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
  ring

private theorem blockDiag4_sub {α : Type*} [CommRing α]
    (W W' : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) α)
    (X X' : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) α) (Y Y' : Matrix (Fin 8) (Fin 8) α)
    (Z Z' : Matrix (Fin 12) (Fin 12) α) :
    (blockDiag4 W X Y Z : Matrix ι ι α) - blockDiag4 W' X' Y' Z'
      = blockDiag4 (W - W') (X - X') (Y - Y') (Z - Z') := by
  rw [sub_eq_add_neg, ← neg_one_smul α (blockDiag4 W' X' Y' Z'), blockDiag4_smul, blockDiag4_add]
  simp [sub_eq_add_neg]

/-- Per-axis quarter-turn averages `QT^a = (1/4) ∑_{g ∈ axis a, quarter} ρ_b(g)`
on each of the four core blocks. -/
noncomputable def QT_axis_cp (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((4 : ℂ)⁻¹) • ((axisQuarterMoves a).map fun g => (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ)).sum

noncomputable def QT_axis_ep (a : Fin 3) : Matrix (Fin 12) (Fin 12) ℂ :=
  ((4 : ℂ)⁻¹) • ((axisQuarterMoves a).map fun g => (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ)).sum

noncomputable def QT_axis_co (a : Fin 3) : Matrix (Fin 8) (Fin 8) ℂ :=
  ((4 : ℂ)⁻¹) • ((axisQuarterMoves a).map fun g => coMat (move g)).sum

noncomputable def QT_axis_eo (a : Fin 3) : Matrix (Fin 12) (Fin 12) ℂ :=
  ((4 : ℂ)⁻¹) • ((axisQuarterMoves a).map fun g => eoMat (move g)).sum

/-- Full 228×228 per-axis quarter-turn average `QT^a` (`a : Fin 3`). -/
noncomputable def QT_axis (a : Fin 3) : Matrix ι ι ℂ :=
  ((4 : ℂ)⁻¹) • ((axisQuarterMoves a).map rho).sum

private lemma list_sum_four {α : Type*} [AddCommMonoid α] (x0 x1 x2 x3 : α) :
    [x0, x1, x2, x3].sum = x0 + x1 + x2 + x3 := by
  simp [add_assoc]

theorem QT_axis_eq (a : Fin 3) :
    QT_axis a =
      blockDiag4
        (QT_axis_cp a ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
        (QT_axis_ep a ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ))
        (QT_axis_co a)
        (QT_axis_eo a) := by
  fin_cases a <;>
  · simp only [QT_axis, QT_axis_cp, QT_axis_ep, QT_axis_co, QT_axis_eo,
      axisQuarterMoves, List.map, list_sum_four, rho,
      blockDiag4_add, blockDiag4_smul, ← add_kronecker, smul_kronecker]

/-! ### Eigenbasis per-axis sums and commutators over `ℤ` and `ℤ√(-3)` -/

def cpAxisEig (a : Fin 3) (i j : Fin 8) : ℤ :=
  match a with
  | 0 => cpConj 0 i j + cpConj 1 i j + cpConj 3 i j + cpConj 4 i j
  | 1 => cpConj 6 i j + cpConj 7 i j + cpConj 9 i j + cpConj 10 i j
  | 2 => cpConj 12 i j + cpConj 13 i j + cpConj 15 i j + cpConj 16 i j

def epAxisEig (a : Fin 3) (i j : Fin 12) : ℤ :=
  match a with
  | 0 => epConj 0 i j + epConj 1 i j + epConj 3 i j + epConj 4 i j
  | 1 => epConj 6 i j + epConj 7 i j + epConj 9 i j + epConj 10 i j
  | 2 => epConj 12 i j + epConj 13 i j + epConj 15 i j + epConj 16 i j

def eoAxisEig (a : Fin 3) (i j : Fin 12) : ℤ :=
  match a with
  | 0 => eoConj 0 i j + eoConj 1 i j + eoConj 3 i j + eoConj 4 i j
  | 1 => eoConj 6 i j + eoConj 7 i j + eoConj 9 i j + eoConj 10 i j
  | 2 => eoConj 12 i j + eoConj 13 i j + eoConj 15 i j + eoConj 16 i j

def coAxisEig (a : Fin 3) (i j : Fin 8) : ℤ√(-3) :=
  match a with
  | 0 => coConj 0 i j + coConj 1 i j + coConj 3 i j + coConj 4 i j
  | 1 => coConj 6 i j + coConj 7 i j + coConj 9 i j + coConj 10 i j
  | 2 => coConj 12 i j + coConj 13 i j + coConj 15 i j + coConj 16 i j

def cpCommEig (a c : Fin 3) (i j : Fin 8) : ℤ :=
  sum8 (fun k => cpAxisEig a i k * cpAxisEig c k j) -
  sum8 (fun k => cpAxisEig c i k * cpAxisEig a k j)

def epCommEig (a c : Fin 3) (i j : Fin 12) : ℤ :=
  sum12 (fun k => epAxisEig a i k * epAxisEig c k j) -
  sum12 (fun k => epAxisEig c i k * epAxisEig a k j)

def eoCommEig (a c : Fin 3) (i j : Fin 12) : ℤ :=
  sum12 (fun k => eoAxisEig a i k * eoAxisEig c k j) -
  sum12 (fun k => eoAxisEig c i k * eoAxisEig a k j)

def coCommEig (a c : Fin 3) (i j : Fin 8) : ℤ√(-3) :=
  sum8 (fun k => coAxisEig a i k * coAxisEig c k j) -
  sum8 (fun k => coAxisEig c i k * coAxisEig a k j)

private lemma sum8_eq_finset {α : Type} [AddCommMonoid α] (f : Fin 8 → α) :
    sum8 f = ∑ k : Fin 8, f k := by
  simp [sum8, Fin.sum_univ_eight]

private lemma sum12_eq_finset {α : Type} [AddCommMonoid α] (f : Fin 12 → α) :
    sum12 f = ∑ k : Fin 12, f k := by
  simp [sum12, Fin.sum_univ_succ, add_assoc]

private lemma conj_comm_eq {n : Type*} [Fintype n] [DecidableEq n]
    (B C X Y : Matrix n n ℂ) (hBC : B * C = 1) :
    C * (X * Y - Y * X) * B =
      (C * X * B) * (C * Y * B) - (C * Y * B) * (C * X * B) := by
  have hmul : ∀ U V : Matrix n n ℂ, C * (U * V) * B = (C * U * B) * (C * V * B) := by
    intro U V
    calc C * (U * V) * B = C * U * 1 * V * B := by simp [Matrix.mul_assoc]
      _ = C * U * (B * C) * V * B := by rw [hBC]
      _ = (C * U * B) * (C * V * B) := by simp [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.sub_mul, hmul X Y, hmul Y X]

private lemma conj_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B C M : Matrix n n ℂ) (hBC : B * C = 1) (_hCB : C * B = 1) :
    M = 0 ↔ C * M * B = 0 := by
  constructor
  · intro h; rw [h]; simp
  · intro h
    calc M = 1 * M * 1 := by simp
      _ = (B * C) * M * (B * C) := by rw [hBC]
      _ = B * (C * M * B) * C := by simp [Matrix.mul_assoc]
      _ = 0 := by rw [h]; simp

private lemma mul_blockProj_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B C M : Matrix n n ℂ) (hBC : B * C = 1) (hCB : C * B = 1) (ms : n → ℂ) :
    M * blockProj B C ms = 0 ↔ ∀ i j : n, (C * M * B) i j * ms j = 0 := by
  rw [conj_eq_zero_iff B C (M * blockProj B C ms) hBC hCB]
  have h1 : C * (M * blockProj B C ms) * B = (C * M * B) * diagonal ms := by
    unfold blockProj
    calc C * (M * (B * diagonal ms * C)) * B
        = (C * M * B) * diagonal ms * (C * B) := by simp [Matrix.mul_assoc]
      _ = (C * M * B) * diagonal ms := by rw [hCB, Matrix.mul_one]
  rw [h1]
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.mul_diagonal] using hij
  · intro h; ext i j
    simpa [Matrix.mul_diagonal] using h i j

private lemma cp_conj_entry (g : Fin 18) (i j : Fin 8) :
    (Ccp * (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ) * Bcp) i j =
      ((cpK : ℂ))⁻¹ * (cpConj g i j : ℂ) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  have hinner : ∀ k : Fin 8,
      (∑ x : Fin 8, Ccp i x * (if (move g).cp k = x then (1 : ℂ) else 0) * Bcp k j) =
      Ccp i ((move g).cp k) * Bcp k j := by
    intro k
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [(move_eq_repo g).1]
  simp [Ccp, Bcp, cpConj, sum8_eq_finset, Finset.mul_sum, mul_assoc]

private lemma ep_conj_entry (g : Fin 18) (i j : Fin 12) :
    (Cep * (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ) * Bep) i j =
      ((epK : ℂ))⁻¹ * (epConj g i j : ℂ) := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  have hinner : ∀ k : Fin 12,
      (∑ x : Fin 12, Cep i x * (if (move g).ep k = x then (1 : ℂ) else 0) * Bep k j) =
      Cep i ((move g).ep k) * Bep k j := by
    intro k
    simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  simp_rw [hinner]
  rw [(move_eq_repo g).2.2.1]
  simp [Cep, Bep, epConj, sum12_eq_finset, Finset.mul_sum, mul_assoc]

private lemma eo_conj_entry (g : Fin 18) (i j : Fin 12) :
    (Ceo * (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) * Beo) i j =
      ((eoK : ℂ))⁻¹ * (eoConj g i j : ℂ) := by
  simp only [Matrix.mul_apply, eoMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  simp only [Ceo, Beo, eoConj, sum12_eq_finset, Matrix.smul_apply, Matrix.map_apply,
    Int.coe_castRingHom, smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : ∑ l : Fin 12, ((eoK : ℂ))⁻¹ * (eoC i l : ℂ) *
      (if (move g).ep k = l then (if (move g).eo k = 0 then (1 : ℂ) else -1) else 0) *
      (eoB k j : ℂ) =
      ((eoK : ℂ))⁻¹ * (eoC i ((move g).ep k) : ℂ) *
      (if (move g).eo k = 0 then (1 : ℂ) else -1) * (eoB k j : ℂ) := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum, (move_eq_repo g).2.2.1, (move_eq_repo g).2.2.2]
  split_ifs <;> push_cast <;> ring

private lemma co_conj_entry (g : Fin 18) (i j : Fin 8) :
    (Cco * coMat (move g) * Bco) i j =
      (((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) * toC (coConj g i j) := by
  simp only [Matrix.mul_apply, coMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  simp only [Cco, Bco, coConj, sum8_eq_finset, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_sum, map_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsum : ∑ l : Fin 8, ((coK : ℂ))⁻¹ * toC (coC i l) *
      (if (move g).cp k = l then ω ^ ((move g).co k).val else 0) * toC (coB k j) =
      ((coK : ℂ))⁻¹ * toC (coC i ((move g).cp k)) * ω ^ ((move g).co k).val * toC (coB k j) := by
    simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hsum, (move_eq_repo g).1, (move_eq_repo g).2.1, toC_twoOmegaPow]
  ring

private lemma cpAxis_conj_entry (a : Fin 3) (i j : Fin 8) :
    (Ccp * QT_axis_cp a * Bcp) i j =
      ((4 : ℂ)⁻¹ * ((cpK : ℂ))⁻¹) * (cpAxisEig a i j : ℂ) := by
  fin_cases a <;>
  · simp only [QT_axis_cp, axisQuarterMoves, List.map, list_sum_four, cpAxisEig,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, cp_conj_entry, Int.cast_add]
    ring

private lemma epAxis_conj_entry (a : Fin 3) (i j : Fin 12) :
    (Cep * QT_axis_ep a * Bep) i j =
      ((4 : ℂ)⁻¹ * ((epK : ℂ))⁻¹) * (epAxisEig a i j : ℂ) := by
  fin_cases a <;>
  · simp only [QT_axis_ep, axisQuarterMoves, List.map, list_sum_four, epAxisEig,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ep_conj_entry, Int.cast_add]
    ring

private lemma eoAxis_conj_entry (a : Fin 3) (i j : Fin 12) :
    (Ceo * QT_axis_eo a * Beo) i j =
      ((4 : ℂ)⁻¹ * ((eoK : ℂ))⁻¹) * (eoAxisEig a i j : ℂ) := by
  fin_cases a <;>
  · simp only [QT_axis_eo, axisQuarterMoves, List.map, list_sum_four, eoAxisEig,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, eo_conj_entry, Int.cast_add]
    ring

private lemma coAxis_conj_entry (a : Fin 3) (i j : Fin 8) :
    (Cco * QT_axis_co a * Bco) i j =
      ((4 : ℂ)⁻¹ * ((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) * toC (coAxisEig a i j) := by
  fin_cases a <;>
  · simp only [QT_axis_co, axisQuarterMoves, List.map, list_sum_four, coAxisEig,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, co_conj_entry, map_add]
    ring

private lemma cpComm_conj_entry (a c : Fin 3) (i j : Fin 8) :
    (Ccp * (QT_axis_cp a * QT_axis_cp c - QT_axis_cp c * QT_axis_cp a) * Bcp) i j =
      (((4 : ℂ)⁻¹ * ((cpK : ℂ))⁻¹) ^ 2) * (cpCommEig a c i j : ℂ) := by
  rw [conj_comm_eq Bcp Ccp _ _ cp_invC]
  simp only [Matrix.sub_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [cpAxis_conj_entry]
  simp only [cpCommEig, sum8_eq_finset, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  simp only [mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

private lemma epComm_conj_entry (a c : Fin 3) (i j : Fin 12) :
    (Cep * (QT_axis_ep a * QT_axis_ep c - QT_axis_ep c * QT_axis_ep a) * Bep) i j =
      (((4 : ℂ)⁻¹ * ((epK : ℂ))⁻¹) ^ 2) * (epCommEig a c i j : ℂ) := by
  rw [conj_comm_eq Bep Cep _ _ ep_invC]
  simp only [Matrix.sub_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [epAxis_conj_entry]
  simp only [epCommEig, sum12_eq_finset, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  simp only [mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

private lemma eoComm_conj_entry (a c : Fin 3) (i j : Fin 12) :
    (Ceo * (QT_axis_eo a * QT_axis_eo c - QT_axis_eo c * QT_axis_eo a) * Beo) i j =
      (((4 : ℂ)⁻¹ * ((eoK : ℂ))⁻¹) ^ 2) * (eoCommEig a c i j : ℂ) := by
  rw [conj_comm_eq Beo Ceo _ _ eo_invC]
  simp only [Matrix.sub_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [eoAxis_conj_entry]
  simp only [eoCommEig, sum12_eq_finset, Int.cast_sub, Int.cast_sum, Int.cast_mul]
  simp only [mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

private lemma coComm_conj_entry (a c : Fin 3) (i j : Fin 8) :
    (Cco * (QT_axis_co a * QT_axis_co c - QT_axis_co c * QT_axis_co a) * Bco) i j =
      (((4 : ℂ)⁻¹ * ((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) ^ 2) * toC (coCommEig a c i j) := by
  rw [conj_comm_eq Bco Cco _ _ co_invC]
  simp only [Matrix.sub_apply]
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp_rw [coAxis_conj_entry]
  simp only [coCommEig, sum8_eq_finset, map_sub, map_sum, map_mul]
  simp only [mul_sub, Finset.mul_sum]
  congr 1 <;> exact Finset.sum_congr rfl fun k _ => by ring

/-! ### Exact per-axis commutator vanishing on `cp` and non-vanishing on `ep`, `co`, `eo` -/

private theorem cpCommEig_zero_all : ∀ a c : Fin 3, ∀ i j : Fin 8, cpCommEig a c i j = 0 := by
  decide +kernel

private theorem epCommEig_ne_zero_all :
    ∀ a c : Fin 3, a ≠ c → ∃ i j : Fin 12, epCommEig a c i j ≠ 0 := by
  decide +kernel

private theorem eoCommEig_ne_zero_all :
    ∀ a c : Fin 3, a ≠ c → ∃ i j : Fin 12, eoCommEig a c i j ≠ 0 := by
  decide +kernel

private theorem coCommEig_ne_zero_all :
    ∀ a c : Fin 3, a ≠ c → ∃ i j : Fin 8, coCommEig a c i j ≠ 0 := by
  decide +kernel

/-- Exact vanishing of all per-axis commutators on the `cp` block. -/
theorem QT_axis_cp_comm (a c : Fin 3) :
    QT_axis_cp a * QT_axis_cp c - QT_axis_cp c * QT_axis_cp a = 0 := by
  rw [conj_eq_zero_iff Bcp Ccp _ cp_invC cp_invC']
  ext i j
  rw [cpComm_conj_entry, cpCommEig_zero_all a c i j]
  simp

/-- Exact non-vanishing of all distinct-axis commutators on `ep`. -/
theorem QT_axis_ep_noncomm (a c : Fin 3) (hac : a ≠ c) :
    QT_axis_ep a * QT_axis_ep c - QT_axis_ep c * QT_axis_ep a ≠ 0 := by
  rw [ne_eq, conj_eq_zero_iff Bep Cep _ ep_invC ep_invC']
  obtain ⟨i, j, hij⟩ := epCommEig_ne_zero_all a c hac
  intro h
  have h0 := congrFun (congrFun h i) j
  rw [epComm_conj_entry] at h0
  have hscale : (((4 : ℂ)⁻¹ * ((epK : ℂ))⁻¹) ^ 2) ≠ 0 := by norm_num [epK]
  simp only [Matrix.zero_apply, mul_eq_zero, hscale, false_or, Int.cast_eq_zero] at h0
  exact hij h0

/-- Exact non-vanishing of all distinct-axis commutators on `eo`. -/
theorem QT_axis_eo_noncomm (a c : Fin 3) (hac : a ≠ c) :
    QT_axis_eo a * QT_axis_eo c - QT_axis_eo c * QT_axis_eo a ≠ 0 := by
  rw [ne_eq, conj_eq_zero_iff Beo Ceo _ eo_invC eo_invC']
  obtain ⟨i, j, hij⟩ := eoCommEig_ne_zero_all a c hac
  intro h
  have h0 := congrFun (congrFun h i) j
  rw [eoComm_conj_entry] at h0
  have hscale : (((4 : ℂ)⁻¹ * ((eoK : ℂ))⁻¹) ^ 2) ≠ 0 := by norm_num [eoK]
  simp only [Matrix.zero_apply, mul_eq_zero, hscale, false_or, Int.cast_eq_zero] at h0
  exact hij h0

/-- Exact non-vanishing of all distinct-axis commutators on `co`. -/
theorem QT_axis_co_noncomm (a c : Fin 3) (hac : a ≠ c) :
    QT_axis_co a * QT_axis_co c - QT_axis_co c * QT_axis_co a ≠ 0 := by
  rw [ne_eq, conj_eq_zero_iff Bco Cco _ co_invC co_invC']
  obtain ⟨i, j, hij⟩ := coCommEig_ne_zero_all a c hac
  intro h
  have h0 := congrFun (congrFun h i) j
  rw [coComm_conj_entry] at h0
  have hscale : (((4 : ℂ)⁻¹ * ((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) ^ 2) ≠ 0 := by norm_num [coK]
  simp only [Matrix.zero_apply, mul_eq_zero, hscale, false_or] at h0
  exact hij (toC_injective (by simpa using h0))

/-- Full 228×228 per-axis commutators are nonzero for every `a ≠ c`. -/
theorem QT_axis_noncomm (a c : Fin 3) (hac : a ≠ c) :
    QT_axis a * QT_axis c - QT_axis c * QT_axis a ≠ 0 := by
  rw [QT_axis_eq, QT_axis_eq, blockDiag4_mul, blockDiag4_mul, blockDiag4_sub]
  intro h
  have hep := ((blockDiag4_eq_zero_iff _ _ _ _).mp h).2.1
  rw [← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one, kron_one_sub,
    kron_one_eq_zero_iff] at hep
  exact QT_axis_ep_noncomm a c hac hep

/-! ### Exact sector-restricted noncommutative support `Supp_nc(α)` -/

/-- Exact operator-level sector-restricted noncommutative support:
block `b` lies in `Supp_nc(s)` iff there exist axes `a, c` such that
`Π_b [QT^a, QT^c] Π_b Q_s ≠ 0`. -/
def HasNoncommSupport (b : CoreBlock) (s : Fin 9) : Prop :=
  ∃ a c : Fin 3,
    match b with
    | .cp => (QT_axis_cp a * QT_axis_cp c - QT_axis_cp c * QT_axis_cp a) * Qcp s ≠ 0
    | .ep => (QT_axis_ep a * QT_axis_ep c - QT_axis_ep c * QT_axis_ep a) * Qep s ≠ 0
    | .co => (QT_axis_co a * QT_axis_co c - QT_axis_co c * QT_axis_co a) * Qco s ≠ 0
    | .eo => (QT_axis_eo a * QT_axis_eo c - QT_axis_eo c * QT_axis_eo a) * Qeo s ≠ 0

private theorem epComm_mul_Qep_zero_iff (a c : Fin 3) (s : Fin 9) :
    (QT_axis_ep a * QT_axis_ep c - QT_axis_ep c * QT_axis_ep a) * Qep s = 0 ↔
      ∀ i j : Fin 12, maskEp s j = 1 → epCommEig a c i j = 0 := by
  rw [Qep, mul_blockProj_eq_zero_iff Bep Cep _ ep_invC ep_invC']
  have hscale : (((4 : ℂ)⁻¹ * ((epK : ℂ))⁻¹) ^ 2) ≠ 0 := by norm_num [epK]
  constructor
  · intro h i j hj
    have h0 := h i j
    rw [hj, epComm_conj_entry] at h0
    simpa [hscale] using h0
  · intro h i j
    rw [epComm_conj_entry]
    by_cases hj : maskEp s j = 1
    · rw [h i j hj]; simp
    · have hj0 : maskEp s j = 0 := by unfold maskEp at hj ⊢; split_ifs at hj ⊢ <;> simp_all
      rw [hj0]; simp

private theorem eoComm_mul_Qeo_zero_iff (a c : Fin 3) (s : Fin 9) :
    (QT_axis_eo a * QT_axis_eo c - QT_axis_eo c * QT_axis_eo a) * Qeo s = 0 ↔
      ∀ i j : Fin 12, maskEo s j = 1 → eoCommEig a c i j = 0 := by
  rw [Qeo, mul_blockProj_eq_zero_iff Beo Ceo _ eo_invC eo_invC']
  have hscale : (((4 : ℂ)⁻¹ * ((eoK : ℂ))⁻¹) ^ 2) ≠ 0 := by norm_num [eoK]
  constructor
  · intro h i j hj
    have h0 := h i j
    rw [hj, eoComm_conj_entry] at h0
    simpa [hscale] using h0
  · intro h i j
    rw [eoComm_conj_entry]
    by_cases hj : maskEo s j = 1
    · rw [h i j hj]; simp
    · have hj0 : maskEo s j = 0 := by unfold maskEo at hj ⊢; split_ifs at hj ⊢ <;> simp_all
      rw [hj0]; simp

private theorem coComm_mul_Qco_zero_iff (a c : Fin 3) (s : Fin 9) :
    (QT_axis_co a * QT_axis_co c - QT_axis_co c * QT_axis_co a) * Qco s = 0 ↔
      ∀ i j : Fin 8, maskCo s j = 1 → coCommEig a c i j = 0 := by
  rw [Qco, mul_blockProj_eq_zero_iff Bco Cco _ co_invC co_invC']
  have hscale : (((4 : ℂ)⁻¹ * ((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) ^ 2) ≠ 0 := by norm_num [coK]
  constructor
  · intro h i j hj
    have h0 := h i j
    rw [hj, coComm_conj_entry] at h0
    simp only [map_one, mul_one, mul_eq_zero, hscale, false_or] at h0
    exact toC_injective (by simpa using h0)
  · intro h i j
    rw [coComm_conj_entry]
    by_cases hj : maskCo s j = 1
    · rw [h i j hj]; simp
    · have hj0 : maskCo s j = 0 := by unfold maskCo at hj ⊢; split_ifs at hj ⊢ <;> simp_all
      rw [hj0]; simp

/-- Decidable check for `HasNoncommSupport`. -/
def hasNoncommSupportB (b : CoreBlock) (s : Fin 9) : Bool :=
  match b with
  | .cp => false
  | .ep => (List.finRange 3).any fun a => (List.finRange 3).any fun c =>
      (List.finRange 12).any fun i => (List.finRange 12).any fun j =>
        decide (maskEp s j = 1 ∧ epCommEig a c i j ≠ 0)
  | .co => (List.finRange 3).any fun a => (List.finRange 3).any fun c =>
      (List.finRange 8).any fun i => (List.finRange 8).any fun j =>
        decide (maskCo s j = 1 ∧ coCommEig a c i j ≠ 0)
  | .eo => (List.finRange 3).any fun a => (List.finRange 3).any fun c =>
      (List.finRange 12).any fun i => (List.finRange 12).any fun j =>
        decide (maskEo s j = 1 ∧ eoCommEig a c i j ≠ 0)

theorem hasNoncommSupport_iff (b : CoreBlock) (s : Fin 9) :
    HasNoncommSupport b s ↔ hasNoncommSupportB b s = true := by
  cases b with
  | cp =>
    simp [HasNoncommSupport, hasNoncommSupportB, QT_axis_cp_comm]
  | ep =>
    simp only [HasNoncommSupport, hasNoncommSupportB, ne_eq, epComm_mul_Qep_zero_iff,
      List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  | co =>
    simp only [HasNoncommSupport, hasNoncommSupportB, ne_eq, coComm_mul_Qco_zero_iff,
      List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  | eo =>
    simp only [HasNoncommSupport, hasNoncommSupportB, ne_eq, eoComm_mul_Qeo_zero_iff,
      List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl

/-- `Supp_nc(s)` as a `Finset CoreBlock`, matching `HasNoncommSupport`. -/
def suppNc (s : Fin 9) : Finset CoreBlock :=
  Finset.univ.filter fun b => hasNoncommSupportB b s

theorem mem_suppNc_iff (b : CoreBlock) (s : Fin 9) :
    b ∈ suppNc s ↔ HasNoncommSupport b s := by
  simp [suppNc, hasNoncommSupport_iff]

/-! ### The sector-restricted action support `Π_b [QT^a, QT^c] Π_b Q_s ≠ 0` -/

/-- Explicit lookup table for the sector-restricted action support (0-indexed sectors).
Kernel evaluation shows that the action support is empty not only for `S1` but also for
`S7`, `S8` and `S9`. -/
def expectedActSuppB : CoreBlock → Fin 9 → Bool
  | .cp, _ => false
  | .ep, s => s == 2 || s == 3 || s == 5
  | .co, s => s == 3
  | .eo, s => s == 1 || s == 2 || s == 4 || s == 5

theorem hasNoncommSupportB_eq (b : CoreBlock) (s : Fin 9) :
    hasNoncommSupportB b s = expectedActSuppB b s := by
  cases b
  · rfl
  · revert s; decide +kernel
  · revert s; decide +kernel
  · revert s; decide +kernel

/-- `suppNc` rewritten through the explicit lookup table. -/
def actSuppTable (s : Fin 9) : Finset CoreBlock :=
  Finset.univ.filter fun b => expectedActSuppB b s

theorem suppNc_eq_table (s : Fin 9) : suppNc s = actSuppTable s := by
  unfold suppNc actSuppTable
  congr 1
  funext b
  exact congrArg (fun x => x = true) (hasNoncommSupportB_eq b s)

/-- Exact table of the sector-restricted action support
`b ∈ suppNc s ↔ ∃ a c, Π_b [QT^a, QT^c] Π_b Q_s ≠ 0` (0-indexed: `0 = S1, …, 8 = S9`).
It vanishes on `S1` (which is `G`-invariant), but also on `S7` and `S9`, which are not
`G`-invariant. Hence it does **not** reproduce the registered `Supp_nc` table of Paper II,
which lists `Supp_nc(S7) = {ep, co, eo}` and `Supp_nc(S9) = {co}`. -/
theorem exact_sectorRestricted_action_support_table :
    suppNc 0 = ∅ ∧
    suppNc 1 = {.eo} ∧
    suppNc 2 = {.ep, .eo} ∧
    suppNc 3 = {.ep, .co} ∧
    suppNc 4 = {.eo} ∧
    suppNc 5 = {.ep, .eo} ∧
    suppNc 6 = ∅ ∧
    suppNc 7 = ∅ ∧
    suppNc 8 = ∅ := by
  simp only [suppNc_eq_table]
  decide

/-! ### Physical block support `BlockSupp(Q_s) = {b : Π_b Q_s ≠ 0}` -/

private theorem blockProj_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B C : Matrix n n ℂ) (hCB : C * B = 1) (_hBC : B * C = 1) (m : n → ℂ) :
    blockProj B C m = 0 ↔ ∀ j, m j = 0 := by
  constructor
  · intro h j
    have h1 : diagonal m = 0 := by
      calc diagonal m = (C * B) * diagonal m * (C * B) := by rw [hCB]; simp
        _ = C * blockProj B C m * B := by simp only [blockProj, Matrix.mul_assoc]
        _ = 0 := by rw [h]; simp
    have h2 := congrFun (congrFun h1 j) j
    simpa using h2
  · intro h
    have : diagonal m = 0 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simpa using h i
      · simp [hij]
    simp [blockProj, this]

theorem Qcp_eq_zero_iff (s : Fin 9) : Qcp s = 0 ↔ ∀ j, maskCp s j = 0 := by
  rw [Qcp, blockProj_eq_zero_iff Bcp Ccp cp_invC' cp_invC]
  simp

theorem Qep_eq_zero_iff (s : Fin 9) : Qep s = 0 ↔ ∀ j, maskEp s j = 0 := by
  rw [Qep, blockProj_eq_zero_iff Bep Cep ep_invC' ep_invC]
  simp

theorem Qeo_eq_zero_iff (s : Fin 9) : Qeo s = 0 ↔ ∀ j, maskEo s j = 0 := by
  rw [Qeo, blockProj_eq_zero_iff Beo Ceo eo_invC' eo_invC]
  simp

theorem Qco_eq_zero_iff (s : Fin 9) : Qco s = 0 ↔ ∀ j, maskCo s j = 0 := by
  rw [Qco, blockProj_eq_zero_iff Bco Cco co_invC' co_invC]
  constructor
  · intro h j
    exact toC_injective (by simpa using h j)
  · intro h j
    rw [h j]
    simp

/-- `Π_b Q_s ≠ 0`, i.e. `b ∈ BlockSupp(Q_s)`. -/
def BlockOccupied (b : CoreBlock) (s : Fin 9) : Prop :=
  match b with
  | .cp => Qcp s ≠ 0
  | .ep => Qep s ≠ 0
  | .co => Qco s ≠ 0
  | .eo => Qeo s ≠ 0

def blockOccupiedB : CoreBlock → Fin 9 → Bool
  | .cp, s => (List.finRange 8).any fun j => decide (maskCp s j ≠ 0)
  | .ep, s => (List.finRange 12).any fun j => decide (maskEp s j ≠ 0)
  | .co, s => (List.finRange 8).any fun j => decide (maskCo s j ≠ 0)
  | .eo, s => (List.finRange 12).any fun j => decide (maskEo s j ≠ 0)

theorem blockOccupied_iff (b : CoreBlock) (s : Fin 9) :
    BlockOccupied b s ↔ blockOccupiedB b s = true := by
  cases b
  · simp only [BlockOccupied, blockOccupiedB, ne_eq, Qcp_eq_zero_iff, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · simp only [BlockOccupied, blockOccupiedB, ne_eq, Qep_eq_zero_iff, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · simp only [BlockOccupied, blockOccupiedB, ne_eq, Qco_eq_zero_iff, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · simp only [BlockOccupied, blockOccupiedB, ne_eq, Qeo_eq_zero_iff, List.any_eq_true,
      List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl

/-- The physical block support `BlockSupp(Q_s)`. -/
def blockSupp (s : Fin 9) : Finset CoreBlock :=
  Finset.univ.filter fun b => blockOccupiedB b s

theorem mem_blockSupp_iff (b : CoreBlock) (s : Fin 9) : b ∈ blockSupp s ↔ BlockOccupied b s := by
  simp [blockSupp, blockOccupied_iff]

/-- Exact physical-support table (matches the "Physical support" column of Paper II). -/
theorem exact_blockSupp_table :
    blockSupp 0 = {.cp, .ep} ∧
    blockSupp 1 = {.eo} ∧
    blockSupp 2 = {.ep, .eo} ∧
    blockSupp 3 = {.ep, .co} ∧
    blockSupp 4 = {.eo} ∧
    blockSupp 5 = {.ep, .eo} ∧
    blockSupp 6 = {.cp, .ep, .co, .eo} ∧
    blockSupp 7 = {.cp} ∧
    blockSupp 8 = {.cp, .co} := by
  decide +kernel

/-! ### Paper II's registered noncommutative support `Supp_nc` -/

/-- Blocks on which some per-axis commutator `[QT^a, QT^c]` is nonzero. -/
def BlockNoncomm (b : CoreBlock) : Prop :=
  ∃ a c : Fin 3,
    match b with
    | .cp => QT_axis_cp a * QT_axis_cp c - QT_axis_cp c * QT_axis_cp a ≠ 0
    | .ep => QT_axis_ep a * QT_axis_ep c - QT_axis_ep c * QT_axis_ep a ≠ 0
    | .co => QT_axis_co a * QT_axis_co c - QT_axis_co c * QT_axis_co a ≠ 0
    | .eo => QT_axis_eo a * QT_axis_eo c - QT_axis_eo c * QT_axis_eo a ≠ 0

theorem blockNoncomm_cp : ¬ BlockNoncomm .cp := by
  rintro ⟨a, c, h⟩
  exact h (QT_axis_cp_comm a c)

theorem blockNoncomm_ep : BlockNoncomm .ep := by
  refine ⟨0, 1, ?_⟩
  exact QT_axis_ep_noncomm 0 1 (by decide)

theorem blockNoncomm_co : BlockNoncomm .co := by
  refine ⟨0, 1, ?_⟩
  exact QT_axis_co_noncomm 0 1 (by decide)

theorem blockNoncomm_eo : BlockNoncomm .eo := by
  refine ⟨0, 1, ?_⟩
  exact QT_axis_eo_noncomm 0 1 (by decide)

def blockNoncommB : CoreBlock → Bool
  | .cp => false
  | .ep => true
  | .co => true
  | .eo => true

theorem blockNoncomm_iff (b : CoreBlock) : BlockNoncomm b ↔ blockNoncommB b = true := by
  cases b
  · simp [blockNoncomm_cp, blockNoncommB]
  · simp [blockNoncomm_ep, blockNoncommB]
  · simp [blockNoncomm_co, blockNoncommB]
  · simp [blockNoncomm_eo, blockNoncommB]

/-- Operator-level form of Paper II's registered support predicate:
`b ∈ Supp_nc(s)` iff `s ≠ S1`, `Π_b Q_s ≠ 0`, and the block `b` carries a nonzero per-axis
commutator `[QT^a, QT^c]`. The clause `s ≠ S1` is the sector exclusion forced by the exact
`G`-invariance of `S1` (`S1_exact_G_invariance`); without it the printed Paper II v2.0 formula
(occupancy + block noncommutativity) would give `Supp_nc(S1) = {ep}`. -/
def HasRegisteredSupport (b : CoreBlock) (s : Fin 9) : Prop :=
  s ≠ 0 ∧ BlockOccupied b s ∧ BlockNoncomm b

def registeredSupportB (b : CoreBlock) (s : Fin 9) : Bool :=
  decide (s ≠ 0) && blockOccupiedB b s && blockNoncommB b

theorem hasRegisteredSupport_iff (b : CoreBlock) (s : Fin 9) :
    HasRegisteredSupport b s ↔ registeredSupportB b s = true := by
  simp [HasRegisteredSupport, registeredSupportB, blockOccupied_iff, blockNoncomm_iff, and_assoc]

/-- `Supp_nc(s)` as registered in Paper II. -/
def suppNcReg (s : Fin 9) : Finset CoreBlock :=
  Finset.univ.filter fun b => registeredSupportB b s

theorem mem_suppNcReg_iff (b : CoreBlock) (s : Fin 9) :
    b ∈ suppNcReg s ↔ HasRegisteredSupport b s := by
  simp [suppNcReg, hasRegisteredSupport_iff]

/-- **Exact registered `Supp_nc` table** of Paper II for all nine sectors. -/
theorem exact_suppNc_table :
    suppNcReg 0 = ∅ ∧
    suppNcReg 1 = {.eo} ∧
    suppNcReg 2 = {.ep, .eo} ∧
    suppNcReg 3 = {.ep, .co} ∧
    suppNcReg 4 = {.eo} ∧
    suppNcReg 5 = {.ep, .eo} ∧
    suppNcReg 6 = {.ep, .co, .eo} ∧
    suppNcReg 7 = ∅ ∧
    suppNcReg 8 = {.co} := by
  decide +kernel

/-- The registered support differs from the sector-restricted action support exactly on
`S7` and `S9`. -/
theorem registered_vs_action_support :
    (∀ s : Fin 9, suppNcReg s = suppNc s ↔ (s ≠ 6 ∧ s ≠ 8)) ∧
    suppNc 6 = ∅ ∧ suppNcReg 6 = {.ep, .co, .eo} ∧
    suppNc 8 = ∅ ∧ suppNcReg 8 = {.co} := by
  simp only [suppNc_eq_table]
  decide +kernel

/-! ### Exact Type I / Type II classification and 15-pair overlap decomposition -/

/-- The 9 Type I edges (direct edges with nonempty `Supp_nc(α) ∩ Supp_nc(β)`). -/
def typeIEdges : Finset (Fin 9 × Fin 9) :=
  {(1, 4), (1, 5), (2, 5), (2, 6), (3, 5), (3, 8), (4, 5), (5, 6), (6, 8)}

/-- The 6 false-positive non-edges (nonempty `Supp_nc(α) ∩ Supp_nc(β)`, yet no direct edge). -/
def falsePositiveNonEdges : Finset (Fin 9 × Fin 9) :=
  {(1, 2), (1, 6), (2, 3), (2, 4), (3, 6), (4, 6)}

/-- Exact 15-pair overlap decomposition:
the unordered pairs `s < t` with `(suppNcReg s ∩ suppNcReg t).Nonempty` have cardinality 15
and are precisely the disjoint union of the 9 Type I edges and 6 false-positive non-edges. -/
theorem exact_overlap_15_decomposition :
    (unorderedPairs.filter fun p => (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty).card = 15 ∧
    (unorderedPairs.filter fun p => (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty) =
      typeIEdges ∪ falsePositiveNonEdges ∧
    Disjoint typeIEdges falsePositiveNonEdges := by
  decide +kernel

/-- Every Type I edge is a direct edge with nonempty `Supp_nc` overlap. -/
theorem typeI_edges_certified :
    ∀ p ∈ typeIEdges, DirectEdge p.1 p.2 ∧ (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty := by
  intro p hp
  have hlt : p.1 < p.2 := by revert p hp; decide
  have hcan : p ∈ canonicalEdges := by revert p hp; decide
  have hne : (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty := by revert p hp; decide +kernel
  exact ⟨(exact_10_edge_direct_graph.2.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).mpr hcan, hne⟩

/-- Every false-positive pair has nonempty `Supp_nc` overlap yet is NOT a direct edge. -/
theorem false_positive_nonedges_certified :
    ∀ p ∈ falsePositiveNonEdges, ¬ DirectEdge p.1 p.2 ∧ (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty := by
  intro p hp
  have hlt : p.1 < p.2 := by revert p hp; decide
  have hnot : p ∉ canonicalEdges := by revert p hp; decide
  have hne : (suppNcReg p.1 ∩ suppNcReg p.2).Nonempty := by revert p hp; decide +kernel
  exact ⟨fun h => hnot ((exact_10_edge_direct_graph.2.2 p (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)).mp h), hne⟩

/-- `S8--S9` (`(7, 8)`) is the unique Type II edge: the unique unordered direct edge
with empty `Supp_nc` overlap, carried solely on the commutative `cp` block. -/
theorem unique_typeII_edge :
    (∀ s t : Fin 9, s < t →
      ((DirectEdge s t ∧ suppNcReg s ∩ suppNcReg t = ∅) ↔ (s, t) = (7, 8))) ∧
    (cpEdge 7 8 = true ∧ epEdge 7 8 = false ∧ coEdge 7 8 = false ∧ eoEdge 7 8 = false) := by
  refine ⟨fun s t hlt => ?_, ?_⟩
  · rw [exact_10_edge_direct_graph.2.2 (s, t) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)]
    revert s t hlt
    decide +kernel
  · decide +kernel

/-- For comparison: under the sector-restricted action support, only 8 unordered pairs have
nonempty overlap, and they contain only 5 of the 10 direct edges. -/
theorem action_support_overlap_count :
    (unorderedPairs.filter fun p => (suppNc p.1 ∩ suppNc p.2).Nonempty).card = 8 ∧
    (unorderedPairs.filter fun p =>
      isCanonicalEdge p.1 p.2 && decide (suppNc p.1 ∩ suppNc p.2).Nonempty).card = 5 := by
  simp only [suppNc_eq_table]
  decide

end Paper2
