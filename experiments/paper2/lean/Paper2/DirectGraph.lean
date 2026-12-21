import Paper2.Projectors

/-!
# Paper II v3.0 companion, part 2: Exact 10-edge direct transport graph `K`,
degree sequence, block-locality, and exact `G`-invariance of `S1`.

Every direct-transport block `Q t * rho g * Q s` is reduced to its four small-block
components `(cp, ep, co, eo)` in the exact `Certificates` eigenbases, so vanishing /
non-vanishing is decided by exact integer / `ℤ√(-3)` arithmetic in the Lean kernel.
-/

namespace Paper2
open Matrix Module RubikSpectralCert
open scoped Kronecker

/-! ### Block-diagonal and Kronecker vanishing equivalences -/

theorem blockDiag4_eq_zero_iff (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ) (Y : Matrix (Fin 8) (Fin 8) ℂ)
    (Z : Matrix (Fin 12) (Fin 12) ℂ) :
    blockDiag4 W X Y Z = 0 ↔ W = 0 ∧ X = 0 ∧ Y = 0 ∧ Z = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inl i)) (Sum.inl j)
    · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inl i))) (Sum.inr (Sum.inl j))
    · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inr (Sum.inl i)))) (Sum.inr (Sum.inr (Sum.inl j)))
    · ext i j; simpa [blockDiag4] using congrFun (congrFun h (Sum.inr (Sum.inr (Sum.inr i)))) (Sum.inr (Sum.inr (Sum.inr j)))
  · rintro ⟨rfl, rfl, rfl, rfl⟩; exact blockDiag4_zero

theorem kron_one_eq_zero_iff {m k : ℕ} [NeZero k] (A : Matrix (Fin m) (Fin m) ℂ) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) = 0 ↔ A = 0 := by
  constructor
  · intro h; ext i j
    have h0 := congrFun (congrFun h (i, (0 : Fin k))) (j, (0 : Fin k))
    simpa [kroneckerMap_apply] using h0
  · rintro rfl; exact zero_kronecker _

theorem Q_mul_rho_mul_Q (t s : Fin 9) (g : Fin 18) :
    Q t * rho g * Q s =
      blockDiag4
        ((Qcp t * permMat (move g).cp * Qcp s) ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
        ((Qep t * permMat (move g).ep * Qep s) ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ))
        (Qco t * coMat (move g) * Qco s)
        (Qeo t * eoMat (move g) * Qeo s) := by
  simp only [Q, rho, blockDiag4_mul, ← mul_kronecker_mul, Matrix.mul_one]

/-! ### Conjugated generator entries in the four small-block eigenbases -/

def sum8 {α : Type} [Add α] (f : Fin 8 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7

def sum12 {α : Type} [Add α] (f : Fin 12 → α) : α :=
  f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 + f 10 + f 11

private theorem sum8_eq_sum {α : Type} [AddCommMonoid α] (f : Fin 8 → α) :
    sum8 f = ∑ k : Fin 8, f k := by
  simp [sum8, Fin.sum_univ_eight]

private theorem sum12_eq_sum {α : Type} [AddCommMonoid α] (f : Fin 12 → α) :
    sum12 f = ∑ k : Fin 12, f k := by
  simp [sum12, Fin.sum_univ_succ, add_assoc]

def cpConj (g : Fin 18) (i j : Fin 8) : ℤ :=
  sum8 fun k => cpC i (Repo.cp g k) * cpB k j

def epConj (g : Fin 18) (i j : Fin 12) : ℤ :=
  sum12 fun k => epC i (Repo.ep g k) * epB k j

def eoConj (g : Fin 18) (i j : Fin 12) : ℤ :=
  sum12 fun k => (if Repo.eo g k = 0 then (1 : ℤ) else -1) * eoC i (Repo.ep g k) * eoB k j

def coConj (g : Fin 18) (i j : Fin 8) : ℤ√(-3) :=
  sum8 fun k => coC i (Repo.cp g k) * twoOmegaPow (Repo.co g k) * coB k j

private theorem blockProj_sandwich_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    (B C M : Matrix n n ℂ) (hCB : C * B = 1) (mt ms : n → ℂ) :
    blockProj B C mt * M * blockProj B C ms = 0 ↔
      ∀ i j : n, mt i * (C * M * B) i j * ms j = 0 := by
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
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simpa [Matrix.mul_apply, diagonal_apply] using hij
  · intro h; ext i j
    simpa [Matrix.mul_apply, diagonal_apply] using h i j

private theorem permMat_mul_eq {n : ℕ}
    (C B : Matrix (Fin n) (Fin n) ℂ) (π : Fin n → Fin n) (i j : Fin n) :
    (C * (permMat π : Matrix (Fin n) (Fin n) ℂ) * B) i j = ∑ k : Fin n, C i (π k) * B k j := by
  simp only [Matrix.mul_apply, permMat, Matrix.of_apply]
  conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

theorem cp_block_zero_iff (t s : Fin 9) (g : Fin 18) :
    Qcp t * permMat (move g).cp * Qcp s = 0 ↔
      ∀ i j : Fin 8, maskCp t i = 1 → maskCp s j = 1 → cpConj g i j = 0 := by
  rw [Qcp, Qcp, blockProj_sandwich_eq_zero_iff Bcp Ccp _ cp_invC']
  have hentry : ∀ i j : Fin 8, (Ccp * (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ) * Bcp) i j = ((cpK : ℂ))⁻¹ * (cpConj g i j : ℂ) := by
    intro i j
    rw [permMat_mul_eq, (move_eq_repo g).1]
    simp only [Ccp, Bcp, cpConj, sum8_eq_sum, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  have hk : ((cpK : ℂ))⁻¹ ≠ 0 := by simp [cpK]
  constructor
  · intro h i j hi hj
    have h0 := h i j
    rw [hi, hj, hentry] at h0
    simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
    exact_mod_cast h0
  · intro h i j
    rw [hentry]
    by_cases hi : maskCp t i = 1
    · by_cases hj : maskCp s j = 1
      · rw [h i j hi hj]; simp
      · have hj0 : maskCp s j = 0 := by unfold maskCp at hj ⊢; split_ifs at hj ⊢ <;> simp_all
        rw [hj0]; simp
    · have hi0 : maskCp t i = 0 := by unfold maskCp at hi ⊢; split_ifs at hi ⊢ <;> simp_all
      rw [hi0]; simp

theorem ep_block_zero_iff (t s : Fin 9) (g : Fin 18) :
    Qep t * permMat (move g).ep * Qep s = 0 ↔
      ∀ i j : Fin 12, maskEp t i = 1 → maskEp s j = 1 → epConj g i j = 0 := by
  rw [Qep, Qep, blockProj_sandwich_eq_zero_iff Bep Cep _ ep_invC']
  have hentry : ∀ i j : Fin 12, (Cep * (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ) * Bep) i j = ((epK : ℂ))⁻¹ * (epConj g i j : ℂ) := by
    intro i j
    rw [permMat_mul_eq, (move_eq_repo g).2.2.1]
    simp only [Cep, Bep, epConj, sum12_eq_sum, Matrix.smul_apply, Matrix.map_apply, Int.coe_castRingHom,
      smul_eq_mul, Int.cast_sum, Int.cast_mul, Finset.mul_sum, mul_assoc]
  have hk : ((epK : ℂ))⁻¹ ≠ 0 := by simp [epK]
  constructor
  · intro h i j hi hj
    have h0 := h i j
    rw [hi, hj, hentry] at h0
    simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
    exact_mod_cast h0
  · intro h i j
    rw [hentry]
    by_cases hi : maskEp t i = 1
    · by_cases hj : maskEp s j = 1
      · rw [h i j hi hj]; simp
      · have hj0 : maskEp s j = 0 := by unfold maskEp at hj ⊢; split_ifs at hj ⊢ <;> simp_all
        rw [hj0]; simp
    · have hi0 : maskEp t i = 0 := by unfold maskEp at hi ⊢; split_ifs at hi ⊢ <;> simp_all
      rw [hi0]; simp

theorem eo_block_zero_iff (t s : Fin 9) (g : Fin 18) :
    Qeo t * eoMat (move g) * Qeo s = 0 ↔
      ∀ i j : Fin 12, maskEo t i = 1 → maskEo s j = 1 → eoConj g i j = 0 := by
  rw [Qeo, Qeo, blockProj_sandwich_eq_zero_iff Beo Ceo _ eo_invC']
  have hentry : ∀ i j : Fin 12, (Ceo * (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) * Beo) i j = ((eoK : ℂ))⁻¹ * (eoConj g i j : ℂ) := by
    intro i j
    simp only [Matrix.mul_apply, eoMat, Matrix.of_apply]
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    simp only [Ceo, Beo, eoConj, sum12_eq_sum, Matrix.smul_apply, Matrix.map_apply,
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
  have hk : ((eoK : ℂ))⁻¹ ≠ 0 := by simp [eoK]
  constructor
  · intro h i j hi hj
    have h0 := h i j
    rw [hi, hj, hentry] at h0
    simp only [Int.cast_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
    exact_mod_cast h0
  · intro h i j
    rw [hentry]
    by_cases hi : maskEo t i = 1
    · by_cases hj : maskEo s j = 1
      · rw [h i j hi hj]; simp
      · have hj0 : maskEo s j = 0 := by unfold maskEo at hj ⊢; split_ifs at hj ⊢ <;> simp_all
        rw [hj0]; simp
    · have hi0 : maskEo t i = 0 := by unfold maskEo at hi ⊢; split_ifs at hi ⊢ <;> simp_all
      rw [hi0]; simp

theorem co_block_zero_iff (t s : Fin 9) (g : Fin 18) :
    Qco t * coMat (move g) * Qco s = 0 ↔
      ∀ i j : Fin 8, maskCo t i = 1 → maskCo s j = 1 → coConj g i j = 0 := by
  rw [Qco, Qco, blockProj_sandwich_eq_zero_iff Bco Cco _ co_invC']
  have hentry : ∀ i j : Fin 8,
      (Cco * coMat (move g) * Bco) i j = (((coK : ℂ))⁻¹ * (1 / 2 : ℂ)) * toC (coConj g i j) := by
    intro i j
    simp only [Matrix.mul_apply, coMat, Matrix.of_apply]
    conv_lhs => arg 2; ext k; rw [Finset.sum_mul]
    simp only [Cco, Bco, coConj, sum8_eq_sum, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      map_sum, map_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsum : ∑ l : Fin 8, ((coK : ℂ))⁻¹ * toC (coC i l) *
        (if (move g).cp k = l then ω ^ ((move g).co k).val else 0) * toC (coB k j) =
        ((coK : ℂ))⁻¹ * toC (coC i ((move g).cp k)) * ω ^ ((move g).co k).val * toC (coB k j) := by
      simp only [mul_ite, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum, (move_eq_repo g).1, (move_eq_repo g).2.1, toC_twoOmegaPow]
    ring
  have hk : ((coK : ℂ))⁻¹ * (1 / 2 : ℂ) ≠ 0 := by norm_num [coK]
  constructor
  · intro h i j hi hj
    have h0 := h i j
    rw [hi, hj, hentry] at h0
    simp only [map_one, one_mul, mul_one, mul_eq_zero, hk, false_or] at h0
    exact toC_injective (by simpa using h0)
  · intro h i j
    rw [hentry]
    by_cases hi : maskCo t i = 1
    · by_cases hj : maskCo s j = 1
      · rw [h i j hi hj]; simp
      · have hj0 : maskCo s j = 0 := by unfold maskCo at hj ⊢; split_ifs at hj ⊢ <;> simp_all
        rw [hj0]; simp
    · have hi0 : maskCo t i = 0 := by unfold maskCo at hi ⊢; split_ifs at hi ⊢ <;> simp_all
      rw [hi0]; simp

/-! ### Decidable block-level direct-edge predicates -/

def cpEdge (s t : Fin 9) : Bool :=
  (List.finRange 18).any fun g =>
    (List.finRange 8).any fun i =>
      (List.finRange 8).any fun j =>
        decide (maskCp t i = 1 ∧ maskCp s j = 1 ∧ cpConj g i j ≠ 0)

def epEdge (s t : Fin 9) : Bool :=
  (List.finRange 18).any fun g =>
    (List.finRange 12).any fun i =>
      (List.finRange 12).any fun j =>
        decide (maskEp t i = 1 ∧ maskEp s j = 1 ∧ epConj g i j ≠ 0)

def coEdge (s t : Fin 9) : Bool :=
  (List.finRange 18).any fun g =>
    (List.finRange 8).any fun i =>
      (List.finRange 8).any fun j =>
        decide (maskCo t i = 1 ∧ maskCo s j = 1 ∧ coConj g i j ≠ 0)

def eoEdge (s t : Fin 9) : Bool :=
  (List.finRange 18).any fun g =>
    (List.finRange 12).any fun i =>
      (List.finRange 12).any fun j =>
        decide (maskEo t i = 1 ∧ maskEo s j = 1 ∧ eoConj g i j ≠ 0)

def anyBlockEdge (s t : Fin 9) : Bool :=
  decide (s ≠ t) && (cpEdge s t || epEdge s t || coEdge s t || eoEdge s t)

/-- Exact direct-transport edge predicate on the 9 QH sectors: `s ≠ t` and some face turn
`g : Fin 18` has nonzero off-diagonal block `Q t * rho g * Q s ≠ 0`. -/
def DirectEdge (s t : Fin 9) : Prop :=
  s ≠ t ∧ ∃ g : Fin 18, Q t * rho g * Q s ≠ 0

theorem cpEdge_iff (s t : Fin 9) :
    cpEdge s t = true ↔ ∃ g : Fin 18, Qcp t * permMat (move g).cp * Qcp s ≠ 0 := by
  simp only [cpEdge, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq,
    cp_block_zero_iff]
  push Not
  rfl

theorem epEdge_iff (s t : Fin 9) :
    epEdge s t = true ↔ ∃ g : Fin 18, Qep t * permMat (move g).ep * Qep s ≠ 0 := by
  simp only [epEdge, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq,
    ep_block_zero_iff]
  push Not
  rfl

theorem coEdge_iff (s t : Fin 9) :
    coEdge s t = true ↔ ∃ g : Fin 18, Qco t * coMat (move g) * Qco s ≠ 0 := by
  simp only [coEdge, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq,
    co_block_zero_iff]
  push Not
  rfl

theorem eoEdge_iff (s t : Fin 9) :
    eoEdge s t = true ↔ ∃ g : Fin 18, Qeo t * eoMat (move g) * Qeo s ≠ 0 := by
  simp only [eoEdge, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq, ne_eq,
    eo_block_zero_iff]
  push Not
  rfl

theorem directEdge_iff_anyBlockEdge (s t : Fin 9) :
    DirectEdge s t ↔ anyBlockEdge s t = true := by
  unfold DirectEdge anyBlockEdge
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, cpEdge_iff, epEdge_iff,
    coEdge_iff, eoEdge_iff]
  constructor
  · rintro ⟨hne, g, hg⟩
    refine ⟨hne, ?_⟩
    rw [Q_mul_rho_mul_Q, ne_eq, blockDiag4_eq_zero_iff, kron_one_eq_zero_iff, kron_one_eq_zero_iff] at hg
    push Not at hg
    by_cases h1 : Qcp t * permMat (move g).cp * Qcp s = 0
    · by_cases h2 : Qep t * permMat (move g).ep * Qep s = 0
      · by_cases h3 : Qco t * coMat (move g) * Qco s = 0
        · right; exact ⟨g, hg h1 h2 h3⟩
        · left; right; exact ⟨g, h3⟩
      · left; left; right; exact ⟨g, h2⟩
    · left; left; left; exact ⟨g, h1⟩
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with ((⟨g, hg⟩ | ⟨g, hg⟩) | ⟨g, hg⟩) | ⟨g, hg⟩
    · exact ⟨g, fun h0 => by
        have := ((blockDiag4_eq_zero_iff _ _ _ _).mp (by rwa [← Q_mul_rho_mul_Q])).1
        rw [kron_one_eq_zero_iff] at this; exact hg this⟩
    · exact ⟨g, fun h0 => by
        have := ((blockDiag4_eq_zero_iff _ _ _ _).mp (by rwa [← Q_mul_rho_mul_Q])).2.1
        rw [kron_one_eq_zero_iff] at this; exact hg this⟩
    · exact ⟨g, fun h0 => hg ((blockDiag4_eq_zero_iff _ _ _ _).mp (by rwa [← Q_mul_rho_mul_Q])).2.2.1⟩
    · exact ⟨g, fun h0 => hg ((blockDiag4_eq_zero_iff _ _ _ _).mp (by rwa [← Q_mul_rho_mul_Q])).2.2.2⟩

/-- Symmetry of the direct transport graph (from Hermiticity of `Q s` and `ρ(g)ᴴ = ρ(g⁻¹)`). -/
theorem directEdge_symm (s t : Fin 9) : DirectEdge s t ↔ DirectEdge t s := by
  have hdir : ∀ a b : Fin 9, DirectEdge a b → DirectEdge b a := by
    rintro a b ⟨hab, g, hg⟩
    refine ⟨hab.symm, inverseMoveIndex g, ?_⟩
    intro h0
    apply hg
    have h1 := congrArg Matrix.conjTranspose h0
    simp only [conjTranspose_zero, conjTranspose_mul, (Q_isHermitian a).eq, (Q_isHermitian b).eq,
      rho_conjTranspose, inverseMoveIndex_involutive, Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_assoc] using h1
  exact ⟨hdir s t, hdir t s⟩

/-! ### Exact 10-edge census, block-locality table, degree sequence, and `S1` invariance -/

/-- The declared 10 unordered edges of the canonical Rubik direct graph `K` (0-based: `S1 = 0, …, S9 = 8`):
`{S2--S5, S2--S6, S3--S6, S3--S7, S4--S6, S4--S9, S5--S6, S6--S7, S7--S9, S8--S9}`. -/
def isCanonicalEdge (s t : Fin 9) : Bool :=
  (s == 1 && t == 4) || (s == 1 && t == 5) || (s == 2 && t == 5) ||
  (s == 2 && t == 6) || (s == 3 && t == 5) || (s == 3 && t == 8) ||
  (s == 4 && t == 5) || (s == 5 && t == 6) || (s == 6 && t == 8) ||
  (s == 7 && t == 8)

def canonicalEdges : Finset (Fin 9 × Fin 9) :=
  {(1, 4), (1, 5), (2, 5), (2, 6), (3, 5), (3, 8), (4, 5), (5, 6), (6, 8), (7, 8)}

def unorderedPairs : Finset (Fin 9 × Fin 9) := Finset.univ.filter (fun p => p.1 < p.2)

theorem cpEdge_table : ∀ s t : Fin 9, s < t →
    cpEdge s t = ((s == 6 && t == 8) || (s == 7 && t == 8)) := by decide +kernel

theorem epEdge_table : ∀ s t : Fin 9, s < t →
    epEdge s t = ((s == 2 && t == 5) || (s == 2 && t == 6) || (s == 3 && t == 5) || (s == 5 && t == 6)) := by
  decide +kernel

theorem coEdge_table : ∀ s t : Fin 9, s < t →
    coEdge s t = ((s == 3 && t == 8) || (s == 6 && t == 8)) := by decide +kernel

theorem eoEdge_table : ∀ s t : Fin 9, s < t →
    eoEdge s t = ((s == 1 && t == 4) || (s == 1 && t == 5) || (s == 2 && t == 5) ||
      (s == 2 && t == 6) || (s == 4 && t == 5) || (s == 5 && t == 6)) := by decide +kernel

/-- Kernel-checked boolean table for all 36 unordered pairs `(s, t)` with `s < t`. -/
theorem anyBlockEdge_eq_canonical :
    ∀ s t : Fin 9, s < t → anyBlockEdge s t = isCanonicalEdge s t := by
  intro s t hlt
  unfold anyBlockEdge
  rw [cpEdge_table s t hlt, epEdge_table s t hlt, coEdge_table s t hlt, eoEdge_table s t hlt]
  revert s t hlt; decide

theorem isCanonicalEdge_iff_mem (p : Fin 9 × Fin 9) :
    isCanonicalEdge p.1 p.2 = true ↔ p ∈ canonicalEdges := by
  rcases p with ⟨s, t⟩
  fin_cases s <;> fin_cases t <;> decide

/-- **Exact 10-edge direct transport census.** Among all 36 unordered pairs `(s, t)` with `s < t`,
`DirectEdge s t` holds if and only if `(s, t) ∈ canonicalEdges` (exact 10 edges, 26 non-edges). -/
theorem exact_10_edge_direct_graph :
    unorderedPairs.card = 36 ∧ canonicalEdges.card = 10 ∧
    (∀ p ∈ unorderedPairs, DirectEdge p.1 p.2 ↔ p ∈ canonicalEdges) := by
  refine ⟨by decide, by decide, fun p hp => ?_⟩
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  rw [directEdge_iff_anyBlockEdge, anyBlockEdge_eq_canonical p.1 p.2 hlt, isCanonicalEdge_iff_mem]

/-- Exact block-locality of the 10 edges, matching Paper II's direct edge table:
each entry records `(cpEdge, epEdge, coEdge, eoEdge)`. -/
theorem exact_edge_block_locality :
    (cpEdge 1 4, epEdge 1 4, coEdge 1 4, eoEdge 1 4) = (false, false, false, true) ∧
    (cpEdge 1 5, epEdge 1 5, coEdge 1 5, eoEdge 1 5) = (false, false, false, true) ∧
    (cpEdge 2 5, epEdge 2 5, coEdge 2 5, eoEdge 2 5) = (false, true, false, true) ∧
    (cpEdge 2 6, epEdge 2 6, coEdge 2 6, eoEdge 2 6) = (false, true, false, true) ∧
    (cpEdge 3 5, epEdge 3 5, coEdge 3 5, eoEdge 3 5) = (false, true, false, false) ∧
    (cpEdge 3 8, epEdge 3 8, coEdge 3 8, eoEdge 3 8) = (false, false, true, false) ∧
    (cpEdge 4 5, epEdge 4 5, coEdge 4 5, eoEdge 4 5) = (false, false, false, true) ∧
    (cpEdge 5 6, epEdge 5 6, coEdge 5 6, eoEdge 5 6) = (false, true, false, true) ∧
    (cpEdge 6 8, epEdge 6 8, coEdge 6 8, eoEdge 6 8) = (true, false, true, false) ∧
    (cpEdge 7 8, epEdge 7 8, coEdge 7 8, eoEdge 7 8) = (true, false, false, false) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [cpEdge_table _ _ (by decide), epEdge_table _ _ (by decide),
         coEdge_table _ _ (by decide), eoEdge_table _ _ (by decide)]; decide)

/-- Degree of sector `s` in the direct transport graph `K`. -/
def degreeK (s : Fin 9) : ℕ :=
  ((List.finRange 9).filter (fun t => isCanonicalEdge s t || isCanonicalEdge t s)).length

theorem anyBlockEdge_symm_canonical (s t : Fin 9) :
    anyBlockEdge s t = (isCanonicalEdge s t || isCanonicalEdge t s) := by
  rcases lt_trichotomy s t with hlt | rfl | hgt
  · rw [anyBlockEdge_eq_canonical s t hlt]
    have h0 : isCanonicalEdge t s = false := by
      revert s t hlt; decide
    simp [h0]
  · have h1 : anyBlockEdge s s = false := by simp only [anyBlockEdge, ne_eq, not_true_eq_false, decide_false, Bool.false_and]
    have h2 : isCanonicalEdge s s = false := by revert s; decide
    simp [h1, h2]
  · have hsymm : anyBlockEdge s t = anyBlockEdge t s := by
      apply Bool.eq_iff_iff.mpr
      rw [← directEdge_iff_anyBlockEdge, ← directEdge_iff_anyBlockEdge]
      exact directEdge_symm s t
    rw [hsymm, anyBlockEdge_eq_canonical t s hgt]
    have h0 : isCanonicalEdge s t = false := by
      clear hsymm; revert s t hgt; decide
    simp [h0]

theorem degreeK_eq_card (s : Fin 9) :
    degreeK s = (Finset.univ.filter (fun t => anyBlockEdge s t = true)).card := by
  simp only [anyBlockEdge_symm_canonical]
  fin_cases s <;> decide

/-- **Exact degree sequence `(0, 2, 2, 2, 2, 5, 3, 1, 3)` and unique degree-5 hub `S6` (`5`).** -/
theorem exact_degree_sequence :
    (List.finRange 9).map degreeK = [0, 2, 2, 2, 2, 5, 3, 1, 3] ∧
    (∀ s : Fin 9, degreeK s = 5 ↔ s = 5) := by
  decide

/-- **Exact `G`-invariance of `S1` (upgrades Paper II Computational Observation to exact theorem).**
Every off-diagonal block from `S1` (`0`) vanishes identically, and `Q 0` commutes with every
face-turn generator `ρ(g)`. -/
theorem S1_offdiag_zero : ∀ t : Fin 9, t ≠ 0 → ∀ g : Fin 18, Q t * rho g * Q 0 = 0 := by
  intro t ht g
  by_contra hne
  have hedge : DirectEdge 0 t := ⟨ht.symm, g, hne⟩
  rw [directEdge_iff_anyBlockEdge, anyBlockEdge_symm_canonical] at hedge
  have hnone : ∀ u : Fin 9, (isCanonicalEdge 0 u || isCanonicalEdge u 0) = false := by decide
  rw [hnone t] at hedge
  cases hedge

theorem S1_exact_G_invariance (g : Fin 18) : Q 0 * rho g = rho g * Q 0 := by
  have hright : ∀ h : Fin 18, rho h * Q 0 = Q 0 * rho h * Q 0 := by
    intro h
    calc rho h * Q 0 = 1 * (rho h * Q 0) := (Matrix.one_mul _).symm
      _ = (∑ t : Fin 9, Q t) * (rho h * Q 0) := by rw [Q_sum]
      _ = ∑ t : Fin 9, Q t * rho h * Q 0 := by simp only [Matrix.sum_mul, Matrix.mul_assoc]
      _ = Q 0 * rho h * Q 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ 0)]
          have h0 : ∑ t ∈ Finset.univ.erase 0, Q t * rho h * Q 0 = 0 :=
            Finset.sum_eq_zero fun t ht => S1_offdiag_zero t (Finset.mem_erase.mp ht).1 h
          rw [h0, add_zero]
  have hleft : Q 0 * rho g = Q 0 * rho g * Q 0 := by
    have h1 := congrArg Matrix.conjTranspose (hright (inverseMoveIndex g))
    simp only [conjTranspose_mul, (Q_isHermitian 0).eq, rho_conjTranspose,
      inverseMoveIndex_involutive, Matrix.mul_assoc] at h1
    simpa only [Matrix.mul_assoc] using h1
  rw [hleft, ← hright g]

end Paper2
