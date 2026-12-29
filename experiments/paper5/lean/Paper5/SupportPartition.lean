import Mathlib

/-!
# Paper V v3.0 — Low-order support partition, image–kernel incidence, and the exact
same-support counterexample

This module formalizes, over exact arithmetic:

* Theorem 3.1: the four low-order classes defined by the Boolean pair (R₁, R₂) are
  exhaustive and pairwise disjoint, and the class of a pair is unique.
* Lemma 6.1: for composable linear maps, A ∘ B = 0 ↔ range B ≤ ker A (and the matrix form).
* Lemma 6.2: rank protection (full column rank of A, or full row rank of B).
* Theorem 4.1: the exact 3×3 same-support counterexample. The two skew-symmetric integer
  systems {X, Y₀} and {X, Y₁} have identical generator-indexed Boolean direct support on the
  coordinate sectorization, yet Q₁[X, Y₀]Q₃ = 0 while Q₁[X, Y₁]Q₃ ≠ 0. The Lie algebra of
  {X, Y₀} is span{X}, so the channel 3 → 1 is absent at every Lie depth in the first system,
  while it appears at Lie depth 1 (Paper V convention: generators have Lie depth 0) in the
  second.
-/

namespace Paper5
namespace SupportPartition

open Matrix

/-! ## Theorem 3.1: four-class partition -/

/-- The four low-order support classes of Theorem 3.1. -/
inductive LowOrderClass
  | directAndBracket
  | directOnly
  | bracketEmergent
  | lowOrderSilent
  deriving DecidableEq, Repr

/-- Classification of an ordered pair by its Boolean pair (R₁, R₂). -/
def classify (r1 r2 : Bool) : LowOrderClass :=
  match r1, r2 with
  | true, true => .directAndBracket
  | true, false => .directOnly
  | false, true => .bracketEmergent
  | false, false => .lowOrderSilent

/-- The Boolean signature (R₁, R₂) of each class. -/
def signature : LowOrderClass → Bool × Bool
  | .directAndBracket => (true, true)
  | .directOnly => (true, false)
  | .bracketEmergent => (false, true)
  | .lowOrderSilent => (false, false)

theorem signature_classify (r1 r2 : Bool) : signature (classify r1 r2) = (r1, r2) := by
  cases r1 <;> cases r2 <;> rfl

theorem classify_signature (c : LowOrderClass) : classify (signature c).1 (signature c).2 = c := by
  cases c <;> rfl

/-- Every ordered pair belongs to at least one class (exhaustiveness). -/
theorem classify_exhaustive (r1 r2 : Bool) :
    ∃ c : LowOrderClass, c = classify r1 r2 := ⟨_, rfl⟩

/-- The class of a pair is unique. -/
theorem classify_unique (r1 r2 : Bool) (c : LowOrderClass)
    (hc : signature c = (r1, r2)) : c = classify r1 r2 := by
  have h := classify_signature c
  rw [hc] at h
  exact h.symm

/-- Distinct classes have distinct signatures (mutual disjointness). -/
theorem signature_injective : Function.Injective signature := by
  intro c c' h
  have := congrArg (fun s : Bool × Bool => classify s.1 s.2) h
  simpa [classify_signature] using this

/-- The four classes are pairwise distinct. -/
theorem four_classes_distinct :
    LowOrderClass.directAndBracket ≠ LowOrderClass.directOnly ∧
    LowOrderClass.directAndBracket ≠ LowOrderClass.bracketEmergent ∧
    LowOrderClass.directAndBracket ≠ LowOrderClass.lowOrderSilent ∧
    LowOrderClass.directOnly ≠ LowOrderClass.bracketEmergent ∧
    LowOrderClass.directOnly ≠ LowOrderClass.lowOrderSilent ∧
    LowOrderClass.bracketEmergent ≠ LowOrderClass.lowOrderSilent := by
  decide

/-- Boolean aggregate direct support R₁(i,j) = max_g 1[Q_i X_g Q_j ≠ 0], for a finite
generator family and one-dimensional coordinate sectors (blocks are entries). -/
def directSupport {G : Type*} [Fintype G] {n : ℕ} (X : G → Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : Bool :=
  decide (∃ g, X g i j ≠ 0)

/-- Boolean aggregate commutator support R₂(i,j) over generator pairs. -/
def commutatorSupport {G : Type*} [Fintype G] {n : ℕ} (X : G → Matrix (Fin n) (Fin n) ℤ)
    (i j : Fin n) : Bool :=
  decide (∃ g h, (X g * X h - X h * X g) i j ≠ 0)

/-! ## Lemma 6.1: image–kernel incidence -/

section Incidence

variable {K : Type*} [Field K]
variable {V W Z : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [AddCommGroup Z] [Module K Z]

/-- Lemma 6.1 (linear-map form): A ∘ B = 0 ↔ range B ≤ ker A. -/
theorem comp_eq_zero_iff_range_le_ker (A : W →ₗ[K] Z) (B : V →ₗ[K] W) :
    A.comp B = 0 ↔ LinearMap.range B ≤ LinearMap.ker A :=
  LinearMap.range_le_ker_iff.symm

/-- Lemma 6.1 (matrix form). -/
theorem matrix_mul_eq_zero_iff_range_le_ker {m n p : Type*} [Fintype n] [Fintype p]
    [DecidableEq n] [DecidableEq p] (A : Matrix m n K) (B : Matrix n p K) :
    A * B = 0 ↔ LinearMap.range B.mulVecLin ≤ LinearMap.ker A.mulVecLin := by
  rw [← comp_eq_zero_iff_range_le_ker]
  change A * B = 0 ↔ (Matrix.toLin' A).comp (Matrix.toLin' B) = 0
  rw [← Matrix.toLin'_mul]
  constructor
  · intro h; rw [h, map_zero]
  · intro h
    apply Matrix.toLin'.injective
    rw [h, map_zero]

/-- Lemma 6.2, first half: if A is injective (full column rank) and B ≠ 0 then A ∘ B ≠ 0. -/
theorem comp_ne_zero_of_injective (A : W →ₗ[K] Z) (B : V →ₗ[K] W)
    (hA : Function.Injective A) (hB : B ≠ 0) : A.comp B ≠ 0 := by
  intro h
  apply hB
  rw [comp_eq_zero_iff_range_le_ker] at h
  ext v
  have : B v ∈ LinearMap.ker A := h ⟨v, rfl⟩
  simpa [LinearMap.mem_ker, LinearMap.ker_eq_bot.mpr hA] using this

/-- Lemma 6.2, second half: if B is surjective (full row rank) and A ≠ 0 then A ∘ B ≠ 0. -/
theorem comp_ne_zero_of_surjective (A : W →ₗ[K] Z) (B : V →ₗ[K] W)
    (hB : Function.Surjective B) (hA : A ≠ 0) : A.comp B ≠ 0 := by
  intro h
  apply hA
  rw [comp_eq_zero_iff_range_le_ker] at h
  ext w
  obtain ⟨v, rfl⟩ := hB w
  exact h ⟨v, rfl⟩

end Incidence

/-! ## Theorem 4.1: exact same-support counterexample -/

/-- First generator, common to both systems. -/
def X : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; -1, 0, 1; 0, -1, 0]

/-- Second generator of system S₀: Y₀ = 2X. -/
def Y0 : Matrix (Fin 3) (Fin 3) ℤ := (2 : ℤ) • X

/-- Second generator of system S₁. -/
def Y1 : Matrix (Fin 3) (Fin 3) ℤ := !![0, 2, 0; -2, 0, 3; 0, -3, 0]

/-- Matrix commutator. -/
def comm {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℤ) : Matrix (Fin n) (Fin n) ℤ := A * B - B * A

theorem X_skew : Xᵀ = -X := by decide
theorem Y0_skew : Y0ᵀ = -Y0 := by decide
theorem Y1_skew : Y1ᵀ = -Y1 := by decide

/-- Generator-indexed Boolean direct support on the coordinate sectorization:
the entry (i, j) of each generator is nonzero or not. -/
def supportTensor (A B : Matrix (Fin 3) (Fin 3) ℤ) : Fin 2 → Fin 3 → Fin 3 → Bool :=
  fun g i j => decide ((![A, B] : Fin 2 → Matrix (Fin 3) (Fin 3) ℤ) g i j ≠ 0)

/-- The two systems have identical generator-indexed Boolean direct support. -/
theorem identical_direct_support : supportTensor X Y0 = supportTensor X Y1 := by decide

/-- No generator of either system has a direct 1–3 block (sectors indexed from 0). -/
theorem no_direct_one_three :
    X 0 2 = 0 ∧ X 2 0 = 0 ∧ Y0 0 2 = 0 ∧ Y0 2 0 = 0 ∧ Y1 0 2 = 0 ∧ Y1 2 0 = 0 := by
  decide

/-- The two systems do have nonzero direct blocks between 1–2 and 2–3. -/
theorem direct_blocks_nonzero :
    X 0 1 ≠ 0 ∧ X 1 2 ≠ 0 ∧ Y0 0 1 ≠ 0 ∧ Y0 1 2 ≠ 0 ∧ Y1 0 1 ≠ 0 ∧ Y1 1 2 ≠ 0 := by
  decide

theorem comm_X_Y0 : comm X Y0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [comm, X, Y0]

theorem comm_X_Y1 : comm X Y1 = !![0, 0, 1; 0, 0, 0; -1, 0, 0] := by ext i j; fin_cases i <;> fin_cases j <;> simp [comm, X, Y1]

/-- Q₁[X, Y₀]Q₃ = 0. -/
theorem corner_comm_Y0 : comm X Y0 0 2 = 0 := by simp [comm, X, Y0]

/-- Q₁[X, Y₁]Q₃ ≠ 0. -/
theorem corner_comm_Y1 : comm X Y1 0 2 ≠ 0 := by simp [comm, X, Y1]

/-- Termwise cancellation at the intermediate sector 2 in S₀:
Q₁XQ₂Y₀Q₃ = Q₁Y₀Q₂XQ₃ = 2 ≠ 0. -/
theorem cancellation_terms_Y0 : X 0 1 * Y0 1 2 = 2 ∧ Y0 0 1 * X 1 2 = 2 := by decide

/-- In S₁ the two orders differ: 3 versus 2. -/
theorem cancellation_terms_Y1 : X 0 1 * Y1 1 2 = 3 ∧ Y1 0 1 * X 1 2 = 2 := by decide

/-- Nested commutators of a generator family, with generators at Lie depth 0. -/
inductive NestedComm {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℤ)) :
    ℕ → Matrix (Fin n) (Fin n) ℤ → Prop
  | gen {A} (hA : A ∈ S) : NestedComm S 0 A
  | bracket {d A B} (hA : A ∈ S) (hB : NestedComm S d B) : NestedComm S (d + 1) (comm A B)

/-- The Lie filtration space L_{≤ d}: span of all nested commutators of depth at most d. -/
def lieFiltration {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℤ)) (d : ℕ) :
    Submodule ℤ (Matrix (Fin n) (Fin n) ℤ) :=
  Submodule.span ℤ {M | ∃ e ≤ d, NestedComm S e M}

/-- The generated Lie algebra: span of all nested commutators. -/
def lieAlgebra {n : ℕ} (S : Set (Matrix (Fin n) (Fin n) ℤ)) :
    Submodule ℤ (Matrix (Fin n) (Fin n) ℤ) :=
  Submodule.span ℤ {M | ∃ e, NestedComm S e M}

/-- Channel block Q_i M Q_j for coordinate sectors is the entry (i, j). -/
def channelVanishes {n : ℕ} (L : Submodule ℤ (Matrix (Fin n) (Fin n) ℤ)) (i j : Fin n) : Prop :=
  ∀ M ∈ L, M i j = 0

theorem nestedComm_S0_multiple (d : ℕ) (M : Matrix (Fin 3) (Fin 3) ℤ)
    (h : NestedComm {X, Y0} d M) : ∃ c : ℤ, M = c • X := by
  induction h with
  | gen hA =>
    rcases hA with hA | hA
    · exact ⟨1, by rw [hA, one_smul]⟩
    · exact ⟨2, by rw [Set.mem_singleton_iff.mp hA]; rfl⟩
  | bracket hA hB ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨0, ?_⟩
    rw [hc]
    rcases hA with hA | hA
    · rw [hA]; simp only [comm, smul_mul_assoc, mul_smul_comm, sub_self, zero_smul]
    · rw [Set.mem_singleton_iff.mp hA]; simp only [comm, Y0, smul_mul_assoc, mul_smul_comm, smul_smul, zero_smul, mul_comm, sub_self]

/-- Every element of the Lie algebra generated by {X, Y₀} is an integer multiple of X. -/
theorem lieAlgebra_S0_le : lieAlgebra {X, Y0} ≤ Submodule.span ℤ {X} := by
  apply Submodule.span_le.mpr
  rintro M ⟨e, he⟩
  obtain ⟨c, rfl⟩ := nestedComm_S0_multiple e M he
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem X_mem_lieAlgebra_S0 : X ∈ lieAlgebra {X, Y0} :=
  Submodule.subset_span ⟨0, NestedComm.gen (Set.mem_insert X {Y0})⟩

/-- The Lie algebra of S₀ is exactly span{X}. -/
theorem lieAlgebra_S0_eq : lieAlgebra {X, Y0} = Submodule.span ℤ {X} := by
  apply le_antisymm lieAlgebra_S0_le
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact X_mem_lieAlgebra_S0

/-- In S₀ the channel 3 → 1 is absent at every Lie depth. -/
theorem S0_channel_absent_all_depths (d : ℕ) : channelVanishes (lieFiltration {X, Y0} d) 0 2 := by
  intro M hM
  have h1 : M ∈ lieAlgebra {X, Y0} := by
    refine Submodule.span_mono ?_ hM
    rintro N ⟨e, -, he⟩
    exact ⟨e, he⟩
  have h2 := lieAlgebra_S0_le h1
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp h2
  rw [← hc]
  simp [X]

/-- Consequently the exact Lie depth of channel 3 → 1 in S₀ is infinite:
no filtration stage contains an element with nonzero Q₁–Q₃ block. -/
theorem S0_channel_infinite_depth :
    ¬ ∃ d, ¬ channelVanishes (lieFiltration {X, Y0} d) 0 2 := by
  rintro ⟨d, hd⟩
  exact hd (S0_channel_absent_all_depths d)

/-- In S₁ the generators have zero Q₁–Q₃ block, so the channel is absent at Lie depth 0. -/
theorem S1_channel_absent_depth_zero : channelVanishes (lieFiltration {X, Y1} 0) 0 2 := by
  intro M hM
  -- M is in the span of nested commutators of depth 0, i.e. the generators.
  have hsub : {M : Matrix (Fin 3) (Fin 3) ℤ | ∃ e ≤ 0, NestedComm {X, Y1} e M} ⊆
      {M | M 0 2 = 0} := by
    rintro N ⟨e, he, hN⟩
    have he0 : e = 0 := Nat.le_zero.mp he
    subst he0
    cases hN with
    | gen hA =>
      rcases hA with hA | hA
      · rw [hA]; decide
      · rw [Set.mem_singleton_iff.mp hA]; decide
  have hle : lieFiltration {X, Y1} 0 ≤ LinearMap.ker
      ((Matrix.entryLinearMap ℤ ℤ (0 : Fin 3) (2 : Fin 3))) := by
    apply Submodule.span_le.mpr
    intro N hN
    exact hsub hN
  exact hle hM

/-- The simple commutator [X, Y₁] is a nested commutator of depth 1 in S₁. -/
theorem comm_X_Y1_nested : NestedComm {X, Y1} 1 (comm X Y1) :=
  NestedComm.bracket (Set.mem_insert X {Y1})
    (NestedComm.gen (Set.mem_insert_of_mem X (Set.mem_singleton Y1)))

/-- In S₁ the channel 3 → 1 is present at Lie depth 1. -/
theorem S1_channel_present_depth_one :
    ¬ channelVanishes (lieFiltration {X, Y1} 1) 0 2 := by
  intro h
  apply corner_comm_Y1
  apply h
  exact Submodule.subset_span ⟨1, le_rfl, comm_X_Y1_nested⟩

/-- Theorem 4.1. The systems S₀ = {X, Y₀} and S₁ = {X, Y₁} are skew-symmetric, have identical
generator-indexed Boolean direct support with vanishing direct 1–3 blocks, but
Q₁[X, Y₀]Q₃ = 0 and Q₁[X, Y₁]Q₃ ≠ 0; the channel 3 → 1 is absent at every Lie depth in S₀
and appears first at Lie depth 1 in S₁. -/
theorem theorem_4_1 :
    (Xᵀ = -X ∧ Y0ᵀ = -Y0 ∧ Y1ᵀ = -Y1) ∧
    supportTensor X Y0 = supportTensor X Y1 ∧
    (X 0 2 = 0 ∧ Y0 0 2 = 0 ∧ Y1 0 2 = 0) ∧
    comm X Y0 0 2 = 0 ∧ comm X Y1 0 2 ≠ 0 ∧
    (∀ d, channelVanishes (lieFiltration {X, Y0} d) 0 2) ∧
    channelVanishes (lieFiltration {X, Y1} 0) 0 2 ∧
    ¬ channelVanishes (lieFiltration {X, Y1} 1) 0 2 :=
  ⟨⟨X_skew, Y0_skew, Y1_skew⟩, identical_direct_support,
    ⟨no_direct_one_three.1, no_direct_one_three.2.2.1, no_direct_one_three.2.2.2.2.1⟩,
    corner_comm_Y0, corner_comm_Y1, S0_channel_absent_all_depths,
    S1_channel_absent_depth_zero, S1_channel_present_depth_one⟩

end SupportPartition
end Paper5
