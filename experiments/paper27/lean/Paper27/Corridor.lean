import Std
import Paper27.Mass

/-!
# Paper XXVII: corridors, two-corridor accounting, general-n credit arithmetic, and carrier condition

Formalizes:
- Concrete corridors and the two-corridor rule (Type-I and Type-II macros).
- General-n credit arithmetic identities generalizing Paper XXVII (8.1):
  total credit `(n - 1)² - (n + 2)`, splitting as `(n² - 4n - 1) + n` for target `(n - 1, 1)`
  and `(n - 1)(n - 5) + 3(n - 2)` for target `(n - 2, 2)`, specializing to `27 = 20 + 7 = 12 + 15` at `n = 7`.
- General-n rank-2 terminal budgets `B₂(n - 1, 1) = n` and `B₂(n - 2, 2) = 3(n - 2)`.
- General-n carrier condition `{n - 3, n - 2} ⊆ d({3, ..., n - 2})` and its equivalence
  with the two-step `p² d` singleton-fusion recursion.
-/

namespace Rime.Paper27

/-- A concrete corridor from `source` to `target` realized by a word of length `word.length`. -/
structure Corridor (n : Nat) where
  defect : Fin n → Fin n
  source : Mass n
  word : Word
  target : Mass n
  exec : runMass defect word source = target

/-- Endpoint-normalized length of a corridor. -/
def Corridor.length {n : Nat} (c : Corridor n) : Nat :=
  c.word.length

/-- Corridor surplus `S(μ → μ') = τ(μ') - τ(μ) - ℓ`. -/
def Corridor.surplus {n : Nat} (c : Corridor n) : Int :=
  maturity n c.target - maturity n c.source - (c.length : Int)

/-- Compatible composition of two corridors `c₁` and `c₂`. -/
def Corridor.comp {n : Nat} (c₁ c₂ : Corridor n)
    (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source) : Corridor n where
  defect := c₁.defect
  source := c₁.source
  word := c₁.word ++ c₂.word
  target := c₂.target
  exec := by
    rw [runMass_append, c₁.exec, hmid, hd, c₂.exec]

theorem Corridor.comp_length {n : Nat} (c₁ c₂ : Corridor n)
    (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source) :
    (c₁.comp c₂ hd hmid).length = c₁.length + c₂.length := by
  simp [Corridor.comp, Corridor.length, List.length_append]

theorem Corridor.comp_surplus {n : Nat} (c₁ c₂ : Corridor n)
    (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source) :
    (c₁.comp c₂ hd hmid).surplus = c₁.surplus + c₂.surplus := by
  simp only [Corridor.comp, Corridor.surplus, Corridor.length, List.length_append]
  rw [hmid]
  omega

/-- The two-corridor macro rule from Paper XXVII §2. -/
inductive Macro (n : Nat) where
  | typeI (c : Corridor n) (hS : c.surplus ≥ 0) : Macro n
  | typeII (c₁ c₂ : Corridor n) (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source)
      (hS₁ : c₁.surplus < 0) (hS : c₁.surplus + c₂.surplus ≥ 0) : Macro n

def Macro.source {n : Nat} : Macro n → Mass n
  | .typeI c _ => c.source
  | .typeII c₁ _ _ _ _ _ => c₁.source

def Macro.target {n : Nat} : Macro n → Mass n
  | .typeI c _ => c.target
  | .typeII _ c₂ _ _ _ _ => c₂.target

def Macro.totalSurplus {n : Nat} : Macro n → Int
  | .typeI c _ => c.surplus
  | .typeII c₁ c₂ _ _ _ _ => c₁.surplus + c₂.surplus

theorem Macro.totalSurplus_nonneg {n : Nat} (m : Macro n) : m.totalSurplus ≥ 0 := by
  cases m with
  | typeI _ hS => exact hS
  | typeII _ _ _ _ _ hS => exact hS

/-! ### General-n credit arithmetic (generalizing Paper XXVII (8.1)) -/

/-- Total maturity credit from the rank-`(n-3)` carrier partition `(2,2,2,1^{n-6})`
(whose maturity is `n + 2`) to the reset point mass `(n)` (maturity `(n - 1)²`). -/
def carrierTotalCredit (n : Nat) : Int :=
  ((n : Int) - 1) ^ 2 - ((n : Int) + 2)

/-- Remaining rank-2 budget `B₂(n - 1, 1) = n`. -/
def budgetNMinusOneOne (n : Nat) : Int := (n : Int)

/-- Remaining rank-2 budget `B₂(n - 2, 2) = 3(n - 2)`. -/
def budgetNMinusTwoTwo (n : Nat) : Int := 3 * ((n : Int) - 2)

/-- General-n heavy-comb credit split for target `(n - 1, 1)`:
`(n - 1)² - (n + 2) = (n² - 4n - 1) + n`. -/
theorem credit_split_heavy_comb (n : Nat) :
    carrierTotalCredit n = ((n : Int) ^ 2 - 4 * (n : Int) - 1) + budgetNMinusOneOne n := by
  unfold carrierTotalCredit budgetNMinusOneOne
  have h1 : ((n : Int) - 1) ^ 2 = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : (n : Int) ^ 2 = (n : Int) * (n : Int) := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
  rw [h1, h2]
  omega

/-- General-n fallback credit split for target `(n - 2, 2)`:
`(n - 1)² - (n + 2) = (n - 1)(n - 5) + 3(n - 2)`. -/
theorem credit_split_fallback (n : Nat) :
    carrierTotalCredit n =
      ((n : Int) - 1) * ((n : Int) - 5) + budgetNMinusTwoTwo n := by
  unfold carrierTotalCredit budgetNMinusTwoTwo
  have h1 : ((n : Int) - 1) ^ 2 = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  have h2 : ((n : Int) - 1) * ((n : Int) - 5) =
      (n : Int) * (n : Int) - 6 * (n : Int) + 5 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]
    omega
  rw [h1, h2]
  omega

/-- Exact specialization to Paper XXVII equation (8.1) at `n = 7`:
`27 = 20 + 7 = 12 + 15`. -/
theorem credit_split_n7 :
    carrierTotalCredit 7 = 27 ∧
    ((7 : Int) ^ 2 - 4 * 7 - 1) + budgetNMinusOneOne 7 = 27 ∧
    ((7 : Int) - 1) * ((7 : Int) - 5) + budgetNMinusTwoTwo 7 = 27 ∧
    budgetNMinusOneOne 7 = 7 ∧
    budgetNMinusTwoTwo 7 = 15 := by
  decide

/-- General-n rank-2 mass vector with `a` at `x` and `b` at `y` (`x ≠ y`). -/
def twoPointMass {n : Nat} (x y : Fin n) (a b : Nat) : Mass n :=
  fun i => if i = x then a else if i = y then b else 0

theorem sumFin_twoPoint {n : Nat} {x y : Fin n} (hxy : x ≠ y) (a b : Nat) :
    sumFin (twoPointMass x y a b) = a + b := by
  have h : twoPointMass x y a b =
      (fun i => (if i = x then a else 0) + (if i = y then b else 0)) := by
    funext i
    unfold twoPointMass
    by_cases hx : i = x
    · subst hx; simp [hxy]
    · by_cases hy : i = y
      · subst hy; simp [hx]
      · simp [hx, hy]
  rw [h, sumFin_add, sumFin_ite_eq, sumFin_ite_eq]

theorem rank_twoPointMass {n : Nat} {x y : Fin n} (hxy : x ≠ y) {a b : Nat}
    (ha : a > 0) (hb : b > 0) :
    rank (twoPointMass x y a b) = 2 := by
  unfold rank
  have h : (fun i : Fin n => if twoPointMass x y a b i > 0 then 1 else 0) =
      twoPointMass x y 1 1 := by
    funext i
    unfold twoPointMass
    by_cases hx : i = x
    · subst hx; simp [ha]
    · by_cases hy : i = y
      · subst hy; simp [hx, hb]
      · simp [hx, hy]
  rw [h, sumFin_twoPoint hxy]

theorem sumSq_twoPointMass {n : Nat} {x y : Fin n} (hxy : x ≠ y) (a b : Nat) :
    sumSq (twoPointMass x y a b) = a * a + b * b := by
  unfold sumSq
  have h : (fun i : Fin n => twoPointMass x y a b i * twoPointMass x y a b i) =
      twoPointMass x y (a * a) (b * b) := by
    funext i
    unfold twoPointMass
    by_cases hx : i = x
    · subst hx; simp
    · by_cases hy : i = y
      · subst hy; simp [hx]
      · simp [hx, hy]
  rw [h, sumFin_twoPoint hxy]

/-- Remaining budget from any `(n - 1, 1)` rank-2 mass state is `n` (for `n ≥ 4`). -/
theorem budget_of_nMinusOneOne {n : Nat} (hn : n ≥ 4) {x y : Fin n} (hxy : x ≠ y) :
    ((n : Int) - 1) ^ 2 - maturity n (twoPointMass x y (n - 1) 1) = budgetNMinusOneOne n := by
  unfold maturity budgetNMinusOneOne
  have hnu : isUniform (twoPointMass x y (n - 1) 1) = false := by
    cases h : isUniform (twoPointMass x y (n - 1) 1) with
    | false => rfl
    | true =>
      have hx := (isUniform_iff _).1 h x
      simp [twoPointMass] at hx
      omega
  rw [hnu]
  simp only [Bool.false_eq_true, ↓reduceIte, rawMaturity]
  rw [rank_twoPointMass hxy (by omega) (by omega), sumSq_twoPointMass hxy]
  have hsq1 : ((n : Int) - 1) ^ 2 = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [hsq1]
  push_cast
  have hcast : (((n - 1) : Nat) : Int) = (n : Int) - 1 := by omega
  rw [hcast]
  have hmul : ((n : Int) - 1) * ((n : Int) - 1) = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]; omega
  rw [hmul]
  omega

/-- Remaining budget from any `(n - 2, 2)` rank-2 mass state is `3(n - 2)` (for `n ≥ 4`). -/
theorem budget_of_nMinusTwoTwo {n : Nat} (hn : n ≥ 4) {x y : Fin n} (hxy : x ≠ y) :
    ((n : Int) - 1) ^ 2 - maturity n (twoPointMass x y (n - 2) 2) = budgetNMinusTwoTwo n := by
  unfold maturity budgetNMinusTwoTwo
  have hnu : isUniform (twoPointMass x y (n - 2) 2) = false := by
    cases h : isUniform (twoPointMass x y (n - 2) 2) with
    | false => rfl
    | true =>
      have hx := (isUniform_iff _).1 h x
      simp [twoPointMass] at hx
      omega
  rw [hnu]
  simp only [Bool.false_eq_true, ↓reduceIte, rawMaturity]
  rw [rank_twoPointMass hxy (by omega) (by omega), sumSq_twoPointMass hxy]
  have hsq1 : ((n : Int) - 1) ^ 2 = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [hsq1]
  push_cast
  have hcast : (((n - 2) : Nat) : Int) = (n : Int) - 2 := by omega
  rw [hcast]
  have hmul : ((n : Int) - 2) * ((n : Int) - 2) = (n : Int) * (n : Int) - 4 * (n : Int) + 4 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [hmul]
  omega

/-! ### General-n extremal carrier condition and two-step `p² d` characterization -/

/-- A rooted binary rank-`(n-1)` defect on `Fin n` with kernel `K_d = {0, n - 1}`
mapped to `0`, acting bijectively on `{1, ..., n - 2}` onto `{1, ..., n - 2}`. -/
structure RootedDefect (n : Nat) (hn : n ≥ 6) where
  d : Fin n → Fin n
  map_zero : d ⟨0, by omega⟩ = ⟨0, by omega⟩
  map_last : d ⟨n - 1, by omega⟩ = ⟨0, by omega⟩
  map_interior : ∀ i : Fin n, 1 ≤ i.val → i.val ≤ n - 2 →
    1 ≤ (d i).val ∧ (d i).val ≤ n - 2
  inj_interior : ∀ i j : Fin n,
    1 ≤ i.val → i.val ≤ n - 2 →
    1 ≤ j.val → j.val ≤ n - 2 →
    d i = d j → i = j
  surj_interior : ∀ y : Fin n, 1 ≤ y.val → y.val ≤ n - 2 →
    ∃ i : Fin n, 1 ≤ i.val ∧ i.val ≤ n - 2 ∧ d i = y

/-- The exact mass state after `d · p² d` on a rooted defect `D`:
- mass 2 at `0` and `d(2)`;
- mass 1 at `d(i)` for `3 ≤ i ≤ n - 2`;
- mass 0 at `d(1)` and `n - 1`. -/
def afterFirstP2D {n : Nat} {hn : n ≥ 6} (D : RootedDefect n hn) : Mass n :=
  fun y =>
    if y.val = 0 then 2
    else if y = D.d ⟨2, by omega⟩ then 2
    else if y = D.d ⟨1, by omega⟩ ∨ y.val = n - 1 then 0
    else 1

/-- The second `p² d` return fuses two singletons at `0` iff both coordinates
`n - 3` and `n - 2` (which `p²` rotates into `K_d = {n - 1, 0}`) carry mass 1
in `afterFirstP2D D`. -/
def SecondP2DFusesTwoSingletons {n : Nat} {hn : n ≥ 6} (D : RootedDefect n hn) : Prop :=
  afterFirstP2D D ⟨n - 3, by omega⟩ = 1 ∧ afterFirstP2D D ⟨n - 2, by omega⟩ = 1

/-- Intrinsic general-n carrier condition: `{n - 3, n - 2} ⊆ d({3, ..., n - 2})`. -/
def CarrierCondition {n : Nat} {hn : n ≥ 6} (D : RootedDefect n hn) : Prop :=
  (∃ i : Fin n, 3 ≤ i.val ∧ i.val ≤ n - 2 ∧ D.d i = ⟨n - 3, by omega⟩) ∧
  (∃ j : Fin n, 3 ≤ j.val ∧ j.val ≤ n - 2 ∧ D.d j = ⟨n - 2, by omega⟩)

/-- For all `n ≥ 6`, the two-step `p² d` singleton-fusion recursion holds
iff `{n - 3, n - 2} ⊆ d({3, ..., n - 2})`. -/
theorem carrierCondition_iff_secondP2D {n : Nat} {hn : n ≥ 6} (D : RootedDefect n hn) :
    SecondP2DFusesTwoSingletons D ↔ CarrierCondition D := by
  have hsingle : ∀ y : Fin n, 1 ≤ y.val → y.val ≤ n - 2 →
      (afterFirstP2D D y = 1 ↔ ∃ i : Fin n, 3 ≤ i.val ∧ i.val ≤ n - 2 ∧ D.d i = y) := by
    intro y hy1 hy2
    unfold afterFirstP2D
    have hy0 : y.val ≠ 0 := by omega
    have hyn : y.val ≠ n - 1 := by omega
    simp only [hy0, hyn, ↓reduceIte, or_false]
    constructor
    · intro h
      have hne2 : y ≠ D.d ⟨2, by omega⟩ := by
        intro heq; simp [heq] at h
      have hne1 : y ≠ D.d ⟨1, by omega⟩ := by
        intro heq
        rw [heq] at h hne2
        simp [hne2] at h
      obtain ⟨i, hi1, hi2, hdi⟩ := D.surj_interior y hy1 hy2
      have hi_ne1 : i.val ≠ 1 := by
        intro hv
        have : i = ⟨1, by omega⟩ := Fin.ext hv
        rw [this] at hdi
        exact hne1 hdi.symm
      have hi_ne2 : i.val ≠ 2 := by
        intro hv
        have : i = ⟨2, by omega⟩ := Fin.ext hv
        rw [this] at hdi
        exact hne2 hdi.symm
      exact ⟨i, by omega, hi2, hdi⟩
    · rintro ⟨i, hi3, hi2, hdi⟩
      have hne2 : y ≠ D.d ⟨2, by omega⟩ := by
        intro heq
        have hinj := D.inj_interior i ⟨2, by omega⟩ (by omega) hi2 (by simp) (by simp; omega) (hdi.trans heq)
        have hv := congrArg Fin.val hinj
        simp at hv; omega
      have hne1 : y ≠ D.d ⟨1, by omega⟩ := by
        intro heq
        have hinj := D.inj_interior i ⟨1, by omega⟩ (by omega) hi2 (by simp) (by simp; omega) (hdi.trans heq)
        have hv := congrArg Fin.val hinj
        simp at hv; omega
      simp [hne2, hne1]
  unfold SecondP2DFusesTwoSingletons CarrierCondition
  rw [hsingle ⟨n - 3, by omega⟩ (by simp; omega) (by simp; omega),
      hsingle ⟨n - 2, by omega⟩ (by simp; omega) (by simp)]

end Rime.Paper27
