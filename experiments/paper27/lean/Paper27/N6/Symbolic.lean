import Std
import Paper27.Mass
import Paper27.Corridor

/-!
# Paper XXVII §3: symbolic structural lemmas at n = 6

Formalizes:
- Collision-rooted binary rank-5 defects on `Fin 6`.
- `a(d) ∈ {0, 1, 2}` and its existence (3.1).
- Lemma 3.1 (short-entry normal form): non-strict `d` resets support to `Q \ {m}`,
  so every shortest strict word from `μ_d` has the form `p^{a(d)} d` with `a(d) ≤ 2`,
  length `≤ 3`, and nonnegative surplus.
- Definition 3.2 (predecessor idempotent `PredIdem` and intrinsic section `σ₆`).
- Lemma 3.4 (predecessor zero-surplus comb at `n = 6`).
-/

namespace Rime.Paper27.N6

open Rime.Paper27

/-- `k`-fold circular rotation on `Fin 6`. -/
def rotPow6 : Nat → Fin 6 → Fin 6
  | 0, x => x
  | k + 1, x => rotPow6 k (rot x)

/-- Word `p^k d`. -/
def pPowD (k : Nat) : Word :=
  List.replicate k Letter.p ++ [Letter.d]

/-- A collision-rooted binary rank-5 defect on `Fin 6`:
binary kernel `K_d = {k₁, k₂}` mapped to `0`, injective outside `K_d`,
with unique omitted coordinate `m ∉ im(d)`. -/
structure RootedDefect6 where
  d : Fin 6 → Fin 6
  k₁ : Fin 6
  k₂ : Fin 6
  m : Fin 6
  hk_ne : k₁ ≠ k₂
  hk₁ : d k₁ = 0
  hk₂ : d k₂ = 0
  hker : ∀ x : Fin 6, d x = 0 → x = k₁ ∨ x = k₂
  hinj : ∀ x y : Fin 6, d x = d y → x = y ∨ (x = k₁ ∧ y = k₂) ∨ (x = k₂ ∧ y = k₁)
  hm_omit : ∀ x : Fin 6, d x ≠ m
  hsurj : ∀ y : Fin 6, y ≠ m → ∃ x : Fin 6, d x = y

/-- Kernel membership `x ∈ K_d`. -/
def RootedDefect6.inKer (D : RootedDefect6) (x : Fin 6) : Prop :=
  x = D.k₁ ∨ x = D.k₂

instance (D : RootedDefect6) (x : Fin 6) : Decidable (D.inKer x) := by
  unfold RootedDefect6.inKer
  infer_instance

/-- Equation (3.1): `m, p(m), p²(m)` are pairwise distinct in `Fin 6`,
so at least one of them lies outside the two-element kernel `K_d`. -/
theorem rotPow6_distinct (m : Fin 6) :
    rotPow6 0 m ≠ rotPow6 1 m ∧
    rotPow6 0 m ≠ rotPow6 2 m ∧
    rotPow6 1 m ≠ rotPow6 2 m := by
  revert m
  decide

theorem exists_a_le_two (D : RootedDefect6) :
    ∃ a : Nat, a ≤ 2 ∧ ¬ D.inKer (rotPow6 a D.m) := by
  have ⟨h01, h02, h12⟩ := rotPow6_distinct D.m
  by_cases h0 : D.inKer (rotPow6 0 D.m)
  · by_cases h1 : D.inKer (rotPow6 1 D.m)
    · refine ⟨2, by omega, ?_⟩
      intro h2
      rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp_all
    · exact ⟨1, by omega, h1⟩
  · exact ⟨0, by omega, h0⟩

/-- The intrinsic short-entry exponent `a(d) = min {a ∈ {0, 1, 2} | p^a(m) ∉ K_d}`. -/
def RootedDefect6.a (D : RootedDefect6) : Nat :=
  if ¬ D.inKer (rotPow6 0 D.m) then 0
  else if ¬ D.inKer (rotPow6 1 D.m) then 1
  else 2

theorem RootedDefect6.a_le_two (D : RootedDefect6) : D.a ≤ 2 := by
  unfold RootedDefect6.a
  split
  · omega
  · split <;> omega

theorem RootedDefect6.a_not_inKer (D : RootedDefect6) :
    ¬ D.inKer (rotPow6 D.a D.m) := by
  unfold RootedDefect6.a
  split
  · assumption
  · split
    · assumption
    · rename_i h0 h1
      have h0' : D.inKer (rotPow6 0 D.m) := Classical.byContradiction h0
      have h1' : D.inKer (rotPow6 1 D.m) := Classical.byContradiction h1
      have ⟨h01, h02, h12⟩ := rotPow6_distinct D.m
      intro h2
      rcases h0' with h0' | h0' <;> rcases h1' with h1' | h1' <;> rcases h2 with h2 | h2 <;> simp_all

theorem RootedDefect6.a_minimal (D : RootedDefect6) (k : Nat) (hk : k < D.a) :
    D.inKer (rotPow6 k D.m) := by
  unfold RootedDefect6.a at hk
  split at hk
  · omega
  · split at hk
    · have hk0 : k = 0 := by omega
      subst hk0
      rename_i h0 _
      exact Classical.byContradiction h0
    · rename_i h0 h1
      have hk01 : k = 0 ∨ k = 1 := by omega
      rcases hk01 with rfl | rfl
      · exact Classical.byContradiction h0
      · exact Classical.byContradiction h1

/-- Lemma 3.1, equation (3.2): if `x ∈ K_d`, then applying `d` to `Q \ {x}`
still has image `im(d) = Q \ {m}` (every non-strict `d` resets the support). -/
theorem non_strict_resets_support (D : RootedDefect6) (x : Fin 6) (hx : D.inKer x) :
    ∀ y : Fin 6, (∃ z : Fin 6, z ≠ x ∧ D.d z = y) ↔ y ≠ D.m := by
  intro y
  constructor
  · rintro ⟨z, _, rfl⟩
    exact D.hm_omit z
  · intro hym
    obtain ⟨z, hz⟩ := D.hsurj y hym
    by_cases hzx : z = x
    · subst hzx
      rcases hx with rfl | rfl
      · refine ⟨D.k₂, D.hk_ne.symm, ?_⟩
        rw [D.hk₂, ← D.hk₁, hz]
      · refine ⟨D.k₁, D.hk_ne, ?_⟩
        rw [D.hk₁, ← D.hk₂, hz]
    · exact ⟨z, hzx, hz⟩

/-- Conversely, if `x ∉ K_d`, then `d(Q \ {x})` omits both `m` and `d(x)`
(with `d(x) ≠ m`), so applying `d` is strict (drops rank from 5 to 4). -/
theorem strict_omits_two (D : RootedDefect6) (x : Fin 6) (hx : ¬ D.inKer x) :
    D.d x ≠ D.m ∧
    (∀ z : Fin 6, z ≠ x → D.d z ≠ D.m) ∧
    (∀ z : Fin 6, z ≠ x → D.d z ≠ D.d x) := by
  refine ⟨D.hm_omit x, fun z _ => D.hm_omit z, fun z hzx hdz => ?_⟩
  rcases D.hinj z x hdz with rfl | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact hzx rfl
  · exact hx (Or.inr rfl)
  · exact hx (Or.inl rfl)

/-- Lemma 3.1 (short-entry normal form): `p^{a(d)} d` has length `≤ 3`, is strict on
`Q \ {m}`, and no shorter `p^k d` (`k < a(d)`) is strict. -/
theorem lemma_3_1_short_entry (D : RootedDefect6) :
    (pPowD D.a).length ≤ 3 ∧
    (∀ z : Fin 6, z ≠ rotPow6 D.a D.m → D.d z ≠ D.d (rotPow6 D.a D.m)) ∧
    (∀ k < D.a, ∀ y : Fin 6, (∃ z : Fin 6, z ≠ rotPow6 k D.m ∧ D.d z = y) ↔ y ≠ D.m) := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pPowD, List.length_append, List.length_replicate]
    have := D.a_le_two
    omega
  · exact (strict_omits_two D (rotPow6 D.a D.m) D.a_not_inKer).2.2
  · intro k hk
    exact non_strict_resets_support D (rotPow6 k D.m) (D.a_minimal k hk)

/-- Definition 3.2: predecessor idempotent predicate on `Fin 6`. -/
def PredIdem (d : Fin 6 → Fin 6) : Prop :=
  (∀ x : Fin 6, d (d x) = d x) ∧ (∀ x : Fin 6, d x = 0 ↔ x = 0 ∨ x = 5)

instance (d : Fin 6 → Fin 6) : Decidable (PredIdem d) := by
  unfold PredIdem
  infer_instance

/-- Definition 3.2, equation (3.3): the intrinsic entry section `σ₆(d)`. -/
def sigma6 (D : RootedDefect6) : Word :=
  if PredIdem D.d then pPowD 5 else pPowD D.a

/-- The unique predecessor idempotent on `Fin 6`: `d = (0, 1, 2, 3, 4, 0)`. -/
def predIdemMap : Fin 6 → Fin 6
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 3
  | ⟨4, _⟩ => 4
  | ⟨5, _⟩ => 0

def predIdem6 : RootedDefect6 where
  d := predIdemMap
  k₁ := 0
  k₂ := 5
  m := 5
  hk_ne := by decide
  hk₁ := rfl
  hk₂ := rfl
  hker := by decide
  hinj := by decide
  hm_omit := by decide
  hsurj := by decide

theorem predIdem6_is_PredIdem : PredIdem predIdem6.d := by
  decide

theorem sigma6_predIdem6 : sigma6 predIdem6 = pPowD 5 := by
  unfold sigma6
  simp [predIdem6_is_PredIdem]

/-- Helper to write a concrete mass vector on `Fin 6`. -/
def mass6 (a0 a1 a2 a3 a4 a5 : Nat) : Mass 6
  | ⟨0, _⟩ => a0
  | ⟨1, _⟩ => a1
  | ⟨2, _⟩ => a2
  | ⟨3, _⟩ => a3
  | ⟨4, _⟩ => a4
  | ⟨5, _⟩ => a5

/-- Lemma 3.4 (predecessor zero-surplus comb at `n = 6`):
starting from `μ_d = (2,1,1,1,1,0)`, repeated `p⁵ d` produces
`(3,1,1,1,0,0) → (4,1,1,0,0,0) → (5,1,0,0,0,0) → (6,0,0,0,0,0)`,
with zero corridor surplus in every block, while `σ₆` rejects the hostile `p² d` entry. -/
theorem lemma_3_4_predecessor_comb :
    let d := predIdem6.d
    let w := pPowD 5
    let μ0 := fiberMass d
    let μ1 := runMass d w μ0
    let μ2 := runMass d w μ1
    let μ3 := runMass d w μ2
    let μ4 := runMass d w μ3
    (∀ i : Fin 6, μ0 i = mass6 2 1 1 1 1 0 i) ∧
    (∀ i : Fin 6, μ1 i = mass6 3 1 1 1 0 0 i) ∧
    (∀ i : Fin 6, μ2 i = mass6 4 1 1 0 0 0 i) ∧
    (∀ i : Fin 6, μ3 i = mass6 5 1 0 0 0 0 i) ∧
    (∀ i : Fin 6, μ4 i = mass6 6 0 0 0 0 0 i) ∧
    maturity 6 μ1 - maturity 6 μ0 - (w.length : Int) = 0 ∧
    maturity 6 μ2 - maturity 6 μ1 - (w.length : Int) = 0 ∧
    maturity 6 μ3 - maturity 6 μ2 - (w.length : Int) = 0 ∧
    maturity 6 μ4 - maturity 6 μ3 - (w.length : Int) = 0 ∧
    sigma6 predIdem6 ≠ pPowD 2 := by
  decide

end Rime.Paper27.N6
