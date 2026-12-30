import Std
import Paper28
import Paper27.Mass
import Paper27.Corridor
import Paper27.CreditBridge
import Paper27.N7.Carrier
import Paper27.N7.FiveCellData
import Paper27.N7.LowTransport

/-!
# Paper XXVII §8: Identity Boundary, Credit Reallocation, and Theorem 8.1

Kernel-verified 27-credit closure for all 35 contexts in `C_sel^(7)`:
- 30 contexts with `α ≠ e`: covered by Theorem 7.3 (`LowTransport`) plus the
  universal length-7 offset-1 reset tail `p⁶ d` (`20 + B₂(6,1) = 20 + 7 = 27`).
- 5 non-predecessor contexts with `α = e`:
  - `(3, e, S)`, `(4, e, S)`, `(5, e, I)`: direct offset-1 heavy comb + `p⁶ d`.
  - `(4, e, I)`: offset-2 heavy-comb + `p³ d p² d` bridge (length 7).
  - `(5, e, S)`: rank-2 `(5, 2)` fallback (`C2`, length 12) + `p d p⁶ d` tail
    (length 9 ≤ `B₂(5,2) = 15`, closing `12 + 15 = 27`).
- Connected explicitly to `Paper27.CreditBridge` (`Rime.Paper28.CreditLaw`).
-/

namespace Rime.Paper27.N7

open Rime.Paper27

/-! ### Functoriality of pushforward: `runMass d w μ = (applyWord d w)_* μ` -/

theorem sumFinAux_swap {n : Nat} (F : Fin n → Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinAux (fun y => sumFin (fun x => F x y)) k hk =
      sumFin (fun x => sumFinAux (fun y => F x y) k hk)
  | 0, _ => by
    simp only [sumFinAux]
    rw [sumFin_const, Nat.mul_zero]
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_swap F k (Nat.le_of_succ_le hk), sumFin_add]

theorem sumFin_swap {n : Nat} (F : Fin n → Fin n → Nat) :
    sumFin (fun y => sumFin (fun x => F x y)) =
    sumFin (fun x => sumFin (fun y => F x y)) :=
  sumFinAux_swap F n (Nat.le_refl n)

theorem pushforward_comp {n : Nat} (f g : Fin n → Fin n) (μ : Mass n) :
    pushforward g (pushforward f μ) = pushforward (fun x => g (f x)) μ := by
  funext z
  unfold pushforward
  have h1 : (fun y : Fin n => if g y = z then sumFin (fun x => if f x = y then μ x else 0) else 0) =
      (fun y : Fin n => sumFin (fun x => if g y = z then (if f x = y then μ x else 0) else 0)) := by
    funext y
    by_cases hgy : g y = z
    · simp [hgy]
    · simp [hgy, sumFin_const]
  rw [h1, sumFin_swap]
  apply sumFin_congr
  intro x
  have h2 : (fun y : Fin n => if g y = z then (if f x = y then μ x else 0) else 0) =
      (fun y : Fin n => if y = f x then (if g (f x) = z then μ x else 0) else 0) := by
    funext y
    by_cases hy : y = f x
    · subst hy; simp
    · have hne : f x ≠ y := fun h => hy h.symm
      simp [hy, hne]
  rw [h2, sumFin_ite_eq]

theorem runMass_eq_pushforward_applyWord {n : Nat} (d : Fin n → Fin n) :
    ∀ (w : Word) (μ : Mass n),
      runMass d w μ = pushforward (applyWord d w) μ
  | [], μ => by
    funext y
    unfold runMass pushforward applyWord
    have h : (fun x : Fin n => if x = y then μ x else 0) =
        (fun x : Fin n => if x = y then μ y else 0) := by
      funext x; by_cases hx : x = y <;> simp [hx]
    rw [h, sumFin_ite_eq]
  | a :: w, μ => by
    unfold runMass
    rw [runMass_eq_pushforward_applyWord d w (pushforward (applyLetter d a) μ)]
    rw [pushforward_comp]
    rfl

/-- If every coordinate in the support of `μ` maps to `0` under `applyWord d w`,
and `totalMass μ = 7`, then `runMass d w μ = pointMass 0`. -/
theorem runMass_eq_pointMass_zero (d : Fin 7 → Fin 7) (w : Word) (μ : Mass 7)
    (htot : totalMass μ = 7)
    (hsupp : ∀ x : Fin 7, μ x > 0 → applyWord d w x = 0) :
    runMass d w μ = pointMass (0 : Fin 7) := by
  rw [runMass_eq_pushforward_applyWord]
  funext y
  unfold pushforward pointMass
  by_cases hy : y = 0
  · subst hy
    simp only [↓reduceIte]
    have h : (fun x : Fin 7 => if applyWord d w x = 0 then μ x else 0) = μ := by
      funext x
      by_cases hx : μ x > 0
      · simp [hsupp x hx]
      · have hx0 : μ x = 0 := by omega
        simp [hx0]
    rw [h]
    exact htot
  · simp only [hy, ↓reduceIte]
    have h : (fun x : Fin 7 => if applyWord d w x = y then μ x else 0) = fun _ => 0 := by
      funext x
      by_cases hx : μ x > 0
      · have h0 := hsupp x hx
        have hne : applyWord d w x ≠ y := by rw [h0]; exact fun h => hy h.symm
        simp [hne]
      · have hx0 : μ x = 0 := by omega
        simp [hx0]
    rw [h, sumFin_const]

/-- Universal offset-1 rank-2 reset tail `p⁶ d` (length 7 = `B₂(6, 1)`). -/
def offsetOneTail : Word :=
  [.p, .p, .p, .p, .p, .p, .d]

/-- Explicit offset-2 bridge tail `p³ d p² d` (length 7) for `(4, e, I)`. -/
def bridgeTail_4I : Word :=
  [.p, .p, .p, .d, .p, .p, .d]

/-- Explicit rank-2 `(5, 2)` fallback tail `p d p⁶ d` (length 9 ≤ `B₂(5, 2) = 15`) for `(5, e, S)`. -/
def fallbackTail_5S : Word :=
  [.p, .d, .p, .p, .p, .p, .p, .p, .d]

/-- Universal offset-1 reset lemma: for EVERY ambient carrier parameter `c`,
`p⁶ d` sends both `0` and `1` to `0`, resetting `heavyCombTargetMass 1`
to `pointMass 0` in 7 steps with zero surplus. -/
theorem universal_offset_one_tail :
    allAmbient.all (fun c =>
      let d := defectOfParam c
      (applyWord d offsetOneTail 0 == 0) &&
      (applyWord d offsetOneTail 1 == 0)) = true := by
  rfl

/-- Concrete completion channel classification for the 5 non-predecessor `α = e` contexts. -/
inductive IdentityChannel where
  | directOffsetOne (w₁ w₂ : Word) : IdentityChannel
  | offsetTwoBridge (w₁ w₂ tail : Word) : IdentityChannel
  | rankTwoFallback52 (w₁ w₂ tail : Word) : IdentityChannel
  deriving DecidableEq, Repr

def IdentityChannel.totalWord : IdentityChannel → Word
  | .directOffsetOne w₁ w₂ => w₁ ++ w₂ ++ offsetOneTail
  | .offsetTwoBridge w₁ w₂ tail => w₁ ++ w₂ ++ tail
  | .rankTwoFallback52 w₁ w₂ tail => w₁ ++ w₂ ++ tail

/-- The 5 non-predecessor `α = e` cells from the §8 identity boundary table. -/
def identityBoundaryTable : List (CarrierParam × IdentityChannel) :=
  [ (⟨.h3, .p123, .swap⟩,
      .directOffsetOne
        [.p, .d, .p, .p, .d, .p, .p, .p, .p, .d]
        [.d, .p, .d, .p, .d, .p, .p, .p, .p, .d]),
    (⟨.h4, .p123, .id⟩,
      .offsetTwoBridge
        [.p, .p, .d, .p, .p, .p, .p, .d]
        [.p, .p, .p, .d, .p, .p, .d]
        bridgeTail_4I),
    (⟨.h4, .p123, .swap⟩,
      .directOffsetOne
        [.p, .p, .d, .p, .p, .p, .p, .d]
        [.p, .d, .p, .p, .p, .p, .p, .d]),
    (⟨.h5, .p123, .id⟩,
      .directOffsetOne
        [.p, .p, .p, .d, .d, .p, .p, .d]
        [.p, .d, .p, .d, .d, .p, .p, .p, .p, .d]),
    (⟨.h5, .p123, .swap⟩,
      .rankTwoFallback52
        [.p, .p, .p, .p, .d]
        [.p, .p, .p, .p, .p, .p, .d]
        fallbackTail_5S) ]

/-- Complete reset word selector for every context `c ∈ allSelected` (35 contexts):
- If `c.alpha ≠ e`, uses the first certified offset-1 witness from Theorem 7.3 + `p⁶ d`.
- If `c.alpha = e`, uses the §8 identity boundary table. -/
def selectedResetWord (c : CarrierParam) : Word :=
  if c.alpha == .p123 then
    match identityBoundaryTable.find? (fun e => e.1 == c) with
    | some (_, ch) => ch.totalWord
    | none => []
  else
    match goodWitnessTable.find? (fun W => W.param == c) with
    | some W => W.w₁ ++ W.w₂ ++ offsetOneTail
    | none => []

/-- Kernel check that for every `c ∈ allSelected` (all 35 contexts),
1. `massBudget 7 (sourceState4 c).toMass = 27`,
2. `totalMass (sourceState4 c).toMass = 7`,
3. `selectedResetWord c` has length `≤ 27`,
4. `selectedResetWord c` collapses the entire support of `sourceState4 c` to `0`. -/
theorem all_35_selected_reset_verified :
    allSelected.all (fun c =>
      let d := defectOfParam c
      let src := (sourceState4 c).toMass
      let w := selectedResetWord c
      decide (massBudget 7 src = 27) &&
      decide (totalMass src = 7) &&
      decide (w.length ≤ 27) &&
      (List.finRange 7).all (fun x =>
        if src x > 0 then decide (applyWord d w x = 0) else true)) = true := by
  decide

/-- Predecessor boundary exception `(3, e, I)` (outside `C_sel^(7)`):
handled independently by the zero-surplus `p⁶ d` predecessor section. -/
theorem predecessor_boundary_p6d_comb :
    let d := defectOfParam predParam
    let w := offsetOneTail
    let w5 := w ++ w ++ w ++ w ++ w
    (List.finRange 7).all (fun x =>
      if fiberMass d x > 0 then decide (applyWord d w5 x = 0) else true) = true ∧
    w5.length = 35 := by
  exact ⟨rfl, rfl⟩

/-- Theorem 8.1 (extremal carrier completion at `n = 7` with Paper XXVIII credit bridge):
for every context `c ∈ C_sel^(7)` (all 35 non-predecessor extremal carrier contexts),
there exists a concrete `Corridor 7` from `(sourceState4 c).toMass` to `pointMass 0`
whose length is `≤ 27`, whose surplus is `≥ 0`, and whose `Rime.Paper28.Receipt`
satisfies `Rime.Paper28.CreditLaw (massBudget 7)` with source budget `27` and
terminal budget `0`. -/
theorem theorem_8_1_extremal_carrier_closure :
    ∀ c ∈ allSelected,
      ∃ corr : Corridor 7,
        corr.defect = defectOfParam c ∧
        corr.source = (sourceState4 c).toMass ∧
        corr.target = pointMass (0 : Fin 7) ∧
        corr.length ≤ 27 ∧
        corr.surplus ≥ 0 ∧
        massBudget 7 corr.source = 27 ∧
        massBudget 7 corr.target = 0 ∧
        Rime.Paper28.CreditLaw (massBudget 7) corr.toReceipt := by
  intro c hc
  have h := List.all_eq_true.1 all_35_selected_reset_verified c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hbud, htot⟩, hlen⟩, hsupp⟩ := h
  have hexec : runMass (defectOfParam c) (selectedResetWord c) (sourceState4 c).toMass =
      pointMass (0 : Fin 7) := by
    apply runMass_eq_pointMass_zero (defectOfParam c) (selectedResetWord c)
      (sourceState4 c).toMass htot
    intro x hx
    have hx' := List.all_eq_true.1 hsupp x (List.mem_finRange x)
    simp only [hx, ↓reduceIte, decide_eq_true_eq] at hx'
    exact hx'
  let corr : Corridor 7 :=
    { defect := defectOfParam c
      source := (sourceState4 c).toMass
      word := selectedResetWord c
      target := pointMass (0 : Fin 7)
      exec := hexec }
  have htgt : massBudget 7 (pointMass (0 : Fin 7)) = 0 := by
    unfold massBudget
    rw [maturity_pointMass (by omega) (0 : Fin 7)]
    omega
  have hcl : Rime.Paper28.CreditLaw (massBudget 7) corr.toReceipt :=
    corridor_creditLaw corr
  have hsrc : massBudget 7 corr.source = 27 := hbud
  have htgt' : massBudget 7 corr.target = 0 := htgt
  have hlen' : corr.length ≤ 27 := hlen
  have hsurp : corr.surplus ≥ 0 := by
    have hcl' : massBudget 7 corr.source =
        (corr.length : Int) + corr.surplus + massBudget 7 corr.target := hcl
    rw [hsrc, htgt'] at hcl'
    omega
  exact ⟨corr, rfl, rfl, rfl, hlen', hsurp, hsrc, htgt', hcl⟩

end Rime.Paper27.N7
