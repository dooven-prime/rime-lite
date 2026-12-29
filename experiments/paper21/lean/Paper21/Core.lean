import Mathlib
import Formalization.UniformModularZeroRouteField

/-!
# Paper XXI v2.0 — Core arbitrary-depth itineraries, routed products, Example 2.3, and Theorem 3.1

This module extends the vendored Paper XXI v1.0 definitions to arbitrary depth `d`
over an arbitrary field `F` (finite or characteristic zero):

* Arbitrary-depth words `Word d`, sector paths `SectorPath d`, supported paths,
  prefix evaluations `evalPrefix`, and survivor sets `Surv`.
* Full routed products `routedProduct` (with every intermediate sector projector)
  vs. endpoint-only products `endpointProduct`, and `routedProduct = 0 ↔ Surv = ∅`.
* **Example 2.3**: over `ZMod 5`, `w = (S, R, S)`, `s = 0101` is supported, has
  zero routed product, and has nonzero endpoint-projected word.
* **Theorem 3.1**: prefix-pole intersection formula and both survival alternatives.
-/

namespace Paper21

open Formalization.UniformModularZeroRoute

/-! ## Generator action over an arbitrary field -/

/-- Inverse label in the alphabet `{S, R, RInv}`. -/
def invLabel : Label → Label
  | .S => .S
  | .R => .RInv
  | .RInv => .R

@[simp] theorem invLabel_invLabel (a : Label) : invLabel (invLabel a) = a := by
  cases a <;> rfl

/-- Projective action of `S, R, U = R⁻¹` on `P¹(F) = Option F` over any field `F`. -/
def evalGen (F : Type*) [Field F] [DecidableEq F] :
    Label → ProjectivePoint F → ProjectivePoint F
  | .S, none => some 0
  | .S, some x => if x = 0 then none else some (-x⁻¹)
  | .R, none => some 0
  | .R, some x => if x = -1 then none else some (-(x + 1)⁻¹)
  | .RInv, none => some (-1)
  | .RInv, some x => if x = 0 then none else some (-1 - x⁻¹)

/-- Agreement with the vendored v1.0 `evalGenerator` on every finite field. -/
theorem evalGen_eq_evalGenerator (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a : Label) (x : ProjectivePoint F) :
    evalGen F a x = evalGenerator F a x := by
  cases a <;> cases x <;> rfl

private theorem add_one_ne_zero' {F : Type*} [Field F] {x : F} (h : x ≠ -1) :
    x + 1 ≠ 0 := by
  intro hx
  apply h
  calc x = (x + 1) - 1 := by ring
       _ = -1 := by rw [hx]; ring

theorem evalGen_inv_left (F : Type*) [Field F] [DecidableEq F]
    (a : Label) (x : ProjectivePoint F) :
    evalGen F (invLabel a) (evalGen F a x) = x := by
  cases a with
  | S =>
      cases x with
      | none => simp [invLabel, evalGen]
      | some x =>
          by_cases hx : x = 0
          · simp [invLabel, evalGen, hx]
          · have h1 : -x⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero hx)
            simp [invLabel, evalGen, hx, h1]
  | R =>
      cases x with
      | none => simp [invLabel, evalGen]
      | some x =>
          by_cases hx : x = -1
          · simp [invLabel, evalGen, hx]
          · have h1 : x + 1 ≠ 0 := add_one_ne_zero' hx
            have h2 : -(x + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero h1)
            simp only [invLabel, evalGen, hx, ↓reduceIte, h2]
            congr 1
            field_simp [h1]
            ring
  | RInv =>
      cases x with
      | none => simp [invLabel, evalGen]
      | some x =>
          by_cases hx : x = 0
          · simp [invLabel, evalGen, hx]
          · have h1 : -1 - x⁻¹ ≠ -1 := by
              intro h
              apply hx
              have hinv : x⁻¹ = 0 := by linear_combination -h
              exact inv_eq_zero.mp hinv
            simp only [invLabel, evalGen, hx, ↓reduceIte, h1]
            congr 1
            have h2 : -1 - x⁻¹ + 1 = -x⁻¹ := by ring
            rw [h2]
            simp

theorem evalGen_inv_right (F : Type*) [Field F] [DecidableEq F]
    (a : Label) (x : ProjectivePoint F) :
    evalGen F a (evalGen F (invLabel a) x) = x := by
  have h := evalGen_inv_left F (invLabel a) x
  simpa using h

/-- Each labelled generator induces a bijection of `P¹(F)`. -/
def evalGenEquiv (F : Type*) [Field F] [DecidableEq F] (a : Label) :
    ProjectivePoint F ≃ ProjectivePoint F where
  toFun := evalGen F a
  invFun := evalGen F (invLabel a)
  left_inv := evalGen_inv_left F a
  right_inv := evalGen_inv_right F a

theorem evalGen_ne_infinity_of_infinity (F : Type*) [Field F] [DecidableEq F] (a : Label) :
    evalGen F a none ≠ none := by
  cases a <;> simp [evalGen]

theorem sector_cases (sec : Sector) : sec = 0 ∨ sec = 1 := by
  fin_cases sec <;> simp

@[simp] theorem pSector_none (F : Type*) : pointSector F none = 0 := rfl

@[simp] theorem pSector_some (F : Type*) (x : F) : pointSector F (some x) = 1 := rfl

/-! ## Arbitrary-depth words, sector paths, prefixes, and survivors -/

abbrev Word (d : ℕ) := Fin d → Label
abbrev SectorPath (d : ℕ) := Fin (d + 1) → Sector
abbrev Route (d : ℕ) := Word d × SectorPath d

/-- A sector path is supported iff it has no consecutive zeros (`0 → 0`). -/
def SupportedPath {d : ℕ} (s : SectorPath d) : Prop :=
  ∀ i : Fin d, ¬ (s i.castSucc = 0 ∧ s i.succ = 0)

instance {d : ℕ} : DecidablePred (@SupportedPath d) := by
  intro s
  unfold SupportedPath
  infer_instance

/-- Over every field `F`, `SupportedPath s` is equivalent to step-by-step sector support. -/
theorem supportedPath_iff_step_supported (F : Type*) [Field F] [DecidableEq F]
    {d : ℕ} (w : Word d) (s : SectorPath d) :
    SupportedPath s ↔
      ∀ i : Fin d, ∃ x : ProjectivePoint F,
        pointSector F x = s i.castSucc ∧
        pointSector F (evalGen F (w i) x) = s i.succ := by
  constructor
  · intro hs i
    have hns := hs i
    rcases sector_cases (s i.castSucc) with hc0 | hc1 <;>
    rcases sector_cases (s i.succ) with hs0 | hs1
    · exact absurd ⟨hc0, hs0⟩ hns
    · refine ⟨none, by simp [hc0], ?_⟩
      cases w i <;> simp [evalGen, hs1]
    · cases w i with
      | S => exact ⟨some 0, by simp [hc1], by simp [evalGen, hs0]⟩
      | R => exact ⟨some (-1), by simp [hc1], by simp [evalGen, hs0]⟩
      | RInv => exact ⟨some 0, by simp [hc1], by simp [evalGen, hs0]⟩
    · cases w i with
      | S => exact ⟨some 1, by simp [hc1], by simp [evalGen, hs1]⟩
      | R => exact ⟨some 0, by simp [hc1], by simp [evalGen, hs1]⟩
      | RInv => exact ⟨some (-1), by simp [hc1], by simp [evalGen, hs1]⟩
  · intro h i ⟨h0, h1⟩
    rcases h i with ⟨x, hx, hax⟩
    cases x with
    | none =>
        have hne := evalGen_ne_infinity_of_infinity F (w i)
        cases hgx : evalGen F (w i) none with
        | none => exact hne hgx
        | some y =>
            rw [hgx, pSector_some, h1] at hax
            exact absurd hax (by decide)
    | some y =>
        rw [pSector_some, h0] at hx
        exact absurd hx (by decide)

/-- Auxiliary chronological prefix evaluation `G_k = a_k ⋯ a_1`. -/
def evalPrefixAux (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ k : ℕ, k ≤ d → ProjectivePoint F → ProjectivePoint F
  | 0, _, x => x
  | k + 1, hk, x =>
      evalGen F (w ⟨k, hk⟩) (evalPrefixAux F w k (Nat.le_of_succ_le hk) x)

/-- Auxiliary inverse prefix evaluation `G_k⁻¹ = a_1⁻¹ ⋯ a_k⁻¹`. -/
def evalPrefixInvAux (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ k : ℕ, k ≤ d → ProjectivePoint F → ProjectivePoint F
  | 0, _, x => x
  | k + 1, hk, x =>
      evalPrefixInvAux F w k (Nat.le_of_succ_le hk)
        (evalGen F (invLabel (w ⟨k, hk⟩)) x)

theorem evalPrefixAux_inv_left (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : ProjectivePoint F),
      evalPrefixInvAux F w k hk (evalPrefixAux F w k hk x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [evalPrefixAux, evalPrefixInvAux, evalGen_inv_left]
      exact evalPrefixAux_inv_left F w k (Nat.le_of_succ_le hk) x

theorem evalPrefixAux_inv_right (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : ProjectivePoint F),
      evalPrefixAux F w k hk (evalPrefixInvAux F w k hk x) = x
  | 0, _, _ => rfl
  | k + 1, hk, x => by
      simp only [evalPrefixAux, evalPrefixInvAux]
      rw [evalPrefixAux_inv_right F w k (Nat.le_of_succ_le hk)]
      exact evalGen_inv_right F (w ⟨k, hk⟩) x

/-- Chronological prefix evaluation `G_k(x)` for `k : Fin (d + 1)`. -/
def evalPrefix (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d)
    (k : Fin (d + 1)) (x : ProjectivePoint F) : ProjectivePoint F :=
  evalPrefixAux F w k.val (Nat.le_of_lt_succ k.isLt) x

/-- Inverse prefix evaluation `G_k⁻¹(x)` for `k : Fin (d + 1)`. -/
def evalPrefixInv (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d)
    (k : Fin (d + 1)) (x : ProjectivePoint F) : ProjectivePoint F :=
  evalPrefixInvAux F w k.val (Nat.le_of_lt_succ k.isLt) x

@[simp] theorem evalPrefix_zero (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (x : ProjectivePoint F) :
    evalPrefix F w 0 x = x := rfl

@[simp] theorem evalPrefix_succ (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (i : Fin d) (x : ProjectivePoint F) :
    evalPrefix F w i.succ x = evalGen F (w i) (evalPrefix F w i.castSucc x) := rfl

@[simp] theorem evalPrefix_inv_left (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) (x : ProjectivePoint F) :
    evalPrefixInv F w k (evalPrefix F w k x) = x :=
  evalPrefixAux_inv_left F w k.val (Nat.le_of_lt_succ k.isLt) x

@[simp] theorem evalPrefix_inv_right (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) (x : ProjectivePoint F) :
    evalPrefix F w k (evalPrefixInv F w k x) = x :=
  evalPrefixAux_inv_right F w k.val (Nat.le_of_lt_succ k.isLt) x

/-- Initial survivor set `Surv_F(w, s)` (Definition 2.1). -/
def Surv (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) : Set (ProjectivePoint F) :=
  {x | ∀ k : Fin (d + 1), pointSector F (evalPrefix F w k x) = s k}

instance (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) (x : ProjectivePoint F) :
    Decidable (x ∈ Surv F w s) := by
  change Decidable (∀ k : Fin (d + 1), pointSector F (evalPrefix F w k x) = s k)
  infer_instance

/-! ## Block 1: Routed products, endpoint products, and Example 2.3 -/

/-- Standard basis vector `e_x ∈ ℂ^{X_F}`. -/
def basisVec {F : Type*} [DecidableEq F] (x : ProjectivePoint F) :
    ProjectivePoint F → ℂ :=
  fun y => if y = x then 1 else 0

/-- Coordinate sector projector `Q_sec` on `ℂ^{X_F}`. -/
def sectorProj (F : Type*) [Field F] [DecidableEq F] (sec : Sector) :
    (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ) where
  toFun f y := if pointSector F y = sec then f y else 0
  map_add' f g := by
    ext y
    by_cases h : pointSector F y = sec <;> simp [h]
  map_smul' c f := by
    ext y
    by_cases h : pointSector F y = sec <;> simp [h]

/-- Permutation operator `P_a` on `ℂ^{X_F}` sending `e_x ↦ e_{a(x)}`. -/
def permOp (F : Type*) [Field F] [DecidableEq F] (a : Label) :
    (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ) where
  toFun f y := f (evalGen F (invLabel a) y)
  map_add' f g := by ext y; rfl
  map_smul' c f := by ext y; rfl

theorem sectorProj_basisVec (F : Type*) [Field F] [DecidableEq F]
    (sec : Sector) (x : ProjectivePoint F) :
    sectorProj F sec (basisVec x) =
      if pointSector F x = sec then basisVec x else 0 := by
  ext y
  by_cases hy : y = x
  · subst hy
    by_cases hs : pointSector F y = sec <;> simp [sectorProj, basisVec, hs]
  · by_cases hs : pointSector F y = sec <;>
    by_cases hx : pointSector F x = sec <;>
      simp [sectorProj, basisVec, hy, hs, hx]

theorem permOp_basisVec (F : Type*) [Field F] [DecidableEq F]
    (a : Label) (x : ProjectivePoint F) :
    permOp F a (basisVec x) = basisVec (evalGen F a x) := by
  ext y
  simp only [permOp, LinearMap.coe_mk, AddHom.coe_mk, basisVec]
  by_cases h : y = evalGen F a x
  · subst h
    simp [evalGen_inv_left]
  · have h' : evalGen F (invLabel a) y ≠ x := by
      intro heq
      apply h
      rw [← heq, evalGen_inv_right]
    simp [h, h']

/-- Auxiliary prefix routed product `Q_{s_k} P_{a_k} Q_{s_{k-1}} ⋯ P_{a_1} Q_{s_0}`. -/
def routedProductAux (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    ∀ k : ℕ, k ≤ d → (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ)
  | 0, _ => sectorProj F (s 0)
  | k + 1, hk =>
      (sectorProj F (s ⟨k + 1, Nat.succ_lt_succ hk⟩)).comp
        ((permOp F (w ⟨k, hk⟩)).comp
          (routedProductAux F w s k (Nat.le_of_succ_le hk)))

/-- Complete routed product `T_{w,s} = Q_{s_d} P_{a_d} Q_{s_{d-1}} ⋯ Q_{s_1} P_{a_1} Q_{s_0}`. -/
def routedProduct (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ) :=
  routedProductAux F w s d le_rfl

/-- Auxiliary unprojected word operator `P_{a_k} ⋯ P_{a_1}`. -/
def wordOpAux (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ k : ℕ, k ≤ d → (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ)
  | 0, _ => LinearMap.id
  | k + 1, hk =>
      (permOp F (w ⟨k, hk⟩)).comp (wordOpAux F w k (Nat.le_of_succ_le hk))

/-- Endpoint-only projected product `Q_{s_d} P_{a_d} ⋯ P_{a_1} Q_{s_0}` (v1.0 display). -/
def endpointProduct (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    (ProjectivePoint F → ℂ) →ₗ[ℂ] (ProjectivePoint F → ℂ) :=
  (sectorProj F (s (Fin.last d))).comp
    ((wordOpAux F w d le_rfl).comp (sectorProj F (s 0)))

private theorem routedProductAux_apply (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    ∀ (k : ℕ) (hk : k ≤ d) (f : ProjectivePoint F → ℂ) (y : ProjectivePoint F),
      routedProductAux F w s k hk f y =
        if ∀ j : Fin (d + 1), j.val ≤ k →
            pointSector F (evalPrefix F w j (evalPrefixInvAux F w k hk y)) = s j
        then f (evalPrefixInvAux F w k hk y)
        else 0
  | 0, _, f, y => by
      simp only [routedProductAux, sectorProj, LinearMap.coe_mk, AddHom.coe_mk, evalPrefixInvAux]
      have hiff :
          (pointSector F y = s 0) ↔
            (∀ j : Fin (d + 1), j.val ≤ 0 → pointSector F (evalPrefix F w j y) = s j) := by
        constructor
        · intro h j hj
          have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
          subst hj0
          simpa using h
        · intro h
          simpa using h 0 (Nat.zero_le 0)
      by_cases h : pointSector F y = s 0
      · simp [h]
      · simp [h]
  | k + 1, hk, f, y => by
      have hk' : k ≤ d := Nat.le_of_succ_le hk
      simp only [routedProductAux, LinearMap.comp_apply, sectorProj, permOp,
        LinearMap.coe_mk, AddHom.coe_mk]
      rw [routedProductAux_apply F w s k hk' f (evalGen F (invLabel (w ⟨k, hk⟩)) y)]
      have hlast :
          evalPrefix F w ⟨k + 1, Nat.succ_lt_succ hk⟩
            (evalPrefixInvAux F w (k + 1) hk y) = y :=
        evalPrefixAux_inv_right F w (k + 1) hk y
      have hiff :
          (pointSector F y = s ⟨k + 1, Nat.succ_lt_succ hk⟩ ∧
            ∀ j : Fin (d + 1), j.val ≤ k →
              pointSector F (evalPrefix F w j
                (evalPrefixInvAux F w k hk' (evalGen F (invLabel (w ⟨k, hk⟩)) y))) = s j) ↔
          (∀ j : Fin (d + 1), j.val ≤ k + 1 →
            pointSector F (evalPrefix F w j (evalPrefixInvAux F w (k + 1) hk y)) = s j) := by
        constructor
        · rintro ⟨h1, h2⟩ j hj
          rcases Nat.lt_or_eq_of_le hj with hlt | heq
          · exact h2 j (Nat.lt_succ_iff.mp hlt)
          · have hjeq : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext heq
            subst hjeq
            rw [hlast]
            exact h1
        · intro h
          refine ⟨?_, fun j hj => h j (Nat.le_succ_of_le hj)⟩
          have := h ⟨k + 1, Nat.succ_lt_succ hk⟩ le_rfl
          rwa [hlast] at this
      by_cases hy : pointSector F y = s ⟨k + 1, Nat.succ_lt_succ hk⟩
      · by_cases hprev :
            ∀ j : Fin (d + 1), j.val ≤ k →
              pointSector F (evalPrefix F w j
                (evalPrefixInvAux F w k hk' (evalGen F (invLabel (w ⟨k, hk⟩)) y))) = s j
        · rw [if_pos hy, if_pos hprev, if_pos (hiff.mp ⟨hy, hprev⟩)]; rfl
        · have hnot : ¬ (∀ j : Fin (d + 1), j.val ≤ k + 1 →
              pointSector F (evalPrefix F w j (evalPrefixInvAux F w (k + 1) hk y)) = s j) :=
            fun hall => hprev (hiff.mpr hall).2
          simp [hy, hprev, hnot]
      · have hnot : ¬ (∀ j : Fin (d + 1), j.val ≤ k + 1 →
            pointSector F (evalPrefix F w j (evalPrefixInvAux F w (k + 1) hk y)) = s j) :=
          fun hall => hy (hiff.mpr hall).1
        simp [hy, hnot]

/-- Action of `T_{w,s}` on any basis vector `e_x` (Definition 2.1). -/
theorem routedProduct_apply_basisVec (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) (x : ProjectivePoint F) :
    routedProduct F w s (basisVec x) =
      if x ∈ Surv F w s then basisVec (evalPrefix F w (Fin.last d) x) else 0 := by
  ext y
  rw [routedProduct, routedProductAux_apply]
  have hsurv : ∀ z : ProjectivePoint F,
      (∀ j : Fin (d + 1), j.val ≤ d → pointSector F (evalPrefix F w j z) = s j) ↔
        z ∈ Surv F w s := by
    intro z
    constructor
    · intro h j; exact h j (Nat.le_of_lt_succ j.isLt)
    · intro h j _; exact h j
  by_cases hy : y = evalPrefix F w (Fin.last d) x
  · subst hy
    have hinv : evalPrefixInvAux F w d le_rfl (evalPrefix F w (Fin.last d) x) = x :=
      evalPrefixAux_inv_left F w d le_rfl x
    rw [hinv]
    by_cases hx : x ∈ Surv F w s
    · simp [hx, hsurv, basisVec]
    · simp [hx, hsurv]
  · have hinvne : evalPrefixInvAux F w d le_rfl y ≠ x := by
      intro heq
      apply hy
      rw [← heq]
      exact (evalPrefixAux_inv_right F w d le_rfl y).symm
    by_cases hx : x ∈ Surv F w s
    · by_cases hz : evalPrefixInvAux F w d le_rfl y ∈ Surv F w s
      · simp [hy, hinvne, hx, hz, hsurv, basisVec]
      · simp [hy, hx, hz, hsurv, basisVec]
    · by_cases hz : evalPrefixInvAux F w d le_rfl y ∈ Surv F w s
      · simp [hinvne, hx, hz, hsurv, basisVec]
      · simp [hx, hz, hsurv]

/-- `T_{w,s} = 0` if and only if `Surv_F(w, s) = ∅` (Definition 2.1). -/
theorem routedProduct_eq_zero_iff (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    routedProduct F w s = 0 ↔ Surv F w s = ∅ := by
  constructor
  · intro h
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h0 := congrArg (fun T => T (basisVec x) (evalPrefix F w (Fin.last d) x)) h
    rw [routedProduct_apply_basisVec, if_pos hx] at h0
    simp [basisVec] at h0
  · intro h
    ext f y
    rw [routedProduct, routedProductAux_apply]
    have hnot : ¬ (∀ j : Fin (d + 1), j.val ≤ d →
        pointSector F (evalPrefix F w j (evalPrefixInvAux F w d le_rfl y)) = s j) := by
      intro hall
      have hmem : evalPrefixInvAux F w d le_rfl y ∈ Surv F w s :=
        fun j => hall j (Nat.le_of_lt_succ j.isLt)
      rw [h] at hmem
      exact hmem
    simp [hnot]

/-- Word for Example 2.3: `w = (S, R, S)`. -/
def example23Word : Word 3 := ![.S, .R, .S]

/-- Sector path for Example 2.3: `s = 0101`. -/
def example23Path : SectorPath 3 := ![0, 1, 0, 1]

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Example 2.3**: over `𝔽₅`, `w = (S, R, S)` and `s = 0101` form a supported
route whose complete routed product vanishes, while its endpoint-projected word
`Q₁ P_S P_R P_S Q₀` is nonzero (sending `e_∞ ↦ e_1`). -/
theorem example23_witness :
    SupportedPath example23Path ∧
    Surv (ZMod 5) example23Word example23Path = ∅ ∧
    routedProduct (ZMod 5) example23Word example23Path = 0 ∧
    endpointProduct (ZMod 5) example23Word example23Path (basisVec none) =
      basisVec (some (1 : ZMod 5)) ∧
    endpointProduct (ZMod 5) example23Word example23Path ≠ 0 := by
  have hsupp : SupportedPath example23Path := by
    intro i
    fin_cases i <;> decide
  have hsurv : Surv (ZMod 5) example23Word example23Path = ∅ := by
    ext x
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hx
    have h0 := hx 0
    have h2 := hx 2
    cases x with
    | some y =>
        simp [example23Path, evalPrefix, evalPrefixAux] at h0
    | none =>
        have hstep : evalPrefix (ZMod 5) example23Word 2 none = some (-1 : ZMod 5) := by
          simp [evalPrefix, evalPrefixAux, example23Word, evalGen]
        rw [hstep] at h2
        simp [example23Path] at h2
  have hrouted : routedProduct (ZMod 5) example23Word example23Path = 0 :=
    (routedProduct_eq_zero_iff (ZMod 5) example23Word example23Path).mpr hsurv
  have hend :
      endpointProduct (ZMod 5) example23Word example23Path (basisVec none) =
        basisVec (some (1 : ZMod 5)) := by
    simp only [endpointProduct, wordOpAux, LinearMap.comp_apply, LinearMap.id_apply,
      example23Path, Fin.last]
    rw [sectorProj_basisVec]
    simp only [pSector_none, Matrix.cons_val_zero, ↓reduceIte]
    rw [permOp_basisVec, permOp_basisVec, permOp_basisVec]
    have hval :
        evalGen (ZMod 5) (example23Word ⟨2, by decide⟩)
          (evalGen (ZMod 5) (example23Word ⟨1, by decide⟩)
            (evalGen (ZMod 5) (example23Word ⟨0, by decide⟩) none)) =
          some (1 : ZMod 5) := by
      simp [example23Word, evalGen]
    rw [hval]
    rw [sectorProj_basisVec]
    exact if_pos (by decide)
  have hend_ne : endpointProduct (ZMod 5) example23Word example23Path ≠ 0 := by
    intro h0
    have h1 := congrArg (fun T => T (basisVec none) (some (1 : ZMod 5))) h0
    rw [hend] at h1
    simp [basisVec] at h1
  exact ⟨hsupp, hsurv, hrouted, hend, hend_ne⟩

/-! ## Block 2: Theorem 3.1 (Arbitrary-depth prefix-pole criterion) -/

/-- The `k`-th prefix pole `z_k(w) = G_k⁻¹(∞)`. -/
def prefixPole (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) : ProjectivePoint F :=
  evalPrefixInv F w k none

/-- Forced-infinity index set `I₀(s) = {k : s_k = 0}`. -/
def forcedIdx {d : ℕ} (s : SectorPath d) : Set (Fin (d + 1)) :=
  {k | s k = 0}

/-- Forbidden-infinity (finite-sector) index set `I₁(s) = {k : s_k = 1}`. -/
def forbiddenIdx {d : ℕ} (s : SectorPath d) : Set (Fin (d + 1)) :=
  {k | s k = 1}

theorem evalPrefix_eq_none_iff (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) (x : ProjectivePoint F) :
    evalPrefix F w k x = none ↔ x = prefixPole F w k := by
  constructor
  · intro h
    calc x = evalPrefixInv F w k (evalPrefix F w k x) := (evalPrefix_inv_left F w k x).symm
         _ = prefixPole F w k := by rw [h]; rfl
  · rintro rfl
    exact evalPrefix_inv_right F w k none

theorem pointSector_eq_zero_iff' (F : Type*) [Field F] [DecidableEq F]
    (x : ProjectivePoint F) :
    pointSector F x = 0 ↔ x = none := by
  cases x <;> simp [pointSector]

theorem pointSector_eq_one_iff' (F : Type*) [Field F] [DecidableEq F]
    (x : ProjectivePoint F) :
    pointSector F x = 1 ↔ x ≠ none := by
  cases x <;> simp [pointSector]

/-- **Theorem 3.1 (Prefix-pole intersection formula)**:
`Surv_F(w, s) = (⋂_{k ∈ I₀(s)} {z_k(w)}) ∩ (⋂_{k ∈ I₁(s)} (X_F  {z_k(w)}))`. -/
theorem theorem3_1_surv_eq_inter (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    Surv F w s =
      (⋂ k ∈ forcedIdx s, ({prefixPole F w k} : Set (ProjectivePoint F))) ∩
      (⋂ k ∈ forbiddenIdx s, ({prefixPole F w k} : Set (ProjectivePoint F))ᶜ) := by
  ext x
  simp only [Surv, Set.mem_inter_iff, Set.mem_iInter,
    Set.mem_singleton_iff, Set.mem_compl_iff, forcedIdx, forbiddenIdx]
  constructor
  · intro hx
    refine ⟨fun k hk => ?_, fun k hk hEq => ?_⟩
    · have h0 : pointSector F (evalPrefix F w k x) = 0 := by rw [hx k, hk]
      exact (evalPrefix_eq_none_iff F w k x).mp ((pointSector_eq_zero_iff' F _).mp h0)
    · have h1 : pointSector F (evalPrefix F w k x) = 1 := by rw [hx k, hk]
      have hne := (pointSector_eq_one_iff' F _).mp h1
      exact hne ((evalPrefix_eq_none_iff F w k x).mpr hEq)
  · rintro ⟨h0, h1⟩ k
    rcases sector_cases (s k) with hsk | hsk
    · have hx : x = prefixPole F w k := h0 k hsk
      have hev := (evalPrefix_eq_none_iff F w k x).mpr hx
      rw [hev, pSector_none, hsk]
    · have hx : x ≠ prefixPole F w k := h1 k hsk
      have hne : evalPrefix F w k x ≠ none :=
        fun hev => hx ((evalPrefix_eq_none_iff F w k x).mp hev)
      rw [(pointSector_eq_one_iff' F _).mpr hne, hsk]

/-- **Theorem 3.1 (Forced-pole alternative)**: when `I₀(s)` is nonempty (say `k₀ ∈ I₀(s)`),
`Surv_F(w, s)` is the singleton `{z_{k₀}(w)}` if all forced poles agree with `z_{k₀}(w)`
and no forbidden pole equals `z_{k₀}(w)`; otherwise it is empty. -/
theorem theorem3_1_forced_nonempty (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) {k0 : Fin (d + 1)} (hk0 : k0 ∈ forcedIdx s) :
    ((∀ i ∈ forcedIdx s, prefixPole F w i = prefixPole F w k0) ∧
     (∀ j ∈ forbiddenIdx s, prefixPole F w j ≠ prefixPole F w k0) →
       Surv F w s = {prefixPole F w k0}) ∧
    (¬ ((∀ i ∈ forcedIdx s, prefixPole F w i = prefixPole F w k0) ∧
        (∀ j ∈ forbiddenIdx s, prefixPole F w j ≠ prefixPole F w k0)) →
       Surv F w s = ∅) := by
  rw [theorem3_1_surv_eq_inter]
  constructor
  · rintro ⟨hall, hforb⟩
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_singleton_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨h0, _⟩
      exact h0 k0 hk0
    · rintro rfl
      refine ⟨fun i hi => (hall i hi).symm, fun j hj hEq => hforb j hj hEq.symm⟩
  · intro hnot
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_singleton_iff,
      Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨h0, h1⟩
    have hxk0 : x = prefixPole F w k0 := h0 k0 hk0
    apply hnot
    refine ⟨fun i hi => (h0 i hi).symm.trans hxk0, fun j hj hEq => h1 j hj (hxk0.trans hEq.symm)⟩

/-- **Theorem 3.1 (All-finite alternative)**: when `I₀(s) = ∅`, `Surv_F(w, s)` is the
complement of the entire prefix-pole set. -/
theorem theorem3_1_forced_empty (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) (hempty : forcedIdx s = ∅) :
    Surv F w s = (Set.range (prefixPole F w))ᶜ := by
  rw [theorem3_1_surv_eq_inter]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_singleton_iff,
    Set.mem_compl_iff, Set.mem_range, not_exists]
  constructor
  · rintro ⟨_, h1⟩ k hEq
    have hk1 : k ∈ forbiddenIdx s := by
      rcases sector_cases (s k) with hsk | hsk
      · exfalso
        have : k ∈ forcedIdx s := hsk
        rw [hempty] at this
        exact this
      · exact hsk
    exact h1 k hk1 hEq.symm
  · intro h
    refine ⟨fun k hk => by rw [hempty] at hk; exact False.elim hk,
      fun k _ hEq => h k hEq.symm⟩

end Paper21
