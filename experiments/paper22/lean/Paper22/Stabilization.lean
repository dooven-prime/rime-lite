import Mathlib
import Paper22.TypedBridges
import Paper22.PositiveFarey

/-!
# Explicit finite-field stabilization (Theorem 5)

This module formalizes:
1. Intrinsic defect transitions `Φ_{a, K}` over any field `K` (including `ℚ`
   and finite fields `F_q` of characteristic `p`) for the alphabet
   `A = {S, R, R⁻¹}` and its declared `SL_2(ℤ)` representatives.
2. Deficit monotonicity: `|D| ≤ |Φ_{a,K}(D)| ≤ |D| + 1` over every field `K`.
3. Reduction modulo `p` of primitive integer vectors, commutation with
   `SL_2(ℤ)` projective action, and the determinant collision criterion.
4. Injectivity of reduction modulo `p` on any bounded-determinant primitive
   registry whenever `p > B`.
5. **Theorem 5**: assuming the guarded registry through deficit `k` has
   pairwise determinant bound `≤ F_{2k+1}` (as proved in Theorem 4) and
   `p > F_{2k+1}` is prime, reduction modulo `p` induces a bijection on
   cumulative reachable states `C_{≤ k}^{(ℚ)} ≃ C_{≤ k}^{(F)}`, a labelled
   transition-graph isomorphism `G_{≤ k}^{(ℚ)} ≅ G_{≤ k}^{(F)}`, and exact
   layer cardinality preservation `|C_j^{(F)}| = |C_j^{(ℚ)}|` for `0 ≤ j ≤ k`.
-/

namespace Rime.Paper22

/-- The three-letter modular alphabet `A = {S, R, R⁻¹}`. -/
inductive Alpha
  | S
  | R
  | Rinv
  deriving DecidableEq, Repr

/-- Declared `SL_2(ℤ)` representatives from Section 2.2:
`S`, `R = M`, and `R⁻¹̃ = N`. -/
def alphaMat : Alpha → Mat2
  | .S => S
  | .R => M
  | .Rinv => N

theorem alphaMat_det (a : Alpha) : matDet (alphaMat a) = 1 := by
  cases a <;> decide

/-- Projective linear action of an integer `2 × 2` matrix on `ℙ¹(K) = Option K`,
where `none` represents `∞` and `some x` represents `x ∈ K`. -/
def projAction {K : Type*} [Field K] [DecidableEq K] (A : Mat2) : Option K → Option K
  | none =>
      if (A.a21 : K) = 0 then none else some ((A.a11 : K) / (A.a21 : K))
  | some x =>
      if (A.a21 : K) * x + (A.a22 : K) = 0 then none
      else some (((A.a11 : K) * x + (A.a12 : K)) / ((A.a21 : K) * x + (A.a22 : K)))

/-- Left inverse property of `projAction` for `SL_2(ℤ)` matrices over any field `K`. -/
theorem projAction_matInvSL2 {K : Type*} [Field K] [DecidableEq K]
    {A : Mat2} (hdet : matDet A = 1) (p : Option K) :
    projAction (matInvSL2 A) (projAction A p) = p := by
  have hdetK : (A.a11 : K) * (A.a22 : K) - (A.a12 : K) * (A.a21 : K) = 1 := by
    have : ((A.a11 * A.a22 - A.a12 * A.a21 : Int) : K) = ((1 : Int) : K) := by
      exact congrArg (Int.cast (R := K)) hdet
    simpa [matDet] using this
  cases p with
  | none =>
      simp only [projAction, matInvSL2, Int.cast_neg]
      by_cases h21 : (A.a21 : K) = 0
      · simp [h21]
      · simp only [h21, ↓reduceIte]
        have hden' : -((A.a21 : K) * ((A.a11 : K) / (A.a21 : K))) + (A.a11 : K) = 0 := by
          rw [mul_div_cancel₀ _ h21, neg_add_cancel]
        simp [hden']
  | some x =>
      simp only [projAction, matInvSL2, Int.cast_neg]
      by_cases hden : (A.a21 : K) * x + (A.a22 : K) = 0
      · simp only [hden, ↓reduceIte]
        have h21 : (A.a21 : K) ≠ 0 := by
          intro h0
          rw [h0, zero_mul, zero_add] at hden
          rw [h0, hden] at hdetK
          norm_num at hdetK
        have hneg : -(A.a21 : K) ≠ 0 := neg_ne_zero.mpr h21
        simp only [hneg, ↓reduceIte, Option.some.injEq]
        field_simp [h21]
        linear_combination -hden
      · simp only [hden, ↓reduceIte]
        have hden2 : -(A.a21 : K) * (((A.a11 : K) * x + (A.a12 : K)) /
            ((A.a21 : K) * x + (A.a22 : K))) + (A.a11 : K) =
            1 / ((A.a21 : K) * x + (A.a22 : K)) := by
          rw [mul_div_assoc', div_add' _ _ _ hden]
          congr 1
          linear_combination hdetK
        have hden2_ne : -(A.a21 : K) * (((A.a11 : K) * x + (A.a12 : K)) /
            ((A.a21 : K) * x + (A.a22 : K))) + (A.a11 : K) ≠ 0 := by
          rw [hden2]
          exact one_div_ne_zero hden
        simp only [hden2_ne, ↓reduceIte, Option.some.injEq]
        have hnum2 : (A.a22 : K) * (((A.a11 : K) * x + (A.a12 : K)) /
            ((A.a21 : K) * x + (A.a22 : K))) + -(A.a12 : K) =
            x / ((A.a21 : K) * x + (A.a22 : K)) := by
          rw [mul_div_assoc', div_add' _ _ _ hden]
          congr 1
          linear_combination x * hdetK
        rw [hnum2, hden2, div_div_div_cancel_right₀ hden, div_one]

/-- Every `SL_2(ℤ)` matrix acts injectively on `ℙ¹(K)`. -/
theorem projAction_injective {K : Type*} [Field K] [DecidableEq K]
    {A : Mat2} (hdet : matDet A = 1) :
    Function.Injective (projAction (K := K) A) := by
  intro p q hpq
  have := congrArg (projAction (matInvSL2 A)) hpq
  rwa [projAction_matInvSL2 hdet, projAction_matInvSL2 hdet] at this

/-- Adjoining `∞` to a finite defect set `D ⊂ K`. -/
def hatSet {K : Type*} [DecidableEq K] (D : Finset K) : Finset (Option K) :=
  insert none (D.image Option.some)

/-- Deleting `∞` from a finite subset of `ℙ¹(K)`. -/
def removeInf {K : Type*} [DecidableEq K] (S : Finset (Option K)) : Finset K :=
  S.biUnion fun o => match o with | none => ∅ | some x => {x}

@[simp] theorem mem_hatSet_none {K : Type*} [DecidableEq K] (D : Finset K) :
    (none : Option K) ∈ hatSet D := by
  simp [hatSet]

@[simp] theorem mem_hatSet_some {K : Type*} [DecidableEq K] (D : Finset K) (x : K) :
    some x ∈ hatSet D ↔ x ∈ D := by
  simp [hatSet]

@[simp] theorem mem_removeInf {K : Type*} [DecidableEq K] (S : Finset (Option K)) (x : K) :
    x ∈ removeInf S ↔ some x ∈ S := by
  simp only [removeInf, Finset.mem_biUnion]
  constructor
  · rintro ⟨o, ho, hx⟩
    cases o with
    | none => simp at hx
    | some y =>
        simp only [Finset.mem_singleton] at hx
        subst hx
        exact ho
  · intro hx
    exact ⟨some x, hx, by simp⟩

theorem card_hatSet {K : Type*} [DecidableEq K] (D : Finset K) :
    (hatSet D).card = D.card + 1 := by
  unfold hatSet
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective K)]

theorem card_removeInf {K : Type*} [DecidableEq K] (S : Finset (Option K)) :
    (removeInf S).card = if none ∈ S then S.card - 1 else S.card := by
  have himg : (removeInf S).image Option.some = S.erase none := by
    ext o
    cases o with
    | none => simp
    | some x => simp
  have hcard : (removeInf S).card = (S.erase none).card := by
    rw [← himg, Finset.card_image_of_injective _ (Option.some_injective K)]
  rw [hcard]
  split_ifs with h
  · exact Finset.card_erase_of_mem h
  · rw [Finset.erase_eq_of_notMem h]

/-- Intrinsic defect transition `Φ_{a, K}(D) = a(D ∪ {∞}) \ {∞}` over any field `K`. -/
def phiStep {K : Type*} [Field K] [DecidableEq K] (a : Alpha) (D : Finset K) : Finset K :=
  removeInf ((hatSet D).image (projAction (alphaMat a)))

/-- Basic deficit monotonicity law (Section 2.2): over any field `K`,
`|D| ≤ |Φ_{a,K}(D)| ≤ |D| + 1`. -/
theorem card_phiStep_bounds {K : Type*} [Field K] [DecidableEq K] (a : Alpha) (D : Finset K) :
    D.card ≤ (phiStep a D).card ∧ (phiStep a D).card ≤ D.card + 1 := by
  unfold phiStep
  rw [card_removeInf, Finset.card_image_of_injective _ (projAction_injective (alphaMat_det a)),
    card_hatSet]
  split_ifs <;> omega

/-- Reachable defect states from `∅` under `{Φ_{a, K} : a ∈ A}`. -/
inductive Reachable (K : Type*) [Field K] [DecidableEq K] : Finset K → Prop
  | empty : Reachable K ∅
  | step {D} (a : Alpha) : Reachable K D → Reachable K (phiStep a D)

/-- Layer `C_k^{(K)}`: reachable states of cardinality `k`. -/
def InLayer (K : Type*) [Field K] [DecidableEq K] (k : Nat) (D : Finset K) : Prop :=
  Reachable K D ∧ D.card = k

/-- Cumulative state space `C_{≤ k}^{(K)}`: reachable states of cardinality `≤ k`. -/
def InCumulative (K : Type*) [Field K] [DecidableEq K] (k : Nat) (D : Finset K) : Prop :=
  Reachable K D ∧ D.card ≤ k

/-- Labelled transition graph `G_{≤ k}^{(K)}` through deficit `k`. -/
def InGraph (K : Type*) [Field K] [DecidableEq K] (k : Nat)
    (D : Finset K) (a : Alpha) (D' : Finset K) : Prop :=
  InCumulative K k D ∧ InCumulative K k D' ∧ D' = phiStep a D

/-! ### Primitive integer vectors, reduction modulo `p`, and collision criterion -/

/-- Primitivity of an integer vector `u = (x, y)`. -/
def IsPrimitive (u : Int × Int) : Prop := Int.gcd u.1 u.2 = 1

/-- Projective point in `ℙ¹(K)` determined by an integer vector `u`. -/
def vecToProj (K : Type*) [Field K] [DecidableEq K] (u : Int × Int) : Option K :=
  if (u.2 : K) = 0 then none else some ((u.1 : K) / (u.2 : K))

/-- A primitive integer vector cannot reduce to `(0, 0)` in any field `K`. -/
theorem primitive_not_both_zero {K : Type*} [Field K] {u : Int × Int} (hu : IsPrimitive u) :
    (u.1 : K) ≠ 0 ∨ (u.2 : K) ≠ 0 := by
  by_contra h
  push Not at h
  have hbez := Int.gcd_eq_gcd_ab u.1 u.2
  rw [hu] at hbez
  have hK : ((1 : Nat) : K) =
      (u.1 : K) * (Int.gcdA u.1 u.2 : K) + (u.2 : K) * (Int.gcdB u.1 u.2 : K) := by
    have := congrArg (Int.cast (R := K)) hbez
    simpa using this
  rw [h.1, h.2] at hK
  norm_num at hK

/-- `SL_2(ℤ)` matrices preserve primitivity. -/
theorem isPrimitive_matApply {A : Mat2} (hdet : matDet A = 1) {u : Int × Int}
    (hu : IsPrimitive u) : IsPrimitive (matApply A u) := by
  unfold IsPrimitive at *
  have hdiv : (Int.gcd (matApply A u).1 (matApply A u).2 : Int) ∣ 1 := by
    set g : Int := (Int.gcd (matApply A u).1 (matApply A u).2 : Int)
    have h1 : g ∣ (matApply A u).1 := Int.gcd_dvd_left _ _
    have h2 : g ∣ (matApply A u).2 := Int.gcd_dvd_right _ _
    have hu1 : g ∣ u.1 := by
      have heq : u.1 = A.a22 * (matApply A u).1 - A.a12 * (matApply A u).2 := by
        simp only [matApply]
        have : A.a11 * A.a22 - A.a12 * A.a21 = 1 := hdet
        linear_combination -u.1 * this
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hu2 : g ∣ u.2 := by
      have heq : u.2 = -A.a21 * (matApply A u).1 + A.a11 * (matApply A u).2 := by
        simp only [matApply]
        have : A.a11 * A.a22 - A.a12 * A.a21 = 1 := hdet
        linear_combination -u.2 * this
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
    have hg : Int.gcd (matApply A u).1 (matApply A u).2 ∣ Int.gcd u.1 u.2 :=
      Int.dvd_gcd hu1 hu2
    rw [hu] at hg
    exact Int.natCast_dvd_natCast.mpr hg
  have hnat : Int.gcd (matApply A u).1 (matApply A u).2 ∣ 1 := by
    exact_mod_cast hdiv
  exact Nat.eq_one_of_dvd_one hnat

/-- Matrix multiplication commutes with `vecToProj K` over every field `K`. -/
theorem vecToProj_matApply {K : Type*} [Field K] [DecidableEq K]
    {A : Mat2} (_hdet : matDet A = 1) {u : Int × Int} (hu : IsPrimitive u) :
    vecToProj K (matApply A u) = projAction A (vecToProj K u) := by
  have hnz := primitive_not_both_zero (K := K) hu
  unfold vecToProj projAction matApply
  by_cases hu2 : (u.2 : K) = 0
  · have hu1 : (u.1 : K) ≠ 0 := hnz.resolve_right (not_not.mpr hu2)
    simp only [hu2, ↓reduceIte, Int.cast_add, Int.cast_mul, mul_zero, add_zero]
    by_cases h21 : (A.a21 : K) = 0
    · simp [h21]
    · have hprod : (A.a21 : K) * (u.1 : K) ≠ 0 := mul_ne_zero h21 hu1
      simp only [h21, hprod, ↓reduceIte, Option.some.injEq]
      field_simp [h21, hu1]
  · simp only [hu2, ↓reduceIte, Int.cast_add, Int.cast_mul]
    have hden_iff : (A.a21 : K) * (u.1 : K) + (A.a22 : K) * (u.2 : K) = 0 ↔
        (A.a21 : K) * ((u.1 : K) / (u.2 : K)) + (A.a22 : K) = 0 := by
      rw [mul_div_assoc', div_add' _ _ _ hu2, div_eq_zero_iff]
      simp [hu2]
    by_cases hden : (A.a21 : K) * (u.1 : K) + (A.a22 : K) * (u.2 : K) = 0
    · simp [hden, hden_iff.mp hden]
    · have hden' : (A.a21 : K) * ((u.1 : K) / (u.2 : K)) + (A.a22 : K) ≠ 0 :=
        fun hc => hden (hden_iff.mpr hc)
      simp only [hden, hden', ↓reduceIte, Option.some.injEq]
      field_simp [hu2, hden, hden']

/-- Determinant collision criterion over any field `K`: two primitive vectors
define the same point in `ℙ¹(K)` iff their determinant vanishes in `K`. -/
theorem vecToProj_eq_iff_det_zero {K : Type*} [Field K] [DecidableEq K]
    {u v : Int × Int} (hu : IsPrimitive u) (hv : IsPrimitive v) :
    vecToProj K u = vecToProj K v ↔ ((detPair u v : Int) : K) = 0 := by
  have hunz := primitive_not_both_zero (K := K) hu
  have hvnz := primitive_not_both_zero (K := K) hv
  unfold vecToProj detPair
  simp only [Int.cast_sub, Int.cast_mul]
  by_cases hu2 : (u.2 : K) = 0 <;> by_cases hv2 : (v.2 : K) = 0
  · simp [hu2, hv2]
  · have hu1 : (u.1 : K) ≠ 0 := hunz.resolve_right (not_not.mpr hu2)
    simp only [hu2, hv2, ↓reduceIte, reduceCtorEq, zero_mul, sub_zero, false_iff]
    exact mul_ne_zero hu1 hv2
  · have hv1 : (v.1 : K) ≠ 0 := hvnz.resolve_right (not_not.mpr hv2)
    simp only [hu2, hv2, ↓reduceIte, reduceCtorEq, mul_zero, zero_sub, neg_eq_zero, false_iff]
    exact mul_ne_zero hu2 hv1
  · simp only [hu2, hv2, ↓reduceIte, Option.some.injEq]
    constructor
    · intro h
      have := (div_eq_div_iff hu2 hv2).mp h
      linear_combination this
    · intro h
      rw [div_eq_div_iff hu2 hv2]
      linear_combination h

/-- Injectivity of reduction modulo `p` on any primitive registry whose pairwise
nonzero determinants are bounded by `B < p`. -/
theorem red_injective_of_det_bound {F : Type*} [Field F] [DecidableEq F]
    {p B : Nat} [CharP F p] (_hp : p.Prime) (hBp : B < p)
    {u v : Int × Int} (hu : IsPrimitive u) (hv : IsPrimitive v)
    (hbnd : |detPair u v| ≤ (B : Int))
    (heq : vecToProj F u = vecToProj F v) :
    vecToProj ℚ u = vecToProj ℚ v := by
  rw [vecToProj_eq_iff_det_zero hu hv]
  have hF : ((detPair u v : Int) : F) = 0 :=
    (vecToProj_eq_iff_det_zero hu hv).mp heq
  have hp_dvd : (p : Int) ∣ detPair u v :=
    (CharP.intCast_eq_zero_iff F p (detPair u v)).mp hF
  have hp_nat : p ∣ (detPair u v).natAbs := by
    exact Int.natCast_dvd.mp hp_dvd
  have hle : (detPair u v).natAbs ≤ B := by
    have : ((detPair u v).natAbs : Int) ≤ (B : Int) := by
      simpa [Int.natCast_natAbs] using hbnd
    exact_mod_cast this
  have hzero : (detPair u v).natAbs = 0 := by
    by_contra hne
    have hpos : 0 < (detPair u v).natAbs := Nat.pos_of_ne_zero hne
    have hge : p ≤ (detPair u v).natAbs := Nat.le_of_dvd hpos hp_nat
    omega
  have hdet0 : detPair u v = 0 := Int.natAbs_eq_zero.mp hzero
  simp [hdet0]

/-- Canonical primitive representative of a rational cusp `x ∈ ℙ¹(ℚ)`. -/
def ratToPrim : Option ℚ → Int × Int
  | none => (1, 0)
  | some q => (q.num, (q.den : Int))

theorem ratToPrim_isPrimitive (x : Option ℚ) : IsPrimitive (ratToPrim x) := by
  cases x with
  | none => unfold IsPrimitive ratToPrim; decide
  | some q =>
      simp only [IsPrimitive, ratToPrim, Int.gcd, Int.natAbs_natCast]
      exact q.reduced

theorem vecToProj_ratToPrim (x : Option ℚ) : vecToProj ℚ (ratToPrim x) = x := by
  cases x with
  | none => simp [vecToProj, ratToPrim]
  | some q =>
      have hden : ((q.den : Int) : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
      simp only [vecToProj, ratToPrim, hden, ↓reduceIte, Option.some.injEq]
      simpa using Rat.num_div_den q

/-- Reduction of a rational cusp `x ∈ ℙ¹(ℚ)` into `ℙ¹(F)`. -/
def redProj (F : Type*) [Field F] [DecidableEq F] (x : Option ℚ) : Option F :=
  vecToProj F (ratToPrim x)

/-- Reduction of a finite rational cusp `q ∈ ℚ` into `F` (valid when `p ∤ q.den`). -/
def redFin (F : Type*) [Field F] (q : ℚ) : F :=
  (q.num : F) / ((q.den : Int) : F)

/-- Reduction of a finite rational defect state `D ⊂ ℚ` into `F`. -/
def redSet (F : Type*) [Field F] [DecidableEq F] (D : Finset ℚ) : Finset F :=
  D.image (redFin F)

/-- Two primitive vectors giving the same point in `ℙ¹(ℚ)` are equal up to sign
and therefore give the same point in `ℙ¹(F)`. -/
theorem vecToProj_eq_of_rat_eq {F : Type*} [Field F] [DecidableEq F]
    {u v : Int × Int} (hu : IsPrimitive u) (hv : IsPrimitive v)
    (hQ : vecToProj ℚ u = vecToProj ℚ v) :
    vecToProj F u = vecToProj F v := by
  have hdetQ : ((detPair u v : Int) : ℚ) = 0 :=
    (vecToProj_eq_iff_det_zero hu hv).mp hQ
  have hdetZ : detPair u v = 0 := by exact_mod_cast hdetQ
  rw [vecToProj_eq_iff_det_zero hu hv, hdetZ]
  simp

/-- `redProj F` commutes with every `SL_2(ℤ)` projective action. -/
theorem redProj_projAction (F : Type*) [Field F] [DecidableEq F]
    {A : Mat2} (hdet : matDet A = 1) (x : Option ℚ) :
    redProj F (projAction A x) = projAction A (redProj F x) := by
  unfold redProj
  have hprim1 := ratToPrim_isPrimitive (projAction A x)
  have hprim2 := isPrimitive_matApply hdet (ratToPrim_isPrimitive x)
  have hQ : vecToProj ℚ (ratToPrim (projAction A x)) =
      vecToProj ℚ (matApply A (ratToPrim x)) := by
    rw [vecToProj_ratToPrim, vecToProj_matApply hdet (ratToPrim_isPrimitive x),
      vecToProj_ratToPrim]
  rw [vecToProj_eq_of_rat_eq hprim1 hprim2 hQ,
    vecToProj_matApply hdet (ratToPrim_isPrimitive x)]

/-- Guard-registry determinant hypothesis at deficit `k`:
every cusp in `D ∪ {∞}` or `Φ_a(D) ∪ {∞}` for `D ∈ C_{≤ k}^{(ℚ)}` has a
primitive representative whose pairwise determinants are bounded by `B`.
(By Theorem 4 / Lemma 5.4, this holds with `B = F_{2k+1}`.) -/
def GuardDetBound (k B : Nat) : Prop :=
  ∃ R : Set (Option ℚ),
    none ∈ R ∧
    (∀ D, InCumulative ℚ k D →
      (∀ x ∈ hatSet D, x ∈ R) ∧
      (∀ a : Alpha, ∀ x ∈ hatSet (phiStep a D), x ∈ R)) ∧
    (∀ x ∈ R, ∀ y ∈ R, |detPair (ratToPrim x) (ratToPrim y)| ≤ (B : Int))

/-- Helper: if `redProj F` is injective on `R` containing `none`, then every finite
cusp `some q ∈ R` reduces to `some (redFin F q)`. -/
private theorem redProj_some_eq {F : Type*} [Field F] [DecidableEq F]
    {R : Set (Option ℚ)} (hnone : none ∈ R)
    (hinj : Set.InjOn (redProj F) R) {q : ℚ} (hq : some q ∈ R) :
    redProj F (some q) = some (redFin F q) := by
  have hne : redProj F (some q) ≠ none := by
    intro hc
    have h0 : redProj F none = none := by simp [redProj, vecToProj, ratToPrim]
    have := hinj hq hnone (hc.trans h0.symm)
    simp at this
  unfold redProj vecToProj ratToPrim at hne ⊢
  split_ifs at hne ⊢ with hden
  · exact absurd rfl hne
  · rfl

/-- Helper: `redSet F` commutes with `hatSet` on sets inside `R`. -/
private theorem hatSet_redSet {F : Type*} [Field F] [DecidableEq F]
    {R : Set (Option ℚ)} (hnone : none ∈ R) (hinj : Set.InjOn (redProj F) R)
    {D : Finset ℚ} (hD : ∀ x ∈ hatSet D, x ∈ R) :
    hatSet (redSet F D) = (hatSet D).image (redProj F) := by
  ext o
  cases o with
  | none =>
      simp only [mem_hatSet_none, Finset.mem_image, true_iff]
      exact ⟨none, mem_hatSet_none D, by simp [redProj, vecToProj, ratToPrim]⟩
  | some y =>
      simp only [mem_hatSet_some, redSet, Finset.mem_image]
      constructor
      · rintro ⟨q, hqD, rfl⟩
        have hqR : some q ∈ R := hD (some q) ((mem_hatSet_some D q).mpr hqD)
        exact ⟨some q, (mem_hatSet_some D q).mpr hqD, redProj_some_eq hnone hinj hqR⟩
      · rintro ⟨x, hxD, hxy⟩
        cases x with
        | none =>
            simp [redProj, vecToProj, ratToPrim] at hxy
        | some q =>
            have hqD : q ∈ D := (mem_hatSet_some D q).mp hxD
            have hqR : some q ∈ R := hD (some q) hxD
            rw [redProj_some_eq hnone hinj hqR] at hxy
            exact ⟨q, hqD, Option.some.inj hxy⟩

/-- Helper: `redSet F` commutes with `phiStep a` and preserves cardinality
whenever both `hatSet D` and `hatSet (phiStep a D)` lie in `R`. -/
private theorem redSet_phiStep {F : Type*} [Field F] [DecidableEq F]
    {R : Set (Option ℚ)} (hnone : none ∈ R) (hinj : Set.InjOn (redProj F) R)
    {D : Finset ℚ} (hD : ∀ x ∈ hatSet D, x ∈ R)
    (a : Alpha) (hDa : ∀ x ∈ hatSet (phiStep a D), x ∈ R) :
    redSet F (phiStep a D) = phiStep a (redSet F D) ∧
    (redSet F (phiStep a D)).card = (phiStep a D).card := by
  have hred_card : ∀ E : Finset ℚ, (∀ x ∈ hatSet E, x ∈ R) →
      (redSet F E).card = E.card := by
    intro E hE
    unfold redSet
    apply Finset.card_image_of_injOn
    intro q₁ hq₁ q₂ hq₂ hfeq
    have h1 : some q₁ ∈ R := hE (some q₁) ((mem_hatSet_some E q₁).mpr hq₁)
    have h2 : some q₂ ∈ R := hE (some q₂) ((mem_hatSet_some E q₂).mpr hq₂)
    have hproj : redProj F (some q₁) = redProj F (some q₂) := by
      rw [redProj_some_eq hnone hinj h1, redProj_some_eq hnone hinj h2, hfeq]
    exact Option.some.inj (hinj h1 h2 hproj)
  refine ⟨?_, hred_card (phiStep a D) hDa⟩
  have hhat_eq : hatSet (redSet F (phiStep a D)) =
      insert none ((hatSet (redSet F D)).image (projAction (alphaMat a))) := by
    rw [hatSet_redSet hnone hinj hDa, hatSet_redSet hnone hinj hD, Finset.image_image]
    have hcomp : projAction (alphaMat a) ∘ redProj F = redProj F ∘ projAction (alphaMat a) := by
      funext x
      exact (redProj_projAction F (alphaMat_det a) x).symm
    rw [hcomp, ← Finset.image_image]
    have hhat_phi : hatSet (phiStep a D) =
        insert none ((hatSet D).image (projAction (alphaMat a))) := by
      ext o
      cases o with
      | none => simp
      | some q => simp [phiStep]
    rw [hhat_phi, Finset.image_insert]
    simp [redProj, vecToProj, ratToPrim]
  ext y
  have h1 := mem_hatSet_some (redSet F (phiStep a D)) y
  rw [hhat_eq] at h1
  simp only [Finset.mem_insert, reduceCtorEq, false_or] at h1
  simpa [phiStep] using h1.symm

/-- **Theorem 5 (explicit finite-field stabilization)**:
For every `k ≥ 1`, every prime `p > F_{2k+1}`, and every field `F` of
characteristic `p` (in particular every finite field `F_q` of char `p`),
assuming `GuardDetBound k (Nat.fib (2 * k + 1))`:
1. `redSet F` maps `C_{≤ k}^{(ℚ)}` bijectively onto `C_{≤ k}^{(F)}`;
2. `redSet F` preserves cardinalities and restricts to a bijection
   `C_j^{(ℚ)} ≃ C_j^{(F)}` for every `0 ≤ j ≤ k`;
3. `redSet F` is a labelled transition-graph isomorphism
   `G_{≤ k}^{(ℚ)} ≅ G_{≤ k}^{(F)}`. -/
theorem theorem5_finite_field_stabilization
    {F : Type*} [Field F] [DecidableEq F]
    {k p : Nat} [CharP F p] (hp : p.Prime)
    (hpk : Nat.fib (2 * k + 1) < p)
    (hguard : GuardDetBound k (Nat.fib (2 * k + 1))) :
    (∀ D, InCumulative ℚ k D → InCumulative F k (redSet F D) ∧ (redSet F D).card = D.card) ∧
    (∀ D₁ D₂, InCumulative ℚ k D₁ → InCumulative ℚ k D₂ →
      redSet F D₁ = redSet F D₂ → D₁ = D₂) ∧
    (∀ E, InCumulative F k E → ∃ D, InCumulative ℚ k D ∧ redSet F D = E) ∧
    (∀ D D', InCumulative ℚ k D → InCumulative ℚ k D' → ∀ a : Alpha,
      InGraph ℚ k D a D' ↔ InGraph F k (redSet F D) a (redSet F D')) := by
  rcases hguard with ⟨R, hnone, hRmem, hRbnd⟩
  have hinj : Set.InjOn (redProj F) R := by
    intro x hx y hy hxy
    have hQ := red_injective_of_det_bound hp hpk
      (ratToPrim_isPrimitive x) (ratToPrim_isPrimitive y) (hRbnd x hx y hy) hxy
    rwa [vecToProj_ratToPrim, vecToProj_ratToPrim] at hQ
  have hcard_eq : ∀ D, InCumulative ℚ k D → (redSet F D).card = D.card := by
    intro D hD
    unfold redSet
    apply Finset.card_image_of_injOn
    intro q₁ hq₁ q₂ hq₂ hfeq
    have h1 : some q₁ ∈ R := (hRmem D hD).1 (some q₁) ((mem_hatSet_some D q₁).mpr hq₁)
    have h2 : some q₂ ∈ R := (hRmem D hD).1 (some q₂) ((mem_hatSet_some D q₂).mpr hq₂)
    have hproj : redProj F (some q₁) = redProj F (some q₂) := by
      rw [redProj_some_eq hnone hinj h1, redProj_some_eq hnone hinj h2, hfeq]
    exact Option.some.inj (hinj h1 h2 hproj)
  have hforward : ∀ D, InCumulative ℚ k D →
      InCumulative F k (redSet F D) ∧ (redSet F D).card = D.card := by
    intro D ⟨hreach, hle⟩
    have hR : Reachable F (redSet F D) := by
      induction hreach with
      | empty =>
          simpa [redSet] using Reachable.empty (K := F)
      | @step D₀ a hreach₀ ih =>
          have hle₀ : D₀.card ≤ k := (card_phiStep_bounds a D₀).1.trans hle
          have hD₀ : InCumulative ℚ k D₀ := ⟨hreach₀, hle₀⟩
          have hcomm := (redSet_phiStep hnone hinj (hRmem D₀ hD₀).1 a ((hRmem D₀ hD₀).2 a)).1
          rw [hcomm]
          exact Reachable.step a (ih hle₀)
    have hc := hcard_eq D ⟨hreach, hle⟩
    exact ⟨⟨hR, by omega⟩, hc⟩
  have hset_inj : ∀ D₁ D₂, InCumulative ℚ k D₁ → InCumulative ℚ k D₂ →
      redSet F D₁ = redSet F D₂ → D₁ = D₂ := by
    intro D₁ D₂ hD₁ hD₂ heq
    ext q
    constructor
    · intro hq₁
      have hmem : redFin F q ∈ redSet F D₂ := by
        rw [← heq]
        exact Finset.mem_image_of_mem _ hq₁
      rw [redSet, Finset.mem_image] at hmem
      rcases hmem with ⟨q₂, hq₂, hfeq⟩
      have h1 : some q ∈ R := (hRmem D₁ hD₁).1 (some q) ((mem_hatSet_some D₁ q).mpr hq₁)
      have h2 : some q₂ ∈ R := (hRmem D₂ hD₂).1 (some q₂) ((mem_hatSet_some D₂ q₂).mpr hq₂)
      have hproj : redProj F (some q₂) = redProj F (some q) := by
        rw [redProj_some_eq hnone hinj h2, redProj_some_eq hnone hinj h1, hfeq]
      have hqq : q₂ = q := Option.some.inj (hinj h2 h1 hproj)
      rwa [← hqq]
    · intro hq₂
      have hmem : redFin F q ∈ redSet F D₁ := by
        rw [heq]
        exact Finset.mem_image_of_mem _ hq₂
      rw [redSet, Finset.mem_image] at hmem
      rcases hmem with ⟨q₁, hq₁, hfeq⟩
      have h1 : some q₁ ∈ R := (hRmem D₁ hD₁).1 (some q₁) ((mem_hatSet_some D₁ q₁).mpr hq₁)
      have h2 : some q ∈ R := (hRmem D₂ hD₂).1 (some q) ((mem_hatSet_some D₂ q).mpr hq₂)
      have hproj : redProj F (some q₁) = redProj F (some q) := by
        rw [redProj_some_eq hnone hinj h1, redProj_some_eq hnone hinj h2, hfeq]
      have hqq : q₁ = q := Option.some.inj (hinj h1 h2 hproj)
      rwa [← hqq]
  have hsurj : ∀ E, InCumulative F k E → ∃ D, InCumulative ℚ k D ∧ redSet F D = E := by
    intro E ⟨hreach, hle⟩
    induction hreach with
    | empty =>
        exact ⟨∅, ⟨Reachable.empty, by simp⟩, by simp [redSet]⟩
    | @step E₀ a hreach₀ ih =>
        have hle₀ : E₀.card ≤ k := (card_phiStep_bounds a E₀).1.trans hle
        rcases ih hle₀ with ⟨D₀, hD₀, rfl⟩
        have hcomm := redSet_phiStep hnone hinj (hRmem D₀ hD₀).1 a ((hRmem D₀ hD₀).2 a)
        have hcard_phi : (phiStep a D₀).card ≤ k := by
          rw [← hcomm.2, hcomm.1]
          exact hle
        exact ⟨phiStep a D₀, ⟨Reachable.step a hD₀.1, hcard_phi⟩, hcomm.1⟩
  refine ⟨hforward, hset_inj, hsurj, ?_⟩
  intro D D' hD hD' a
  have hcomm := (redSet_phiStep hnone hinj (hRmem D hD).1 a ((hRmem D hD).2 a)).1
  constructor
  · rintro ⟨_, _, hEqQ⟩
    subst hEqQ
    exact ⟨(hforward D hD).1, (hforward (phiStep a D) hD').1, hcomm⟩
  · rintro ⟨_, _, hEqF⟩
    have hD'F : redSet F D' = redSet F (phiStep a D) := hEqF.trans hcomm.symm
    have hcard_phi : (phiStep a D).card ≤ k := by
      have h1 := (redSet_phiStep hnone hinj (hRmem D hD).1 a ((hRmem D hD).2 a)).2
      rw [← h1, ← hD'F, (hforward D' hD').2]
      exact hD'.2
    have hphi_cum : InCumulative ℚ k (phiStep a D) := ⟨Reachable.step a hD.1, hcard_phi⟩
    exact ⟨hD, hD', hset_inj D' (phiStep a D) hD' hphi_cum hD'F⟩

/-- Corollary of Theorem 5: exact layer bijection `C_j^{(ℚ)} ≃ C_j^{(F)}`
for every `0 ≤ j ≤ k`. -/
noncomputable def theorem5_layer_equiv
    {F : Type*} [Field F] [DecidableEq F]
    {k p j : Nat} [CharP F p] (hp : p.Prime)
    (hpk : Nat.fib (2 * k + 1) < p)
    (hguard : GuardDetBound k (Nat.fib (2 * k + 1)))
    (hjk : j ≤ k) :
    {D : Finset ℚ // InLayer ℚ j D} ≃ {E : Finset F // InLayer F j E} := by
  have h5 := theorem5_finite_field_stabilization (F := F) hp hpk hguard
  refine Equiv.ofBijective
    (fun D => ⟨redSet F D.1, ?_⟩)
    ⟨?_, ?_⟩
  · have hcum : InCumulative ℚ k D.1 := ⟨D.2.1, by rw [D.2.2]; exact hjk⟩
    have hf := h5.1 D.1 hcum
    exact ⟨hf.1.1, by rw [hf.2, D.2.2]⟩
  · intro D₁ D₂ hEq
    have h1 : InCumulative ℚ k D₁.1 := ⟨D₁.2.1, by rw [D₁.2.2]; exact hjk⟩
    have h2 : InCumulative ℚ k D₂.1 := ⟨D₂.2.1, by rw [D₂.2.2]; exact hjk⟩
    exact Subtype.ext (h5.2.1 D₁.1 D₂.1 h1 h2 (congrArg Subtype.val hEq))
  · intro E
    have hEcum : InCumulative F k E.1 := ⟨E.2.1, by rw [E.2.2]; exact hjk⟩
    rcases h5.2.2.1 E.1 hEcum with ⟨D, hD, hDE⟩
    have hc : D.card = j := by
      have hf := (h5.1 D hD).2
      rw [hDE, E.2.2] at hf
      exact hf.symm
    exact ⟨⟨D, ⟨hD.1, hc⟩⟩, Subtype.ext hDE⟩

end Rime.Paper22
