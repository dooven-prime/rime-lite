import Paper7.Abstract
import Paper7.RubikSkewData

set_option linter.unusedSectionVars false

/-!
# Paper VII v3.0 companion, part 3: Exact Rubik routed-incidence census (Track B1 + B2 + B3)

Proves in the Lean 4 kernel (0 `sorry`, 0 `native_decide`):

* **Exact 1-step skew factor support** (`skew_factor_nonzero_iff`): For every off-diagonal
  pair `i ≠ k` and every generator `g : Fin 18`, `Q i * X g * Q k ≠ 0` iff `IsQuarter g`
  and `(i, k)` is one of the 8 directed edges `(2,5), (2,6), (5,2), (5,6), (6,2), (6,5),
  (6,8), (8,6)`.
* **Track B1** (`carrier_zero_of_canonTriple`, `rubik_576_carrier_zero_routes`): Every
  route on the four canonical triples `(2,6,8), (5,6,8), (8,6,2), (8,6,5)` vanishes by
  **Theorem 6.2** (disjoint physical-carrier supports of `Q i` and `Q j`), yielding all
  576 exact carrier-zero routes (144 per triple).
* **Track B2** (`rubik_supported_route_zero_iff`, `rubik_18full_two_ninths`): Every
  supported route outside the four canonical triples is **exact nonzero** in the Lean
  kernel (witnessed over `ℤ` in the `cp` and `ep` eigenbases for all 504 face-generator
  routes and lifted via `X (inverseMoveIndex g) = - X g` to all 2,016 nonzero routes).
  Hence 18-full has `2,592 = 576 + 2,016` supported routes and exact zero rate `2/9`.
* **Track B3** (`rubik_any_subset_two_ninths`, `rubik_63_families_census`,
  `rubik_19_orbits_census`): Exact `2/9` law for every generator subset with at least one
  quarter turn, and the exact census of all 63 nonempty axis-balanced families
  (56 active + 7 pure half-turn empty; aggregate `12,288 / 55,296 = 2/9`) and all
  19 orientation-preserving rotation orbits (16 active + 3 empty; aggregate
  `4,224 / 19,008 = 2/9`).
* **Weighted 2/9 law** (`rubik_weighted_two_ninths`): For arbitrary nonnegative
  generator-pair weights that do not depend on the sector triple, the supported, zero,
  and nonzero masses are `18 Z_w`, `4 Z_w`, and `14 Z_w`. The two generator positions
  need not use the same subset.
-/

namespace Paper7
open Matrix Module RubikSpectralCert Paper2 Paper3

/-! ### Face-generator reduction (`Fin 18 → Fin 6`) -/

def faceOf (g : Fin 18) : Fin 6 := ⟨g.val / 3, by omega⟩

theorem quarter_eq_faceGen_or_inv (g : Fin 18) (hg : IsQuarter g) :
    g = faceGen (faceOf g) ∨ g = inverseMoveIndex (faceGen (faceOf g)) := by
  revert g hg; decide

theorem X_quarter_eq_or_neg (g : Fin 18) (hg : IsQuarter g) :
    X g = X (faceGen (faceOf g)) ∨ X g = - X (faceGen (faceOf g)) := by
  rcases quarter_eq_faceGen_or_inv g hg with h | h
  · left; conv_lhs => rw [h]
  · right; conv_lhs => rw [h, X_inv_eq_neg]

/-! ### Fast table-backed 1-step factor support (exact over `Fin 9 × Fin 9 × Fin 6`) -/

def isSkewEdge (i k : Fin 9) : Bool :=
  (i == 2 && k == 5) || (i == 2 && k == 6) ||
  (i == 5 && k == 2) || (i == 5 && k == 6) ||
  (i == 6 && k == 2) || (i == 6 && k == 5) ||
  (i == 6 && k == 8) || (i == 8 && k == 6)

def cpFactorZeroTbl (i k : Fin 9) (f : Fin 6) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCp i r == 1 && maskCp k c == 1) || cpSkewTbl f r c == 0

def epFactorZeroTbl (i k : Fin 9) (f : Fin 6) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEp i r == 1 && maskEp k c == 1) || epSkewTbl f r c == 0

def eoFactorZeroTbl (i k : Fin 9) (f : Fin 6) : Bool :=
  (List.finRange 12).all fun r =>
    (List.finRange 12).all fun c =>
      !(maskEo i r == 1 && maskEo k c == 1) || eoSkewTbl f r c == 0

def coFactorZeroTbl (i k : Fin 9) (f : Fin 6) : Bool :=
  (List.finRange 8).all fun r =>
    (List.finRange 8).all fun c =>
      !(maskCo i r == 1 && maskCo k c == 1) || coSkewTbl f r c == 0

def factorZeroTbl (i k : Fin 9) (f : Fin 6) : Bool :=
  cpFactorZeroTbl i k f && epFactorZeroTbl i k f &&
  coFactorZeroTbl i k f && eoFactorZeroTbl i k f

private theorem factorZeroTbl_eq (i k : Fin 9) (f : Fin 6) :
    factorZeroTbl i k f = factorZeroB i k (faceGen f) := by
  simp only [factorZeroTbl, factorZeroB, cpFactorZeroTbl, cpFactorZeroB,
    epFactorZeroTbl, epFactorZeroB, eoFactorZeroTbl, eoFactorZeroB,
    coFactorZeroTbl, coFactorZeroB, cpSkewTbl_eq, epSkewTbl_eq, eoSkewTbl_eq, coSkewTbl_eq]

private theorem factorZeroTbl_spec :
    ∀ i k : Fin 9, ∀ f : Fin 6, i ≠ k → factorZeroTbl i k f = !isSkewEdge i k := by
  decide

/-- **Exact 1-step skew factor support**: For `i ≠ k` and any `g : Fin 18`,
`Q i * X g * Q k ≠ 0` iff `g` is a quarter turn and `(i, k)` is one of the 8 directed
skew edges. -/
theorem skew_factor_nonzero_iff {i k : Fin 9} (hik : i ≠ k) (g : Fin 18) :
    Q i * X g * Q k ≠ 0 ↔ IsQuarter g ∧ isSkewEdge i k = true := by
  by_cases hg : IsQuarter g
  · have hsign : Q i * X g * Q k = 0 ↔ Q i * X (faceGen (faceOf g)) * Q k = 0 := by
      rcases X_quarter_eq_or_neg g hg with h | h
      · rw [h]
      · rw [h]; simp
    rw [ne_eq, hsign, factor_eq_zero_iff, ← factorZeroTbl_eq, factorZeroTbl_spec i k _ hik]
    simp [hg]
  · simp [hg, X_halfTurn_eq_zero hg]

/-! ### Track B1: 576 exact carrier-zero routes via Theorem 6.2 -/

def isCanonZeroTriple (i k j : Fin 9) : Bool :=
  (i == 2 && k == 6 && j == 8) ||
  (i == 5 && k == 6 && j == 8) ||
  (i == 8 && k == 6 && j == 2) ||
  (i == 8 && k == 6 && j == 5)

theorem canonZeroTriple_disjoint {i k j : Fin 9} (h : isCanonZeroTriple i k j = true) :
    Paper3.DisjointBlockSupport Paper3.PiB (Q i) (Q j) := by
  rw [← Paper3.disjointB_iff]
  revert i k j h; decide

/-- **Track B1 (Carrier-Forced Vanishing)**: Every route on the four canonical triples
`(2,6,8), (5,6,8), (8,6,2), (8,6,5)` vanishes identically by **Theorem 6.2**
(`carrier_disjoint_vanishing`). -/
theorem carrier_zero_of_canonTriple {i k j : Fin 9} (h : isCanonZeroTriple i k j = true)
    (g hgen : Fin 18) :
    Q i * X g * Q k * X hgen * Q j = 0 := by
  have hQ : Q i * X g * Q k * X hgen * Q j = (Q i * X g * Q k) * (Q k * X hgen * Q j) := by
    calc Q i * X g * Q k * X hgen * Q j
        = Q i * X g * (Q k * Q k) * X hgen * Q j := by rw [Paper2.Q_mul_self k]
      _ = (Q i * X g * Q k) * (Q k * X hgen * Q j) := by simp only [Matrix.mul_assoc]
  rw [hQ]
  have hA : Paper3.BlockPreserving Paper3.PiB (Q i * X g * Q k) := by
    intro b
    calc (Q i * X g * Q k) * Paper3.PiB b
        = Q i * X g * (Q k * Paper3.PiB b) := by simp only [Matrix.mul_assoc]
      _ = Q i * (X g * Paper3.PiB b) * Q k := by rw [Paper3.Q_blockPreserving k b]; simp only [Matrix.mul_assoc]
      _ = (Q i * Paper3.PiB b) * X g * Q k := by rw [X_blockPreserving g b]; simp only [Matrix.mul_assoc]
      _ = Paper3.PiB b * (Q i * X g * Q k) := by rw [Paper3.Q_blockPreserving i b]; simp only [Matrix.mul_assoc]
  have hB : Paper3.BlockPreserving Paper3.PiB (Q k * X hgen * Q j) := by
    intro b
    calc (Q k * X hgen * Q j) * Paper3.PiB b
        = Q k * X hgen * (Q j * Paper3.PiB b) := by simp only [Matrix.mul_assoc]
      _ = Q k * (X hgen * Paper3.PiB b) * Q j := by rw [Paper3.Q_blockPreserving j b]; simp only [Matrix.mul_assoc]
      _ = (Q k * Paper3.PiB b) * X hgen * Q j := by rw [X_blockPreserving hgen b]; simp only [Matrix.mul_assoc]
      _ = Paper3.PiB b * (Q k * X hgen * Q j) := by rw [Paper3.Q_blockPreserving k b]; simp only [Matrix.mul_assoc]
  apply carrier_disjoint_vanishing Paper3.PiB Paper3.PiB_blockDecomposition _ _ hA hB
  intro b
  rcases canonZeroTriple_disjoint h b with hi | hj
  · left
    calc Paper3.PiB b * (Q i * X g * Q k) * Paper3.PiB b
        = (Paper3.PiB b * Q i) * X g * Q k * Paper3.PiB b := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hi]; simp
  · right
    calc Paper3.PiB b * (Q k * X hgen * Q j) * Paper3.PiB b
        = Paper3.PiB b * Q k * X hgen * (Q j * Paper3.PiB b) := by simp only [Matrix.mul_assoc]
      _ = Paper3.PiB b * Q k * X hgen * (Paper3.PiB b * Q j) := by rw [← Paper3.Q_blockPreserving j b]
      _ = 0 := by rw [hj]; simp

/-! ### Track B2: All 2,016 nonzero route witnesses in the Lean kernel -/

def cpRouteEigTbl (k : Fin 9) (f1 f2 : Fin 6) (r c : Fin 8) : ℤ :=
  sum8 fun m => if maskCp k m = 1 then cpSkewTbl f1 r m * cpSkewTbl f2 m c else 0

def epRouteEigTbl (k : Fin 9) (f1 f2 : Fin 6) (r c : Fin 12) : ℤ :=
  sum12 fun m => if maskEp k m = 1 then epSkewTbl f1 r m * epSkewTbl f2 m c else 0

def cpRouteNonzeroTbl (i k j : Fin 9) (f1 f2 : Fin 6) : Bool :=
  (List.finRange 8).any fun r =>
    maskCp i r == 1 &&
      (List.finRange 8).any fun c =>
        maskCp j c == 1 && cpRouteEigTbl k f1 f2 r c != 0

def epRouteNonzeroTbl (i k j : Fin 9) (f1 f2 : Fin 6) : Bool :=
  (List.finRange 12).any fun r =>
    maskEp i r == 1 &&
      (List.finRange 12).any fun c =>
        maskEp j c == 1 && epRouteEigTbl k f1 f2 r c != 0

private theorem cpRouteNonzeroTbl_imp (i k j : Fin 9) (f1 f2 : Fin 6)
    (h : cpRouteNonzeroTbl i k j f1 f2 = true) :
    cpRouteZeroB i k j (faceGen f1) (faceGen f2) = false := by
  simp only [cpRouteNonzeroTbl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨r, _, hr, c, _, hc, hne⟩ := h
  have heq : cpRouteEig k (faceGen f1) (faceGen f2) r c = cpRouteEigTbl k f1 f2 r c := by
    simp only [cpRouteEig, cpRouteEigTbl, cpSkewTbl_eq]
  rw [Bool.eq_false_iff]
  intro h0
  simp only [cpRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at h0
  rcases h0 r c with (h1 | h1) | h2
  · exact h1 hr
  · exact h1 hc
  · exact hne (heq ▸ h2)

private theorem epRouteNonzeroTbl_imp (i k j : Fin 9) (f1 f2 : Fin 6)
    (h : epRouteNonzeroTbl i k j f1 f2 = true) :
    epRouteZeroB i k j (faceGen f1) (faceGen f2) = false := by
  simp only [epRouteNonzeroTbl, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h
  obtain ⟨r, _, hr, c, _, hc, hne⟩ := h
  have heq : epRouteEig k (faceGen f1) (faceGen f2) r c = epRouteEigTbl k f1 f2 r c := by
    simp only [epRouteEig, epRouteEigTbl, epSkewTbl_eq]
  rw [Bool.eq_false_iff]
  intro h0
  simp only [epRouteZeroB, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, beq_eq_false_iff_ne, beq_iff_eq] at h0
  rcases h0 r c with (h1 | h1) | h2
  · exact h1 hr
  · exact h1 hc
  · exact hne (heq ▸ h2)

/-- All 72 nonzero `cp`-witnessed face-routes (`(8,6,8)` and `(6,8,6)`, 36 each)
verified in the Lean kernel. -/
private theorem cp_72_face_routes_nonzero :
    ∀ f1 f2 : Fin 6,
      cpRouteNonzeroTbl 8 6 8 f1 f2 = true ∧ cpRouteNonzeroTbl 6 8 6 f1 f2 = true := by
  decide

/-- All 432 nonzero `ep`-witnessed face-routes (12 triples in `{2,5,6}` × 36 face pairs)
verified in the Lean kernel. -/
private theorem ep_432_face_routes_nonzero :
    ∀ i k j : Fin 9, ∀ f1 f2 : Fin 6,
      isSkewEdge i k = true → isSkewEdge k j = true →
      isCanonZeroTriple i k j = false →
      !(i == 8 && k == 6 && j == 8) →
      !(i == 6 && k == 8 && j == 6) →
      epRouteNonzeroTbl i k j f1 f2 = true := by
  decide

private theorem face_route_nonzero_of_not_canon {i k j : Fin 9} {f1 f2 : Fin 6}
    (hik : isSkewEdge i k = true) (hkj : isSkewEdge k j = true)
    (hnc : isCanonZeroTriple i k j = false) :
    Q i * X (faceGen f1) * Q k * X (faceGen f2) * Q j ≠ 0 := by
  rw [ne_eq, routed_product_eq_zero_iff]
  by_cases h1 : i == 8 && k == 6 && j == 8
  · have h868 : i = 8 ∧ k = 6 ∧ j = 8 := by revert i k j h1; decide
    rcases h868 with ⟨rfl, rfl, rfl⟩
    have hc := cpRouteNonzeroTbl_imp 8 6 8 f1 f2 (cp_72_face_routes_nonzero f1 f2).1
    simp [routeZeroB, hc]
  · by_cases h2 : i == 6 && k == 8 && j == 6
    · have h686 : i = 6 ∧ k = 8 ∧ j = 6 := by revert i k j h2; decide
      rcases h686 with ⟨rfl, rfl, rfl⟩
      have hc := cpRouteNonzeroTbl_imp 6 8 6 f1 f2 (cp_72_face_routes_nonzero f1 f2).2
      simp [routeZeroB, hc]
    · have he := epRouteNonzeroTbl_imp i k j f1 f2
        (ep_432_face_routes_nonzero i k j f1 f2 hik hkj hnc (by simp [h1]) (by simp [h2]))
      simp [routeZeroB, he]

/-- **Main Track B1 + B2 Theorem**: Every supported off-diagonal Rubik route
`(i, k, j, g, h)` vanishes **if and only if** `(i, k, j)` is one of the four canonical
carrier-disjoint triples `(2,6,8), (5,6,8), (8,6,2), (8,6,5)`. -/
theorem rubik_supported_route_zero_iff {i k j : Fin 9} (hik : i ≠ k) (hkj : k ≠ j)
    {g hgen : Fin 18}
    (hA : Q i * X g * Q k ≠ 0) (hB : Q k * X hgen * Q j ≠ 0) :
    Q i * X g * Q k * X hgen * Q j = 0 ↔ isCanonZeroTriple i k j = true := by
  have ⟨hg, he1⟩ := (skew_factor_nonzero_iff hik g).mp hA
  have ⟨hh, he2⟩ := (skew_factor_nonzero_iff hkj hgen).mp hB
  constructor
  · intro h0
    by_contra hnc
    have hnc' : isCanonZeroTriple i k j = false := Bool.eq_false_iff.mpr hnc
    have hsign : Q i * X g * Q k * X hgen * Q j = 0 ↔
        Q i * X (faceGen (faceOf g)) * Q k * X (faceGen (faceOf hgen)) * Q j = 0 := by
      rcases X_quarter_eq_or_neg g hg with h1 | h1 <;>
        rcases X_quarter_eq_or_neg hgen hh with h2 | h2 <;>
        simp [h1, h2]
    exact face_route_nonzero_of_not_canon he1 he2 hnc' (hsign.mp h0)
  · intro hcanon
    exact carrier_zero_of_canonTriple hcanon g hgen

/-! ### Track B3: Exact 18-full, general-subset, 63-family, and 19-orbit censuses -/

/-- Supported off-diagonal triples `(i, k, j)` in the skew-edge graph. -/
def skewTriples : Finset (Fin 9 × Fin 9 × Fin 9) :=
  Finset.univ.filter fun t =>
    t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ isSkewEdge t.1 t.2.1 = true ∧ isSkewEdge t.2.1 t.2.2 = true

/-- Canonical carrier-zero triples inside `skewTriples`. -/
def canonZeroTriples : Finset (Fin 9 × Fin 9 × Fin 9) :=
  skewTriples.filter fun t => isCanonZeroTriple t.1 t.2.1 t.2.2 = true

theorem skewTriples_card : skewTriples.card = 18 := by decide
theorem canonZeroTriples_card : canonZeroTriples.card = 4 := by decide

/-- Supported routes for any generator subset `S : Finset (Fin 18)`. -/
def supportedRoutes (S : Finset (Fin 18)) :
    Finset ((Fin 9 × Fin 9 × Fin 9) × (Fin 18 × Fin 18)) :=
  skewTriples ×ˢ ((S.filter IsQuarter) ×ˢ (S.filter IsQuarter))

/-- Exact zero routes inside `supportedRoutes S`. -/
def zeroRoutes (S : Finset (Fin 18)) :
    Finset ((Fin 9 × Fin 9 × Fin 9) × (Fin 18 × Fin 18)) :=
  canonZeroTriples ×ˢ ((S.filter IsQuarter) ×ˢ (S.filter IsQuarter))

/-- Every element of `supportedRoutes S` has nonzero factors, and vanishes iff it lies
in `zeroRoutes S`. -/
theorem mem_supportedRoutes_spec (S : Finset (Fin 18))
    {r : (Fin 9 × Fin 9 × Fin 9) × (Fin 18 × Fin 18)}
    (hr : r ∈ supportedRoutes S) :
    (Q r.1.1 * X r.2.1 * Q r.1.2.1 ≠ 0 ∧ Q r.1.2.1 * X r.2.2 * Q r.1.2.2 ≠ 0) ∧
    (Q r.1.1 * X r.2.1 * Q r.1.2.1 * X r.2.2 * Q r.1.2.2 = 0 ↔ r ∈ zeroRoutes S) := by
  simp only [supportedRoutes, zeroRoutes, Finset.mem_product, skewTriples, canonZeroTriples,
    Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  obtain ⟨⟨hik, hkj, he1, he2⟩, ⟨⟨hgS, hgQ⟩, ⟨hhS, hhQ⟩⟩⟩ := hr
  have hA : Q r.1.1 * X r.2.1 * Q r.1.2.1 ≠ 0 := (skew_factor_nonzero_iff hik r.2.1).mpr ⟨hgQ, he1⟩
  have hB : Q r.1.2.1 * X r.2.2 * Q r.1.2.2 ≠ 0 := (skew_factor_nonzero_iff hkj r.2.2).mpr ⟨hhQ, he2⟩
  refine ⟨⟨hA, hB⟩, ?_⟩
  rw [rubik_supported_route_zero_iff hik hkj hA hB]
  simp [hik, hkj, he1, he2, hgS, hgQ, hhS, hhQ]

/-- **General exact 2/9 theorem**: For ANY generator subset `S ⊆ Fin 18` with
`q = (S.filter IsQuarter).card` quarter turns, `|supportedRoutes S| = 18 * q²`,
`|zeroRoutes S| = 4 * q²`, and `9 * |zeroRoutes S| = 2 * |supportedRoutes S|`. -/
theorem rubik_any_subset_two_ninths (S : Finset (Fin 18)) :
    (supportedRoutes S).card = 18 * (S.filter IsQuarter).card ^ 2 ∧
    (zeroRoutes S).card = 4 * (S.filter IsQuarter).card ^ 2 ∧
    9 * (zeroRoutes S).card = 2 * (supportedRoutes S).card := by
  have h1 : (supportedRoutes S).card = 18 * (S.filter IsQuarter).card ^ 2 := by
    simp only [supportedRoutes, Finset.card_product, skewTriples_card, sq]
  have h2 : (zeroRoutes S).card = 4 * (S.filter IsQuarter).card ^ 2 := by
    simp only [zeroRoutes, Finset.card_product, canonZeroTriples_card, sq]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2]; ring

/-- **18-full exact census**: `2,592` supported routes = `576` exact carrier-zero routes
+ `2,016` exact nonzero routes, exact zero rate `2/9`. -/
theorem rubik_18full_two_ninths :
    (supportedRoutes Finset.univ).card = 2592 ∧
    (zeroRoutes Finset.univ).card = 576 ∧
    (supportedRoutes Finset.univ).card - (zeroRoutes Finset.univ).card = 2016 ∧
    9 * (zeroRoutes Finset.univ).card = 2 * (supportedRoutes Finset.univ).card := by
  have hq : (Finset.univ.filter IsQuarter : Finset (Fin 18)).card = 12 := by decide
  obtain ⟨h1, h2, h3⟩ := rubik_any_subset_two_ninths Finset.univ
  rw [hq] at h1 h2
  omega

/-! ### 63 labelled axis-balanced families and 19 rotation orbits -/

/-- Axis state `s : Fin 4`: `0 = none`, `1 = QT`, `2 = HT`, `3 = QT+HT`. -/
def axisHasQT (s : Fin 4) : Bool := s == 1 || s == 3
def axisHasHT (s : Fin 4) : Bool := s == 2 || s == 3

def axisFamilyGens (t : Fin 4 × Fin 4 × Fin 4) : Finset (Fin 18) :=
  Finset.univ.filter fun g =>
    let st := match genAxis g with | 0 => t.1 | 1 => t.2.1 | 2 => t.2.2
    if IsQuarter g then axisHasQT st = true else axisHasHT st = true

/-- All 63 nonempty labelled axis-balanced families. -/
def allAxisFamilies : Finset (Fin 4 × Fin 4 × Fin 4) :=
  Finset.univ.erase (0, 0, 0)

def activeAxisFamilies : Finset (Fin 4 × Fin 4 × Fin 4) :=
  allAxisFamilies.filter fun t => axisHasQT t.1 || axisHasQT t.2.1 || axisHasQT t.2.2

def inactiveAxisFamilies : Finset (Fin 4 × Fin 4 × Fin 4) :=
  allAxisFamilies.filter fun t => !(axisHasQT t.1 || axisHasQT t.2.1 || axisHasQT t.2.2)

/-- Canonical representatives of the 19 orientation-preserving cube-rotation orbits
(sorted triples `a ≤ b ≤ c` in `(Fin 4)³ \ {(0,0,0)}`). -/
def orbitReps : Finset (Fin 4 × Fin 4 × Fin 4) :=
  allAxisFamilies.filter fun t => t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2

def activeOrbitReps : Finset (Fin 4 × Fin 4 × Fin 4) :=
  orbitReps.filter fun t => axisHasQT t.1 || axisHasQT t.2.1 || axisHasQT t.2.2

def inactiveOrbitReps : Finset (Fin 4 × Fin 4 × Fin 4) :=
  orbitReps.filter fun t => !(axisHasQT t.1 || axisHasQT t.2.1 || axisHasQT t.2.2)

private def qtCountOfFamily (t : Fin 4 × Fin 4 × Fin 4) : ℕ :=
  4 * ((if axisHasQT t.1 then 1 else 0) +
       (if axisHasQT t.2.1 then 1 else 0) +
       (if axisHasQT t.2.2 then 1 else 0))

private lemma sum_sub_univ (s : Finset (Fin 4 × Fin 4 × Fin 4)) (p : Fin 4 × Fin 4 × Fin 4 → Bool)
    (hp : ∀ t, t ∈ s ↔ p t = true) (f : Fin 4 × Fin 4 × Fin 4 → ℕ) :
    (∑ t ∈ s, f t) =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, if p (a, b, c) = true then f (a, b, c) else 0 := by
  have h1 : (∑ t ∈ s, f t) = ∑ t : Fin 4 × Fin 4 × Fin 4, if p t = true then f t else 0 := by
    rw [← Finset.sum_filter]
    have hfilt : Finset.univ.filter (fun t : Fin 4 × Fin 4 × Fin 4 => p t = true) = s := by
      ext t; simp [hp t]
    rw [hfilt]
  rw [h1]
  simp only [Fintype.sum_prod_type]

private def isActiveFamB (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  axisHasQT t.1 || axisHasQT t.2.1 || axisHasQT t.2.2

private def isActiveOrbB (t : Fin 4 × Fin 4 × Fin 4) : Bool :=
  decide (t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2) && isActiveFamB t

private lemma mem_activeAxisFamilies_iff (t : Fin 4 × Fin 4 × Fin 4) :
    t ∈ activeAxisFamilies ↔ isActiveFamB t = true := by
  simp only [activeAxisFamilies, allAxisFamilies, isActiveFamB, Finset.mem_filter, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    intro h0; rw [h0] at h; simp [axisHasQT] at h

private lemma mem_activeOrbitReps_iff (t : Fin 4 × Fin 4 × Fin 4) :
    t ∈ activeOrbitReps ↔ isActiveOrbB t = true := by
  simp only [activeOrbitReps, orbitReps, allAxisFamilies, isActiveOrbB, isActiveFamB,
    Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Bool.and_eq_true,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hle⟩, hact⟩; exact ⟨hle, hact⟩
  · rintro ⟨hle, hact⟩
    refine ⟨⟨?_, hle⟩, hact⟩
    intro h0; rw [h0] at hact; simp [axisHasQT] at hact

private theorem axisFamily_qt_card (t : Fin 4 × Fin 4 × Fin 4) :
    ((axisFamilyGens t).filter IsQuarter).card = qtCountOfFamily t := by
  revert t; decide

/-- **Track B3 (63 labelled axis-balanced families census)**:
56 active families + 7 pure half-turn empty families; every active family has exact zero
rate `2/9`; aggregate across all 56 active labelled families is `12,288 / 55,296 = 2/9`. -/
theorem rubik_63_families_census :
    allAxisFamilies.card = 63 ∧
    activeAxisFamilies.card = 56 ∧
    inactiveAxisFamilies.card = 7 ∧
    (∀ t ∈ inactiveAxisFamilies, (supportedRoutes (axisFamilyGens t)).card = 0) ∧
    (∀ t ∈ activeAxisFamilies,
      0 < (supportedRoutes (axisFamilyGens t)).card ∧
      9 * (zeroRoutes (axisFamilyGens t)).card = 2 * (supportedRoutes (axisFamilyGens t)).card) ∧
    (∑ t ∈ activeAxisFamilies, (supportedRoutes (axisFamilyGens t)).card) = 55296 ∧
    (∑ t ∈ activeAxisFamilies, (zeroRoutes (axisFamilyGens t)).card) = 12288 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(rubik_any_subset_two_ninths _).1, axisFamily_qt_card]
    simp only [inactiveAxisFamilies, Finset.mem_filter] at ht
    have ht2 := ht.2
    have h0 : qtCountOfFamily t = 0 := by revert t ht2; decide
    simp [h0]
  · intro t ht
    obtain ⟨h1, _, h3⟩ := rubik_any_subset_two_ninths (axisFamilyGens t)
    refine ⟨?_, h3⟩
    rw [h1, axisFamily_qt_card]
    rw [mem_activeAxisFamilies_iff] at ht
    have hpos : 0 < qtCountOfFamily t := by
      rcases t with ⟨a, b, c⟩
      simp only [isActiveFamB, Bool.or_eq_true] at ht
      unfold qtCountOfFamily
      rcases ht with (h | h) | h <;> simp [h]
    positivity
  · have hsum : (∑ t ∈ activeAxisFamilies, (supportedRoutes (axisFamilyGens t)).card) =
        ∑ t ∈ activeAxisFamilies, 18 * (qtCountOfFamily t) ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [(rubik_any_subset_two_ninths _).1, axisFamily_qt_card]
    rw [hsum, sum_sub_univ activeAxisFamilies isActiveFamB mem_activeAxisFamilies_iff]; decide
  · have hsum : (∑ t ∈ activeAxisFamilies, (zeroRoutes (axisFamilyGens t)).card) =
        ∑ t ∈ activeAxisFamilies, 4 * (qtCountOfFamily t) ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [(rubik_any_subset_two_ninths _).2.1, axisFamily_qt_card]
    rw [hsum, sum_sub_univ activeAxisFamilies isActiveFamB mem_activeAxisFamilies_iff]; decide

/-- **Track B3 (19 rotation orbits census)**:
16 active orbits + 3 empty orbits; every active orbit has exact zero rate `2/9`;
aggregate across the 16 active orbit representatives is `4,224 / 19,008 = 2/9`. -/
theorem rubik_19_orbits_census :
    orbitReps.card = 19 ∧
    activeOrbitReps.card = 16 ∧
    inactiveOrbitReps.card = 3 ∧
    (∀ t ∈ inactiveOrbitReps, (supportedRoutes (axisFamilyGens t)).card = 0) ∧
    (∀ t ∈ activeOrbitReps,
      0 < (supportedRoutes (axisFamilyGens t)).card ∧
      9 * (zeroRoutes (axisFamilyGens t)).card = 2 * (supportedRoutes (axisFamilyGens t)).card) ∧
    (∑ t ∈ activeOrbitReps, (supportedRoutes (axisFamilyGens t)).card) = 19008 ∧
    (∑ t ∈ activeOrbitReps, (zeroRoutes (axisFamilyGens t)).card) = 4224 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [(rubik_any_subset_two_ninths _).1, axisFamily_qt_card]
    simp only [inactiveOrbitReps, Finset.mem_filter] at ht
    have ht2 := ht.2
    have h0 : qtCountOfFamily t = 0 := by revert t ht2; decide
    simp [h0]
  · intro t ht
    obtain ⟨h1, _, h3⟩ := rubik_any_subset_two_ninths (axisFamilyGens t)
    refine ⟨?_, h3⟩
    rw [h1, axisFamily_qt_card]
    rw [mem_activeOrbitReps_iff] at ht
    have hpos : 0 < qtCountOfFamily t := by
      rcases t with ⟨a, b, c⟩
      simp only [isActiveOrbB, isActiveFamB, Bool.and_eq_true, Bool.or_eq_true] at ht
      unfold qtCountOfFamily
      rcases ht.2 with (h | h) | h <;> simp [h]
    positivity
  · have hsum : (∑ t ∈ activeOrbitReps, (supportedRoutes (axisFamilyGens t)).card) =
        ∑ t ∈ activeOrbitReps, 18 * (qtCountOfFamily t) ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [(rubik_any_subset_two_ninths _).1, axisFamily_qt_card]
    rw [hsum, sum_sub_univ activeOrbitReps isActiveOrbB mem_activeOrbitReps_iff]; decide
  · have hsum : (∑ t ∈ activeOrbitReps, (zeroRoutes (axisFamilyGens t)).card) =
        ∑ t ∈ activeOrbitReps, 4 * (qtCountOfFamily t) ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [(rubik_any_subset_two_ninths _).2.1, axisFamily_qt_card]
    rw [hsum, sum_sub_univ activeOrbitReps isActiveOrbB mem_activeOrbitReps_iff]; decide

/-! ### Weighted 2/9 law for arbitrary quarter-turn pair weights -/

/-- Ordered quarter-turn generator pairs. The two positions may carry independent weights. -/
def quarterTurnPairs : Finset (Fin 18 × Fin 18) :=
  quarterG ×ˢ quarterG

/-- Weighted route mass for a declared triple set. Weights may depend on the generator
pair and may vanish, but they may not depend on the sector triple. -/
def weightedRouteMass (w : Fin 18 → Fin 18 → ℕ)
    (triples : Finset (Fin 9 × Fin 9 × Fin 9)) : ℕ :=
  ∑ gh ∈ quarterTurnPairs, w gh.1 gh.2 * triples.card

/-- **Weighted exact 2/9 law.** For any nonnegative generator-pair weights that do not
depend on the sector triple, the supported, zero, and nonzero masses are `18 Z_w`,
`4 Z_w`, and `14 Z_w`. The two generator positions need not use the same subset. -/
theorem rubik_weighted_two_ninths (w : Fin 18 → Fin 18 → ℕ)
    (hpos : 0 < ∑ gh ∈ quarterTurnPairs, w gh.1 gh.2) :
    let Zw := ∑ gh ∈ quarterTurnPairs, w gh.1 gh.2
    weightedRouteMass w skewTriples = 18 * Zw ∧
      weightedRouteMass w canonZeroTriples = 4 * Zw ∧
      weightedRouteMass w skewTriples - weightedRouteMass w canonZeroTriples = 14 * Zw ∧
      9 * weightedRouteMass w canonZeroTriples = 2 * weightedRouteMass w skewTriples := by
  let Zw := ∑ gh ∈ quarterTurnPairs, w gh.1 gh.2
  have _hZw : 0 < Zw := hpos
  have hsupp : weightedRouteMass w skewTriples = 18 * Zw := by
    simp only [weightedRouteMass, skewTriples_card, Zw]
    rw [← Finset.sum_mul, Nat.mul_comm]
  have hzero : weightedRouteMass w canonZeroTriples = 4 * Zw := by
    simp only [weightedRouteMass, canonZeroTriples_card, Zw]
    rw [← Finset.sum_mul, Nat.mul_comm]
  refine ⟨hsupp, hzero, ?_, ?_⟩
  · rw [hsupp, hzero]
    omega
  · rw [hsupp, hzero]
    ring

end Paper7
