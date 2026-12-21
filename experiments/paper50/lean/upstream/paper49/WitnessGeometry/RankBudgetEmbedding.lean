import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

/-! Finite deterministic systems admit graded-signature encodings once a
compact near-orthogonal label code is constructed. -/

namespace WitnessGeometry.RankBudgetEmbedding

open scoped RealInnerProductSpace

noncomputable section

variable {State Label Signature Letter : Type*}
  [Fintype Signature] [DecidableEq Signature]

/-- A deterministic system with a nonincreasing integer level, an unchanged
label on level-preserving steps, and an independently evolving signature. -/
structure GradedSystem where
  height : ℕ
  level : State → ℕ
  label : State → Label
  signature : State → Signature
  step : State → Letter → State
  nextSignature : Signature → Letter → Signature
  height_pos : 0 < height
  level_pos : ∀ x, 1 ≤ level x
  level_le_height : ∀ x, level x ≤ height
  step_level_le : ∀ x a, level (step x a) ≤ level x
  label_of_level_eq : ∀ x a, level (step x a) = level x →
    label (step x a) = label x
  signature_step : ∀ x a, signature (step x a) = nextSignature (signature x) a
  label_signature_injective : Function.Injective fun x => (label x, signature x)

/-- Unit vectors whose distinct-label inner products lie in `[0, δ]`. -/
structure NearOrthogonalLabelCode (β : Type*) [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (δ : ℝ) : Prop where
  delta_nonneg : 0 ≤ δ
  delta_lt_one : δ < 1
  unit_norm_sq : ∀ label, ‖V label‖ ^ 2 = 1
  inner_nonneg : ∀ ⦃a b⦄, a ≠ b → 0 ≤ inner ℝ (V a) (V b)
  inner_le : ∀ ⦃a b⦄, a ≠ b → inner ℝ (V a) (V b) ≤ δ

/-- Apply a finite word of deterministic letters to a state. -/
def runWord (G : GradedSystem (State := State) (Label := Label)
    (Signature := Signature) (Letter := Letter)) (x : State) (word : List Letter) : State :=
  word.foldl G.step x

theorem NearOrthogonalLabelCode.inner_nonneg_all {β : Type*} [Fintype β]
    {V : Label → EuclideanSpace ℝ β} {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (a b : Label) :
    0 ≤ inner ℝ (V a) (V b) := by
  by_cases h : a = b
  · subst b
    rw [real_inner_self_eq_norm_sq, C.unit_norm_sq]
    norm_num
  · exact C.inner_nonneg h

/-- The orthogonal signature-block space used by the rank-budget encoding. -/
abbrev BlockSpace (Signature β : Type*) [Fintype Signature] [Fintype β] :=
  EuclideanSpace ℝ (Signature × β)

omit [DecidableEq Signature] in
theorem blockSpace_finrank {β : Type*} [Fintype β] :
    Module.finrank ℝ (BlockSpace Signature β) =
      Fintype.card Signature * Fintype.card β := by
  simp [BlockSpace, Fintype.card_prod]

/-- Put a label vector in a single signature block and scale it by `amplitude`. -/
def blockCode {β : Type*} [Fintype β] (V : Label → EuclideanSpace ℝ β)
    (signature : Signature) (label : Label) (amplitude : ℝ) :
    BlockSpace Signature β :=
  WithLp.toLp 2 fun p => if p.1 = signature then amplitude * (V label).ofLp p.2 else 0

theorem blockCode_inner {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (signature otherSignature : Signature)
    (label otherLabel : Label) (amplitude otherAmplitude : ℝ) :
    inner ℝ (blockCode V signature label amplitude)
        (blockCode V otherSignature otherLabel otherAmplitude) =
      if signature = otherSignature then
        otherAmplitude * amplitude * inner ℝ (V otherLabel) (V label) else 0 := by
  classical
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [PiLp.inner_apply, Real.inner_apply, dotProduct]
  simp only [blockCode, star_trivial, Fintype.sum_prod_type]
  change (∑ s : Signature, ∑ k : β,
      (if s = otherSignature then otherAmplitude * (V otherLabel).ofLp k else 0) *
      (if s = signature then amplitude * (V label).ofLp k else 0)) =
    if signature = otherSignature then
      otherAmplitude * amplitude * ∑ k : β, (V otherLabel).ofLp k * (V label).ofLp k else 0
  by_cases hs : signature = otherSignature
  · have hrow (s : Signature) :
      (∑ k : β,
        (if s = otherSignature then otherAmplitude * (V otherLabel).ofLp k else 0) *
        (if s = signature then amplitude * (V label).ofLp k else 0)) =
      if s = signature then
        (otherAmplitude * amplitude) *
          ∑ k : β, (V otherLabel).ofLp k * (V label).ofLp k else 0 := by
      by_cases h : s = signature
      · subst s
        simp [hs, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        ring
      · have hother : s ≠ otherSignature := by simpa [hs] using h
        simp [h, hother]
    calc
      _ = ∑ s, if s = signature then
            (otherAmplitude * amplitude) *
              ∑ k : β, (V otherLabel).ofLp k * (V label).ofLp k else 0 := by
        apply Finset.sum_congr rfl
        intro s _
        exact hrow s
      _ = _ := by
        rw [Finset.sum_ite_eq']
        simp only [Finset.mem_univ, if_true, if_pos hs]
  · have hrow (s : Signature) :
      (∑ k : β,
        (if s = otherSignature then otherAmplitude * (V otherLabel).ofLp k else 0) *
        (if s = signature then amplitude * (V label).ofLp k else 0)) = 0 := by
      by_cases h : s = signature
      · have hother : s ≠ otherSignature := by
          intro hxy
          exact hs (h.symm.trans hxy)
        simp only [if_neg hother, if_pos h, zero_mul, Finset.sum_const_zero]
      · simp only [if_neg h, mul_zero, Finset.sum_const_zero]
    simp_rw [hrow]
    simp [hs]

/-- The squared norm assigned to a level. The remaining norm budget is
distributed uniformly over the levels. -/
def levelBudget (separation : ℝ) (height level : ℕ) : ℝ :=
  separation ^ 2 / 2 + (1 - separation ^ 2 / 2) / (height : ℝ) * (level : ℝ)

def levelAmplitude (separation : ℝ) (height level : ℕ) : ℝ :=
  Real.sqrt (levelBudget separation height level)

def encode {β : Type*} [Fintype β] (V : Label → EuclideanSpace ℝ β)
    (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter)) (x : State) :
    EuclideanSpace ℝ (Signature × β) :=
  blockCode V (G.signature x) (G.label x)
    (levelAmplitude separation G.height (G.level x))

private theorem defect_nonneg (separation : ℝ) (hsq : separation ^ 2 ≤ 2) :
    0 ≤ 1 - separation ^ 2 / 2 := by
  nlinarith

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_nonneg
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) :
    0 ≤ levelBudget separation G.height (G.level x) := by
  unfold levelBudget
  have hbase : 0 ≤ separation ^ 2 / 2 := by positivity
  have hdef := defect_nonneg separation hsq
  have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
  have hlevel : 0 ≤ (G.level x : ℝ) := by positivity
  positivity

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_le_one
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) :
    levelBudget separation G.height (G.level x) ≤ 1 := by
  unfold levelBudget
  have hdef := defect_nonneg separation hsq
  have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
  have hlevel : (G.level x : ℝ) ≤ (G.height : ℝ) := by
    exact_mod_cast G.level_le_height x
  have hratio : (G.level x : ℝ) / (G.height : ℝ) ≤ 1 :=
    (div_le_one hheight).2 hlevel
  have hsum : separation ^ 2 / 2 + (1 - separation ^ 2 / 2) = 1 := by ring
  have hterm : (1 - separation ^ 2 / 2) / (G.height : ℝ) * (G.level x : ℝ) ≤
      1 - separation ^ 2 / 2 := by
    calc
      _ = (1 - separation ^ 2 / 2) * ((G.level x : ℝ) / (G.height : ℝ)) := by
        field_simp [ne_of_gt hheight]
      _ ≤ 1 - separation ^ 2 / 2 := mul_le_of_le_one_right hdef hratio
  nlinarith [hsum, hterm]

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_lower
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) :
    separation ^ 2 / 2 + (1 - separation ^ 2 / 2) / (G.height : ℝ) ≤
      levelBudget separation G.height (G.level x) := by
  unfold levelBudget
  have hdef := defect_nonneg separation hsq
  have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
  have hlevel : (1 : ℝ) ≤ (G.level x : ℝ) := by
    exact_mod_cast G.level_pos x
  have hcoef : 0 ≤ (1 - separation ^ 2 / 2) / (G.height : ℝ) :=
    div_nonneg hdef hheight.le
  have hterm' : (1 - separation ^ 2 / 2) / (G.height : ℝ) ≤
      (1 - separation ^ 2 / 2) / (G.height : ℝ) * (G.level x : ℝ) := by
    simpa using mul_le_mul_of_nonneg_left hlevel hcoef
  nlinarith [hterm']

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_drop
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) (a : Letter) :
    levelBudget separation G.height (G.level (G.step x a)) ≤
      levelBudget separation G.height (G.level x) := by
  unfold levelBudget
  have hlevel : (G.level (G.step x a) : ℝ) ≤ (G.level x : ℝ) := by
    exact_mod_cast G.step_level_le x a
  have hdef := defect_nonneg separation hsq
  have hheight : 0 ≤ (1 - separation ^ 2 / 2) / (G.height : ℝ) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hlevel hheight]

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_strict_drop
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2)
    (x : State) (a : Letter) (hdrop : G.level (G.step x a) < G.level x) :
    levelBudget separation G.height (G.level (G.step x a)) +
      (1 - separation ^ 2 / 2) / (G.height : ℝ) ≤
    levelBudget separation G.height (G.level x) := by
  unfold levelBudget
  have hdef := defect_nonneg separation hsq
  have hlevel : (G.level (G.step x a) : ℝ) + 1 ≤ (G.level x : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hdrop
  have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
  have hratio : (1 - separation ^ 2 / 2) / (G.height : ℝ) *
      (G.level (G.step x a) : ℝ) + (1 - separation ^ 2 / 2) / (G.height : ℝ) ≤
      (1 - separation ^ 2 / 2) / (G.height : ℝ) * (G.level x : ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left hlevel (div_nonneg hdef hheight.le)]
  nlinarith [hratio]

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelAmplitude_le_one
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) :
    levelAmplitude separation G.height (G.level x) ≤ 1 := by
  unfold levelAmplitude
  rw [Real.sqrt_le_one]
  exact levelBudget_le_one G separation hsq x

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelAmplitude_nonneg
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (x : State) :
    0 ≤ levelAmplitude separation G.height (G.level x) :=
  Real.sqrt_nonneg _

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelAmplitude_sq
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (separation : ℝ) (hsq : separation ^ 2 ≤ 2) (x : State) :
    levelAmplitude separation G.height (G.level x) ^ 2 =
      levelBudget separation G.height (G.level x) := by
  unfold levelAmplitude
  exact Real.sq_sqrt (levelBudget_nonneg G separation hsq x)

private theorem encode_inner {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter)) (x y : State) :
    inner ℝ (encode V separation G x) (encode V separation G y) =
      if G.signature x = G.signature y then
        levelAmplitude separation G.height (G.level y) *
          levelAmplitude separation G.height (G.level x) *
          inner ℝ (V (G.label y)) (V (G.label x)) else 0 := by
  exact blockCode_inner V (G.signature x) (G.signature y) (G.label x) (G.label y)
    (levelAmplitude separation G.height (G.level x))
    (levelAmplitude separation G.height (G.level y))

private theorem encode_norm_sq {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x : State) :
    ‖encode V separation G x‖ ^ 2 =
      levelBudget separation G.height (G.level x) := by
  rw [← real_inner_self_eq_norm_sq]
  rw [encode_inner]
  simp only [if_true]
  have hinner : inner ℝ (V (G.label x)) (V (G.label x)) = 1 := by
    rw [real_inner_self_eq_norm_sq, C.unit_norm_sq]
  rw [hinner]
  calc
    _ = levelAmplitude separation G.height (G.level x) ^ 2 := by ring
    _ = levelBudget separation G.height (G.level x) := levelAmplitude_sq G separation hsq x

private theorem encode_inner_nonneg {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (x y : State) :
    0 ≤ inner ℝ (encode V separation G x) (encode V separation G y) := by
  rw [encode_inner]
  by_cases h : G.signature x = G.signature y
  · simp only [if_pos h]
    exact mul_nonneg (mul_nonneg (levelAmplitude_nonneg G separation y)
      (levelAmplitude_nonneg G separation x))
      (C.inner_nonneg_all (G.label y) (G.label x))
  · simp [h]

private theorem encode_inner_le_of_ne {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x y : State) (hxy : x ≠ y) :
    inner ℝ (encode V separation G x) (encode V separation G y) ≤ δ := by
  rw [encode_inner]
  by_cases hsig : G.signature x = G.signature y
  · have hlabel : G.label x ≠ G.label y := by
      intro heq
      apply hxy
      apply G.label_signature_injective
      exact Prod.ext heq hsig
    have hcorr := C.inner_le hlabel.symm
    have hcorrNonneg := C.inner_nonneg hlabel.symm
    have hampX := levelAmplitude_nonneg G separation x
    have hampY := levelAmplitude_nonneg G separation y
    have hampXLe := levelAmplitude_le_one G separation hsq x
    have hampYLe := levelAmplitude_le_one G separation hsq y
    have hprod : levelAmplitude separation G.height (G.level y) *
        levelAmplitude separation G.height (G.level x) ≤ 1 := by
      nlinarith [mul_le_mul hampYLe hampXLe hampX (by norm_num : 0 ≤ (1 : ℝ))]
    have := mul_le_mul hprod hcorr hcorrNonneg (by norm_num : 0 ≤ (1 : ℝ))
    simpa [hsig] using this
  · simp [hsig, C.delta_nonneg]

private theorem encode_sq_distance {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β)
    {δ : ℝ} (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x y : State) :
    ‖encode V separation G x - encode V separation G y‖ ^ 2 =
      levelBudget separation G.height (G.level x) +
        levelBudget separation G.height (G.level y) -
        2 * inner ℝ (encode V separation G x) (encode V separation G y) := by
  rw [norm_sub_sq_real]
  rw [encode_norm_sq V C separation G hsq x, encode_norm_sq V C separation G hsq y]
  ring

/-- Distinct states remain separated when the label code has the critical
correlation budget `defect / (2 * height)`. -/
theorem encode_squared_gap {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (C : NearOrthogonalLabelCode β V
      ((1 - separation ^ 2 / 2) / (2 * (G.height : ℝ))))
    (x y : State) (hxy : x ≠ y) :
    separation ^ 2 ≤ ‖encode V separation G x - encode V separation G y‖ ^ 2 := by
  let δ := (1 - separation ^ 2 / 2) / (2 * (G.height : ℝ))
  have hdef : 0 ≤ 1 - separation ^ 2 / 2 := defect_nonneg separation hsq
  have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
  have hdelta : 2 * δ = (1 - separation ^ 2 / 2) / (G.height : ℝ) := by
    dsimp [δ]
    field_simp [ne_of_gt hheight]
  have hlowX := levelBudget_lower G separation hsq x
  have hlowY := levelBudget_lower G separation hsq y
  have hcross := encode_inner_le_of_ne V C separation G hsq x y hxy
  have hcross' : inner ℝ (encode V separation G x) (encode V separation G y) ≤ δ := by
    simpa [δ] using hcross
  have hdist := encode_sq_distance V C separation G hsq x y
  have hbase : separation ^ 2 ≤
      2 * (separation ^ 2 / 2 + (1 - separation ^ 2 / 2) / (G.height : ℝ)) - 2 * δ := by
    rw [hdelta]
    have hshare : 0 ≤ (1 - separation ^ 2 / 2) / (G.height : ℝ) :=
      div_nonneg hdef hheight.le
    nlinarith [hshare]
  rw [hdist]
  nlinarith [hlowX, hlowY, hcross', hbase]

/-- Every graded-signature code point stays in the unit ball. -/
theorem encode_mem_unit_ball {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x : State) :
    ‖encode V separation G x‖ ≤ 1 := by
  have hnorm := encode_norm_sq V C separation G hsq x
  have hbudget := levelBudget_le_one G separation hsq x
  have hnormNonneg := norm_nonneg (encode V separation G x)
  nlinarith

private theorem encode_inner_mono_on_level_preserving {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (x y : State) (a : Letter)
    (hx : G.level (G.step x a) = G.level x)
    (hy : G.level (G.step y a) = G.level y) :
    inner ℝ (encode V separation G x) (encode V separation G y) ≤
      inner ℝ (encode V separation G (G.step x a))
        (encode V separation G (G.step y a)) := by
  by_cases hsig : G.signature x = G.signature y
  · have hsig' : G.signature (G.step x a) = G.signature (G.step y a) := by
      rw [G.signature_step, G.signature_step, hsig]
    have hlabelX := G.label_of_level_eq x a hx
    have hlabelY := G.label_of_level_eq y a hy
    simp [encode_inner, hsig, hsig', hx, hy, hlabelX, hlabelY]
  · have hnew := encode_inner_nonneg V C separation G (G.step x a) (G.step y a)
    rw [encode_inner]
    simp [hsig]
    exact hnew

omit [Fintype Signature] [DecidableEq Signature] in
private theorem levelBudget_sum_drops
    (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x y : State) (a : Letter)
    (hdrop : G.level (G.step x a) < G.level x ∨
      G.level (G.step y a) < G.level y) :
    levelBudget separation G.height (G.level (G.step x a)) +
      levelBudget separation G.height (G.level (G.step y a)) +
        (1 - separation ^ 2 / 2) / (G.height : ℝ) ≤
      levelBudget separation G.height (G.level x) +
        levelBudget separation G.height (G.level y) := by
  rcases hdrop with hxdrop | hydrop
  · have hxstrict := levelBudget_strict_drop G separation hsq x a hxdrop
    have hyweak := levelBudget_drop G separation hsq y a
    nlinarith [add_le_add hxstrict hyweak]
  · have hxweak := levelBudget_drop G separation hsq x a
    have hystrict := levelBudget_strict_drop G separation hsq y a hydrop
    nlinarith [add_le_add hxweak hystrict]

/-- A level drop pays for any possible loss of correlation in the label code. -/
private theorem encode_squared_distance_on_level_drop {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (hdelta : 2 * δ = (1 - separation ^ 2 / 2) / (G.height : ℝ))
    (x y : State) (a : Letter)
    (hxy : x ≠ y)
    (hdrop : G.level (G.step x a) < G.level x ∨
      G.level (G.step y a) < G.level y) :
    ‖encode V separation G (G.step x a) - encode V separation G (G.step y a)‖ ^ 2 ≤
      ‖encode V separation G x - encode V separation G y‖ ^ 2 := by
  have hsum := levelBudget_sum_drops separation G hsq x y a hdrop
  have hcrossOld := encode_inner_le_of_ne V C separation G hsq x y hxy
  have hcrossNew := encode_inner_nonneg V C separation G (G.step x a) (G.step y a)
  rw [encode_sq_distance V C separation G hsq (G.step x a) (G.step y a),
    encode_sq_distance V C separation G hsq x y]
  nlinarith

/-- Under a level-preserving letter, the label code is unchanged. If two
signatures merge, nonnegative label correlations make their distance shrink. -/
private theorem encode_squared_distance_on_preserved_levels {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x y : State) (a : Letter)
    (hx : G.level (G.step x a) = G.level x)
    (hy : G.level (G.step y a) = G.level y) :
    ‖encode V separation G (G.step x a) - encode V separation G (G.step y a)‖ ^ 2 ≤
      ‖encode V separation G x - encode V separation G y‖ ^ 2 := by
  rw [encode_sq_distance V C separation G hsq (G.step x a) (G.step y a),
    encode_sq_distance V C separation G hsq x y]
  have hbudgetX : levelBudget separation G.height (G.level (G.step x a)) =
      levelBudget separation G.height (G.level x) := by rw [hx]
  have hbudgetY : levelBudget separation G.height (G.level (G.step y a)) =
      levelBudget separation G.height (G.level y) := by rw [hy]
  rw [hbudgetX, hbudgetY]
  have hcross := encode_inner_mono_on_level_preserving V C separation G x y a hx hy
  linarith

private theorem encode_inner_eq_of_preserved_levels {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (x y : State) (a : Letter)
    (hx : G.level (G.step x a) = G.level x)
    (hy : G.level (G.step y a) = G.level y) :
    inner ℝ (encode V separation G x) (encode V separation G y) ≤
      inner ℝ (encode V separation G (G.step x a))
        (encode V separation G (G.step y a)) := by
  by_cases hsig : G.signature x = G.signature y
  · have hsig' : G.signature (G.step x a) = G.signature (G.step y a) := by
      rw [G.signature_step, G.signature_step, hsig]
    have hlabelX := G.label_of_level_eq x a hx
    have hlabelY := G.label_of_level_eq y a hy
    simp [encode_inner, hsig, hsig', hx, hy, hlabelX, hlabelY]
  · have hnew := encode_inner_nonneg V C separation G (G.step x a) (G.step y a)
    rw [encode_inner]
    simp [hsig]
    exact hnew

private theorem encode_squared_distance_no_level_drop {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) {δ : ℝ}
    (C : NearOrthogonalLabelCode β V δ) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2) (x y : State) (a : Letter)
    (hx : G.level (G.step x a) = G.level x)
    (hy : G.level (G.step y a) = G.level y) :
    ‖encode V separation G (G.step x a) - encode V separation G (G.step y a)‖ ^ 2 ≤
      ‖encode V separation G x - encode V separation G y‖ ^ 2 := by
  rw [encode_sq_distance V C separation G hsq (G.step x a) (G.step y a),
    encode_sq_distance V C separation G hsq x y]
  have hbx : levelBudget separation G.height (G.level (G.step x a)) =
      levelBudget separation G.height (G.level x) := by rw [hx]
  have hby : levelBudget separation G.height (G.level (G.step y a)) =
      levelBudget separation G.height (G.level y) := by rw [hy]
  rw [hbx, hby]
  have hinner := encode_inner_eq_of_preserved_levels V C separation G x y a hx hy
  linarith

/-- Applying the same deterministic letter to both states does not increase
the squared distance of their graded-signature encodings. -/
theorem encode_step_squared_nonexpansive {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (C : NearOrthogonalLabelCode β V
      ((1 - separation ^ 2 / 2) / (2 * (G.height : ℝ))))
    (x y : State) (a : Letter) :
    ‖encode V separation G (G.step x a) -
        encode V separation G (G.step y a)‖ ^ 2 ≤
      ‖encode V separation G x - encode V separation G y‖ ^ 2 := by
  by_cases hxy : x = y
  · subst y
    simp
  · have hxle := G.step_level_le x a
    have hyle := G.step_level_le y a
    by_cases hx : G.level (G.step x a) = G.level x
    · by_cases hy : G.level (G.step y a) = G.level y
      · exact encode_squared_distance_no_level_drop V C separation G hsq x y a hx hy
      · have hydrop : G.level (G.step y a) < G.level y := by omega
        have hdefect : 2 * ((1 - separation ^ 2 / 2) /
            (2 * (G.height : ℝ))) =
            (1 - separation ^ 2 / 2) / (G.height : ℝ) := by
          have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
          field_simp [ne_of_gt hheight]
        exact encode_squared_distance_on_level_drop V C separation G hsq hdefect
          x y a hxy (Or.inr hydrop)
    · have hxdrop : G.level (G.step x a) < G.level x := by omega
      have hdefect : 2 * ((1 - separation ^ 2 / 2) /
          (2 * (G.height : ℝ))) =
          (1 - separation ^ 2 / 2) / (G.height : ℝ) := by
        have hheight : 0 < (G.height : ℝ) := by exact_mod_cast G.height_pos
        field_simp [ne_of_gt hheight]
      exact encode_squared_distance_on_level_drop V C separation G hsq hdefect
        x y a hxy (Or.inl hxdrop)

/-- The same update is nonexpansive in Euclidean distance, not just squared
distance. -/
theorem encode_step_nonexpansive {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (C : NearOrthogonalLabelCode β V
      ((1 - separation ^ 2 / 2) / (2 * (G.height : ℝ))))
    (x y : State) (a : Letter) :
    ‖encode V separation G (G.step x a) -
        encode V separation G (G.step y a)‖ ≤
      ‖encode V separation G x - encode V separation G y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  exact encode_step_squared_nonexpansive V separation G hsq C x y a

/-- Every common input word acts nonexpansively on the conditional
graded-signature realization. -/
theorem encode_runWord_nonexpansive {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (C : NearOrthogonalLabelCode β V
      ((1 - separation ^ 2 / 2) / (2 * (G.height : ℝ))))
    (word : List Letter) (x y : State) :
    ‖encode V separation G (runWord G x word) -
        encode V separation G (runWord G y word)‖ ≤
      ‖encode V separation G x - encode V separation G y‖ := by
  induction word generalizing x y with
  | nil => simp [runWord]
  | cons a rest ih =>
      change ‖encode V separation G (runWord G (G.step x a) rest) -
          encode V separation G (runWord G (G.step y a) rest)‖ ≤ _
      exact (ih (G.step x a) (G.step y a)).trans
        (encode_step_nonexpansive V separation G hsq C x y a)

/-- Conditional graded-signature realization contract. Under a near-orthogonal
label-code hypothesis, the encoding lies in the unit ball, has the prescribed
pairwise squared gap, and is nonexpansive under every common input word. -/
theorem conditional_embedding_contract {β : Type*} [Fintype β]
    (V : Label → EuclideanSpace ℝ β) (separation : ℝ)
    (G : GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (C : NearOrthogonalLabelCode β V
      ((1 - separation ^ 2 / 2) / (2 * (G.height : ℝ)))) :
    (∀ x, ‖encode V separation G x‖ ≤ 1) ∧
    (∀ x y, x ≠ y →
      separation ^ 2 ≤ ‖encode V separation G x - encode V separation G y‖ ^ 2) ∧
    (∀ (word : List Letter) x y,
      ‖encode V separation G (runWord G x word) -
        encode V separation G (runWord G y word)‖ ≤
      ‖encode V separation G x - encode V separation G y‖) ∧
    Module.finrank ℝ (BlockSpace Signature β) =
      Fintype.card Signature * Fintype.card β := by
  refine ⟨?_, ?_, ?_, blockSpace_finrank⟩
  · intro x
    exact encode_mem_unit_ball V C separation G hsq x
  · intro x y hxy
    exact encode_squared_gap V separation G hsq C x y hxy
  · intro word x y
    exact encode_runWord_nonexpansive V separation G hsq C word x y

end

end WitnessGeometry.RankBudgetEmbedding
