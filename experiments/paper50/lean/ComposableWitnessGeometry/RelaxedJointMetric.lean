import Mathlib

/-!
# Joint metric bounds from a uniform distance band

This interface separates exact algebra from the metric estimate. Any
deterministic binary operation on a set with code points whose nonzero
squared distances lie in one interval satisfies the corresponding joint
Lipschitz inequality whenever the interval ratio fits the requested factor.
-/

namespace ComposableWitnessGeometry.RelaxedJointMetric

/-- Standard one-hot vectors give an exact joint realization for any finite
binary operation whenever the required squared separation is at most two. -/
theorem exists_exact_one_hot_joint_realization
    {X : Type*} [Fintype X] [DecidableEq X]
    (multiply : X → X → X) (separation : ℝ)
    (hseparation : separation ^ 2 ≤ 2) :
    ∃ encode : X → EuclideanSpace ℝ (Fin (Fintype.card X)),
      Function.Injective encode ∧
      (∀ x, ‖encode x‖ = 1) ∧
      (∀ ⦃x y⦄, x ≠ y →
        separation ^ 2 ≤ dist (encode x) (encode y) ^ 2) ∧
      (∀ x x' y y',
        dist (encode (multiply x y)) (encode (multiply x' y')) ^ 2 ≤
          dist (encode x) (encode x') ^ 2 + dist (encode y) (encode y') ^ 2) := by
  classical
  let encode (x : X) : EuclideanSpace ℝ (Fin (Fintype.card X)) :=
    EuclideanSpace.single (Fintype.equivFin X x) 1
  have hencode_injective : Function.Injective encode := by
    intro x y hxy
    have hcoord := congrArg (fun z : EuclideanSpace ℝ
        (Fin (Fintype.card X)) => z.ofLp (Fintype.equivFin X x)) hxy
    by_cases h : x = y
    · exact h
    · simp [encode, h] at hcoord
  have hnorm (x : X) : ‖encode x‖ = 1 := by
    simp [encode]
  have hdist (x y : X) (hxy : x ≠ y) : dist (encode x) (encode y) ^ 2 = 2 := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm x, hnorm y]
    have hinner : inner ℝ (encode x) (encode y) = 0 := by
      dsimp [encode]
      rw [EuclideanSpace.inner_single_left]
      simp [hxy]
    rw [hinner]
    norm_num
  refine ⟨encode, hencode_injective, hnorm, ?_, ?_⟩
  · intro x y hxy
    rw [hdist x y hxy]
    exact hseparation
  · intro x x' y y'
    by_cases hout : multiply x y = multiply x' y'
    · rw [hout, dist_self]
      nlinarith [sq_nonneg (dist (encode x) (encode x')),
        sq_nonneg (dist (encode y) (encode y'))]
    · have hin : x ≠ x' ∨ y ≠ y' := by
        by_contra h
        push Not at h
        exact hout (by rw [h.1, h.2])
      have hnum : dist (encode (multiply x y))
          (encode (multiply x' y')) ^ 2 = 2 := hdist _ _ hout
      have hden : 2 ≤ dist (encode x) (encode x') ^ 2 +
          dist (encode y) (encode y') ^ 2 := by
        rcases hin with hx | hy
        · rw [hdist x x' hx]
          linarith [sq_nonneg (dist (encode y) (encode y'))]
        · rw [hdist y y' hy]
          linarith [sq_nonneg (dist (encode x) (encode x'))]
      rw [hnum]
      exact hden

/-- A uniform squared-distance band turns any deterministic binary operation
into a joint Lipschitz map on the code points. -/
theorem joint_sq_lipschitz_of_distance_band
    {X V : Type*} [NormedAddCommGroup V]
    (multiply : X → X → X) (encode : X → V)
    (lower upper factor : ℝ)
    (hfactor : 0 ≤ factor)
    (hband : ∀ ⦃x y : X⦄, x ≠ y →
      lower ≤ dist (encode x) (encode y) ^ 2 ∧
        dist (encode x) (encode y) ^ 2 ≤ upper)
    (hratio : upper ≤ factor * lower) :
    ∀ x x' y y',
      dist (encode (multiply x y)) (encode (multiply x' y')) ^ 2 ≤
        factor * (dist (encode x) (encode x') ^ 2 +
          dist (encode y) (encode y') ^ 2) := by
  intro x x' y y'
  by_cases houtput : multiply x y = multiply x' y'
  · rw [houtput, dist_self]
    simpa using mul_nonneg hfactor
      (add_nonneg (sq_nonneg (dist (encode x) (encode x'))) (sq_nonneg _))
  · have hinput : x ≠ x' ∨ y ≠ y' := by
      by_contra h
      push Not at h
      exact houtput (by rw [h.1, h.2])
    have hnum := (hband houtput).2
    have hden : lower ≤ dist (encode x) (encode x') ^ 2 +
        dist (encode y) (encode y') ^ 2 := by
      rcases hinput with hx | hy
      · have hxy := (hband hx).1
        exact hxy.trans (le_add_of_nonneg_right (sq_nonneg _))
      · have hxy := (hband hy).1
        exact hxy.trans (le_add_of_nonneg_left (sq_nonneg _))
    calc
      _ ≤ upper := hnum
      _ ≤ factor * lower := hratio
      _ ≤ factor * (dist (encode x) (encode x') ^ 2 +
          dist (encode y) (encode y') ^ 2) :=
        mul_le_mul_of_nonneg_left hden hfactor

/-- The relaxed joint contract follows from a relative width bound on the
nonzero squared distances. -/
theorem joint_sq_lipschitz_of_relative_distance_band
    {X V : Type*} [NormedAddCommGroup V]
    (multiply : X → X → X) (encode : X → V)
    (lower upper lipschitz : ℝ)
    (hband : ∀ ⦃x y : X⦄, x ≠ y →
      lower ≤ dist (encode x) (encode y) ^ 2 ∧
        dist (encode x) (encode y) ^ 2 ≤ upper)
    (hratio : upper ≤ lipschitz ^ 2 * lower) :
    ∀ x x' y y',
      dist (encode (multiply x y)) (encode (multiply x' y')) ^ 2 ≤
        lipschitz ^ 2 * (dist (encode x) (encode x') ^ 2 +
          dist (encode y) (encode y') ^ 2) :=
  joint_sq_lipschitz_of_distance_band multiply encode lower upper
    (lipschitz ^ 2) (sq_nonneg _) hband hratio

/-- For unit vectors with off-diagonal inner products bounded in absolute
value by `eta`, the nonzero squared distances lie in the indicated interval. -/
theorem unit_inner_band_of_near_orthogonal
    {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (vectors : X → V) (eta : ℝ)
    (hnorm : ∀ x, ‖vectors x‖ = 1)
    (hinner : ∀ ⦃x y : X⦄, x ≠ y → |inner ℝ (vectors x) (vectors y)| ≤ eta) :
    ∀ ⦃x y : X⦄, x ≠ y →
      2 * (1 - eta) ≤ dist (vectors x) (vectors y) ^ 2 ∧
        dist (vectors x) (vectors y) ^ 2 ≤ 2 * (1 + eta) := by
  intro x y hxy
  have hdist : dist (vectors x) (vectors y) ^ 2 =
      2 - 2 * inner ℝ (vectors x) (vectors y) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm x, hnorm y]
    ring
  have hinner' := abs_le.mp (hinner hxy)
  rw [hdist]
  constructor <;> nlinarith

/-- For a fixed positive margin and relative squared-distance slack, the
near-orthogonal distance band gives the desired relaxed joint contract. -/
theorem near_orthogonal_relaxed_joint_contract
    {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (multiply : X → X → X) (vectors : X → V)
    (eta lipschitz : ℝ)
    (hnorm : ∀ x, ‖vectors x‖ = 1)
    (hinner : ∀ ⦃x y : X⦄, x ≠ y → |inner ℝ (vectors x) (vectors y)| ≤ eta)
    (hrelative : (1 + eta) ≤ lipschitz ^ 2 * (1 - eta)) :
    ∀ x x' y y',
      dist (vectors (multiply x y)) (vectors (multiply x' y')) ^ 2 ≤
        lipschitz ^ 2 * (dist (vectors x) (vectors x') ^ 2 +
          dist (vectors y) (vectors y') ^ 2) := by
  have hband := unit_inner_band_of_near_orthogonal vectors eta hnorm hinner
  apply joint_sq_lipschitz_of_relative_distance_band multiply vectors
    (2 * (1 - eta)) (2 * (1 + eta)) lipschitz
  · intro x y hxy
    exact hband hxy
  · nlinarith [hrelative]

/-- The explicit slack parameter used by the universal near-orthogonal
construction. -/
noncomputable def universalSlackEta (separation epsilon : ℝ) : ℝ :=
  min (1 - separation ^ 2 / 2)
    (((1 + epsilon) ^ 2 - 1) / ((1 + epsilon) ^ 2 + 1))

theorem universalSlackEta_spec (separation epsilon : ℝ)
    (hsep : 0 < separation) (hsep_sq : separation ^ 2 < 2)
    (heps : 0 < epsilon) :
    0 < universalSlackEta separation epsilon ∧
      universalSlackEta separation epsilon < 1 ∧
      separation ^ 2 ≤ 2 * (1 - universalSlackEta separation epsilon) ∧
      1 + universalSlackEta separation epsilon ≤
        (1 + epsilon) ^ 2 * (1 - universalSlackEta separation epsilon) := by
  let q := 1 - separation ^ 2 / 2
  let l := 1 + epsilon
  let rho := (l ^ 2 - 1) / (l ^ 2 + 1)
  have hq : 0 < q ∧ q < 1 := by dsimp [q]; constructor <;> nlinarith
  have hl : 1 < l := by dsimp [l]; linarith
  have hrho : 0 < rho ∧ rho < 1 := by
    constructor
    · dsimp [rho]
      apply div_pos
      · nlinarith
      · nlinarith
    · dsimp [rho]
      have hden : 0 < l ^ 2 + 1 := by positivity
      rw [div_lt_one hden]
      nlinarith
  have hminleq : min q rho ≤ q := min_le_left _ _
  have hminlerho : min q rho ≤ rho := min_le_right _ _
  have hminltone : min q rho < 1 := (min_le_left _ _).trans_lt hq.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_min hq.1 hrho.1
  · change min q rho < 1
    exact hminltone
  · change separation ^ 2 ≤ 2 * (1 - min q rho)
    have hq' : min q rho ≤ 1 - separation ^ 2 / 2 := hminleq
    nlinarith
  · have h := hminlerho
    dsimp [rho] at h
    have hden : 0 < l ^ 2 + 1 := by positivity
    have hmul : min q rho * (l ^ 2 + 1) ≤ l ^ 2 - 1 :=
      (le_div_iff₀ hden).mp h
    change 1 + min q rho ≤ l ^ 2 * (1 - min q rho)
    nlinarith

/-- A near-orthogonal unit code with the explicit `eta*` correlation bound
has separation `s` and realizes the exact operation with joint constant
`1 + epsilon` on its code points. -/
theorem universal_slack_code_contract
    {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (multiply : X → X → X) (vectors : X → V)
    (separation epsilon : ℝ)
    (hsep : 0 < separation) (hsep_sq : separation ^ 2 < 2)
    (heps : 0 < epsilon)
    (hnorm : ∀ x, ‖vectors x‖ = 1)
    (hinner : ∀ ⦃x y : X⦄, x ≠ y →
      |inner ℝ (vectors x) (vectors y)| ≤ universalSlackEta separation epsilon) :
    (∀ ⦃x y : X⦄, x ≠ y →
      separation ^ 2 ≤ dist (vectors x) (vectors y) ^ 2) ∧
    (∀ x x' y y',
      dist (vectors (multiply x y)) (vectors (multiply x' y')) ^ 2 ≤
        (1 + epsilon) ^ 2 * (dist (vectors x) (vectors x') ^ 2 +
          dist (vectors y) (vectors y') ^ 2)) := by
  obtain ⟨_, _, hgap, hratio⟩ :=
    universalSlackEta_spec separation epsilon hsep hsep_sq heps
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hband := unit_inner_band_of_near_orthogonal vectors
      (universalSlackEta separation epsilon) hnorm hinner
    exact hgap.trans (hband hxy).1
  · exact near_orthogonal_relaxed_joint_contract multiply vectors
      (universalSlackEta separation epsilon) (1 + epsilon)
      hnorm hinner hratio

/-! ### One-sided correlation bands

The finite-potential code imported from XLIX has nonnegative off-diagonal
inner products.  In that setting the upper end of the squared-distance band
is exactly `2`, so the relative-slack parameter can be twice as large (to
first order in the metric slack) as the symmetric absolute-correlation
parameter above.
-/

/-- The correlation budget for a nonnegative-inner-product code. -/
noncomputable def positiveSlackDelta (separation epsilon : ℝ) : ℝ :=
  min (1 - separation ^ 2 / 2)
    (((1 + epsilon) ^ 2 - 1) / (1 + epsilon) ^ 2)

theorem positiveSlackDelta_spec (separation epsilon : ℝ)
    (hsep : 0 < separation) (hsep_sq : separation ^ 2 < 2)
    (heps : 0 < epsilon) :
    0 < positiveSlackDelta separation epsilon ∧
      positiveSlackDelta separation epsilon < 1 ∧
      separation ^ 2 ≤ 2 * (1 - positiveSlackDelta separation epsilon) ∧
      1 ≤ (1 + epsilon) ^ 2 *
        (1 - positiveSlackDelta separation epsilon) := by
  let q := 1 - separation ^ 2 / 2
  let l := 1 + epsilon
  let rho := (l ^ 2 - 1) / l ^ 2
  have hq : 0 < q ∧ q < 1 := by
    dsimp [q]
    constructor <;> nlinarith
  have hl : 0 < l := by
    dsimp [l]
    linarith
  have hl_sq : 0 < l ^ 2 := sq_pos_of_pos hl
  have hrho : 0 < rho ∧ rho < 1 := by
    constructor
    · dsimp [rho]
      exact div_pos (by nlinarith) hl_sq
    · dsimp [rho]
      rw [div_lt_one hl_sq]
      nlinarith
  have hminleq : min q rho ≤ q := min_le_left _ _
  have hminlerho : min q rho ≤ rho := min_le_right _ _
  have hminltone : min q rho < 1 := hminleq.trans_lt hq.2
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_min hq.1 hrho.1
  · change min q rho < 1
    exact hminltone
  · change separation ^ 2 ≤ 2 * (1 - min q rho)
    have hq' : min q rho ≤ 1 - separation ^ 2 / 2 := hminleq
    nlinarith
  · have h := hminlerho
    dsimp [rho] at h
    have hmul : min q rho * l ^ 2 ≤ l ^ 2 - 1 :=
      (le_div_iff₀ hl_sq).mp h
    change 1 ≤ l ^ 2 * (1 - min q rho)
    nlinarith

/-- Nonnegative correlations give the sharper squared-distance band
`[2 * (1 - eta), 2]`. -/
theorem unit_inner_band_of_nonnegative_near_orthogonal
    {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (vectors : X → V) (eta : ℝ)
    (hnorm_sq : ∀ x, ‖vectors x‖ ^ 2 = 1)
    (hinner_nonneg : ∀ ⦃x y : X⦄, x ≠ y →
      0 ≤ inner ℝ (vectors x) (vectors y))
    (hinner_le : ∀ ⦃x y : X⦄, x ≠ y →
      inner ℝ (vectors x) (vectors y) ≤ eta) :
    ∀ ⦃x y : X⦄, x ≠ y →
      2 * (1 - eta) ≤ dist (vectors x) (vectors y) ^ 2 ∧
        dist (vectors x) (vectors y) ^ 2 ≤ 2 := by
  intro x y hxy
  have hdist : dist (vectors x) (vectors y) ^ 2 =
      2 - 2 * inner ℝ (vectors x) (vectors y) := by
    rw [dist_eq_norm, norm_sub_sq_real, hnorm_sq x, hnorm_sq y]
    ring
  have hnonneg := hinner_nonneg hxy
  have hle := hinner_le hxy
  rw [hdist]
  constructor <;> nlinarith

/-- A nonnegative-correlation code realizes a relaxed joint contract from
the sharper one-sided distance-band ratio. -/
theorem positive_inner_relaxed_joint_contract
    {X V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (multiply : X → X → X) (vectors : X → V)
    (eta lipschitz : ℝ)
    (hnorm_sq : ∀ x, ‖vectors x‖ ^ 2 = 1)
    (hinner_nonneg : ∀ ⦃x y : X⦄, x ≠ y →
      0 ≤ inner ℝ (vectors x) (vectors y))
    (hinner_le : ∀ ⦃x y : X⦄, x ≠ y →
      inner ℝ (vectors x) (vectors y) ≤ eta)
    (hrelative : 1 ≤ lipschitz ^ 2 * (1 - eta)) :
    ∀ x x' y y',
      dist (vectors (multiply x y)) (vectors (multiply x' y')) ^ 2 ≤
        lipschitz ^ 2 * (dist (vectors x) (vectors x') ^ 2 +
          dist (vectors y) (vectors y') ^ 2) := by
  have hband := unit_inner_band_of_nonnegative_near_orthogonal vectors eta
    hnorm_sq hinner_nonneg hinner_le
  apply joint_sq_lipschitz_of_distance_band multiply vectors
    (2 * (1 - eta)) 2 (lipschitz ^ 2) (sq_nonneg _)
  · intro x y hxy
    exact hband hxy
  · have hratio : 2 ≤ lipschitz ^ 2 * (2 * (1 - eta)) := by
      nlinarith [hrelative]
    exact hratio

/-- The explicit positive-correlation construction has the sharper slack
parameter `delta_+`. -/
theorem positive_slack_code_contract
    {X V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (multiply : X → X → X) (vectors : X → V)
    (separation epsilon : ℝ)
    (hsep : 0 < separation) (hsep_sq : separation ^ 2 < 2)
    (heps : 0 < epsilon)
    (hnorm_sq : ∀ x, ‖vectors x‖ ^ 2 = 1)
    (hinner_nonneg : ∀ ⦃x y : X⦄, x ≠ y →
      0 ≤ inner ℝ (vectors x) (vectors y))
    (hinner_le : ∀ ⦃x y : X⦄, x ≠ y →
      inner ℝ (vectors x) (vectors y) ≤
        positiveSlackDelta separation epsilon) :
    (∀ ⦃x y : X⦄, x ≠ y →
      separation ^ 2 ≤ dist (vectors x) (vectors y) ^ 2) ∧
    (∀ x x' y y',
      dist (vectors (multiply x y)) (vectors (multiply x' y')) ^ 2 ≤
        (1 + epsilon) ^ 2 * (dist (vectors x) (vectors x') ^ 2 +
          dist (vectors y) (vectors y') ^ 2)) := by
  obtain ⟨hdelta, _, hgap, hratio⟩ :=
    positiveSlackDelta_spec separation epsilon hsep hsep_sq heps
  refine ⟨?_, ?_⟩
  · intro x y hxy
    have hband := unit_inner_band_of_nonnegative_near_orthogonal vectors
      (positiveSlackDelta separation epsilon) hnorm_sq hinner_nonneg hinner_le
    exact hgap.trans (hband hxy).1
  · exact positive_inner_relaxed_joint_contract multiply vectors
      (positiveSlackDelta separation epsilon) (1 + epsilon)
      hnorm_sq hinner_nonneg hinner_le hratio

end ComposableWitnessGeometry.RelaxedJointMetric

#print axioms ComposableWitnessGeometry.RelaxedJointMetric.joint_sq_lipschitz_of_distance_band
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.joint_sq_lipschitz_of_relative_distance_band
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.unit_inner_band_of_near_orthogonal
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.near_orthogonal_relaxed_joint_contract
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.universalSlackEta_spec
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.universal_slack_code_contract
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.positiveSlackDelta_spec
#print axioms ComposableWitnessGeometry.RelaxedJointMetric.positive_slack_code_contract
