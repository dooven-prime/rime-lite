import ComposableWitnessGeometry.RelaxedJointDimension

/-! A compact feasibility proof of the zero-slack plateau. The operation is
arbitrary; dimension-by-dimension projection avoids padding between spaces. -/

namespace ComposableWitnessGeometry.RelaxationPlateau

open Set Filter
open ComposableWitnessGeometry.RelaxedJointDimension
open scoped Topology

noncomputable section

variable {X : Type*}

abbrev CodeArray (X : Type*) (d : ℕ) := X → EuclideanSpace ℝ (Fin d)

private def boundedPairs (X : Type*) (d : ℕ) : Set (CodeArray X d × ℝ) :=
  (Set.pi univ fun _ => Metric.closedBall 0 1) ×ˢ Icc 0 1

private def gapPairs (X : Type*) (s : ℝ) (d : ℕ) : Set (CodeArray X d × ℝ) :=
  ⋂ x : X, ⋂ y : X, ⋂ _ : x ≠ y, {p | s ^ 2 ≤ dist (p.1 x) (p.1 y) ^ 2}

private def contractPairs (mul : X → X → X) (d : ℕ) : Set (CodeArray X d × ℝ) :=
  ⋂ x : X, ⋂ x' : X, ⋂ y : X, ⋂ y' : X,
    {p | dist (p.1 (mul x y)) (p.1 (mul x' y')) ^ 2 ≤
      (1 + p.2) ^ 2 * (dist (p.1 x) (p.1 x') ^ 2 + dist (p.1 y) (p.1 y') ^ 2)}

/-- The slacks in `[0,1]` for which dimension `d` is feasible. -/
def feasibleSlacks (mul : X → X → X) (s : ℝ) (d : ℕ) : Set ℝ :=
  Prod.snd '' (boundedPairs X d ∩ gapPairs X s d ∩ contractPairs mul d)

theorem isCompact_feasibleSlacks (mul : X → X → X) (s : ℝ) (d : ℕ) :
    IsCompact (feasibleSlacks mul s d) := by
  have heval (x : X) : Continuous fun p : CodeArray X d × ℝ => p.1 x :=
    (continuous_apply x).comp continuous_fst
  have hdist (x y : X) :
      Continuous fun p : CodeArray X d × ℝ => dist (p.1 x) (p.1 y) ^ 2 :=
    ((heval x).dist (heval y)).pow 2
  have hbounded : IsCompact (boundedPairs X d) :=
    (isCompact_univ_pi fun _ => isCompact_closedBall _ _).prod isCompact_Icc
  have hgap : IsClosed (gapPairs X s d) :=
    isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ =>
      isClosed_le continuous_const (hdist x y)
  have hcontract : IsClosed (contractPairs mul d) :=
    isClosed_iInter fun x => isClosed_iInter fun x' => isClosed_iInter fun y =>
      isClosed_iInter fun y' => isClosed_le (hdist (mul x y) (mul x' y'))
        (((continuous_const.add continuous_snd).pow 2).mul ((hdist x x').add (hdist y y')))
  exact ((hbounded.inter_right hgap).inter_right hcontract).image continuous_snd

theorem mem_feasibleSlacks_iff (mul : X → X → X) {s : ℝ} (hs : 0 < s)
    (d : ℕ) (epsilon : ℝ) :
    epsilon ∈ feasibleSlacks mul s d ↔
      epsilon ∈ Icc (0 : ℝ) 1 ∧ RelaxedJointCode mul s epsilon d := by
  have hmem (E : CodeArray X d) :
      (E, epsilon) ∈ boundedPairs X d ∩ gapPairs X s d ∩ contractPairs mul d ↔
        ((∀ x, ‖E x‖ ≤ 1) ∧ epsilon ∈ Icc (0 : ℝ) 1) ∧
        (∀ x y, x ≠ y → s ^ 2 ≤ dist (E x) (E y) ^ 2) ∧
        (∀ x x' y y', dist (E (mul x y)) (E (mul x' y')) ^ 2 ≤
          (1 + epsilon) ^ 2 * (dist (E x) (E x') ^ 2 + dist (E y) (E y') ^ 2)) := by
    simp only [boundedPairs, gapPairs, contractPairs, mem_inter_iff, mem_prod, Set.mem_pi,
      mem_univ, true_implies, Metric.mem_closedBall, dist_zero_right, mem_iInter,
      Set.mem_ofPred_eq, and_assoc]
  constructor
  · rintro ⟨⟨E, a⟩, h, rfl⟩
    obtain ⟨⟨hball, heps⟩, hgap, hmul⟩ := (hmem E).mp h
    refine ⟨heps, E, ?_, hball, fun x y => hgap x y, hmul⟩
    intro x y hxy
    by_contra hne
    have h := hgap x y hne
    rw [hxy, dist_self, zero_pow (by decide)] at h
    exact (sq_pos_of_pos hs).not_ge h
  · rintro ⟨heps, E, _, hball, hgap, hmul⟩
    exact ⟨(E, epsilon), (hmem E).mpr ⟨⟨hball, heps⟩, fun _ _ h => hgap h, hmul⟩, rfl⟩

/-- Exact feasibility and positive separation give a nonempty interval on
which the minimum joint dimension equals its value at zero. -/
theorem relaxedJointDimension_plateau (mul : X → X → X) (s : ℝ)
    (hs : 0 < s) (hzero : ∃ d, RelaxedJointCode mul s 0 d) :
    ∃ delta > (0 : ℝ), ∀ epsilon : ℝ, 0 ≤ epsilon → epsilon < delta →
      relaxedJointDimension mul s epsilon = relaxedJointDimension mul s 0 := by
  let d₀ := relaxedJointDimension mul s 0
  let bad := ⋃ d : Fin d₀, feasibleSlacks mul s d
  have hclosed : IsClosed bad := isClosed_iUnion_of_finite fun d =>
    (isCompact_feasibleSlacks mul s d).isClosed
  have hzero_not : (0 : ℝ) ∉ bad := by
    intro hz
    obtain ⟨d, hd⟩ := mem_iUnion.mp hz
    exact d.isLt.not_ge (relaxedJointDimension_le_of_code mul s 0
      ((mem_feasibleSlacks_iff mul hs d 0).mp hd).2)
  obtain ⟨rho, hrho, hball⟩ := Metric.mem_nhds_iff.mp
    (hclosed.isOpen_compl.mem_nhds hzero_not)
  refine ⟨min rho 1, lt_min hrho zero_lt_one, fun epsilon heps hsmall => ?_⟩
  have hexact := relaxedJointDimension_attained mul s 0 hzero
  have hrelaxed := relaxedJointCode_mono_epsilon mul s 0 epsilon le_rfl heps hexact
  apply le_antisymm (relaxedJointDimension_le_of_code mul s epsilon hrelaxed)
  by_contra! hlt
  let d : Fin d₀ := ⟨relaxedJointDimension mul s epsilon, hlt⟩
  have hd := relaxedJointDimension_attained mul s epsilon ⟨d₀, hrelaxed⟩
  have hbad : epsilon ∈ bad :=
    mem_iUnion.mpr ⟨d, (mem_feasibleSlacks_iff mul hs d epsilon).mpr
      ⟨⟨heps, (lt_min_iff.mp hsmall).2.le⟩, hd⟩⟩
  have hsub : epsilon ∈ Metric.ball (0 : ℝ) rho := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg heps] using (lt_min_iff.mp hsmall).1
  exact hball hsub hbad

end

end ComposableWitnessGeometry.RelaxationPlateau

#print axioms ComposableWitnessGeometry.RelaxationPlateau.relaxedJointDimension_plateau
