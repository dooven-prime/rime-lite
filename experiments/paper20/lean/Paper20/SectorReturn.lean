import Paper20.RubikS1Isolation
import Paper20.DistanceTwoActivity

/-!
# Sector-return span, depth-space monotonicity, and the Rubik active-depth profile

A nonzero return combination `∑ a_g Q_i R_g Q_i = c Q_i` with `c ≠ 0` extends every
nonzero routed product ending at `i`. For the canonical Rubik realization the six
half-turns supply this return on every sector, so activity is upward closed in depth.
Together with the minimum-depth census this determines `C_d(i,j)` for all 81 ordered
pairs and all finite depths.

The argument uses the original representation operators `ρ(g)`. It does not apply to
the Paper VII anti-Hermitian generators, whose six half-turns vanish.
-/

namespace Paper20
open Matrix Module RubikSpectralCert Paper2 Paper3
open scoped BigOperators

/-! ### General sector-return span -/

/-- A finite family of transports returns a nonzero multiple of the target projector. -/
def sectorReturnSpan {ι γ : Type*} [Fintype ι] [DecidableEq ι] [Fintype γ]
    (Qi : Matrix ι ι ℂ) (R : γ → Matrix ι ι ℂ) : Prop :=
  ∃ (a : γ → ℂ) (c : ℂ),
    c ≠ 0 ∧ ∑ g : γ, a g • (Qi * R g * Qi) = c • Qi

/-- If the target sector admits a return span, every nonzero routed product ending
there extends by at least one further transport. -/
theorem routed_nonzero_exists_extension {ι γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype γ] {Qi : Matrix ι ι ℂ} {R : γ → Matrix ι ι ℂ} {T : Matrix ι ι ℂ}
    (hspan : sectorReturnSpan Qi R) (hproj : Qi * T = T) (hne : T ≠ 0) :
    ∃ g : γ, Qi * R g * Qi * T ≠ 0 := by
  obtain ⟨a, c, hc, hsum⟩ := hspan
  by_contra hnone
  push Not at hnone
  have hterms : ∑ g : γ, a g • (Qi * R g * Qi * T) = 0 :=
    Finset.sum_eq_zero fun g _ => by rw [hnone g, smul_zero]
  have hmul :
      (∑ g : γ, a g • (Qi * R g * Qi)) * T =
        ∑ g : γ, a g • (Qi * R g * Qi * T) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
  have hzero : c • T = 0 := by
    calc
      c • T = (c • Qi) * T := by rw [Matrix.smul_mul, hproj]
      _ = (∑ g : γ, a g • (Qi * R g * Qi)) * T := by rw [hsum]
      _ = 0 := by rw [hmul, hterms]
  exact hne ((smul_eq_zero.mp hzero).resolve_left hc)

/-! ### Rubik routed products and depth spaces -/

/-- A labelled Rubik routed product of depth `d` from source `j` to target `i`. -/
def IsRubikRouted : ℕ → Fin 9 → Fin 9 → Matrix ι ι ℂ → Prop
  | 0, i, j, T => T = Q i * Q j
  | n + 1, i, j, T =>
      ∃ (g0 : Fin 18) (steps : List (Fin 18 × Fin 9)),
        steps.length = n ∧
          T = routedComposition (Q i) (Q j) (rho g0)
            (steps.map fun p => (rho p.1, Q p.2))

/-- Depth-`d` routed composition space for the canonical Rubik sectorization. -/
noncomputable def depthSpace (d : ℕ) (i j : Fin 9) : Submodule ℂ (Matrix ι ι ℂ) :=
  Submodule.span ℂ {T | IsRubikRouted d i j T}

theorem isRubikRouted_left {d : ℕ} {i j : Fin 9} {T : Matrix ι ι ℂ}
    (h : IsRubikRouted d i j T) : Q i * T = T := by
  cases d with
  | zero =>
      simp only [IsRubikRouted] at h
      subst h
      rw [← Matrix.mul_assoc, Q_mul_self]
  | succ n =>
      obtain ⟨g0, steps, _, rfl⟩ := h
      simp only [routedComposition, ← Matrix.mul_assoc, Q_mul_self]

theorem routedComposition_map (i j : Fin 9) (g0 : Fin 18)
    (steps : List (Fin 18 × Fin 9)) :
    routedComposition (Q i) (Q j) (rho g0) (steps.map fun p => (rho p.1, Q p.2)) =
      Q i * (steps.map fun p => rho p.1 * Q p.2).prod * rho g0 * Q j := by
  simp only [routedComposition]
  rw [List.map_map]
  rfl

theorem extend_zero_diag (i : Fin 9) (g : Fin 18) :
    IsRubikRouted 1 i i (Q i * rho g * Q i) := by
  refine ⟨g, [], rfl, ?_⟩
  simp [routedComposition]

theorem mul_return_diag (i : Fin 9) (g : Fin 18) :
    Q i * rho g * Q i * (Q i * Q i) = Q i * rho g * Q i := by
  simp only [Q_mul_self, Matrix.mul_assoc]

theorem extend_succ {n : ℕ} {i j : Fin 9} {T : Matrix ι ι ℂ} {g : Fin 18}
    (h : IsRubikRouted (n + 1) i j T) :
    IsRubikRouted (n + 2) i j (Q i * rho g * Q i * T) := by
  obtain ⟨g0, steps, hlen, rfl⟩ := h
  refine ⟨g0, (g, i) :: steps, by simp [hlen], ?_⟩
  rw [routedComposition_map, routedComposition_map]
  simp only [List.map_cons, List.prod_cons]
  calc
    Q i * rho g * Q i *
        (Q i * (steps.map fun p => rho p.1 * Q p.2).prod * rho g0 * Q j)
        = Q i * rho g * (Q i * Q i) *
            (steps.map fun p => rho p.1 * Q p.2).prod * rho g0 * Q j := by
          simp only [Matrix.mul_assoc]
    _ = Q i * rho g * Q i *
          (steps.map fun p => rho p.1 * Q p.2).prod * rho g0 * Q j := by
          rw [Q_mul_self]
    _ = Q i * (rho g * Q i *
          (steps.map fun p => rho p.1 * Q p.2).prod) * rho g0 * Q j := by
          simp only [Matrix.mul_assoc]

theorem extend_mem_depthSpace {d : ℕ} {i j : Fin 9} {T : Matrix ι ι ℂ}
    (h : IsRubikRouted d i j T) (g : Fin 18) :
    Q i * rho g * Q i * T ∈ depthSpace (d + 1) i j := by
  cases d with
  | zero =>
      simp only [IsRubikRouted] at h
      subst h
      by_cases hij : i = j
      · subst hij
        rw [mul_return_diag]
        exact Submodule.subset_span (extend_zero_diag i g)
      · have hz : Q i * Q j = 0 := Q_mul_ne hij
        simp [hz]
  | succ n =>
      exact Submodule.subset_span (extend_succ h)

/-- Sector-return span makes the Rubik depth spaces monotone. -/
theorem depthSpace_mono_of_sectorReturnSpan (i j : Fin 9) (d : ℕ)
    (hspan : sectorReturnSpan (Q i) rho) :
    depthSpace d i j ≤ depthSpace (d + 1) i j := by
  refine Submodule.span_le.mpr ?_
  intro T hT
  obtain ⟨a, c, hc, hsum⟩ := hspan
  have hproj : Q i * T = T := isRubikRouted_left hT
  have hcomb :
      T = c⁻¹ • ∑ g : Fin 18, a g • (Q i * rho g * Q i * T) := by
    have hmul :
        (∑ g : Fin 18, a g • (Q i * rho g * Q i)) * T =
          ∑ g : Fin 18, a g • (Q i * rho g * Q i * T) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    have hscale : c • T = ∑ g : Fin 18, a g • (Q i * rho g * Q i * T) := by
      calc
        c • T = (c • Q i) * T := by rw [Matrix.smul_mul, hproj]
        _ = (∑ g : Fin 18, a g • (Q i * rho g * Q i)) * T := by rw [hsum]
        _ = ∑ g : Fin 18, a g • (Q i * rho g * Q i * T) := hmul
    calc
      T = c⁻¹ • (c • T) := by
            rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = c⁻¹ • ∑ g : Fin 18, a g • (Q i * rho g * Q i * T) := by rw [hscale]
  rw [hcomb]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun g _ => ?_)
  exact Submodule.smul_mem _ _ (extend_mem_depthSpace hT g)

/-! ### Half-turn returns on the nine Rubik sectors -/

theorem p9H_ne_zero (s : Fin 9) : (p9 s).2 ≠ 0 := by
  fin_cases s <;> simp [p9]

theorem halfG_sum_rho : ∑ g ∈ halfG, rho g = (6 : ℂ) • HT := by
  simp [HT, smul_smul]

/-- The six half-turns return `6 η_i Q_i` on sector `i`. -/
theorem rubik_halfTurn_return_sum (i : Fin 9) :
    ∑ g ∈ halfG, Q i * rho g * Q i = ((6 : ℂ) * (p9 i).2) • Q i := by
  have hsum :
      ∑ g ∈ halfG, Q i * rho g * Q i = Q i * (∑ g ∈ halfG, rho g) * Q i := by
    simp only [Finset.mul_sum, Finset.sum_mul]
  rw [hsum, halfG_sum_rho, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, HT_mul_Q,
    Matrix.mul_smul, Q_mul_self, smul_smul]

theorem rubik_sectorReturnSpan (i : Fin 9) : sectorReturnSpan (Q i) rho := by
  refine ⟨fun g => if g ∈ halfG then (1 : ℂ) else 0, (6 : ℂ) * (p9 i).2, ?_, ?_⟩
  · exact mul_ne_zero (by norm_num) (p9H_ne_zero i)
  · have hite :
        ∑ g : Fin 18, (if g ∈ halfG then (1 : ℂ) else 0) • (Q i * rho g * Q i) =
          ∑ g ∈ halfG, Q i * rho g * Q i := by
      rw [← Finset.sum_subset (Finset.subset_univ halfG)]
      · refine Finset.sum_congr rfl fun g hg => ?_
        simp [hg]
      · intro g _ hg
        simp [hg]
    rw [hite, rubik_halfTurn_return_sum]

theorem rubik_depthSpace_mono (i j : Fin 9) (d : ℕ) :
    depthSpace d i j ≤ depthSpace (d + 1) i j :=
  depthSpace_mono_of_sectorReturnSpan i j d (rubik_sectorReturnSpan i)

/-! ### Minimum active depth and the complete profile -/

/-- The fourteen ordered overlapping distance-two pairs, source-first and 0-indexed. -/
def isActiveDistanceTwo (j i : Fin 9) : Bool :=
  (j == 2 && i == 1) || (j == 6 && i == 1) || (j == 1 && i == 2) || (j == 3 && i == 2) ||
    (j == 4 && i == 2) || (j == 2 && i == 3) || (j == 6 && i == 3) || (j == 2 && i == 4) ||
    (j == 6 && i == 4) || (j == 1 && i == 6) || (j == 3 && i == 6) || (j == 4 && i == 6) ||
    (j == 7 && i == 6) || (j == 6 && i == 7)

/-- Minimum active depth, or `none` for an all-depth zero pair. -/
def hatMinDepth (j i : Fin 9) : Option ℕ :=
  if i = j then some 0
  else if adjCanon j i then some 1
  else if isActiveDistanceTwo j i then some 2
  else none

def hatNoneB (j i : Fin 9) : Bool :=
  !(decide (i = j)) && !adjCanon j i && !isActiveDistanceTwo j i

def activeByMinB (d : ℕ) (j i : Fin 9) : Bool :=
  match hatMinDepth j i with
  | some m => decide (m ≤ d)
  | none => false

def ActiveAt (d : ℕ) (j i : Fin 9) : Prop :=
  ∃ T : Matrix ι ι ℂ, IsRubikRouted d i j T ∧ T ≠ 0

theorem hatNoneB_iff (j i : Fin 9) : hatNoneB j i = true ↔ hatMinDepth j i = none := by
  unfold hatNoneB hatMinDepth
  by_cases hij : i = j <;> by_cases hadj : adjCanon j i = true <;>
    by_cases htwo : isActiveDistanceTwo j i = true <;> simp [hij, hadj, htwo]

theorem adjCanon_ne {j i : Fin 9} (h : adjCanon j i = true) : i ≠ j := by
  intro hij
  subst hij
  have hdiag : adjCanon i i = false := by revert i; decide
  simp [hdiag] at h

theorem direct_witness {j i : Fin 9} (h : adjCanon j i = true) :
    ∃ g : Fin 18, Q i * rho g * Q j ≠ 0 := by
  have hedge : DirectEdge j i := by
    rw [directEdge_iff_anyBlockEdge, anyBlockEdge_symm_canonical]
    simpa [adjCanon] using h
  exact hedge.2

theorem one_step_zero_of_not_adj {j i : Fin 9} (hne : i ≠ j)
    (h : adjCanon j i = false) (g : Fin 18) : Q i * rho g * Q j = 0 := by
  by_contra hne0
  have hedge : DirectEdge j i := ⟨hne.symm, g, hne0⟩
  have hadj : adjCanon j i = true := by
    have := (directEdge_iff_anyBlockEdge j i).mp hedge
    rwa [anyBlockEdge_symm_canonical] at this
  simp [h] at hadj

theorem isActiveDistanceTwo_iff (j i : Fin 9) :
    isActiveDistanceTwo j i = true ↔
      (j = 2 ∧ i = 1) ∨ (j = 6 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 3 ∧ i = 2) ∨
        (j = 4 ∧ i = 2) ∨ (j = 2 ∧ i = 3) ∨ (j = 6 ∧ i = 3) ∨ (j = 2 ∧ i = 4) ∨
        (j = 6 ∧ i = 4) ∨ (j = 1 ∧ i = 6) ∨ (j = 3 ∧ i = 6) ∨ (j = 4 ∧ i = 6) ∨
        (j = 7 ∧ i = 6) ∨ (j = 6 ∧ i = 7) := by
  revert j i
  decide

theorem activeDistanceTwo_witness {j i : Fin 9}
    (h : isActiveDistanceTwo j i = true) :
    ∃ (g1 g2 : Fin 18) (k : Fin 9), Q i * rho g2 * Q k * rho g1 * Q j ≠ 0 := by
  rcases (isActiveDistanceTwo_iff j i).mp h with
    hji | hji | hji | hji | hji | hji | hji | hji | hji | hji | hji | hji | hji | hji
  · rw [hji.1, hji.2]
    exact ⟨7, 0, 5, route_S3_to_S2_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 5, route_S7_to_S2_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 5, route_S2_to_S3_active⟩
  · rw [hji.1, hji.2]
    exact ⟨6, 0, 5, route_S4_to_S3_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 5, route_S5_to_S3_active⟩
  · rw [hji.1, hji.2]
    exact ⟨7, 0, 5, route_S3_to_S4_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 5, route_S7_to_S4_active⟩
  · rw [hji.1, hji.2]
    exact ⟨7, 0, 5, route_S3_to_S5_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 5, route_S7_to_S5_active⟩
  · rw [hji.1, hji.2]
    exact ⟨6, 0, 5, route_S2_to_S7_active⟩
  · rw [hji.1, hji.2]
    exact ⟨6, 0, 5, route_S4_to_S7_active⟩
  · rw [hji.1, hji.2]
    exact ⟨6, 0, 5, route_S5_to_S7_active⟩
  · rw [hji.1, hji.2]
    exact ⟨12, 0, 8, route_S8_to_S7_active⟩
  · rw [hji.1, hji.2]
    exact ⟨6, 0, 8, route_S7_to_S8_active⟩

theorem hatNone_class :
    ∀ s t : Fin 9,
      hatNoneB s t = true →
        disjointB s t = true ∨ (s, t) ∈ auditedTwelvePairs := by
  set_option maxHeartbeats 2000000 in
  decide +kernel

theorem hatMinDepth_none_null {j i : Fin 9} (h : hatMinDepth j i = none) :
    DisjointBlockSupport PiB (Q j) (Q i) ∨ (j, i) ∈ auditedTwelvePairs := by
  have hnone : hatNoneB j i = true := (hatNoneB_iff j i).mpr h
  rcases hatNone_class j i hnone with hdisj | h12
  · exact Or.inl ((disjointB_iff j i).mp hdisj)
  · exact Or.inr h12

theorem inactive_all_depth_zero {j i : Fin 9} (h : hatMinDepth j i = none) (d : ℕ) :
    ¬ ActiveAt d j i := by
  intro ⟨T, hT, hne⟩
  have hnull := all_38_null_pairs_all_depth_zero j i (hatMinDepth_none_null h)
  cases d with
  | zero =>
      simp only [IsRubikRouted] at hT
      exact hne (hT.trans hnull.1)
  | succ n =>
      obtain ⟨g0, steps, _, rfl⟩ := hT
      exact hne (hnull.2 g0 steps)

theorem two_step_routed (i j : Fin 9) (g1 g2 : Fin 18) (k : Fin 9) :
    IsRubikRouted 2 i j (Q i * rho g2 * Q k * rho g1 * Q j) := by
  refine ⟨g1, [(g2, k)], rfl, ?_⟩
  simp [routedComposition, Matrix.mul_assoc]

theorem active_at_min {j i : Fin 9} {m : ℕ} (h : hatMinDepth j i = some m) :
    ActiveAt m j i := by
  by_cases hij : i = j
  · subst hij
    have hm : m = 0 := by
      simp [hatMinDepth] at h
      exact h.symm
    subst hm
    refine ⟨Q i * Q i, ?_, ?_⟩
    · simp [IsRubikRouted]
    · simpa [Q_mul_self] using Q_ne_zero i
  · by_cases hadj : adjCanon j i = true
    · have hm : m = 1 := by
        simp [hatMinDepth, hij, hadj] at h
        exact h.symm
      subst hm
      obtain ⟨g, hg⟩ := direct_witness hadj
      refine ⟨Q i * rho g * Q j, ⟨g, [], rfl, ?_⟩, hg⟩
      simp [routedComposition]
    · have hadjF : adjCanon j i = false := Bool.eq_false_iff.mpr hadj
      have htwo : isActiveDistanceTwo j i = true := by
        cases htwo : isActiveDistanceTwo j i
        · simp [hatMinDepth, hij, hadjF, htwo] at h
        · rfl
      have hm : m = 2 := by
        simp [hatMinDepth, hij, hadjF, htwo] at h
        exact h.symm
      subst hm
      obtain ⟨g1, g2, k, hg⟩ := activeDistanceTwo_witness htwo
      exact ⟨_, two_step_routed i j g1 g2 k, hg⟩

theorem active_extend {d : ℕ} {j i : Fin 9} (h : ActiveAt d j i) :
    ActiveAt (d + 1) j i := by
  obtain ⟨T, hT, hne⟩ := h
  obtain ⟨g, hg⟩ :=
    routed_nonzero_exists_extension (rubik_sectorReturnSpan i) (isRubikRouted_left hT) hne
  refine ⟨Q i * rho g * Q i * T, ?_, hg⟩
  cases d with
  | zero =>
      simp only [IsRubikRouted] at hT
      subst hT
      by_cases hij : i = j
      · subst hij
        rw [mul_return_diag]
        exact extend_zero_diag i g
      · have hz : Q i * Q j = 0 := Q_mul_ne hij
        exact (hne (by simp [hz])).elim
  | succ n =>
      exact extend_succ hT

theorem active_of_min_le {d m : ℕ} {j i : Fin 9}
    (hmin : hatMinDepth j i = some m) (hle : m ≤ d) : ActiveAt d j i := by
  have hbase := active_at_min hmin
  induction d, hle using Nat.le_induction with
  | base => exact hbase
  | succ d _ ih => exact active_extend ih

theorem hatMinDepth_some_cases {j i : Fin 9} {m : ℕ}
    (h : hatMinDepth j i = some m) : m = 0 ∨ m = 1 ∨ m = 2 := by
  unfold hatMinDepth at h
  split_ifs at h <;> simp_all

theorem not_active_below_min {d m : ℕ} {j i : Fin 9}
    (hmin : hatMinDepth j i = some m) (hlt : d < m) : ¬ ActiveAt d j i := by
  by_cases hij : i = j
  · subst hij
    have hm : m = 0 := by
      simp [hatMinDepth] at hmin
      exact hmin.symm
    subst hm
    exact (Nat.not_lt_zero d hlt).elim
  · by_cases hadj : adjCanon j i = true
    · have hm : m = 1 := by
        simp [hatMinDepth, hij, hadj] at hmin
        exact hmin.symm
      subst hm
      have hd0 : d = 0 := Nat.lt_one_iff.mp hlt
      subst hd0
      intro ⟨T, hT, hne⟩
      simp only [IsRubikRouted] at hT
      exact hne (hT.trans (Q_mul_ne hij))
    · have hadjF : adjCanon j i = false := Bool.eq_false_iff.mpr hadj
      have htwo : isActiveDistanceTwo j i = true := by
        cases htwo : isActiveDistanceTwo j i
        · simp [hatMinDepth, hij, hadjF, htwo] at hmin
        · rfl
      have hm : m = 2 := by
        simp [hatMinDepth, hij, hadjF, htwo] at hmin
        exact hmin.symm
      subst hm
      have hd : d = 0 ∨ d = 1 := by
        have : d < 2 := hlt
        omega
      intro ⟨T, hT, hneT⟩
      rcases hd with hd0 | hd1
      · subst hd0
        simp only [IsRubikRouted] at hT
        exact hneT (hT.trans (Q_mul_ne hij))
      · subst hd1
        obtain ⟨g, steps, hlen, rfl⟩ := hT
        have hnil : steps = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        simp [routedComposition] at hneT
        exact hneT (one_step_zero_of_not_adj hij hadjF g)

theorem depthSpace_ne_bot_iff_activeAt (d : ℕ) (j i : Fin 9) :
    depthSpace d i j ≠ ⊥ ↔ ActiveAt d j i := by
  constructor
  · intro hne
    by_contra hnone
    have hzero : ∀ T, IsRubikRouted d i j T → T = 0 := by
      intro T hT
      by_contra hTne
      exact hnone ⟨T, hT, hTne⟩
    have hbot : depthSpace d i j = ⊥ := by
      refine le_antisymm ?_ bot_le
      refine Submodule.span_le.mpr ?_
      intro T hT
      simp [hzero T hT]
    exact hne hbot
  · intro ⟨T, hT, hne⟩ hbot
    have hmem : T ∈ depthSpace d i j := Submodule.subset_span hT
    rw [hbot] at hmem
    exact hne (by simpa using hmem)

/-- Complete Rubik depth profile: a pair is active at depth `d` exactly when
`d` is at least its minimum active depth. -/
theorem rubik_active_depth_profile (d : ℕ) (j i : Fin 9) :
    depthSpace d i j ≠ ⊥ ↔
      match hatMinDepth j i with
      | some m => m ≤ d
      | none => False := by
  rw [depthSpace_ne_bot_iff_activeAt]
  cases hmin : hatMinDepth j i with
  | none =>
      simp [inactive_all_depth_zero hmin d]
  | some m =>
      constructor
      · intro hact
        by_contra hlt
        exact not_active_below_min hmin (Nat.lt_of_not_ge hlt) hact
      · intro hle
        exact active_of_min_le hmin hle

theorem hatMinDepth_counts :
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => hatMinDepth p.1 p.2 = some 0).card =
      9 ∧
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => hatMinDepth p.1 p.2 = some 1).card =
      20 ∧
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => hatMinDepth p.1 p.2 = some 2).card =
      14 ∧
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p => hatMinDepth p.1 p.2 = none).card =
      38 := by
  decide +kernel

theorem activeByMinB_iff (d : ℕ) (j i : Fin 9) :
    activeByMinB d j i = true ↔
      match hatMinDepth j i with
      | some m => m ≤ d
      | none => False := by
  unfold activeByMinB
  cases hatMinDepth j i <;> simp

/-- Exact active-pair counts: `9` at depth 0, `29` at depth 1, and `43` thereafter. -/
theorem rubik_active_pair_count (d : ℕ) :
    ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
        activeByMinB d p.1 p.2 = true).card =
      if d = 0 then 9 else if d = 1 then 29 else 43 := by
  obtain ⟨h0, h1, h2, hnone⟩ := hatMinDepth_counts
  by_cases hd0 : d = 0
  · subst hd0
    have hset :
        ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
            activeByMinB 0 p.1 p.2 = true) =
          ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
            hatMinDepth p.1 p.2 = some 0) := by
      ext p
      constructor
      · intro hp
        have hact : activeByMinB 0 p.1 p.2 = true := (Finset.mem_filter.mp hp).2
        cases hmin : hatMinDepth p.1 p.2 with
        | none =>
            simp [activeByMinB, hmin] at hact
        | some m =>
            have hm : m ≤ 0 := by
              simpa [activeByMinB, hmin] using hact
            have : m = 0 := Nat.eq_zero_of_le_zero hm
            simp [this, hmin]
      · intro hp
        have hmin : hatMinDepth p.1 p.2 = some 0 := (Finset.mem_filter.mp hp).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activeByMinB, hmin]⟩
    simp [hset, h0]
  · by_cases hd1 : d = 1
    · subst hd1
      have hset :
          ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              activeByMinB 1 p.1 p.2 = true) =
            ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              hatMinDepth p.1 p.2 = some 0) ∪
              ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
                hatMinDepth p.1 p.2 = some 1) := by
        ext p
        constructor
        · intro hp
          have hact : activeByMinB 1 p.1 p.2 = true := (Finset.mem_filter.mp hp).2
          cases hmin : hatMinDepth p.1 p.2 with
          | none =>
              simp [activeByMinB, hmin] at hact
          | some m =>
              have hmle : m ≤ 1 := by
                simpa [activeByMinB, hmin] using hact
              have hm : m = 0 ∨ m = 1 := by omega
              rcases hm with rfl | rfl <;> simp [hmin]
        · intro hp
          rcases Finset.mem_union.mp hp with hp0 | hp1
          · have hmin : hatMinDepth p.1 p.2 = some 0 := (Finset.mem_filter.mp hp0).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activeByMinB, hmin]⟩
          · have hmin : hatMinDepth p.1 p.2 = some 1 := (Finset.mem_filter.mp hp1).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activeByMinB, hmin]⟩
      have hdisj :
          Disjoint
            ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              hatMinDepth p.1 p.2 = some 0)
            ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              hatMinDepth p.1 p.2 = some 1) := by
        refine Finset.disjoint_left.mpr ?_
        intro p hp0 hp1
        simp only [Finset.mem_filter] at hp0 hp1
        simp [hp0.2] at hp1
      simp [hd0, hset, Finset.card_union_of_disjoint hdisj, h0, h1]
    · have hdge : 2 ≤ d := by omega
      have hset :
          ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              activeByMinB d p.1 p.2 = true) =
            ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              hatMinDepth p.1 p.2 ≠ none) := by
        ext p
        constructor
        · intro hp
          have hact : activeByMinB d p.1 p.2 = true := (Finset.mem_filter.mp hp).2
          cases hmin : hatMinDepth p.1 p.2 with
          | none =>
              simp [activeByMinB, hmin] at hact
          | some m =>
              simp [hmin]
        · intro hp
          have hne : hatMinDepth p.1 p.2 ≠ none := (Finset.mem_filter.mp hp).2
          cases hmin : hatMinDepth p.1 p.2 with
          | none =>
              exact (hne hmin).elim
          | some m =>
              have hm : m = 0 ∨ m = 1 ∨ m = 2 := hatMinDepth_some_cases hmin
              have hmle : m ≤ d := by
                rcases hm with rfl | rfl | rfl <;> omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [activeByMinB, hmin, hmle]⟩
      have hcard :
          ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
              hatMinDepth p.1 p.2 ≠ none).card = 43 := by
        have hsplit :=
          Finset.card_filter_add_card_filter_not
            (s := (Finset.univ : Finset (Fin 9 × Fin 9)))
            (fun p => hatMinDepth p.1 p.2 = none)
        have huniv : (Finset.univ : Finset (Fin 9 × Fin 9)).card = 81 := by decide
        have hneg :
            ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
                ¬ hatMinDepth p.1 p.2 = none) =
              ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
                hatMinDepth p.1 p.2 ≠ none) := by
          ext p
          simp
        have hsum :
            38 +
                ((Finset.univ : Finset (Fin 9 × Fin 9)).filter fun p =>
                    hatMinDepth p.1 p.2 ≠ none).card =
              81 := by
          rw [← hneg, ← hnone, ← huniv]
          exact hsplit
        omega
      simp [hd0, hd1, hset, hcard]

end Paper20
