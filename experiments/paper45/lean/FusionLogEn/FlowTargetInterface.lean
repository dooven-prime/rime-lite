import FusionLogEn.TheoremAFinWords

/-! # A target-carrying interface for the normalized-flow schedule

`FlowTarget` records an actual endpoint placement together with its named
packet forest. The root sites carry the endpoint phase, while `gapD` exposes
the target gap vector used by the flow balance. The theorem below connects
that data to the already verified `finRides` execution schedule.

The gap-balance interface generates a real schedule. With an occupied anchor
at site zero, each ride also satisfies `LegOk` and the schedule gets the full
aggregate p-count budget. `TargetPhaseAlignment.lean` closes literal endpoint
equality by tracking named-port displacement and aligning one zero-flow packet.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- A concrete endpoint placement represented by its ordered named packets,
their source intervals, physical root sites, and cyclic gaps. -/
structure FlowTarget (n sRank : ℕ) [NeZero n] where
  placement : Placement n (Finset (ZMod n))
  forest : FlowForest n sRank
  realizes : RealizesFlowForest placement forest
  portsDistinct : forest.PortsDistinct
  gapsMatchPorts : forest.GapsMatchPorts

/-- The endpoint's recorded physical phase at one named-packet index. -/
def FlowTarget.phase (target : FlowTarget n sRank) (i : ℕ) (hi : i < sRank) : ZMod n :=
  target.forest.portAt i hi

/-- The target gap data is read from the same named cyclic forest as its phase. -/
def FlowTarget.targetGap (target : FlowTarget n sRank) (i : ℕ) : ℕ :=
  target.forest.gapD i

/-- Equality of the named source packets, expressed by their source intervals
and sizes. Physical roots and gaps are allowed to differ. -/
def FlowForest.SameNamedPackets (source target : FlowForest n sRank) : Prop :=
  source.sizes = target.sizes ∧ source.starts = target.starts

/-- Normalized-flow balance against a concrete target forest. -/
def FlowTarget.BalancedFrom (target : FlowTarget n sRank)
    (source : FlowForest n sRank) (φ : NormalizedFlows n sRank) (b : ℕ) : Prop :=
  φ.flowD (b % sRank) = 0 ∧
    ∀ m, m + 2 ≤ sRank →
      target.targetGap ((b + m + 1) % sRank) +
          φ.flowD ((b + m + 1) % sRank) =
        source.gapD ((b + m + 1) % sRank) +
          φ.flowD ((b + m) % sRank)

/-- Target-coupled schedule generation. `target` supplies the actual named
endpoint, including its physical phase and gap vector. The route remains a
real sequence of gap rides, and its pull/length premises are passed to the
existing budget theorem without replacing the endpoint by an abstract vector.

`samePackets` records that the source and target forests name the same packet
family. Endpoint equality and the per-ride `LegOk` proof are intentionally not
claimed here. -/
theorem gapRideStepsValid_toFlowTarget (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (source : FlowForest n sRank) (target : FlowTarget n sRank)
    (_samePackets : source.SameNamedPackets target.forest)
    (hR : RealizesFlowForest s.placed source)
    (hD : source.PortsDistinct) (hM : source.GapsMatchPorts)
    (φ : NormalizedFlows n sRank) (b : ℕ)
    (hBalance : target.BalancedFrom source φ b)
    (hfn : ∀ j, φ.flowD j < n) :
    ∃ steps : List (GapRideStep n),
      GapRideStepsValid F s steps ∧ steps.length ≤ sRank - 1 ∧
        (∀ σ ∈ steps, σ.f ≤ n - sRank) ∧
        (∀ σ ∈ steps, ∃ j < sRank, σ.f = φ.flowD j) ∧
        source.SameNamedPackets target.forest := by
  obtain ⟨steps, hsteps, hlen, hmem⟩ :=
    gapRideStepsValid_finRides hn hs2 F s source hR hD hM b φ.flowD
      target.targetGap hBalance.1 hfn hBalance.2
  have hpull : ∀ σ ∈ steps, σ.f ≤ n - sRank := by
    intro σ hσ
    obtain ⟨j, _, hj⟩ := hmem σ hσ
    rw [hj]
    exact φ.flowD_le j
  exact ⟨steps, hsteps, hlen, hpull, hmem, _samePackets⟩

/-- The target-gap schedule inherits a complete finish budget when its source
has an occupied anchor at site zero. Each valid ride preserves that anchor,
which forces every approach-plus-slide leg to use at most `n - 1` rotations. -/
theorem gapRideStepsValid_toFlowTarget_budgeted (hn : 2 ≤ n) (hs2 : 2 ≤ sRank)
    (hsn : sRank ≤ n)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (source : FlowForest n sRank) (target : FlowTarget n sRank)
    (samePackets : source.SameNamedPackets target.forest)
    (hR : RealizesFlowForest s.placed source)
    (hD : source.PortsDistinct) (hM : source.GapsMatchPorts)
    (φ : NormalizedFlows n sRank) (b : ℕ)
    (hBalance : target.BalancedFrom source φ b)
    (hfn : ∀ j, φ.flowD j < n)
    (hzero : s.placed 0 ≠ none)
    (finalRot : ℕ) (hfin : finalRot ≤ n - 1) :
    ∃ steps : List (GapRideStep n),
      GapRideStepsValid F s steps ∧ steps.length ≤ sRank - 1 ∧
        (∀ σ ∈ steps, σ.f ≤ n - sRank) ∧
        (∀ σ ∈ steps, ∃ j < sRank, σ.f = φ.flowD j) ∧
        source.SameNamedPackets target.forest ∧
        FlowFinishBudget n sRank
          ⟨(steps.map GapRideStep.toSpec).map OpenRideSpec.toRide, finalRot⟩ ∧
        (⟨(steps.map GapRideStep.toSpec).map OpenRideSpec.toRide, finalRot⟩ :
          FlowFinishSchedule n).pCount ≤ sRank * (n - 1) := by
  obtain ⟨steps, hsteps, hlen, hpull, hmem, hsame⟩ :=
    gapRideStepsValid_toFlowTarget hn hs2 F s source target samePackets hR hD hM
      φ b hBalance hfn
  have hlegs : ∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk σ :=
    hsteps.legs_of_zero_occupied hn hzero
  let specs := steps.map GapRideStep.toSpec
  let schedule : FlowFinishSchedule n := ⟨specs.map OpenRideSpec.toRide, finalRot⟩
  have hbudget : FlowFinishBudget n sRank schedule :=
    finishSchedule_of_specs_budget n sRank source.hs hsn specs finalRot
      (by simpa [specs] using hlen)
      (by simpa [specs] using hlegs)
      (by
        intro f hf
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp (by simpa [specs] using hf)
        exact hpull σ hσ)
      hfin
  have hpcount : schedule.pCount ≤ sRank * (n - 1) :=
    flowFinishSchedule_pCount_le_budget sRank schedule hbudget
  exact ⟨steps, hsteps, hlen, hpull, hmem, hsame, hbudget, hpcount⟩

/-- The phase field records an actual site of the circle. -/
theorem FlowTarget.phase_site_lt (target : FlowTarget n sRank)
    (i : ℕ) (hi : i < sRank) :
    (target.phase i hi).val < n :=
  ZMod.val_lt _

/-- A total p-letter ledger is sufficient for the finish-length bound. It is
weaker than bounding every ride separately by `n - 1`, and is the appropriate
interface when target geometry allows one long leg to be offset by shorter
remaining legs. -/
theorem flowFinishSchedule_length_le_of_aggregate_pBudget
    (s : ℕ) (σ : FlowFinishSchedule n)
    (hp : σ.pCount ≤ s * (n - 1))
    (hd : σ.dCount ≤ (s - 1) * (n - s)) :
    σ.word.length ≤ s * (n - 1) + (s - 1) * (n - s) := by
  rw [σ.length_eq]
  omega

/-! ## A target-realized control for pointwise `LegOk`

The following rank-two example is a counterexample to deriving the current
pointwise `LegOk` premise from target placement, named-packet agreement, and
flow balance alone. The generated ride is a valid real execution and reaches
the stated endpoint, but its rotation-plus-slide p-count is one full turn.
-/

def legOkControlSource : Placement 6 (Finset (ZMod 6)) := fun q =>
  if q = 5 then some (cyclicInterval (5 : ZMod 6) 3)
  else if q = 2 then some (cyclicInterval (2 : ZMod 6) 3) else none

def legOkControlTarget : Placement 6 (Finset (ZMod 6)) := fun q =>
  if q = 5 then some (cyclicInterval (5 : ZMod 6) 3)
  else if q = 0 then some (cyclicInterval (2 : ZMod 6) 3) else none

def legOkControlSourceForest : FlowForest 6 2 where
  ports := [5, 2]
  sizes := [3, 3]
  starts := [5, 2]
  gaps := [2, 2]
  hlenP := by decide
  hlenS := by decide
  hlenT := by decide
  hlenG := by decide
  hs := by omega
  hsumS := by decide
  hsumG := by decide

def legOkControlTargetForest : FlowForest 6 2 where
  ports := [5, 0]
  sizes := [3, 3]
  starts := [5, 2]
  gaps := [0, 4]
  hlenP := by decide
  hlenS := by decide
  hlenT := by decide
  hlenG := by decide
  hs := by omega
  hsumS := by decide
  hsumG := by decide

/-- The control example keeps the actual named source packets fixed while
changing only their physical root sites and endpoint gaps. -/
theorem legOkControl_sameNamedPackets :
    legOkControlSourceForest.SameNamedPackets legOkControlTargetForest := by
  constructor <;> rfl

theorem legOkControlSource_realized :
    RealizesFlowForest legOkControlSource legOkControlSourceForest := by
  constructor
  · intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · norm_num [legOkControlSource, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, legOkControlSourceForest]
    · norm_num [legOkControlSource, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, legOkControlSourceForest]; decide
  · intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        norm_num [FlowForest.gapAt, legOkControlSourceForest] at hj
        omega
      rcases hj' with rfl | rfl <;>
        (norm_num [legOkControlSource, FlowForest.portAt, FlowForest.gapAt,
          legOkControlSourceForest]; decide)
    · intro j hj
      have hj' : j = 0 ∨ j = 1 := by
        norm_num [FlowForest.gapAt, legOkControlSourceForest] at hj
        omega
      rcases hj' with rfl | rfl <;>
        (norm_num [legOkControlSource, FlowForest.portAt, FlowForest.gapAt,
          legOkControlSourceForest]; decide)

theorem legOkControlTarget_realized :
    RealizesFlowForest legOkControlTarget legOkControlTargetForest := by
  constructor
  · intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · norm_num [legOkControlTarget, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, legOkControlTargetForest]
    · norm_num [legOkControlTarget, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, legOkControlTargetForest]; decide
  · intro i hi
    have hcases : i = 0 ∨ i = 1 := by omega
    rcases hcases with rfl | rfl
    · intro j hj
      norm_num [FlowForest.gapAt, legOkControlTargetForest] at hj
    · intro j hj
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by
        norm_num [FlowForest.gapAt, legOkControlTargetForest] at hj
        omega
      rcases hj' with rfl | rfl | rfl | rfl <;>
        (norm_num [legOkControlTarget, FlowForest.portAt, FlowForest.gapAt,
          legOkControlTargetForest]; decide)

theorem legOkControlTarget_portsDistinct :
    legOkControlTargetForest.PortsDistinct := by
  intro i j hi hj hne
  have hiCases : i = 0 ∨ i = 1 := by omega
  have hjCases : j = 0 ∨ j = 1 := by omega
  rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, legOkControlTargetForest] at * <;> decide)

theorem legOkControlTarget_gapsMatch :
    legOkControlTargetForest.GapsMatchPorts := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, FlowForest.gapAt,
      legOkControlTargetForest] <;> decide)

theorem legOkControlSource_portsDistinct :
    legOkControlSourceForest.PortsDistinct := by
  intro i j hi hj hne
  have hiCases : i = 0 ∨ i = 1 := by omega
  have hjCases : j = 0 ∨ j = 1 := by omega
  rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, legOkControlSourceForest] at * <;> decide)

theorem legOkControlSource_gapsMatch :
    legOkControlSourceForest.GapsMatchPorts := by
  intro i hi
  have hcases : i = 0 ∨ i = 1 := by omega
  rcases hcases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, FlowForest.gapAt,
      legOkControlSourceForest] <;> decide)

def legOkControlTargetFlow : NormalizedFlows 6 2 where
  flows := [2, 0]
  hlen := by decide
  hzero := by
    refine ⟨1, by omega, ?_⟩
    simp
  hcap := by
    intro f hf
    simp at hf
    omega

def legOkControlTargetObject : FlowTarget 6 2 where
  placement := legOkControlTarget
  forest := legOkControlTargetForest
  realizes := legOkControlTarget_realized
  portsDistinct := legOkControlTarget_portsDistinct
  gapsMatchPorts := legOkControlTarget_gapsMatch

def legOkControlStart : Execution 6 (ZMod 6) :=
  ⟨legOkControlSource, none, []⟩

theorem legOkControlTargetFlow_balanced :
    legOkControlTargetObject.BalancedFrom legOkControlSourceForest
      legOkControlTargetFlow 1 := by
  constructor
  · norm_num [FlowTarget.BalancedFrom, NormalizedFlows.flowD,
      legOkControlTargetFlow]
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    norm_num [FlowTarget.BalancedFrom, FlowTarget.targetGap, FlowForest.gapD,
      NormalizedFlows.flowD, legOkControlTargetObject, legOkControlTargetForest,
      legOkControlSourceForest, legOkControlTargetFlow]

theorem legOkControlTargetFlow_lt_n :
    ∀ j, legOkControlTargetFlow.flowD j < 6 := by
  intro j
  have hle := legOkControlTargetFlow.flowD_le j
  omega

theorem legOkControlTarget_bridge_instantiates :
    ∃ steps : List (GapRideStep 6),
      GapRideStepsValid (∅ : Finset (ZMod 6)) legOkControlStart steps ∧
        steps.length ≤ 1 ∧
        (∀ σ ∈ steps, σ.f ≤ 6 - 2) ∧
        (∀ σ ∈ steps, ∃ j < 2, σ.f = legOkControlTargetFlow.flowD j) ∧
        legOkControlSourceForest.SameNamedPackets legOkControlTargetForest := by
  exact gapRideStepsValid_toFlowTarget (n := 6) (sRank := 2) (by omega) (by omega)
    (∅ : Finset (ZMod 6)) legOkControlStart legOkControlSourceForest
    legOkControlTargetObject legOkControl_sameNamedPackets legOkControlSource_realized
    legOkControlSource_portsDistinct legOkControlSource_gapsMatch
    legOkControlTargetFlow 1 legOkControlTargetFlow_balanced legOkControlTargetFlow_lt_n

theorem legOkControlGeneratedRide_notLegOk :
    finRides 2 1 legOkControlTargetFlow.flowD 0 (2 - 1) = [(0, 2)] ∧
      ¬ OpenRideSpec.LegOk (n := 6)
        (gapRideStepAtFF legOkControlSourceForest 0 2
          (by omega) (by omega) (by omega)).toSpec := by
  constructor
  · norm_num [finRides, NormalizedFlows.flowD, legOkControlTargetFlow]
  · norm_num [GapRideStep.toSpec, gapRideStepAtFF, OpenRideSpec.LegOk,
      OpenRideSpec.pCount, rotToPort1, FlowForest.portAt,
      legOkControlSourceForest]

theorem legOkControlGeneratedRide_valid :
    GapRideStepsValid (∅ : Finset (ZMod 6))
      (⟨legOkControlSource, none, []⟩ : Execution 6 (ZMod 6))
      [gapRideStepAtFF legOkControlSourceForest 0 2 (by omega) (by omega) (by omega)] := by
  have hgap : legOkControlSourceForest.gapD 0 = 2 := by
    norm_num [FlowForest.gapD, legOkControlSourceForest]
  have hf : 2 ≤ legOkControlSourceForest.gapAt 0 (by omega) := by
    rw [legOkControlSourceForest.gapAt_eq_gapD 0 (by omega)]
    exact le_of_eq hgap.symm
  exact gapRideStepsValid_singleFF (n := 6) (sRank := 2) (by omega)
    (∅ : Finset (ZMod 6))
    (⟨legOkControlSource, none, []⟩ : Execution 6 (ZMod 6))
    legOkControlSourceForest legOkControlSource_realized 0 2
    (by omega) (by omega) (by omega) hf

theorem legOkControlGeneratedRide_word :
    (gapRideStepAtFF legOkControlSourceForest 0 2
      (by omega) (by omega) (by omega)).toSpec.toRide.word =
        pWord 5 ++ rideWord 2 := by
  rw [gapRideStepAtFF_word]
  norm_num [rotToPort1, FlowForest.portAt, legOkControlSourceForest]

def legOkControlSchedule : FlowFinishSchedule 6 where
  rides := [⟨5, 2, by omega⟩]
  finalRot := 0

theorem legOkControlSchedule_word :
    legOkControlSchedule.word = pWord 5 ++ rideWord 2 := by
  simp [legOkControlSchedule, FlowFinishSchedule.word, FlowRide.word,
    pWord_eq_replicate]

theorem legOkControlSchedule_matchesGeneratedRide :
    legOkControlSchedule.word =
      (gapRideStepAtFF legOkControlSourceForest 0 2
        (by omega) (by omega) (by omega)).toSpec.toRide.word := by
  rw [legOkControlSchedule_word, legOkControlGeneratedRide_word]

theorem legOkControlSchedule_within_aggregate_budget :
    legOkControlSchedule.word.length ≤ 2 * (6 - 1) + (2 - 1) * (6 - 2) := by
  apply flowFinishSchedule_length_le_of_aggregate_pBudget 2 legOkControlSchedule
  · norm_num [FlowFinishSchedule.pCount, FlowRide.pCount, legOkControlSchedule]
  · norm_num [FlowFinishSchedule.dCount, FlowRide.dCount, legOkControlSchedule]

theorem legOkControlRide_reachesTarget :
    (run (∅ : Finset (ZMod 6))
      (⟨legOkControlSource, none, []⟩ : Execution 6 (ZMod 6))
      legOkControlSchedule.word).placed = legOkControlTarget := by
  rw [legOkControlSchedule_word]
  decide

/-! ## Target geometry does not by itself bound the total p-count

The next rank-two example is seed-reachable, has an aligned source forest and a
literal target placement, and satisfies the normalized target-gap balance.
Nevertheless the generated one-ride schedule needs more than `sRank * (n-1)`
`p` letters. Thus an aggregate p-budget for the canonical `finRides` schedule
must use additional phase information from the greedy prefix. -/

def aggregateControlSource : Placement 4 (Finset (ZMod 4)) := fun q =>
  if q = 2 then some (cyclicInterval (2 : ZMod 4) 1)
  else if q = 3 then some (cyclicInterval (3 : ZMod 4) 3) else none

def aggregateControlTarget : Placement 4 (Finset (ZMod 4)) := fun q =>
  if q = 3 then some (cyclicInterval (2 : ZMod 4) 1)
  else if q = 2 then some (cyclicInterval (3 : ZMod 4) 3) else none

def aggregateControlSourceForest : FlowForest 4 2 where
  ports := [2, 3]
  sizes := [1, 3]
  starts := [2, 3]
  gaps := [0, 2]
  hlenP := by decide
  hlenS := by decide
  hlenT := by decide
  hlenG := by decide
  hs := by omega
  hsumS := by decide
  hsumG := by decide

def aggregateControlTargetForest : FlowForest 4 2 where
  ports := [3, 2]
  sizes := [1, 3]
  starts := [2, 3]
  gaps := [2, 0]
  hlenP := by decide
  hlenS := by decide
  hlenT := by decide
  hlenG := by decide
  hs := by omega
  hsumS := by decide
  hsumG := by decide

theorem aggregateControlSource_realized :
    RealizesFlowForest aggregateControlSource aggregateControlSourceForest := by
  constructor
  · intro i hi
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl <;>
      norm_num [aggregateControlSource, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, aggregateControlSourceForest]
    all_goals decide
  · intro i hi
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl
    · intro j hj
      norm_num [FlowForest.gapAt, aggregateControlSourceForest] at hj
    · intro j hj
      have hjCases : j = 0 ∨ j = 1 := by
        norm_num [FlowForest.gapAt, aggregateControlSourceForest] at hj
        omega
      rcases hjCases with rfl | rfl <;>
        (norm_num [aggregateControlSource, FlowForest.portAt, FlowForest.gapAt,
          aggregateControlSourceForest]; decide)

theorem aggregateControlTarget_realized :
    RealizesFlowForest aggregateControlTarget aggregateControlTargetForest := by
  constructor
  · intro i hi
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl <;>
      norm_num [aggregateControlTarget, FlowForest.portAt, FlowForest.startAt,
        FlowForest.sizeAt, aggregateControlTargetForest]
    all_goals decide
  · intro i hi
    have hiCases : i = 0 ∨ i = 1 := by omega
    rcases hiCases with rfl | rfl
    · intro j hj
      have hjCases : j = 0 ∨ j = 1 := by
        norm_num [FlowForest.gapAt, aggregateControlTargetForest] at hj
        omega
      rcases hjCases with rfl | rfl <;>
        (norm_num [aggregateControlTarget, FlowForest.portAt, FlowForest.gapAt,
          aggregateControlTargetForest]; decide)
    · intro j hj
      norm_num [FlowForest.gapAt, aggregateControlTargetForest] at hj

theorem aggregateControlSource_portsDistinct :
    aggregateControlSourceForest.PortsDistinct := by
  intro i j hi hj hne
  have hiCases : i = 0 ∨ i = 1 := by omega
  have hjCases : j = 0 ∨ j = 1 := by omega
  rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, aggregateControlSourceForest] at * <;> decide)

theorem aggregateControlTarget_portsDistinct :
    aggregateControlTargetForest.PortsDistinct := by
  intro i j hi hj hne
  have hiCases : i = 0 ∨ i = 1 := by omega
  have hjCases : j = 0 ∨ j = 1 := by omega
  rcases hiCases with rfl | rfl <;> rcases hjCases with rfl | rfl <;>
    (norm_num [FlowForest.portAt, aggregateControlTargetForest] at * <;> decide)

theorem aggregateControlSource_gapsMatch :
    aggregateControlSourceForest.GapsMatchPorts := by
  intro i hi
  have hiCases : i = 0 ∨ i = 1 := by omega
  rcases hiCases with rfl | rfl <;>
    norm_num [FlowForest.GapsMatchPorts, FlowForest.portAt, FlowForest.gapAt,
      aggregateControlSourceForest]
  all_goals decide

theorem aggregateControlTarget_gapsMatch :
    aggregateControlTargetForest.GapsMatchPorts := by
  intro i hi
  have hiCases : i = 0 ∨ i = 1 := by omega
  rcases hiCases with rfl | rfl <;>
    norm_num [FlowForest.GapsMatchPorts, FlowForest.portAt, FlowForest.gapAt,
      aggregateControlTargetForest]
  all_goals decide

def aggregateControlTargetObject : FlowTarget 4 2 where
  placement := aggregateControlTarget
  forest := aggregateControlTargetForest
  realizes := aggregateControlTarget_realized
  portsDistinct := aggregateControlTarget_portsDistinct
  gapsMatchPorts := aggregateControlTarget_gapsMatch

def aggregateControlFlow : NormalizedFlows 4 2 where
  flows := [0, 2]
  hlen := by decide
  hzero := by exact ⟨0, by omega, by simp⟩
  hcap := by
    intro f hf
    simp at hf
    omega

theorem aggregateControlFlow_balanced :
    aggregateControlTargetObject.BalancedFrom aggregateControlSourceForest
      aggregateControlFlow 0 := by
  constructor
  · norm_num [FlowTarget.BalancedFrom, NormalizedFlows.flowD, aggregateControlFlow]
  · intro m hm
    have hm0 : m = 0 := by omega
    subst m
    norm_num [FlowTarget.BalancedFrom, FlowTarget.targetGap, FlowForest.gapD,
      NormalizedFlows.flowD, aggregateControlTargetObject,
      aggregateControlTargetForest, aggregateControlSourceForest,
      aggregateControlFlow]

theorem aggregateControlFlow_lt_n :
    ∀ j, aggregateControlFlow.flowD j < 4 := by
  intro j
  have hle := aggregateControlFlow.flowD_le j
  omega

def aggregateControlReachWord : List Letter := [.d, .p, .d, .p, .p, .p]

def aggregateControlReachableSource : Execution 4 (ZMod 4) :=
  run (∅ : Finset (ZMod 4)) (singletonExecution 4) aggregateControlReachWord

theorem aggregateControlReachableSource_eq :
    aggregateControlReachableSource.placed = aggregateControlSource := by
  decide

theorem aggregateControlSource_site_zero_empty :
    aggregateControlReachableSource.placed 0 = none := by
  rw [aggregateControlReachableSource_eq]
  unfold aggregateControlSource
  rw [if_neg (by decide : (0 : ZMod 4) ≠ 2)]
  rw [if_neg (by decide : (0 : ZMod 4) ≠ 3)]

theorem aggregateControlTarget_bridge_instantiates :
    ∃ steps : List (GapRideStep 4),
      GapRideStepsValid (∅ : Finset (ZMod 4)) aggregateControlReachableSource steps ∧
        steps.length ≤ 1 ∧
        (∀ σ ∈ steps, σ.f ≤ 4 - 2) ∧
        (∀ σ ∈ steps, ∃ j < 2, σ.f = aggregateControlFlow.flowD j) ∧
        aggregateControlSourceForest.SameNamedPackets aggregateControlTargetForest := by
  have hR : RealizesFlowForest aggregateControlReachableSource.placed
      aggregateControlSourceForest := by
    rw [aggregateControlReachableSource_eq]
    exact aggregateControlSource_realized
  exact gapRideStepsValid_toFlowTarget (n := 4) (sRank := 2) (by omega) (by omega)
    (∅ : Finset (ZMod 4)) aggregateControlReachableSource aggregateControlSourceForest
    aggregateControlTargetObject ⟨rfl, rfl⟩ hR aggregateControlSource_portsDistinct
    aggregateControlSource_gapsMatch aggregateControlFlow 0
    aggregateControlFlow_balanced aggregateControlFlow_lt_n

theorem aggregateControlFinRides :
    finRides 2 0 aggregateControlFlow.flowD 0 1 = [(1, 2)] := by
  norm_num [finRides, NormalizedFlows.flowD, aggregateControlFlow]

theorem aggregateControlReachableSource_toTarget :
    (run (∅ : Finset (ZMod 4)) aggregateControlReachableSource
      ([.p, .p, .p, .d, .p, .d, .p, .p, .p] : List Letter)).placed =
        aggregateControlTarget := by
  simp only [aggregateControlReachableSource, aggregateControlReachWord]
  decide

def aggregateControlSchedule : FlowFinishSchedule 4 where
  rides := [⟨3, 2, by omega⟩]
  finalRot := 3

theorem aggregateControlSchedule_word :
    aggregateControlSchedule.word =
      ([.p, .p, .p, .d, .p, .d, .p, .p, .p] : List Letter) := by
  norm_num [aggregateControlSchedule, FlowFinishSchedule.word,
    FlowRide.word, pWord, rideWord, pdWord]

theorem aggregateControlSchedule_pCount :
    aggregateControlSchedule.pCount = 7 := by
  norm_num [FlowFinishSchedule.pCount, FlowRide.pCount,
    aggregateControlSchedule]

theorem aggregateControlSchedule_exceeds_total_pBudget :
    2 * (4 - 1) < aggregateControlSchedule.pCount := by
  rw [aggregateControlSchedule_pCount]
  norm_num

theorem aggregateControlSchedule_exceeds_finish_length_budget :
    2 * (4 - 1) + (2 - 1) * (4 - 2) <
      aggregateControlSchedule.word.length := by
  rw [aggregateControlSchedule_word]
  norm_num

theorem aggregateControlSchedule_reachesTarget :
    (run (∅ : Finset (ZMod 4)) aggregateControlReachableSource
      aggregateControlSchedule.word).placed = aggregateControlTarget := by
  rw [aggregateControlSchedule_word]
  exact aggregateControlReachableSource_toTarget

theorem aggregateControlSchedule_matchesGeneratedRide :
    aggregateControlSchedule.rides.flatMap FlowRide.word =
      (gapRideStepAtFF aggregateControlSourceForest 1 2
        (by omega) (by omega) (by omega)).toSpec.toRide.word := by
  have hrot : rotToPort1
      (FlowForest.portAt aggregateControlSourceForest 0 (by omega)) = 3 := by
    norm_num [rotToPort1, FlowForest.portAt, aggregateControlSourceForest]
  rw [gapRideStepAtFF_word, hrot]
  have hroute : aggregateControlSchedule.rides.flatMap FlowRide.word =
      ([.p, .p, .p, .d, .p, .d] : List Letter) := by
    simp [aggregateControlSchedule, FlowRide.word, pWord_eq_replicate,
      rideWord, pdWord]
  simpa [pWord_eq_replicate, rideWord, pdWord] using hroute

theorem aggregateControlTarget_balanced_schedule_no_pBudget :
    aggregateControlTargetObject.BalancedFrom aggregateControlSourceForest
        aggregateControlFlow 0 ∧
      aggregateControlReachableSource.placed 0 = none ∧
      aggregateControlSchedule.pCount = 7 ∧
      ¬ aggregateControlSchedule.pCount ≤ 2 * (4 - 1) := by
  exact ⟨aggregateControlFlow_balanced, aggregateControlSource_site_zero_empty,
    aggregateControlSchedule_pCount,
    by norm_num [aggregateControlSchedule_pCount]⟩

end FusionLogEn
