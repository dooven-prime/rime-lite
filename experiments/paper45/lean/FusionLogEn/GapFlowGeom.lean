import FusionLogEn.GapFlow
import FusionLogEn.TheoremAGlue

/-! # Geometric gap-flow corridors (scheme.py `fin_words`)

* `openSlide_after_rotTo`: empty-behind at port `v` ⇒ `OpenSlideInv` after rot to 1.
* `openSlide_preserves_off`: off-corridor ports shift by `f-1` (open-slide analogue of
  `rideWord_preserves_off`).
* `residual_gap_ge_flow`: `g_i + f_{i-1} ≥ f_i` from `g*_i ≥ 0`.
* `GapRideStep` / `openRideSpecsValid_of_gapSteps`: sequential corridor witnesses.
* `covering_forest_gapFlow_corridors`: from a parked covering forest + normalized
  flows with residual-gap witnesses, build `GapFlowCorridors`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]
variable {sRank : ℕ}

/-! ## Open slide after rotating a root to port 1 -/

/-- Empty ports `{v - f, …, v - 1}` behind root `v`, length `f`. -/
def EmptyBehind (s : Placement n (Finset (ZMod n))) (v : ZMod n) (f : ℕ) : Prop :=
  ∀ i : ℕ, i < f → s (v - (f : ZMod n) + (i : ZMod n)) = none

theorem openSlide_after_rotTo (s : Placement n (Finset (ZMod n)))
    (B : Finset (ZMod n)) (v : ZMod n) (f : ℕ)
    (hn : 2 ≤ n) (hf0 : 0 < f) (hfn : f < n)
    (hroot : s v = some B) (hempty : EmptyBehind s v f) :
    OpenSlideInv (rotate (1 - v) s) B f := by
  have h1 : rotate (1 - v) s 1 = some B := by
    simp only [rotate]
    have : (1 : ZMod n) - (1 - v) = v := by ring
    simpa [this] using hroot
  have hempty' : ∀ i : ℕ, i < f →
      rotate (1 - v) s (1 - (f : ZMod n) + (i : ZMod n)) = none := by
    intro i hi
    simp only [rotate]
    have hidx : (1 : ZMod n) - (f : ZMod n) + (i : ZMod n) - (1 - v) =
        v - (f : ZMod n) + (i : ZMod n) := by ring
    rw [hidx]
    exact hempty i hi
  exact openSlide_corridor _ B f hn hf0 hfn h1 hempty'

/-- StrongParked interior empties give `EmptyBehind` for a successor root. -/
theorem strongParked_emptyBehind_of_gap (s : Placement n (Finset (ZMod n)))
    (origin : ZMod n) (hS : StrongParked s origin)
    (u : ZMod n) (kU : ℕ) (B : Finset (ZMod n))
    (hk0 : 0 < kU) (hkn : kU ≤ n)
    (hu : s u = some B)
    (hB : B = cyclicInterval (origin + u) kU)
    (f : ℕ) (hf : f ≤ kU - 1) :
    EmptyBehind s (u + (kU : ZMod n)) f := by
  intro i hi
  -- ports behind successor start u+kU: namely u+kU-f+i for i<f
  -- these lie in (u+1)..(u+kU-1), the StrongParked interior
  have hInt := hS.2 u B kU hu hk0 hkn hB
  have hfpos : 0 < kU := hk0
  -- target port = (u + kU) - f + i = u + (kU - f + i)
  have hport : (u + (kU : ZMod n)) - (f : ZMod n) + (i : ZMod n) =
      u + ((kU - f + i : ℕ) : ZMod n) := by
    have hle : f ≤ kU := Nat.le_trans hf (Nat.sub_le _ _)
    have h1 : (kU : ZMod n) - (f : ZMod n) = ((kU - f : ℕ) : ZMod n) := by
      rw [Nat.cast_sub hle]
    have h2 : (kU : ZMod n) - (f : ZMod n) + (i : ZMod n) =
        ((kU - f + i : ℕ) : ZMod n) := by
      rw [h1, Nat.cast_add]
    calc
      u + (kU : ZMod n) - (f : ZMod n) + (i : ZMod n)
          = u + ((kU : ZMod n) - (f : ZMod n) + (i : ZMod n)) := by ring
      _ = u + ((kU - f + i : ℕ) : ZMod n) := by rw [h2]
  rw [hport]
  have hilo : 1 ≤ kU - f + i := by omega
  have hihi : kU - f + i < kU := by omega
  exact hInt (kU - f + i) hilo hihi

/-! ## Off-corridor preservation for open slides -/

/-- Same port set as `InCorridor` (open corridor coincides with RideInv corridor). -/
theorem openSlide_preserves_off (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (k : ℕ)
    (h : OpenSlideInv s.placed B k) (q : ZMod n)
    (hq : ¬ InCorridor k q) :
    (run F s (rideWord k)).placed (q + ((k - 1 : ℕ) : ZMod n)) = s.placed q := by
  induction k generalizing s q with
  | zero => exact False.elim (Nat.lt_irrefl _ h.k_pos)
  | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · have hq0 := not_inCorridor_ne_zero (k := 1) (by omega) hq
        have hq1 := not_inCorridor_ne_one (k := 1) hq
        have hw : rideWord 1 = [.d] := by simp [rideWord, pdWord]
        rw [hw]
        have hidx : q + (((0 + 1) - 1 : ℕ) : ZMod n) = q := by simp
        rw [hidx]
        change (stepDefect F s).placed q = s.placed q
        rw [stepDefect_placed]
        exact fusionPlacement_preserves_off_ports s.placed q hq0 hq1
      · have hw : rideWord (k + 1) = [.d, .p] ++ rideWord k :=
          rideWord_succ_of_pos k hkpos
        rw [hw, run_append]
        have hslide : OpenSlideInv (run F s [.d, .p]).placed B k := by
          have hs := OpenSlideInv.slide (n := n) hn (s := s.placed) h (by omega)
          have hdp : (run F s [.d, .p]).placed =
              rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rwa [hdp]
        have hq0 := not_inCorridor_ne_zero (k := k + 1) (by omega) hq
        have hq1 := not_inCorridor_ne_one (k := k + 1) hq
        have hshift :
            (run F s [.d, .p]).placed (q + 1) = s.placed q := by
          have hdp : (run F s [.d, .p]).placed =
              rotate 1 (fusionPlacement s.placed) := by
            simp [run, step, stepDefect_placed]
          rw [hdp]; exact rideInv_dp_shift s.placed hq0 hq1
        have hq' : ¬ InCorridor k (q + 1) := not_inCorridor_succ (by omega) hq
        have ihv := ih (run F s [.d, .p]) hslide (q + 1) hq'
        have hidx : (q + 1) + ((k - 1 : ℕ) : ZMod n) =
            q + ((k : ℕ) : ZMod n) := by
          obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
          push_cast; ring
        change (run F (run F s [.d, .p]) (rideWord k)).placed
            (q + ((k : ℕ) : ZMod n)) = s.placed q
        rw [← hidx]
        exact ihv.trans hshift

/-! ## Residual gap arithmetic (Prop. 3.3) -/

/-- From `g*_i = g_i + f_{prev} - f_i ≥ 0`: residual corridor `g_i + f_prev ≥ f_i`. -/
theorem residual_gap_ge_flow (g_i f_prev f_i gStar_i : ℕ)
    (h : gStar_i + f_i = g_i + f_prev) :
    f_i ≤ g_i + f_prev := by
  omega

/-- Target gaps nonnegative and flow balance ⇒ ride capacity against residual. -/
theorem flow_le_residual (g f fPrev gStar : ℕ)
    (hbal : gStar + f = g + fPrev) :
    f ≤ g + fPrev :=
  residual_gap_ge_flow g fPrev f gStar hbal

/-! ## Sequential gap-ride steps ⇒ OpenRideSpecsValid -/

/-- One scheme ride: rotate root `v` to port 1, pull `f` through an empty behind. -/
structure GapRideStep (n : ℕ) [NeZero n] where
  rot : ℕ
  f : ℕ
  hf0 : 1 ≤ f
  hfn : f < n
  B : Finset (ZMod n)
  v : ZMod n
  /-- `rot` matches `rotToPort1 v`. -/
  hrot : rot = rotToPort1 v

def GapRideStep.toSpec (σ : GapRideStep n) : OpenRideSpec n :=
  ⟨σ.rot, σ.f, σ.hf0, σ.hfn, σ.B⟩

/-- Corridor hyp for one step at execution `s`. -/
def GapRideStep.Ready (_F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (σ : GapRideStep n) : Prop :=
  s.placed σ.v = some σ.B ∧ EmptyBehind s.placed σ.v σ.f

theorem GapRideStep.openSlide (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (σ : GapRideStep n)
    (h : σ.Ready F s) :
    OpenSlideInv (run F s (pWord σ.rot)).placed σ.B σ.f := by
  obtain ⟨hroot, hempty⟩ := h
  have hrun : (run F s (pWord σ.rot)).placed = rotate (1 - σ.v) s.placed := by
    have hrot' : σ.rot = (1 - σ.v).val := by simpa [rotToPort1] using σ.hrot
    have hfull := run_rotation F s (1 - σ.v)
    have : run F s (pWord σ.rot) = run F s (pWord (1 - σ.v).val) := by
      simp [hrot']
    rw [this, hfull]
  rw [hrun]
  exact openSlide_after_rotTo s.placed σ.B σ.v σ.f hn
    (Nat.lt_of_lt_of_le (Nat.succ_pos 0) σ.hf0) σ.hfn hroot hempty

/-- If approach and slide used a full turn, the slide's empty corridor
would contain the initially occupied port zero. -/
theorem GapRideStep.legOk_of_zero_occupied {F : Finset (ZMod n)}
    {s : Execution n (ZMod n)} {σ : GapRideStep n}
    (hready : σ.Ready F s) (hzero : s.placed 0 ≠ none) :
    σ.toSpec.LegOk := by
  change σ.rot + (σ.f - 1) ≤ n - 1
  by_contra hleg
  let offset := σ.rot + σ.f - 1 - n
  have hrot_lt : σ.rot < n := σ.hrot ▸ rotToPort1_lt σ.v
  have hoffset : offset < σ.f := by
    dsimp [offset]
    omega
  have hsum : σ.rot + σ.f = n + 1 + offset := by
    dsimp [offset]
    have := σ.hf0
    have := σ.hfn
    omega
  have hrot : (σ.rot : ZMod n) = 1 - σ.v := by
    rw [σ.hrot]
    exact ZMod.natCast_zmod_val _
  have hcast := congrArg (fun z : ℕ => (z : ZMod n)) hsum
  push_cast at hcast
  rw [ZMod.natCast_self, zero_add, hrot] at hcast
  have hsite : σ.v - (σ.f : ZMod n) + (offset : ZMod n) = 0 := by
    linear_combination -hcast
  exact hzero (hsite ▸ hready.2 offset hoffset)

theorem GapRideStep.specsValid_cons (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (σ : GapRideStep n)
    (rest : List (OpenRideSpec n))
    (hready : σ.Ready F s)
    (hrest : OpenRideSpecsValid F (run F s σ.toSpec.toRide.word) rest) :
    OpenRideSpecsValid F s (σ.toSpec :: rest) := by
  have hf0' : 0 < σ.f := Nat.lt_of_lt_of_le (Nat.succ_pos 0) σ.hf0
  have hopen := σ.openSlide hn F s hready
  have h1 : (run F s (pWord σ.rot)).placed 1 = some σ.B := hopen.at_one
  have hempty : ∀ i : ℕ, i < σ.f →
      (run F s (pWord σ.rot)).placed
        (1 - (σ.f : ZMod n) + (i : ZMod n)) = none := by
    intro i hi
    have hL := hopen.at_left_empty
    by_cases hi0 : i = 0
    · subst i; simpa using hL
    · have : 1 ≤ i := by omega
      exact hopen.holes i this hi
  refine ⟨h1, hempty, ?_⟩
  -- toRide.word = pWord rot ++ rideWord f
  simpa [OpenRideSpec.toRide, GapRideStep.toSpec, FlowRide.word] using hrest

/-- All steps ready in sequence ⇒ `OpenRideSpecsValid`. -/
def GapRideStepsValid (F : Finset (ZMod n)) :
    Execution n (ZMod n) → List (GapRideStep n) → Prop
  | _, [] => True
  | s, σ :: rest =>
      σ.Ready F s ∧
        GapRideStepsValid F (run F s σ.toSpec.toRide.word) rest

/-- The occupied port needed for the first leg is restored by every ride. -/
theorem GapRideStepsValid.legs_of_zero_occupied (hn : 2 ≤ n)
    {F : Finset (ZMod n)} {s : Execution n (ZMod n)} {steps : List (GapRideStep n)}
    (hsteps : GapRideStepsValid F s steps) (hzero : s.placed 0 ≠ none) :
    ∀ σ ∈ steps.map GapRideStep.toSpec, OpenRideSpec.LegOk (n := n) σ := by
  induction steps generalizing s with
  | nil => simp
  | cons step rest ih =>
      obtain ⟨hready, hrest⟩ := hsteps
      intro σ hσ
      simp only [List.map_cons, List.mem_cons] at hσ
      rcases hσ with rfl | hσ
      · exact step.legOk_of_zero_occupied hready hzero
      · have hopen := step.openSlide hn F s hready
        have hland := (flowRide_run_of_openSlide hn F s step.B step.toSpec.toRide
          hopen).2.1
        exact ih hrest (by rw [hland]; exact Option.some_ne_none _) σ hσ

theorem openRideSpecsValid_of_gapSteps (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ (s : Execution n (ZMod n)) (steps : List (GapRideStep n)),
      GapRideStepsValid F s steps →
      OpenRideSpecsValid F s (steps.map GapRideStep.toSpec)
  | _, [], _ => trivial
  | s, σ :: rest, ⟨hready, hrest⟩ => by
      have ih := openRideSpecsValid_of_gapSteps hn F
        (run F s σ.toSpec.toRide.word) rest hrest
      have h := GapRideStep.specsValid_cons hn F s σ
        (rest.map GapRideStep.toSpec) hready (by simpa using ih)
      simpa [List.map_cons] using h

/-! ## From GapFlowPlan specs to corridor validity via steps -/

/-- Package: if plan specs arise as `GapRideStep`s that are sequentially ready,
then `GapFlowCorridors` holds. -/
theorem gapFlowCorridors_of_steps (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s₀ : Execution n (ZMod n)) (steps : List (GapRideStep n))
    (h : GapRideStepsValid F s₀ steps) :
    GapFlowCorridors F s₀ (steps.map GapRideStep.toSpec) :=
  openRideSpecsValid_of_gapSteps hn F s₀ steps h

/-- Empty steps (zero-flow) corridors. -/
theorem gapFlowCorridors_nil (F : Finset (ZMod n)) (s₀ : Execution n (ZMod n)) :
    GapFlowCorridors F s₀ [] :=
  openRideSpecsValid_nil F s₀

/-! ## Aligned covering forest ports -/

/-- Ordered covering-forest roots and sizes (indices `< sRank`). -/
structure ForestPorts (n sRank : ℕ) [NeZero n] where
  ports : List (ZMod n)
  sizes : List ℕ
  hlenP : ports.length = sRank
  hlenS : sizes.length = sRank
  hs : 1 ≤ sRank
  hsum : sizes.sum = n

def ForestPorts.sizeAt (fp : ForestPorts n sRank) (i : ℕ) (hi : i < sRank) : ℕ :=
  fp.sizes[i]'(by simpa [fp.hlenS] using hi)

def ForestPorts.portAt (fp : ForestPorts n sRank) (i : ℕ) (hi : i < sRank) : ZMod n :=
  fp.ports[i]'(by simpa [fp.hlenP] using hi)

theorem ForestPorts.sizePos (fp : ForestPorts n sRank)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k) (i : ℕ) (hi : i < sRank) :
    1 ≤ fp.sizeAt i hi :=
  hpos _ (List.getElem_mem (by simpa [fp.hlenS] using hi))

def ForestPorts.gap (fp : ForestPorts n sRank) (i : ℕ) (hi : i < sRank) : ℕ :=
  fp.sizeAt i hi - 1

/-- Successive roots differ by packet size (parked covering). -/
def ForestPorts.Aligned (fp : ForestPorts n sRank) : Prop :=
  ∀ i : ℕ, (hi : i < sRank) →
    fp.portAt ((i + 1) % sRank) (Nat.mod_lt _ (by have := fp.hs; omega)) =
      fp.portAt i hi + (fp.sizeAt i hi : ZMod n)

/-- Placement carries parked packets at `fp.ports` with `fp.sizes`. -/
def RealizesForestPorts (pl : Placement n (Finset (ZMod n))) (origin : ZMod n)
    (fp : ForestPorts n sRank) : Prop :=
  StrongParked pl origin ∧
    ∀ i : ℕ, (hi : i < sRank) →
      pl (fp.portAt i hi) =
        some (cyclicInterval (origin + fp.portAt i hi) (fp.sizeAt i hi))

theorem realizes_emptyBehind_aligned
    (pl : Placement n (Finset (ZMod n))) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts pl origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (i : ℕ) (hi : i < sRank) (f : ℕ) (hf : f ≤ fp.gap i hi) :
    EmptyBehind pl
      (fp.portAt ((i + 1) % sRank) (Nat.mod_lt _ (by have := fp.hs; omega))) f := by
  obtain ⟨hS, hports⟩ := hR
  have hroot := hports i hi
  have hk0 : 0 < fp.sizeAt i hi :=
    Nat.lt_of_lt_of_le (Nat.succ_pos 0) (fp.sizePos hpos i hi)
  have hkn := hkle i hi
  have hempty := strongParked_emptyBehind_of_gap pl origin hS
    (fp.portAt i hi) (fp.sizeAt i hi)
    (cyclicInterval (origin + fp.portAt i hi) (fp.sizeAt i hi))
    hk0 hkn hroot rfl f hf
  have hsuccPort := hA i hi
  simpa [hsuccPort] using hempty

/-- Build a `GapRideStep` for riding the successor of edge `i`. -/
noncomputable def gapRideStepAt (fp : ForestPorts n sRank) (origin : ZMod n)
    (i f : ℕ) (_hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n) : GapRideStep n :=
  let hsucc : (i + 1) % sRank < sRank := Nat.mod_lt _ (by have := fp.hs; omega)
  let v := fp.portAt ((i + 1) % sRank) hsucc
  let sz := fp.sizeAt ((i + 1) % sRank) hsucc
  ⟨rotToPort1 v, f, hf0, hfn, cyclicInterval (origin + v) sz, v, rfl⟩

theorem gapRideStepAt_ready
    (pl : Placement n (Finset (ZMod n))) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts pl origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (hspl : s.placed = pl)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ fp.gap i hi) :
    (gapRideStepAt fp origin i f hi hf0 hfn).Ready F s := by
  constructor
  · rw [hspl]
    dsimp [gapRideStepAt]
    have hsucc : (i + 1) % sRank < sRank := Nat.mod_lt _ (by have := fp.hs; omega)
    exact hR.2 _ hsucc
  · change EmptyBehind s.placed (gapRideStepAt fp origin i f hi hf0 hfn).v f
    rw [hspl]
    dsimp [gapRideStepAt]
    exact realizes_emptyBehind_aligned pl origin fp hR hA hpos hkle i hi f hf

/-- Single positive-flow ride ⇒ `OpenRideSpecsValid` / `GapFlowCorridors`. -/
theorem openRideSpecsValid_single_gapRide (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ fp.gap i hi) :
    OpenRideSpecsValid F s [(gapRideStepAt fp origin i f hi hf0 hfn).toSpec] := by
  have hready :=
    gapRideStepAt_ready s.placed origin fp hR hA hpos hkle F s rfl i f hi hf0 hfn hf
  exact GapRideStep.specsValid_cons hn F s (gapRideStepAt fp origin i f hi hf0 hfn)
    [] hready trivial

theorem gapFlowCorridors_single (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin : ZMod n)
    (fp : ForestPorts n sRank)
    (hR : RealizesForestPorts s.placed origin fp) (hA : fp.Aligned)
    (hpos : ∀ k ∈ fp.sizes, 1 ≤ k)
    (hkle : ∀ i : ℕ, (hi : i < sRank) → fp.sizeAt i hi ≤ n)
    (i f : ℕ) (hi : i < sRank) (hf0 : 1 ≤ f) (hfn : f < n)
    (hf : f ≤ fp.gap i hi) :
    GapFlowCorridors F s [(gapRideStepAt fp origin i f hi hf0 hfn).toSpec] :=
  openRideSpecsValid_single_gapRide hn F s origin fp hR hA hpos hkle i f hi hf0 hfn hf

end FusionLogEn
