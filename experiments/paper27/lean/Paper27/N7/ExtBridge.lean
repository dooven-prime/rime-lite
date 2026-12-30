import Std
import Paper28
import Paper27.Mass
import Paper27.Corridor
import Paper27.Relation
import Paper27.CreditBridge
import Paper27.RawToTypedBridge
import Paper27.CanonicalAlignment
import Paper27.N7.Carrier
import Paper27.N7.LowTransport
import Paper27.N7.Closure

/-!
# Concrete `ext` Carrier Type Bridge (Paper XXVII → Paper XXVIII)

Wires Paper XXVII v2.0's `theorem_8_1_extremal_carrier_closure` with Paper XXVIII's
`ext` rank-5 → rank-4 section return (P28.5b) and canonical alignment (Theorem 6.2):
1. Concrete `ext` rank-5 contexts `(d · p² d)_* 1` and rank-4 canonical `F4/D1/D2/s`
   contexts for all 35 `c ∈ allSelected`.
2. Kernel-verified **non-identity** packetwise atom-bijection handoffs
   `extHandoff c : TypedHandoff (extRank4Actual c) (extRank4Canonical c)` for all 35 contexts.
3. Concrete `extUpperLifts` (retaining a genuine failed channel `p d` alongside the good
   channel `p² d`) and `extLowerLifts` (wired to `theorem_8_1_extremal_carrier_closure`).
4. Concrete nontrivial `Rime.Paper28.ReturnChain` for all 35 `ext` contexts plus
   telescoped `Rime.Paper28.CreditLaw` (budget `30 → 27 → 0`).
5. Finite-scope `TransferRecord`, faithful raw-to-typed bridge, and
   `ProjectableOriginSupply` on the 35 `ext` contexts.
6. Concrete nontrivial `Rime.Paper28.Alignment` on `ext` instantiating the general-`n`
   `symbolicAdapterAlignment` and transporting all 35 `ext` returns via
   `Rime.Paper28.alignment_return_transport`.
-/

namespace Rime.Paper27.N7

open Rime.Paper27

/-! ### Helper: every `CarrierParam` belongs to `allAmbient` -/

theorem mem_allAmbient (c : CarrierParam) : c ∈ allAmbient := by
  cases c with
  | mk h α β =>
    cases h <;> cases α <;> cases β <;> decide

/-! ### Concrete `ext` rank-5 and rank-4 typed contexts -/

/-- The rank-5 preparation word `d · p² d` producing `Sec_5,cand^(7)` on `ext`. -/
def extPrepWord5 : Word := [.d, .p, .p, .d]

/-- The uniform good rank-5 → rank-4 transfer word `p² d` (length 3, surplus 0). -/
def extTransferWord : Word := [.p, .p, .d]

/-- A genuine failed rank-5 channel word `p d` (length 2; remains at rank 5). -/
def extFailedWord : Word := [.p, .d]

/-- Atom positions in the `ext` rank-5 context `(d · p² d)_* 1`. -/
def extRank5Pos (c : CarrierParam) (a : Fin 7) : Fin 7 :=
  applyWord (defectOfParam c) extPrepWord5 a

/-- Atom positions after replaying `p² d` from `extRank5Pos c`. -/
def extRank4ActualPos (c : CarrierParam) (a : Fin 7) : Fin 7 :=
  applyWord (defectOfParam c) extTransferWord (extRank5Pos c a)

/-- Canonical role-addressed `F4/D1/D2/s` atom positions (Paper XXVIII P28.5b):
atoms `0,1 ↦ 0 (F4)`, `2,3 ↦ d1 (D1)`, `4,5 ↦ d2 (D2)`, `6 ↦ s`. -/
def extRank4CanonicalPos (c : CarrierParam) (a : Fin 7) : Fin 7 :=
  let st := sourceState4 c
  match a.val with
  | 0 | 1 => 0
  | 2 | 3 => st.d1
  | 4 | 5 => st.d2
  | _ => st.s

theorem ext_occ0_all_ambient :
    allAmbient.all (fun c =>
      decide (packetMass (extRank5Pos c) 0 > 0) &&
      decide (packetMass (extRank4ActualPos c) 0 > 0) &&
      decide (packetMass (extRank4CanonicalPos c) 0 > 0)) = true := by
  decide

theorem extRank5_occ0 (c : CarrierParam) : packetMass (extRank5Pos c) 0 > 0 := by
  have h := List.all_eq_true.1 ext_occ0_all_ambient c (mem_allAmbient c)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

theorem extRank4Actual_occ0 (c : CarrierParam) : packetMass (extRank4ActualPos c) 0 > 0 := by
  have h := List.all_eq_true.1 ext_occ0_all_ambient c (mem_allAmbient c)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.2

theorem extRank4Canonical_occ0 (c : CarrierParam) : packetMass (extRank4CanonicalPos c) 0 > 0 := by
  have h := List.all_eq_true.1 ext_occ0_all_ambient c (mem_allAmbient c)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-- Concrete `ext` rank-5 typed context `C_5(c) ∈ Sec_5,cand^(7)`. -/
def extRank5Context (c : CarrierParam) : TypedContext 7 where
  defect := defectOfParam c
  state :=
    { pos := extRank5Pos c
      distCoord := 0
      dist_nonempty := extRank5_occ0 c }
  sectionRank := 5

/-- Concrete `ext` rank-4 actual post-`p² d` typed context. -/
def extRank4Actual (c : CarrierParam) : TypedContext 7 where
  defect := defectOfParam c
  state :=
    { pos := extRank4ActualPos c
      distCoord := 0
      dist_nonempty := extRank4Actual_occ0 c }
  sectionRank := 4

/-- Concrete `ext` rank-4 canonical `F4/D1/D2/s` typed context `C_4(c) ∈ Sec_4,ext^(7)`. -/
def extRank4Canonical (c : CarrierParam) : TypedContext 7 where
  defect := defectOfParam c
  state :=
    { pos := extRank4CanonicalPos c
      distCoord := 0
      dist_nonempty := extRank4Canonical_occ0 c }
  sectionRank := 4

/-- Mass projection of `extRank4Canonical c` coincides with `(sourceState4 c).toMass`. -/
theorem extRank4Canonical_toMass_check :
    allSelected.all (fun c =>
      (List.finRange 7).all (fun x =>
        decide ((extRank4Canonical c).toMass x = (sourceState4 c).toMass x))) = true := by
  decide

theorem extRank4Canonical_toMass (c : CarrierParam) (hc : c ∈ allSelected) :
    (extRank4Canonical c).toMass = (sourceState4 c).toMass := by
  funext x
  have h := List.all_eq_true.1 extRank4Canonical_toMass_check c hc
  have hx := List.all_eq_true.1 h x (List.mem_finRange x)
  exact of_decide_eq_true hx

/-! ### Kernel-verified non-identity packetwise atom-bijection handoff (all 35 `ext` contexts) -/

/-- Canonical-to-actual atom list ordered by `F4 (0), D1, D2, s`. -/
def extCanonicalToActualList (c : CarrierParam) : List (Fin 7) :=
  let pos := extRank4ActualPos c
  let st := sourceState4 c
  packetAtoms pos 0 ++ packetAtoms pos st.d1 ++ packetAtoms pos st.d2 ++ packetAtoms pos st.s

/-- Inverse map: canonical atom `b : Fin 7` to actual atom in `extRank4Actual c`. -/
def extHandoffInv (c : CarrierParam) (b : Fin 7) : Fin 7 :=
  (extCanonicalToActualList c).getD b.val 0

/-- Forward map: actual atom `a : Fin 7` to canonical atom in `extRank4Canonical c`. -/
def extHandoffFun (c : CarrierParam) (a : Fin 7) : Fin 7 :=
  ((List.finRange 7).find? (fun b => extHandoffInv c b == a)).getD 0

/-- Kernel verification for all 35 `c ∈ allSelected`:
`(extHandoffFun c, extHandoffInv c)` is a valid non-identity `PacketAtomBijection`
from `extRank4Actual c` to `extRank4Canonical c`. -/
theorem ext_handoff_all_35 :
    allSelected.all (fun c =>
      isPacketAtomBijection (extHandoffFun c) (extHandoffInv c)
        (extRank4Actual c).state (extRank4Canonical c).state &&
      (decide (extHandoffFun c 0 ≠ 0) || decide (extHandoffFun c 1 ≠ 1))) = true := by
  decide

/-- Kernel verification for all 35 `c ∈ allSelected`: rank-5 budget is `30`. -/
theorem ext_budget5_all_35 :
    allSelected.all (fun c => decide (massBudget 7 (packetMass (extRank5Pos c)) = 30)) = true := by
  decide

/-- Kernel verification for all 35 `c ∈ allSelected`: canonical rank-4 has rank `4`. -/
theorem ext_rank4_all_35 :
    allSelected.all (fun c => decide (rank (packetMass (extRank4CanonicalPos c)) = 4)) = true := by
  decide

/-- Kernel verification for all 35 `c ∈ allSelected`:
the failed channel `p d` leaves the state at rank `5`. -/
theorem ext_failed_rank_all_35 :
    allSelected.all (fun c =>
      decide (rank (packetMass (fun a => applyWord (defectOfParam c) extFailedWord (extRank5Pos c a))) = 5)) = true := by
  decide

/-- Explicit `TypedHandoff` from `extRank4Actual c` to `extRank4Canonical c`
for every `c ∈ allSelected`. -/
def extHandoff (c : CarrierParam) (hc : c ∈ allSelected) :
    TypedHandoff (extRank4Actual c) (extRank4Canonical c) where
  same_defect := rfl
  atomBij := PacketAtomBijection.ofBool (extHandoffFun c) (extHandoffInv c)
    (extRank4Actual c).state (extRank4Canonical c).state (by
      have h := List.all_eq_true.1 ext_handoff_all_35 c hc
      simp only [Bool.and_eq_true] at h
      exact h.1)

/-- Every `ext` rank-5 → rank-4 handoff is a genuine non-identity atom bijection
(Paper XXVIII Theorem 5.1, P28.5b). -/
theorem extHandoff_nonidentity (c : CarrierParam) (hc : c ∈ allSelected) :
    (extHandoff c hc).atomBij.toFun ≠ id := by
  intro hid
  dsimp only [extHandoff, PacketAtomBijection.ofBool] at hid
  have h := List.all_eq_true.1 ext_handoff_all_35 c hc
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have hne := h.2
  have h0 : extHandoffFun c 0 = 0 := congrFun hid 0
  have h1 : extHandoffFun c 1 = 1 := congrFun hid 1
  rcases hne with hne0 | hne1
  · exact hne0 h0
  · exact hne1 h1

/-! ### Concrete `ext` Upper and Lower `Paper28.TypedLifts` and `ReturnChain` -/

/-- `Sec_5,ext^(7)`: the 35 concrete rank-5 source contexts. -/
def extSection5 (C : TypedContext 7) : Prop :=
  ∃ c ∈ allSelected, C = extRank5Context c

/-- `Sec_4,ext^(7)`: the 35 concrete canonical rank-4 contexts. -/
def extSection4 (C : TypedContext 7) : Prop :=
  ∃ c ∈ allSelected, C = extRank4Canonical c

/-- Terminal base `P_≤3^(7)` (specifically `pointMass 0`, rank 1, budget 0). -/
def extBase (μ : Mass 7) : Prop :=
  μ = pointMass (0 : Fin 7)

/-- Upper `ProofInterface` on `ext`: offers BOTH the failed channel `p d` and the
good channel `p² d`. -/
def extUpperInterface : ProofInterface (TypedContext 7) Word where
  menuOf := fun _ => [extFailedWord, extTransferWord]
  admissible := fun _ w => w = extFailedWord ∨ w = extTransferWord
  descends := fun C w => ∃ c ∈ allSelected, C = extRank5Context c ∧ w = extTransferWord

/-- Relational upper handoff: replaying `w` from `C` lands at a state admitting
a verified `TypedHandoff` to `target`. -/
def extUpperHandoff (C : TypedContext 7) (w : Word) (target : TypedContext 7) : Prop :=
  ∃ hocc : packetMass (fun a => applyWord C.defect w (C.state.pos a)) 0 > 0,
    Nonempty (TypedHandoff
      { defect := C.defect
        state := C.state.stepWord C.defect w 0 hocc
        sectionRank := 4 }
      target)

/-- Concrete upper `Rime.Paper28.TypedLifts` on `ext` (retaining failed lifts!). -/
def extUpperLifts :
    Rime.Paper28.TypedLifts (TypedContext 7) (TypedContext 7) Word (TypedContext 7 × Word) :=
  extUpperInterface.toTypedLiftsRel extUpperHandoff

/-- Quantifier control: for every `c ∈ allSelected`, the failed channel `p d` is
offered AND retained in `extUpperLifts.lift`, yet fails `GoodChannel` against `extSection4`. -/
theorem ext_upper_failed_channel_control (c : CarrierParam) (hc : c ∈ allSelected) :
    extUpperLifts.lift (extRank5Context c) extFailedWord (extRank5Context c, extFailedWord) ∧
    ¬ GoodChannel extUpperLifts extSection4 (extRank5Context c) extFailedWord := by
  constructor
  · exact ⟨by simp [extUpperInterface], Or.inl rfl, rfl⟩
  · rintro ⟨_, w, target, hlift, hhand, hsec⟩
    obtain ⟨_, _, hw⟩ := hlift
    subst hw
    obtain ⟨hocc, ⟨η⟩⟩ := hhand
    obtain ⟨c', hc', rfl⟩ := hsec
    have hmass : (extRank4Canonical c').toMass =
        runMass (defectOfParam c) extFailedWord (extRank5Context c).toMass := by
      unfold TypedContext.toMass
      rw [η.atomBij.preserves_toMass]
      exact TypedPacketState.toMass_stepWord (defectOfParam c) extFailedWord
        (extRank5Context c).state 0 hocc
    have hr4 : rank (extRank4Canonical c').toMass = 4 := by
      have h := List.all_eq_true.1 ext_rank4_all_35 c' hc'
      exact of_decide_eq_true h
    have hr5 : rank (runMass (defectOfParam c) extFailedWord (extRank5Context c).toMass) = 5 := by
      have h := List.all_eq_true.1 ext_failed_rank_all_35 c hc
      simp only [decide_eq_true_eq] at h
      change rank (runMass (defectOfParam c) extFailedWord (packetMass (extRank5Pos c))) = 5
      rw [← packetMass_applyWord (defectOfParam c) extFailedWord (extRank5Pos c)]
      exact h
    rw [hmass] at hr4
    omega

/-- Upper section return on `ext`: for every `c ∈ allSelected`, `p² d` is a
`GoodChannel` reaching `extRank4Canonical c ∈ extSection4`. -/
theorem ext_upper_reaches (c : CarrierParam) (hc : c ∈ allSelected) :
    GoodChannel extUpperLifts extSection4 (extRank5Context c) extTransferWord ∧
    Rime.Paper28.Reaches extUpperLifts (extRank5Context c) (extRank4Canonical c) := by
  have hoff : extUpperLifts.offered (extRank5Context c) extTransferWord :=
    ⟨by simp [extUpperInterface], Or.inr rfl⟩
  have hlift : extUpperLifts.lift (extRank5Context c) extTransferWord
      (extRank5Context c, extTransferWord) :=
    ⟨by simp [extUpperInterface], Or.inr rfl, rfl⟩
  have hhand : extUpperLifts.handoff (extRank5Context c, extTransferWord) (extRank4Canonical c) :=
    ⟨extRank4Actual_occ0 c, ⟨extHandoff c hc⟩⟩
  exact ⟨⟨hoff, (extRank5Context c, extTransferWord), extRank4Canonical c,
      hlift, hhand, ⟨c, hc, rfl⟩⟩,
    ⟨extTransferWord, (extRank5Context c, extTransferWord), hoff, hlift, hhand⟩⟩

/-- Lower `ProofInterface` on `ext`: offers all 35 `selectedResetWord` words plus
the failed word `p d`, with mass-replay handoff to `Mass 7`. -/
def extLowerInterface : ProofInterface (TypedContext 7) Word where
  menuOf := fun _ => extFailedWord :: allSelected.map selectedResetWord
  admissible := fun _ w => w ∈ (extFailedWord :: allSelected.map selectedResetWord)
  descends := fun C w => runMass C.defect w C.toMass = pointMass (0 : Fin 7) ∧ w.length ≤ 27

/-- Concrete lower `Rime.Paper28.TypedLifts` on `ext` (retaining failed lifts!). -/
def extLowerLifts :
    Rime.Paper28.TypedLifts (TypedContext 7) (Mass 7) Word (TypedContext 7 × Word) :=
  extLowerInterface.toTypedLifts (fun C w => runMass C.defect w C.toMass)

/-- Lower section return on `ext`, wired directly to `theorem_8_1_extremal_carrier_closure`. -/
theorem ext_lower_reaches (c : CarrierParam) (hc : c ∈ allSelected) :
    GoodChannel extLowerLifts extBase (extRank4Canonical c) (selectedResetWord c) ∧
    Rime.Paper28.Reaches extLowerLifts (extRank4Canonical c) (pointMass (0 : Fin 7)) := by
  obtain ⟨corr, hdef, hsrc, htgt, _hlen, _hsurp, _hbsrc, _hbtgt, _hcl⟩ :=
    theorem_8_1_extremal_carrier_closure c hc
  have hmem : selectedResetWord c ∈ extLowerInterface.menuOf (extRank4Canonical c) :=
    List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
  have hrun : runMass (extRank4Canonical c).defect (selectedResetWord c)
      (extRank4Canonical c).toMass = pointMass (0 : Fin 7) := by
    change runMass (defectOfParam c) (selectedResetWord c) (extRank4Canonical c).toMass =
      pointMass (0 : Fin 7)
    rw [extRank4Canonical_toMass c hc]
    have h := List.all_eq_true.1 all_35_selected_reset_verified c hc
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    apply runMass_eq_pointMass_zero (defectOfParam c) (selectedResetWord c)
      (sourceState4 c).toMass h.1.1.2
    intro x hx
    have hx' := List.all_eq_true.1 h.2 x (List.mem_finRange x)
    simp only [hx, ↓reduceIte, decide_eq_true_eq] at hx'
    exact hx'
  have hoff : extLowerLifts.offered (extRank4Canonical c) (selectedResetWord c) :=
    ⟨hmem, hmem⟩
  have hlift : extLowerLifts.lift (extRank4Canonical c) (selectedResetWord c)
      (extRank4Canonical c, selectedResetWord c) :=
    ⟨hmem, hmem, rfl⟩
  have hhand : extLowerLifts.handoff (extRank4Canonical c, selectedResetWord c)
      (pointMass (0 : Fin 7)) := hrun
  exact ⟨⟨hoff, (extRank4Canonical c, selectedResetWord c), pointMass (0 : Fin 7),
      hlift, hhand, rfl⟩,
    ⟨selectedResetWord c, (extRank4Canonical c, selectedResetWord c), hoff, hlift, hhand⟩⟩

/-- **Concrete nontrivial `Rime.Paper28.ReturnChain` on `ext`** (Paper XXVIII Theorem 5.1,
`ext` row, upgraded to a kernel-verified proof): every one of the 35 contexts in
`Sec_5,ext^(7)` admits a concrete `ReturnChain` through `Sec_4,ext^(7)` to `pointMass 0`. -/
theorem ext_returnChain_all_35 :
    ∀ C, extSection5 C →
      Nonempty (Rime.Paper28.ReturnChain
        extUpperLifts extLowerLifts extSection4 extBase C) := by
  intro C hC
  apply Rime.Paper28.existential_return_compose
    extUpperLifts extLowerLifts extSection5 extSection4 extBase
  · intro src hsrc
    obtain ⟨c, hc, rfl⟩ := hsrc
    exact ⟨extRank4Canonical c, ⟨c, hc, rfl⟩, (ext_upper_reaches c hc).2⟩
  · intro mid hmid
    obtain ⟨c, hc, rfl⟩ := hmid
    exact ⟨pointMass (0 : Fin 7), rfl, (ext_lower_reaches c hc).2⟩
  · exact hC

/-- Explicit computable `Rime.Paper28.ReturnChain` constructor for any `c ∈ allSelected`. -/
def extReturnChain (c : CarrierParam) (hc : c ∈ allSelected) :
    Rime.Paper28.ReturnChain
      extUpperLifts extLowerLifts extSection4 extBase (extRank5Context c) where
  middle := extRank4Canonical c
  upperMenu := extTransferWord
  upperWord := (extRank5Context c, extTransferWord)
  lowerMenu := selectedResetWord c
  lowerWord := (extRank4Canonical c, selectedResetWord c)
  terminal := pointMass (0 : Fin 7)
  middle_section := ⟨c, hc, rfl⟩
  upper_offered := ⟨by simp [extUpperInterface], Or.inr rfl⟩
  upper_lift := ⟨by simp [extUpperInterface], Or.inr rfl, rfl⟩
  upper_handoff := ⟨extRank4Actual_occ0 c, ⟨extHandoff c hc⟩⟩
  lower_offered := by
    have hmem : selectedResetWord c ∈ extLowerInterface.menuOf (extRank4Canonical c) :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
    exact ⟨hmem, hmem⟩
  lower_lift := by
    have hmem : selectedResetWord c ∈ extLowerInterface.menuOf (extRank4Canonical c) :=
      List.mem_cons_of_mem _ (List.mem_map_of_mem hc)
    exact ⟨hmem, hmem, rfl⟩
  lower_handoff := by
    have h := (ext_lower_reaches c hc).1
    obtain ⟨_, _, _, hlift, hhand, hbase⟩ := h
    obtain ⟨_, _, hw⟩ := hlift
    subst hw
    rw [hbase] at hhand
    exact hhand
  terminal_base := rfl

/-! ### Telescoped `Paper28.CreditLaw` along the composed `ext` chain (30 → 27 → 0) -/

/-- Upper rank-5 → rank-4 corridor on `ext` (`p² d`, length 3, surplus 0). -/
def extUpperCorridor (c : CarrierParam) (hc : c ∈ allSelected) : Corridor 7 where
  defect := defectOfParam c
  source := (extRank5Context c).toMass
  word := extTransferWord
  target := (extRank4Canonical c).toMass
  exec := by
    unfold TypedContext.toMass
    rw [(extHandoff c hc).atomBij.preserves_toMass]
    unfold TypedPacketState.toMass
    exact (packetMass_applyWord (defectOfParam c) extTransferWord (extRank5Pos c)).symm

/-- Telescoped `Rime.Paper28.CreditLaw` along the composed `Sec_5 → Sec_4 → P_≤3` chain
for all 35 `ext` contexts: upper length `3`, upper surplus `0`, lower length `≤ 27`,
total length `≤ 30`, total surplus `≥ 0`, budget `30 → 27 → 0`. -/
theorem ext_telescoped_credit_all_35 :
    ∀ c (hc : c ∈ allSelected),
      ∃ lower : Corridor 7,
        let upper := extUpperCorridor c hc
        ∃ (hd : upper.defect = lower.defect) (hmid : upper.target = lower.source),
          upper.length = 3 ∧
          upper.surplus = 0 ∧
          lower.length ≤ 27 ∧
          (upper.comp lower hd hmid).length ≤ 30 ∧
          (upper.comp lower hd hmid).surplus ≥ 0 ∧
          Rime.Paper28.CreditLaw (massBudget 7) (upper.comp lower hd hmid).toReceipt := by
  intro c hc
  obtain ⟨lower, hdef, hsrc, _htgt, hlen, hsurp, _hbsrc, _hbtgt, _hcl⟩ :=
    theorem_8_1_extremal_carrier_closure c hc
  let upper := extUpperCorridor c hc
  have hd : upper.defect = lower.defect := hdef.symm
  have hmid : upper.target = lower.source := (extRank4Canonical_toMass c hc).trans hsrc.symm
  have hb5 : massBudget 7 upper.source = 30 :=
    of_decide_eq_true (List.all_eq_true.1 ext_budget5_all_35 c hc)
  have hb4 : massBudget 7 upper.target = 27 := by
    rw [hmid]; exact _hbsrc
  have hulen : upper.length = 3 := rfl
  have husurp : upper.surplus = 0 := by
    have hcl := corridor_creditLaw upper
    unfold Rime.Paper28.CreditLaw Corridor.toReceipt at hcl
    dsimp only at hcl
    rw [hb5, hb4, hulen] at hcl
    omega
  refine ⟨lower, hd, hmid, hulen, husurp, hlen, ?_, ?_,
    corridor_comp_creditLaw upper lower hd hmid⟩
  · rw [Corridor.comp_length, hulen]; omega
  · rw [Corridor.comp_surplus, husurp]; omega

/-! ### Finite-scope `TransferRecord` and `ProjectableOriginSupply` on the 35 `ext` contexts -/

/-- Concrete `TransferRecord 7` for each `c ∈ allSelected`. -/
def extTransferRecord (c : CarrierParam) (hc : c ∈ allSelected) :
    TransferRecord 7 CarrierParam CarrierParam where
  source := extRank5Context c
  word := extTransferWord
  actualTarget := extRank4Actual c
  canonicalTarget := extRank4Canonical c
  same_defect := rfl
  replay := rfl
  handoff := extHandoff c hc
  sourceAuthorized := True
  retTag := c
  iseTag := c

/-- Finite-scope `ext` inherited domain `Sec_4^{inh,ext}(7)` (35 tagged pairs). -/
def extSec4Inh (z : TypedContext 7 × CarrierParam) : Prop :=
  z.2 ∈ allSelected ∧ z.1 = extRank4Canonical z.2

/-- Declared `ext` transfer relation (the 35 concrete `p² d` transfer records). -/
def extDeclaredTransfer (rec : TransferRecord 7 CarrierParam CarrierParam) : Prop :=
  ∃ c, ∃ hc : c ∈ allSelected, rec = extTransferRecord c hc

/-- Finite-scope `Proj_ISE` on `ext`: `iseTag = retTag` and `sourceAuthorized`. -/
def extProjISE (rec : TransferRecord 7 CarrierParam CarrierParam) : Prop :=
  rec.iseTag = rec.retTag ∧ rec.sourceAuthorized

/-- Finite-scope POS on the 35 `ext` contexts (Paper XXVIII P28.6v; does NOT claim
all-`n` POS, which remains Open Problem 7.1). -/
theorem ext_finite_POS_all_35 :
    ProjectableOriginSupply extSec4Inh extDeclaredTransfer extProjISE := by
  intro ⟨C, c⟩ ⟨hc, hC⟩
  dsimp only at hc hC
  subst hC
  exact ⟨extTransferRecord c hc, ⟨⟨c, hc, rfl⟩, rfl, rfl⟩, ⟨rfl, trivial⟩⟩

/-- Kernel certificate that `p² d` is a first exit on every selected `ext`
context: the source has rank 5, the proper prefixes `p` and `p²` preserve
rank 5, and the full word lands at rank 4. -/
theorem ext_firstExit_ranks_all_35 :
    allSelected.all (fun c =>
      decide (rank (extRank5Context c).toMass = 5) &&
      decide (rank (runMass (defectOfParam c) [.p] (extRank5Context c).toMass) = 5) &&
      decide (rank (runMass (defectOfParam c) [.p, .p] (extRank5Context c).toMass) = 5) &&
      decide (rank (extRank4Actual c).toMass = 4)) = true := by
  decide

theorem extRank5_rank (c : CarrierParam) (hc : c ∈ allSelected) :
    rank (extRank5Context c).toMass = 5 := by
  have h := List.all_eq_true.1 ext_firstExit_ranks_all_35 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1

theorem extRank4Actual_rank (c : CarrierParam) (hc : c ∈ allSelected) :
    rank (extRank4Actual c).toMass = 4 := by
  have h := List.all_eq_true.1 ext_firstExit_ranks_all_35 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

theorem extRank5_wellTyped (c : CarrierParam) (hc : c ∈ allSelected) :
    WellTypedContext (extRank5Context c) := by
  unfold WellTypedContext
  exact (extRank5_rank c hc).symm

theorem extRank4Actual_wellTyped (c : CarrierParam) (hc : c ∈ allSelected) :
    WellTypedContext (extRank4Actual c) := by
  unfold WellTypedContext
  exact (extRank4Actual_rank c hc).symm

theorem extRank4Canonical_wellTyped (c : CarrierParam) (hc : c ∈ allSelected) :
    WellTypedContext (extRank4Canonical c) := by
  unfold WellTypedContext
  have h := List.all_eq_true.1 ext_rank4_all_35 c hc
  exact (of_decide_eq_true h).symm

theorem extTransferWord_prefix_rank (c : CarrierParam) (hc : c ∈ allSelected)
    (k : Nat) (hk : k < extTransferWord.length) :
    prefixRank (defectOfParam c) (extRank5Context c).state (extTransferWord.take k) =
      rank (extRank5Context c).toMass := by
  have h := List.all_eq_true.1 ext_firstExit_ranks_all_35 c hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hk3 : k < 3 := hk
  have hk_cases : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hk_cases with rfl | rfl | rfl
  · rfl
  · exact h.1.1.2.trans h.1.1.1.symm
  · exact h.1.2.trans h.1.1.1.symm

/-- Concrete raw first-exit witness for the `ext` transfer word `p² d`. -/
def extRawExit (c : CarrierParam) (hc : c ∈ allSelected) : RawStrictExit 7 where
  defect := defectOfParam c
  source := (extRank5Context c).state
  word := extTransferWord
  target := (extRank4Actual c).state
  replay := rfl
  nonempty_word := by decide
  last_letter_d := rfl
  prefix_rank_preserved := extTransferWord_prefix_rank c hc
  rank_drop := by
    change rank (extRank4Actual c).toMass + 1 = rank (extRank5Context c).toMass
    rw [extRank4Actual_rank c hc, extRank5_rank c hc]

/-- Raw incidence on `ext`: the inherited pair is realized by the concrete
first-exit witness with the same source packet, word, and actual target. -/
def extRawIncidence (z : TypedContext 7 × CarrierParam) (raw : RawStrictExit 7) : Prop :=
  z.2 ∈ allSelected ∧
  z.1 = extRank4Canonical z.2 ∧
  raw.defect = defectOfParam z.2 ∧
  raw.source = (extRank5Context z.2).state ∧
  raw.word = extTransferWord ∧
  raw.target = (extRank4Actual z.2).state

theorem ext_raw_origin_supply_all_35 :
    RawOriginSupply extSec4Inh extRawIncidence := by
  intro z hz
  obtain ⟨hc, hC⟩ := hz
  exact ⟨extRawExit z.2 hc, hc, hC, rfl, rfl, rfl, rfl⟩

/-- Faithful raw-to-typed bridge on the 35 `ext` contexts: each raw first exit
lifts to the concrete transfer record with the same source state, word, and
actual target, well-typed endpoints, and projectability. -/
theorem ext_faithful_bridge_all_35 :
    RawToTypedBridge extRawIncidence extDeclaredTransfer extProjISE := by
  refine ⟨?_⟩
  intro z raw hinc
  obtain ⟨hc, hC, hdef, hsrc, hword, htgt⟩ := hinc
  refine ⟨extTransferRecord z.2 hc, ?_, ⟨trivial, ⟨rfl, trivial⟩⟩⟩
  refine ⟨⟨⟨z.2, hc, rfl⟩, hC.symm, rfl⟩, ?_,
    extRank5_wellTyped z.2 hc, extRank4Actual_wellTyped z.2 hc,
    extRank4Canonical_wellTyped z.2 hc⟩
  exact ⟨hdef.symm, hdef.symm, hword.symm, hsrc.symm, htgt.symm⟩

/-- Finite-scope POS on `ext` derived from raw origin supply and the faithful
same-witness bridge. This does not claim general-`n` POS. -/
theorem ext_finite_POS_from_faithful_bridge_all_35 :
    ProjectableOriginSupply extSec4Inh extDeclaredTransfer extProjISE :=
  rawToTypedBridge_implies_POS extSec4Inh extRawIncidence
    extDeclaredTransfer extProjISE
    ext_raw_origin_supply_all_35 ext_faithful_bridge_all_35

/-! ### Concrete nontrivial `Rime.Paper28.Alignment` on `ext` -/

/-- Canonical rank-4 completion relation on `ext`: corridors whose defect, source,
target, length `≤ 27`, and surplus `≥ 0` witness a valid `ext` reset completion. -/
def extCanonicalLambda4 (corr : Corridor 7) : Prop :=
  ∃ c ∈ allSelected,
    corr.defect = defectOfParam c ∧
    corr.source = (sourceState4 c).toMass ∧
    corr.target = pointMass (0 : Fin 7) ∧
    corr.length ≤ 27 ∧
    corr.surplus ≥ 0

/-- Admitted `ext` adapter macros (Type-I or Type-II macros whose corridors belong
to `extCanonicalLambda4`). -/
def extAdapterOk : Macro 7 → Prop
  | .typeI c _ => extCanonicalLambda4 c
  | .typeII c₁ c₂ _ _ _ _ => extCanonicalLambda4 c₁ ∧ extCanonicalLambda4 c₂

/-- Concrete `Rime.Paper28.Alignment` on `ext`, instantiating the general-`n`
`symbolicAdapterAlignment`. -/
def extCanonicalAlignment :
    Rime.Paper28.Alignment (Macro 7) (CanonicalPath12 7) (CorridorObservable 7) :=
  symbolicAdapterAlignment extCanonicalLambda4 extCanonicalLambda4 extAdapterOk
    (fun _ _ h => h)
    (fun _ _ _ _ _ _ h => h)

/-- Return criterion on `CorridorObservable 7`: reaches target mass `μ` within
budget `≤ 27` and nonnegative surplus. -/
def extReturnCriterion (obs : CorridorObservable 7) (target : Mass 7) : Prop :=
  obs.target = target ∧ obs.totalLength ≤ 27 ∧ obs.totalSurplus ≥ 0

/-- Concrete `ext` alignment transport theorem: for every `c ∈ allSelected`,
Theorem 8.1 supplies an `AdapterReturn` for `extCanonicalAlignment`, which
`Rime.Paper28.alignment_return_transport` transports to a `CanonicalReturn`
in `Path_{1,2}` preserving exact corridor words, length, surplus, and endpoint. -/
theorem ext_alignment_return_transport_all_35 :
    ∀ c ∈ allSelected,
      ∃ m : Macro 7,
        m.source = (sourceState4 c).toMass ∧
        Rime.Paper28.AdapterReturn extCanonicalAlignment extReturnCriterion m
          (pointMass (0 : Fin 7)) ∧
        Rime.Paper28.CanonicalReturn extCanonicalAlignment extReturnCriterion
          (extCanonicalAlignment.image m) (pointMass (0 : Fin 7)) := by
  intro c hc
  obtain ⟨corr, hdef, hsrc, htgt, hlen, hsurp, _hbsrc, _hbtgt, _hcl⟩ :=
    theorem_8_1_extremal_carrier_closure c hc
  let m : Macro 7 := .typeI corr hsurp
  have hadapt : Rime.Paper28.AdapterReturn extCanonicalAlignment extReturnCriterion m
      (pointMass (0 : Fin 7)) := by
    refine ⟨⟨c, hc, hdef, hsrc, htgt, hlen, hsurp⟩, htgt, hlen, hsurp⟩
  exact ⟨m, hsrc, hadapt,
    Rime.Paper28.alignment_return_transport extCanonicalAlignment extReturnCriterion m
      (pointMass (0 : Fin 7)) hadapt⟩

end Rime.Paper27.N7
