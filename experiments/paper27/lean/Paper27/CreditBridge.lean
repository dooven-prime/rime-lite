import Std
import Paper28
import Paper27.Mass
import Paper27.Corridor
import Paper27.Relation

/-!
# Paper XXVII ↔ Paper XXVIII concrete bridge

Instantiates `Rime.Paper28.Receipt`, `Budget`, `SurplusLaw`, `CreditLaw`,
`TypedLifts`, and `ReturnChain` from Paper XXVII's concrete corridors and
relation-valued completion interfaces, without modifying any Paper XXVIII file.

In accordance with Paper XXVIII's two-phase quantifier discipline (Eq. (2.1),
Theorem 5.1, P28.5b), `ProofInterface.toTypedLifts` retains all offered
admissible channels and lifts—including failed lifts where `¬ I.descends s m`—
and evaluates success post-hoc via `GoodChannel`.
-/

namespace Rime.Paper27

/-- Package a Paper XXVII concrete corridor as a `Rime.Paper28.Receipt (Mass n)`. -/
def Corridor.toReceipt {n : Nat} (c : Corridor n) : Rime.Paper28.Receipt (Mass n) where
  source := c.source
  target := c.target
  length := c.length
  surplus := c.surplus

/-- Every concrete Paper XXVII corridor satisfies `Rime.Paper28.SurplusLaw`. -/
theorem corridor_surplusLaw {n : Nat} (c : Corridor n) :
    Rime.Paper28.SurplusLaw (maturity n) c.toReceipt := by
  rfl

/-- Transport via `Rime.Paper28.credit_of_surplus`: every concrete Paper XXVII corridor
satisfies `Rime.Paper28.CreditLaw (massBudget n)`. -/
theorem corridor_creditLaw {n : Nat} (c : Corridor n) :
    Rime.Paper28.CreditLaw (massBudget n) c.toReceipt :=
  Rime.Paper28.credit_of_surplus (((n : Int) - 1) ^ 2) (maturity n) c.toReceipt
    (corridor_surplusLaw c)

/-- Transport via `Rime.Paper28.credit_of_composite`: compatible composition of
two Paper XXVII corridors satisfies `Rime.Paper28.CreditLaw (massBudget n)`. -/
theorem corridor_comp_creditLaw {n : Nat} (c₁ c₂ : Corridor n)
    (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source) :
    Rime.Paper28.CreditLaw (massBudget n) (c₁.comp c₂ hd hmid).toReceipt :=
  Rime.Paper28.credit_of_composite
    (massBudget n) c₁.toReceipt c₂.toReceipt (c₁.comp c₂ hd hmid).toReceipt
    hmid
    (corridor_creditLaw c₁)
    (corridor_creditLaw c₂)
    rfl
    rfl
    (Corridor.comp_length c₁ c₂ hd hmid)
    (Corridor.comp_surplus c₁ c₂ hd hmid)

/-- A concrete two-corridor macro whose total surplus is nonnegative spends at most
the difference of budgets `B(source) - B(target)`. -/
theorem macro_budget_drop {n : Nat} (m : Macro n) :
    match m with
    | .typeI c _ =>
        massBudget n c.source ≥ (c.length : Int) + massBudget n c.target
    | .typeII c₁ c₂ _ _ _ _ =>
        massBudget n c₁.source ≥
          ((c₁.length + c₂.length : Nat) : Int) + massBudget n c₂.target := by
  cases m with
  | typeI c hS =>
    have hcl := corridor_creditLaw c
    unfold Rime.Paper28.CreditLaw Corridor.toReceipt at hcl
    dsimp only at hcl
    omega
  | typeII c₁ c₂ hd hmid _ hS =>
    have hcl := corridor_comp_creditLaw c₁ c₂ hd hmid
    unfold Rime.Paper28.CreditLaw Corridor.toReceipt at hcl
    rw [Corridor.comp_length, Corridor.comp_surplus] at hcl
    dsimp only [Corridor.comp] at hcl
    omega

/-- Paper XXVIII Eq. (2.1): post-hoc evaluation of an offered channel `m` at source `s`
against a target predicate `targetOk`. Failed channels and failed lifts remain in
`system.offered` and `system.lift`; success is evaluated only after the lift relation
is frozen. -/
def GoodChannel {Source : Type u} {Target : Type v} {Menu : Type w} {Word : Type x}
    (system : Rime.Paper28.TypedLifts Source Target Menu Word)
    (targetOk : Target → Prop) (s : Source) (m : Menu) : Prop :=
  system.offered s m ∧
    ∃ w t, system.lift s m w ∧ system.handoff w t ∧ targetOk t

/-- Reaching a target in `targetOk` is equivalent to having at least one `GoodChannel`. -/
theorem reaches_iff_exists_goodChannel
    {Source : Type u} {Target : Type v} {Menu : Type w} {Word : Type x}
    (system : Rime.Paper28.TypedLifts Source Target Menu Word)
    (targetOk : Target → Prop) (s : Source) :
    (∃ t, targetOk t ∧ Rime.Paper28.Reaches system s t) ↔
      ∃ m, GoodChannel system targetOk s m := by
  constructor
  · rintro ⟨t, htok, m, w, hoff, hlift, hhand⟩
    exact ⟨m, hoff, w, t, hlift, hhand, htok⟩
  · rintro ⟨m, hoff, w, t, hlift, hhand, htok⟩
    exact ⟨t, htok, m, w, hoff, hlift, hhand⟩

/-- Instantiate `Rime.Paper28.TypedLifts` from a Paper XXVII `ProofInterface` with a
general relational handoff `handoffRel`. Crucially, `lift` does NOT filter by
`I.descends`: failed lifts remain in `lift` and are evaluated post-hoc via `GoodChannel`. -/
def ProofInterface.toTypedLiftsRel {Source : Type u} {Target : Type v} {Receipt : Type w}
    (I : ProofInterface Source Receipt)
    (handoffRel : Source → Receipt → Target → Prop) :
    Rime.Paper28.TypedLifts Source Target Receipt (Source × Receipt) where
  offered := fun s m => m ∈ I.menuOf s ∧ I.admissible s m
  lift := fun s m w => m ∈ I.menuOf s ∧ I.admissible s m ∧ w = (s, m)
  source := Prod.fst
  handoff := fun w t => handoffRel w.1 w.2 t
  lift_offered := by
    intro s m w h
    exact ⟨h.1, h.2.1⟩
  lift_source := by
    intro s m w h
    rw [h.2.2]

/-- Instantiate `Rime.Paper28.TypedLifts` from a Paper XXVII `ProofInterface` using a
functional handoff target `handoffTarget`. Failed lifts (`¬ I.descends s m`) are
retained in `lift` rather than filtered out. -/
def ProofInterface.toTypedLifts {Source : Type u} {Target : Type v} {Receipt : Type w}
    (I : ProofInterface Source Receipt)
    (handoffTarget : Source → Receipt → Target) :
    Rime.Paper28.TypedLifts Source Target Receipt (Source × Receipt) :=
  I.toTypedLiftsRel (fun s m t => handoffTarget s m = t)

/-- Quantifier-control lemma: an offered admissible channel that fails `I.descends`
is still retained in `(I.toTypedLifts handoffTarget).lift`. -/
theorem ProofInterface.failed_lift_retained
    {Source : Type u} {Target : Type v} {Receipt : Type w}
    (I : ProofInterface Source Receipt)
    (handoffTarget : Source → Receipt → Target)
    (s : Source) (m : Receipt)
    (hmem : m ∈ I.menuOf s) (hadm : I.admissible s m) (_hfail : ¬ I.descends s m) :
    (I.toTypedLifts handoffTarget).lift s m (s, m) :=
  ⟨hmem, hadm, rfl⟩

/-- If a Paper XXVII `ProofInterface` is descent-certified at `s`, then its
`Paper28.TypedLifts` instance reaches `handoffTarget s B` for some certified `B`. -/
theorem ProofInterface.reaches_of_descentCertified
    {Source : Type u} {Target : Type v} {Receipt : Type w}
    (I : ProofInterface Source Receipt)
    (handoffTarget : Source → Receipt → Target)
    (s : Source) (hcert : I.DescentCertified s) :
    ∃ B, B ∈ I.menuOf s ∧ I.admissible s B ∧ I.descends s B ∧
      Rime.Paper28.Reaches (I.toTypedLifts handoffTarget) s (handoffTarget s B) := by
  obtain ⟨B, hmem, hadm, hdesc⟩ := hcert
  exact ⟨B, hmem, hadm, hdesc, B, (s, B), ⟨hmem, hadm⟩, ⟨hmem, hadm, rfl⟩, rfl⟩

/-- Post-hoc `GoodChannel` witness from `DescentCertified` when descent implies `targetOk`. -/
theorem ProofInterface.goodChannel_of_descentCertified
    {Source : Type u} {Target : Type v} {Receipt : Type w}
    (I : ProofInterface Source Receipt)
    (handoffTarget : Source → Receipt → Target)
    (targetOk : Target → Prop)
    (hgood : ∀ s B, I.descends s B → targetOk (handoffTarget s B))
    (s : Source) (hcert : I.DescentCertified s) :
    ∃ B, GoodChannel (I.toTypedLifts handoffTarget) targetOk s B := by
  obtain ⟨B, hmem, hadm, hdesc⟩ := hcert
  exact ⟨B, ⟨hmem, hadm⟩, (s, B), handoffTarget s B, ⟨hmem, hadm, rfl⟩, rfl, hgood s B hdesc⟩

/-- Two-level composition bridge: combining two descent-certified Paper XXVII
`ProofInterface` layers directly produces a `Rime.Paper28.ReturnChain` via
`Rime.Paper28.existential_return_compose`. -/
theorem returnChain_of_interfaces
    {C5 : Type u} {C4 : Type v} {C3 : Type w} {R5 : Type x} {R4 : Type y}
    (I5 : ProofInterface C5 R5) (I4 : ProofInterface C4 R4)
    (handoff5 : C5 → R5 → C4) (handoff4 : C4 → R4 → C3)
    (section5 : C5 → Prop) (section4 : C4 → Prop) (base : C3 → Prop)
    (h5 : ∀ s, section5 s → ∃ B, B ∈ I5.menuOf s ∧ I5.admissible s B ∧ I5.descends s B ∧
      section4 (handoff5 s B))
    (h4 : ∀ m, section4 m → ∃ B, B ∈ I4.menuOf m ∧ I4.admissible m B ∧ I4.descends m B ∧
      base (handoff4 m B))
    (s : C5) (hs : section5 s) :
    Nonempty (Rime.Paper28.ReturnChain
      (I5.toTypedLifts handoff5) (I4.toTypedLifts handoff4) section4 base s) := by
  apply Rime.Paper28.existential_return_compose
    (I5.toTypedLifts handoff5) (I4.toTypedLifts handoff4) section5 section4 base
  · intro src hsrc
    obtain ⟨B, hmem, hadm, _hdesc, hsec⟩ := h5 src hsrc
    exact ⟨handoff5 src B, hsec, B, (src, B), ⟨hmem, hadm⟩, ⟨hmem, hadm, rfl⟩, rfl⟩
  · intro mid hmid
    obtain ⟨B, hmem, hadm, _hdesc, hbase⟩ := h4 mid hmid
    exact ⟨handoff4 mid B, hbase, B, (mid, B), ⟨hmem, hadm⟩, ⟨hmem, hadm, rfl⟩, rfl⟩
  · exact hs

end Rime.Paper27
