import Paper27.TypedTransfer

/-!
# Same-witness raw-to-typed bridge

Raw first-exit replay, supply on an inherited domain, and faithful lifts into
a declared transfer fiber. The bridge consumes separate proofs of supply
and liftability and preserves the raw witness when exporting typed evidence.
-/

namespace Rime.Paper27

/-- Rank after replaying a prefix on the source packet state. -/
def prefixRank {n : Nat} (d : Fin n → Fin n) (src : TypedPacketState n)
    (pre : Word) : Nat :=
  rank (runMass d pre src.toMass)

/-- A raw unit-rank first exit. The target is the actual atomwise replay, and
its distinguished coordinate must be occupied but need not be the image
of the source distinguished coordinate. -/
structure RawStrictExit (n : Nat) where
  defect : Fin n → Fin n
  source : TypedPacketState n
  word : Word
  target : TypedPacketState n
  replay : target.pos = fun a => applyWord defect word (source.pos a)
  nonempty_word : word ≠ []
  last_letter_d : word.getLast? = some Letter.d
  prefix_rank_preserved :
    ∀ k, k < word.length →
      prefixRank defect source (word.take k) = rank source.toMass
  rank_drop : rank target.toMass + 1 = rank source.toMass

/-- An optional ancestry condition, separate from literal atomwise replay. -/
def DistinguishedPacketTransported {n : Nat} (raw : RawStrictExit n) : Prop :=
  raw.target.distCoord = applyWord raw.defect raw.word raw.source.distCoord

/-- Every inherited pair has an incident raw witness in the chosen relation. -/
def RawOriginSupply {n : Nat} {RetTag : Type u}
    (Sec4Inh : TypedContext n × RetTag → Prop)
    (RawIncidence : (TypedContext n × RetTag) → RawStrictExit n → Prop) : Prop :=
  ∀ z, Sec4Inh z → ∃ raw, RawIncidence z raw

/-- Literal realization in the same atom-addressing space. Both states must
agree, not just the defect, word, or projected mass endpoint. -/
def SameWitnessRealization {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (raw : RawStrictExit n) (rec : TransferRecord n RetTag IseTag) : Prop :=
  rec.source.defect = raw.defect ∧
  rec.actualTarget.defect = raw.defect ∧
  rec.word = raw.word ∧
  rec.source.state = raw.source ∧
  rec.actualTarget.state = raw.target

/-- A declared typed transfer realizing the raw witness, with correct
section-rank labels at the source, actual target, and canonical target. -/
def TypedTransferLift {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (z : TypedContext n × RetTag)
    (raw : RawStrictExit n)
    (rec : TransferRecord n RetTag IseTag) : Prop :=
  TransferFiber DeclaredTransfer z rec ∧
  SameWitnessRealization raw rec ∧
  WellTypedContext rec.source ∧
  WellTypedContext rec.actualTarget ∧
  WellTypedContext rec.canonicalTarget

/-- Authorization and projection must concern the same transfer record. -/
def SameWitnessProjectability {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (ProjISE : TransferRecord n RetTag IseTag → Prop)
    (rec : TransferRecord n RetTag IseTag) : Prop :=
  rec.sourceAuthorized ∧ ProjISE rec

theorem TypedTransferLift.toProjectableUnitTransfer
    {n : Nat} {RetTag : Type u} {IseTag : Type v}
    {DeclaredTransfer ProjISE : TransferRecord n RetTag IseTag → Prop}
    {z : TypedContext n × RetTag} {raw : RawStrictExit n} {rec : TransferRecord n RetTag IseTag}
    (hlift : TypedTransferLift DeclaredTransfer z raw rec)
    (hproj : SameWitnessProjectability ProjISE rec) :
    ProjectableUnitTransfer DeclaredTransfer ProjISE z rec := by
  obtain ⟨hfiber, ⟨_, _, _, hsource, htarget⟩, hsrc, hact, hcanon⟩ := hlift
  refine ⟨hfiber, hsrc, hact, hcanon, ?_, hproj.1, hproj.2⟩
  unfold WellTypedContext TypedContext.toMass at hsrc hcanon
  rw [hsrc, hcanon, rec.handoff.atomBij.preserves_toMass, hsource, htarget]
  exact raw.rank_drop

/-- Every incidence in the chosen raw relation lifts to a single authorized,
projectable record in the fixed declared fiber. The raw relation may be a
subrelation of a frontier; its coverage is a separate hypothesis. -/
structure RawToTypedBridge {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (RawIncidence : (TypedContext n × RetTag) → RawStrictExit n → Prop)
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (ProjISE : TransferRecord n RetTag IseTag → Prop) : Prop where
  lift_complete : ∀ z raw, RawIncidence z raw →
    ∃ rec : TransferRecord n RetTag IseTag,
      TypedTransferLift DeclaredTransfer z raw rec ∧
      SameWitnessProjectability ProjISE rec

/-- Supply and liftability yield a projectable unit transfer together with
its originating raw witness. -/
theorem RawToTypedBridge.projectable_origin
    {n : Nat} {RetTag : Type u} {IseTag : Type v}
    {Sec4Inh : TypedContext n × RetTag → Prop}
    {RawIncidence : (TypedContext n × RetTag) → RawStrictExit n → Prop}
    {DeclaredTransfer ProjISE : TransferRecord n RetTag IseTag → Prop}
    (hbridge : RawToTypedBridge RawIncidence DeclaredTransfer ProjISE)
    (hraw : RawOriginSupply Sec4Inh RawIncidence)
    {z : TypedContext n × RetTag} (hz : Sec4Inh z) :
    ∃ raw, RawIncidence z raw ∧ ∃ rec,
      SameWitnessRealization raw rec ∧ ProjectableUnitTransfer DeclaredTransfer ProjISE z rec := by
  obtain ⟨raw, hinc⟩ := hraw z hz
  obtain ⟨rec, hlift, hproj⟩ := hbridge.lift_complete z raw hinc
  exact ⟨raw, hinc, rec, hlift.2.1, hlift.toProjectableUnitTransfer hproj⟩

/-- Forgetting the additional unit-transfer evidence yields POS on the same
inherited domain. -/
theorem rawToTypedBridge_implies_POS {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (Sec4Inh : TypedContext n × RetTag → Prop)
    (RawIncidence : (TypedContext n × RetTag) → RawStrictExit n → Prop)
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (ProjISE : TransferRecord n RetTag IseTag → Prop)
    (hraw : RawOriginSupply Sec4Inh RawIncidence)
    (hbridge : RawToTypedBridge RawIncidence DeclaredTransfer ProjISE) :
    ProjectableOriginSupply Sec4Inh DeclaredTransfer ProjISE := by
  intro z hz
  obtain ⟨_, _, rec, _, hrec⟩ := hbridge.projectable_origin hraw hz
  exact ⟨rec, hrec.toProjectableTransferFiber⟩

end Rime.Paper27
