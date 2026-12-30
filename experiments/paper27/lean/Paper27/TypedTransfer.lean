import Paper27.Corridor

/-!
# Typed transfer and projectability

Source-addressed packet states, replay, packetwise handoffs, and the typed
transfer fibers of Paper XXVIII. This interface does not import a raw-witness
producer, a finite carrier, or the vendored Paper XXVIII implementation.
-/

namespace Rime.Paper27

/-! ### Finite-sum bijection invariance (pure Std) -/

private theorem sumFinAux_swap_tb {n : Nat} (F : Fin n → Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinAux (fun y => sumFin (fun x => F x y)) k hk =
      sumFin (fun x => sumFinAux (fun y => F x y) k hk)
  | 0, _ => by
    simp only [sumFinAux]
    rw [sumFin_const, Nat.mul_zero]
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_swap_tb F k (Nat.le_of_succ_le hk), sumFin_add]

private theorem sumFin_swap_tb {n : Nat} (F : Fin n → Fin n → Nat) :
    sumFin (fun y => sumFin (fun x => F x y)) =
    sumFin (fun x => sumFin (fun y => F x y)) :=
  sumFinAux_swap_tb F n (Nat.le_refl n)

/-- Reindexing `sumFin` along a bijection on `Fin n`. -/
theorem sumFin_bijection {n : Nat} (f g : Fin n → Fin n)
    (hleft : ∀ a, g (f a) = a) (hright : ∀ b, f (g b) = b)
    (F : Fin n → Nat) :
    sumFin (fun a => F (f a)) = sumFin F := by
  have h1 : sumFin (fun a => F (f a)) =
      sumFin (fun a => sumFin (fun b => if f a = b then F b else 0)) := by
    apply sumFin_congr
    intro a
    rw [← sumFin_ite_eq (f a) (F (f a))]
    apply sumFin_congr
    intro b
    by_cases h : b = f a
    · subst h; simp
    · have h' : f a ≠ b := fun he => h he.symm
      simp [h, h']
  rw [h1, ← sumFin_swap_tb]
  apply sumFin_congr
  intro b
  have h2 : (fun a : Fin n => if f a = b then F b else 0) =
      (fun a : Fin n => if a = g b then F b else 0) := by
    funext a
    by_cases ha : a = g b
    · subst ha; simp [hright b]
    · have hne : f a ≠ b := fun hfa => ha (by rw [← hleft a, hfa])
      simp [ha, hne]
  rw [h2, sumFin_ite_eq]

/-! ### Typed packet states and typed contexts -/

/-- Number of source atoms currently occupying coordinate `x`. -/
def packetMass {n : Nat} (pos : Fin n → Fin n) (x : Fin n) : Nat :=
  sumFin (fun a => if pos a = x then 1 else 0)

/-- List of source atoms occupying coordinate `x`. -/
def packetAtoms {n : Nat} (pos : Fin n → Fin n) (x : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun a => pos a == x)

/-- Concrete source-addressed typed packet state on `Fin n` (Paper XXVIII §2,
Paper XXIX §2 (2.1)): each source atom `a : Fin n` occupies coordinate `pos a`,
and `distCoord` marks the occupied coordinate of the distinguished packet. -/
structure TypedPacketState (n : Nat) where
  pos : Fin n → Fin n
  distCoord : Fin n
  dist_nonempty : packetMass pos distCoord > 0

/-- Mass projection `TypedPacketState n → Mass n`. -/
def TypedPacketState.toMass {n : Nat} (st : TypedPacketState n) : Mass n :=
  packetMass st.pos

/-- The distinguished packet as an explicit list of source atoms. -/
def TypedPacketState.distinguishedPacket {n : Nat} (st : TypedPacketState n) : List (Fin n) :=
  packetAtoms st.pos st.distCoord

/-- Total mass of any typed packet state on `Fin n` is `n`. -/
theorem TypedPacketState.toMass_totalMass {n : Nat} (st : TypedPacketState n) :
    totalMass st.toMass = n := by
  unfold totalMass TypedPacketState.toMass packetMass
  rw [sumFin_swap_tb]
  have h : (fun a : Fin n => sumFin (fun x : Fin n => if st.pos a = x then 1 else 0)) =
      fun _ => 1 := by
    funext a
    have ha : (fun x : Fin n => if st.pos a = x then 1 else 0) =
        (fun x : Fin n => if x = st.pos a then 1 else 0) := by
      funext x
      by_cases hx : x = st.pos a
      · subst hx; simp
      · have hx' : st.pos a ≠ x := fun he => hx he.symm
        simp [hx, hx']
    rw [ha, sumFin_ite_eq]
  rw [h, sumFin_const, Nat.mul_one]

/-- Mass projection commutes with pushforward by any map `f : Fin n → Fin n`. -/
theorem packetMass_comp {n : Nat} (f pos : Fin n → Fin n) :
    packetMass (fun a => f (pos a)) = pushforward f (packetMass pos) := by
  funext z
  unfold packetMass pushforward
  have h1 : (fun y : Fin n => if f y = z then sumFin (fun a => if pos a = y then 1 else 0) else 0) =
      (fun y : Fin n => sumFin (fun a => if f y = z then (if pos a = y then 1 else 0) else 0)) := by
    funext y
    by_cases hfy : f y = z
    · simp [hfy]
    · simp [hfy, sumFin_const]
  rw [h1, sumFin_swap_tb]
  apply sumFin_congr
  intro a
  have h2 : (fun y : Fin n => if f y = z then (if pos a = y then 1 else 0) else 0) =
      (fun y : Fin n => if y = pos a then (if f (pos a) = z then 1 else 0) else 0) := by
    funext y
    by_cases hy : y = pos a
    · subst hy; simp
    · have hne : pos a ≠ y := fun h => hy h.symm
      simp [hy, hne]
  rw [h2, sumFin_ite_eq]

/-- Mass projection commutes with word replay `runMass d w`. -/
theorem packetMass_applyWord {n : Nat} (d : Fin n → Fin n) :
    ∀ (w : Word) (pos : Fin n → Fin n),
      packetMass (fun a => applyWord d w (pos a)) = runMass d w (packetMass pos)
  | [], pos => rfl
  | a :: w, pos => by
    unfold runMass applyWord
    rw [packetMass_applyWord d w (fun i => applyLetter d a (pos i))]
    rw [packetMass_comp]

/-- Replay a word `w` on a `TypedPacketState n`, updating the distinguished
packet coordinate to `newDistCoord` (certified occupied). -/
def TypedPacketState.stepWord {n : Nat} (d : Fin n → Fin n) (w : Word)
    (st : TypedPacketState n) (newDistCoord : Fin n)
    (hocc : packetMass (fun a => applyWord d w (st.pos a)) newDistCoord > 0) :
    TypedPacketState n where
  pos := fun a => applyWord d w (st.pos a)
  distCoord := newDistCoord
  dist_nonempty := hocc

/-- Mass projection of `stepWord` equals `runMass d w st.toMass`. -/
theorem TypedPacketState.toMass_stepWord {n : Nat} (d : Fin n → Fin n) (w : Word)
    (st : TypedPacketState n) (newDistCoord : Fin n)
    (hocc : packetMass (fun a => applyWord d w (st.pos a)) newDistCoord > 0) :
    (st.stepWord d w newDistCoord hocc).toMass = runMass d w st.toMass :=
  packetMass_applyWord d w st.pos

/-- Concrete typed context `C = (A, d, μ_r, χ_r)` (Paper XXVIII §2):
a single-defect circular action `d`, a typed packet state `state`, and
the declared section rank `sectionRank`. The rank field is a label; the
independent predicate `WellTypedContext` records that it equals the actual
mass rank. -/
structure TypedContext (n : Nat) where
  defect : Fin n → Fin n
  state : TypedPacketState n
  sectionRank : Nat

def TypedContext.toMass {n : Nat} (C : TypedContext n) : Mass n :=
  C.state.toMass

/-- The declared section rank equals the actual mass rank of the packet state. -/
def WellTypedContext {n : Nat} (C : TypedContext n) : Prop :=
  C.sectionRank = rank C.toMass

def TypedContext.maturity {n : Nat} (C : TypedContext n) : Int :=
  Paper27.maturity n C.toMass

def TypedContext.budget {n : Nat} (C : TypedContext n) : Int :=
  massBudget n C.toMass

/-! ### Packetwise atom-bijection handoff (Paper XXVIII §2, §4 (4.2), P28.5b) -/

/-- Packetwise bijection `η : Fin n ≃ Fin n` from `src` atoms to `dst` atoms
preserving occupied coordinates and the distinguished packet coordinate. -/
structure PacketAtomBijection {n : Nat} (src dst : TypedPacketState n) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ a, invFun (toFun a) = a
  right_inv : ∀ b, toFun (invFun b) = b
  preserves_coord : ∀ a, dst.pos (toFun a) = src.pos a
  preserves_distCoord : dst.distCoord = src.distCoord

def PacketAtomBijection.refl {n : Nat} (st : TypedPacketState n) :
    PacketAtomBijection st st where
  toFun := id
  invFun := id
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  preserves_coord := fun _ => rfl
  preserves_distCoord := rfl

def PacketAtomBijection.symm {n : Nat} {src dst : TypedPacketState n}
    (η : PacketAtomBijection src dst) : PacketAtomBijection dst src where
  toFun := η.invFun
  invFun := η.toFun
  left_inv := η.right_inv
  right_inv := η.left_inv
  preserves_coord := fun b => by
    have h := η.preserves_coord (η.invFun b)
    rw [η.right_inv b] at h
    exact h.symm
  preserves_distCoord := η.preserves_distCoord.symm

def PacketAtomBijection.trans {n : Nat} {s₁ s₂ s₃ : TypedPacketState n}
    (η₁ : PacketAtomBijection s₁ s₂) (η₂ : PacketAtomBijection s₂ s₃) :
    PacketAtomBijection s₁ s₃ where
  toFun := fun a => η₂.toFun (η₁.toFun a)
  invFun := fun c => η₁.invFun (η₂.invFun c)
  left_inv := fun a => by rw [η₂.left_inv, η₁.left_inv]
  right_inv := fun c => by rw [η₁.right_inv, η₂.right_inv]
  preserves_coord := fun a => by rw [η₂.preserves_coord, η₁.preserves_coord]
  preserves_distCoord := η₂.preserves_distCoord.trans η₁.preserves_distCoord

/-- A packetwise atom bijection preserves the projected mass vector. -/
theorem PacketAtomBijection.preserves_toMass {n : Nat} {src dst : TypedPacketState n}
    (η : PacketAtomBijection src dst) :
    dst.toMass = src.toMass := by
  funext x
  unfold TypedPacketState.toMass packetMass
  rw [← sumFin_bijection η.toFun η.invFun η.left_inv η.right_inv
        (fun b => if dst.pos b = x then 1 else 0)]
  apply sumFin_congr
  intro a
  rw [η.preserves_coord a]

/-- Paper XXVIII Eq. (4.2): a packetwise atom bijection preserves maturity `τ`. -/
theorem PacketAtomBijection.preserves_maturity {n : Nat} {src dst : TypedPacketState n}
    (η : PacketAtomBijection src dst) :
    maturity n dst.toMass = maturity n src.toMass := by
  rw [η.preserves_toMass]

/-- A packetwise atom bijection preserves maturity budget `B`. -/
theorem PacketAtomBijection.preserves_budget {n : Nat} {src dst : TypedPacketState n}
    (η : PacketAtomBijection src dst) :
    massBudget n dst.toMass = massBudget n src.toMass := by
  rw [η.preserves_toMass]

/-- A packetwise atom bijection preserves distinguished-packet membership. -/
theorem PacketAtomBijection.preserves_distinguished {n : Nat} {src dst : TypedPacketState n}
    (η : PacketAtomBijection src dst) (a : Fin n) :
    dst.pos (η.toFun a) = dst.distCoord ↔ src.pos a = src.distCoord := by
  rw [η.preserves_coord a, η.preserves_distCoord]

/-- Kernel-decidable checker for a candidate packetwise atom bijection `(f, g)`. -/
def isPacketAtomBijection {n : Nat} (f g : Fin n → Fin n)
    (src dst : TypedPacketState n) : Bool :=
  decide (dst.distCoord = src.distCoord) &&
  (List.finRange n).all (fun a =>
    decide (g (f a) = a) &&
    decide (f (g a) = a) &&
    decide (dst.pos (f a) = src.pos a))

/-- Soundness of `isPacketAtomBijection`: a `true` kernel check yields a
`PacketAtomBijection src dst`. -/
def PacketAtomBijection.ofBool {n : Nat} (f g : Fin n → Fin n)
    (src dst : TypedPacketState n)
    (h : isPacketAtomBijection f g src dst = true) :
    PacketAtomBijection src dst where
  toFun := f
  invFun := g
  left_inv := fun a => by
    unfold isPacketAtomBijection at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact (h.2 a (List.mem_finRange a)).1.1
  right_inv := fun a => by
    unfold isPacketAtomBijection at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact (h.2 a (List.mem_finRange a)).1.2
  preserves_coord := fun a => by
    unfold isPacketAtomBijection at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
    exact (h.2 a (List.mem_finRange a)).2
  preserves_distCoord := by
    unfold isPacketAtomBijection at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1

/-- Typed handoff between two `TypedContext n` values: identical rooted action
and a verified packetwise atom bijection between their packet states. -/
structure TypedHandoff {n : Nat} (C₁ C₂ : TypedContext n) where
  same_defect : C₁.defect = C₂.defect
  atomBij : PacketAtomBijection C₁.state C₂.state

def TypedHandoff.refl {n : Nat} (C : TypedContext n) : TypedHandoff C C where
  same_defect := rfl
  atomBij := PacketAtomBijection.refl C.state

def TypedHandoff.trans {n : Nat} {C₁ C₂ C₃ : TypedContext n}
    (η₁ : TypedHandoff C₁ C₂) (η₂ : TypedHandoff C₂ C₃) : TypedHandoff C₁ C₃ where
  same_defect := η₁.same_defect.trans η₂.same_defect
  atomBij := η₁.atomBij.trans η₂.atomBij

theorem TypedHandoff.preserves_maturity {n : Nat} {C₁ C₂ : TypedContext n}
    (η : TypedHandoff C₁ C₂) : C₂.maturity = C₁.maturity :=
  η.atomBij.preserves_maturity

theorem TypedHandoff.preserves_budget {n : Nat} {C₁ C₂ : TypedContext n}
    (η : TypedHandoff C₁ C₂) : C₂.budget = C₁.budget :=
  η.atomBij.preserves_budget

/-! ### Declared transfer fibers -/

/-- Typed transfer data: exact replay, handoff, authorization requirement, and
return and ISE tags. Membership in the declared relation, ranks, and
authorization are separate conditions on a record. -/
structure TransferRecord (n : Nat) (RetTag : Type u) (IseTag : Type v) where
  source : TypedContext n
  word : Word
  actualTarget : TypedContext n
  canonicalTarget : TypedContext n
  same_defect : actualTarget.defect = source.defect
  replay : actualTarget.state.pos = fun a => applyWord source.defect word (source.state.pos a)
  handoff : TypedHandoff actualTarget canonicalTarget
  sourceAuthorized : Prop
  retTag : RetTag
  iseTag : IseTag

/-- Mass corridor extracted from a `TransferRecord`. -/
def TransferRecord.toCorridor {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (rec : TransferRecord n RetTag IseTag) : Corridor n where
  defect := rec.source.defect
  source := rec.source.toMass
  word := rec.word
  target := rec.canonicalTarget.toMass
  exec := by
    unfold TypedContext.toMass
    rw [rec.handoff.atomBij.preserves_toMass]
    unfold TypedPacketState.toMass
    rw [rec.replay, packetMass_applyWord]

/-- Paper XXVIII §7 transfer fiber `T_{5→4}(C, κ_4^ret)`: all declared transfer
records whose canonical target and return tag match `z`. -/
def TransferFiber {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (z : TypedContext n × RetTag)
    (rec : TransferRecord n RetTag IseTag) : Prop :=
  DeclaredTransfer rec ∧ rec.canonicalTarget = z.1 ∧ rec.retTag = z.2

/-- Paper XXVIII §7 projectable transfer subfiber `T^{proj}_{5→4}(C, κ_4^ret)`:
transfer records in the fiber that satisfy `Proj_ISE` on the same witness. -/
def ProjectableTransferFiber {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (ProjISE : TransferRecord n RetTag IseTag → Prop)
    (z : TypedContext n × RetTag)
    (rec : TransferRecord n RetTag IseTag) : Prop :=
  TransferFiber DeclaredTransfer z rec ∧ ProjISE rec

/-- Every inherited pair has a member in its projectable transfer subfiber
(Paper XXVIII, Open Problem 7.1). -/
def ProjectableOriginSupply {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (Sec4Inh : TypedContext n × RetTag → Prop)
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (ProjISE : TransferRecord n RetTag IseTag → Prop) : Prop :=
  ∀ z, Sec4Inh z → ∃ rec, ProjectableTransferFiber DeclaredTransfer ProjISE z rec

/-- If the actual target is well-typed and a handoff preserves the section-rank
label, then the canonical target is well-typed: the handoff already preserves
mass, hence rank. -/
theorem wellTyped_canonical_of_handoff {n : Nat} {actual canonical : TypedContext n}
    (hact : WellTypedContext actual)
    (hlabel : canonical.sectionRank = actual.sectionRank)
    (η : TypedHandoff actual canonical) :
    WellTypedContext canonical := by
  unfold WellTypedContext at hact ⊢
  rw [hlabel, hact]
  exact (congrArg rank η.atomBij.preserves_toMass).symm

/-- Typed evidence exported by a faithful unit-exit lift. This certifies
membership, rank descent, and projectability on one record, not its
eligibility for a particular recursive return. -/
structure ProjectableUnitTransfer {n : Nat} {RetTag : Type u} {IseTag : Type v}
    (DeclaredTransfer : TransferRecord n RetTag IseTag → Prop)
    (ProjISE : TransferRecord n RetTag IseTag → Prop)
    (z : TypedContext n × RetTag)
    (rec : TransferRecord n RetTag IseTag) : Prop where
  fiber : TransferFiber DeclaredTransfer z rec
  sourceTyped : WellTypedContext rec.source
  actualTyped : WellTypedContext rec.actualTarget
  canonicalTyped : WellTypedContext rec.canonicalTarget
  rank_drop : rec.canonicalTarget.sectionRank + 1 = rec.source.sectionRank
  authorized : rec.sourceAuthorized
  projectable : ProjISE rec

theorem ProjectableUnitTransfer.toProjectableTransferFiber
    {n : Nat} {RetTag : Type u} {IseTag : Type v}
    {DeclaredTransfer ProjISE : TransferRecord n RetTag IseTag → Prop}
    {z : TypedContext n × RetTag} {rec : TransferRecord n RetTag IseTag}
    (h : ProjectableUnitTransfer DeclaredTransfer ProjISE z rec) :
    ProjectableTransferFiber DeclaredTransfer ProjISE z rec :=
  ⟨h.fiber, h.projectable⟩

end Rime.Paper27
