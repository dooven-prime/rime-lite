import Std
import Paper27.Mass
import Paper27.Corridor

/-!
# Paper XXVII §5: the extremal n = 7 carrier

Formalizes:
- Ambient parameter space `C_amb^(7) = {3, 4, 5} × S_3 × S_2` (36 cells),
  splitting into the 35-cell selected carrier `C_sel^(7)` and the single
  predecessor exception `(3, e, I)`.
- Lemma 5.1 (carrier reconstruction): explicit bijection between `C_amb^(7)` and
  all 36 rooted binary rank-6 defects on `Fin 7` satisfying the intrinsic
  carrier condition `{4, 5} ⊆ d({3, 4, 5})`.
- Lemma 5.2 (packet recursion (K)): exact coordinates `F4 = 0`, `D1 = α(2)`,
  `D2 = π(α(2) + 2)`, `s = π(α(3) + 2)` (mod 7) after `d · p² d · p² d`
  for all 36 carrier parameters.
- Definition 5.3: role states, heavy-comb (`C4`) corridors, moved-slot tagging
  `λ(j) → α(j)`, and singleton landing offset `Land`.
-/

namespace Rime.Paper27.N7

open Rime.Paper27

/-- The high-slot parameter `h ∈ {3, 4, 5}`. -/
inductive HSlot where
  | h3 : HSlot
  | h4 : HSlot
  | h5 : HSlot
  deriving DecidableEq, Repr

def HSlot.toFin : HSlot → Fin 7
  | .h3 => 3
  | .h4 => 4
  | .h5 => 5

def allHSlots : List HSlot := [.h3, .h4, .h5]

/-- Permutations `α ∈ S_3` in one-line notation `(α(1), α(2), α(3))`. -/
inductive S3 where
  | p123 : S3
  | p132 : S3
  | p213 : S3
  | p231 : S3
  | p312 : S3
  | p321 : S3
  deriving DecidableEq, Repr

def allS3 : List S3 := [.p123, .p132, .p213, .p231, .p312, .p321]

/-- Low-slot index `j ∈ {1, 2, 3}`. -/
inductive Slot3 where
  | s1 : Slot3
  | s2 : Slot3
  | s3 : Slot3
  deriving DecidableEq, Repr

def allSlots3 : List Slot3 := [.s1, .s2, .s3]

def S3.apply : S3 → Slot3 → Slot3
  | .p123, .s1 => .s1 | .p123, .s2 => .s2 | .p123, .s3 => .s3
  | .p132, .s1 => .s1 | .p132, .s2 => .s3 | .p132, .s3 => .s2
  | .p213, .s1 => .s2 | .p213, .s2 => .s1 | .p213, .s3 => .s3
  | .p231, .s1 => .s2 | .p231, .s2 => .s3 | .p231, .s3 => .s1
  | .p312, .s1 => .s3 | .p312, .s2 => .s1 | .p312, .s3 => .s2
  | .p321, .s1 => .s3 | .p321, .s2 => .s2 | .p321, .s3 => .s1

def Slot3.toFin : Slot3 → Fin 7
  | .s1 => 1
  | .s2 => 2
  | .s3 => 3

/-- Moved-slot predicate `j ∈ Mov(α)` iff `α(j) ≠ j`. -/
def S3.isMoved (α : S3) (j : Slot3) : Bool :=
  decide (α.apply j ≠ j)

def S3.isTransposition : S3 → Bool
  | .p132 | .p213 | .p321 => true
  | _ => false

def S3.isThreeCycle : S3 → Bool
  | .p231 | .p312 => true
  | _ => false

/-- Every nonidentity element of `S_3` is a transposition or a three-cycle. -/
theorem S3.nonid_cases (α : S3) (h : α ≠ .p123) :
    α.isTransposition = true ∨ α.isThreeCycle = true := by
  cases α <;> simp_all [S3.isTransposition, S3.isThreeCycle]

/-- High-pair permutation `β ∈ S_2 = {I, S}`. -/
inductive S2 where
  | id : S2
  | swap : S2
  deriving DecidableEq, Repr

def allS2 : List S2 := [.id, .swap]

/-- Carrier parameter triple `(h, α, β) ∈ {3, 4, 5} × S_3 × S_2`. -/
structure CarrierParam where
  h : HSlot
  alpha : S3
  beta : S2
  deriving DecidableEq, Repr

/-- The 36 ambient carrier parameter cells `C_amb^(7)`. -/
def allAmbient : List CarrierParam :=
  allHSlots.flatMap fun h =>
    allS3.flatMap fun α =>
      allS2.map fun β => ⟨h, α, β⟩

/-- The single predecessor exception `(3, e, I)`. -/
def predParam : CarrierParam := ⟨.h3, .p123, .id⟩

/-- The 35-context selected carrier `C_sel^(7) = C_amb^(7) \ {(3, e, I)}`. -/
def allSelected : List CarrierParam :=
  allAmbient.filter (fun c => decide (c ≠ predParam))

theorem ambient_selected_counts :
    allAmbient.length = 36 ∧
    allSelected.length = 35 ∧
    (allSelected.filter (fun c => decide (c.alpha ≠ .p123))).length = 30 ∧
    (allSelected.filter (fun c => decide (c.alpha = .p123))).length = 5 := by
  decide

/-- Coordinate map `λ(1) = 1`, `λ(2) = 2`, `λ(3) = h`. -/
def lambdaCoord (h : HSlot) : Slot3 → Fin 7
  | .s1 => 1
  | .s2 => 2
  | .s3 => h.toFin

/-- Lemma 5.1, equations (5.2)–(5.3): reconstruct the rooted defect `d : Fin 7 → Fin 7`
from `(h, α, β)`. -/
def defectOfParam (c : CarrierParam) : Fin 7 → Fin 7 :=
  let a1 := (c.alpha.apply .s1).toFin
  let a2 := (c.alpha.apply .s2).toFin
  let a3 := (c.alpha.apply .s3).toFin
  let b1 : Fin 7 := match c.beta with | .id => 4 | .swap => 5
  let b2 : Fin 7 := match c.beta with | .id => 5 | .swap => 4
  fun i =>
    match i.val with
    | 0 => 0
    | 1 => a1
    | 2 => a2
    | 3 => match c.h with | .h3 => a3 | .h4 => b1 | .h5 => b1
    | 4 => match c.h with | .h3 => b1 | .h4 => a3 | .h5 => b2
    | 5 => match c.h with | .h3 => b2 | .h4 => b2 | .h5 => a3
    | _ => 0

/-- Tuple representation of a rooted defect's permutation `π ∈ S_5` on `{1..5}`. -/
abbrev Perm5 := Fin 7 × Fin 7 × Fin 7 × Fin 7 × Fin 7

def perm5OfParam (c : CarrierParam) : Perm5 :=
  let d := defectOfParam c
  (d 1, d 2, d 3, d 4, d 5)

def defectOfPerm5 (p : Perm5) : Fin 7 → Fin 7 :=
  let (p1, p2, p3, p4, p5) := p
  fun i =>
    match i.val with
    | 0 => 0
    | 1 => p1
    | 2 => p2
    | 3 => p3
    | 4 => p4
    | 5 => p5
    | _ => 0

/-- All 120 permutations of `{1, 2, 3, 4, 5}`, built tail-recursively. -/
def allPerm5 : List Perm5 :=
  let vals : List (Fin 7) := [1, 2, 3, 4, 5]
  vals.foldl (fun acc p1 =>
    vals.foldl (fun acc p2 =>
      if p2 == p1 then acc else
      vals.foldl (fun acc p3 =>
        if p3 == p1 || p3 == p2 then acc else
        vals.foldl (fun acc p4 =>
          if p4 == p1 || p4 == p2 || p4 == p3 then acc else
          vals.foldl (fun acc p5 =>
            if p5 == p1 || p5 == p2 || p5 == p3 || p5 == p4 then acc else
            (p1, p2, p3, p4, p5) :: acc
          ) acc
        ) acc
      ) acc
    ) acc
  ) []

/-- Intrinsic carrier condition at `n = 7`: `{4, 5} ⊆ {π(3), π(4), π(5)}`. -/
def isCarrierPerm5 (p : Perm5) : Bool :=
  let (_, _, p3, p4, p5) := p
  let hi := [p3, p4, p5]
  hi.contains 4 && hi.contains 5

/-- Lemma 5.1 (carrier reconstruction):
1. Exactly 36 of the 120 rooted defects in `S_5` satisfy the carrier condition.
2. `perm5OfParam` is injective on `allAmbient`.
3. Every reconstructed defect satisfies the carrier condition, and every carrier
   defect in `S_5` arises from a unique `c ∈ allAmbient`.
4. Equations (5.2) hold: `d(λ(j)) = α(j)` for all `j ∈ {1, 2, 3}`. -/
def hasNoDups {α : Type} [BEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && hasNoDups xs

theorem nodup_of_hasNoDups {α : Type} [DecidableEq α] :
    ∀ l : List α, hasNoDups l = true → l.Nodup
  | [], _ => List.nodup_nil
  | x :: xs, h => by
    simp only [hasNoDups, Bool.and_eq_true, Bool.not_eq_true'] at h
    refine List.nodup_cons.2 ⟨?_, nodup_of_hasNoDups xs h.2⟩
    intro hmem
    have : xs.contains x = true := List.contains_iff_mem.2 hmem
    rw [this] at h
    exact Bool.false_ne_true h.1.symm

theorem lemma_5_1_carrier_reconstruction :
    allPerm5.length = 120 ∧
    (allPerm5.filter isCarrierPerm5).length = 36 ∧
    (allAmbient.map perm5OfParam).Nodup ∧
    allAmbient.all (fun c => isCarrierPerm5 (perm5OfParam c)) = true ∧
    (allPerm5.filter isCarrierPerm5).all (fun p => (allAmbient.map perm5OfParam).contains p) = true ∧
    allAmbient.all (fun c =>
      allSlots3.all (fun j =>
        decide (defectOfParam c (lambdaCoord c.h j) = (c.alpha.apply j).toFin))) = true := by
  refine ⟨rfl, rfl, nodup_of_hasNoDups _ rfl, rfl, rfl, rfl⟩

/-! ### Lemma 5.2 (packet recursion (K)) -/

/-- The entry word `d · p² d · p² d` creating the extremal rank-4 carrier. -/
def carrierEntryWord : Word :=
  [.d, .p, .p, .d, .p, .p, .d]

/-- Equation (K) coordinates `(F4, D1, D2, s)` for a carrier parameter `c`. -/
structure RoleState4 where
  f4 : Fin 7
  d1 : Fin 7
  d2 : Fin 7
  s  : Fin 7
  deriving DecidableEq, Repr

/-- Formula (K) from Lemma 5.2. -/
def sourceState4 (c : CarrierParam) : RoleState4 :=
  let d := defectOfParam c
  let a2 := (c.alpha.apply .s2).toFin
  let a3 := (c.alpha.apply .s3).toFin
  { f4 := 0
    d1 := a2
    d2 := d (rot (rot a2))
    s  := d (rot (rot a3)) }

/-- Direct mass vector of a rank-4 role state (4 distinct coordinates with masses 2, 2, 2, 1). -/
def RoleState4.toMass (st : RoleState4) : Mass 7 :=
  fun y =>
    (if y = st.f4 then 2 else 0) +
    (if y = st.d1 then 2 else 0) +
    (if y = st.d2 then 2 else 0) +
    (if y = st.s  then 1 else 0)

def RoleState4.distinct (st : RoleState4) : Bool :=
  st.f4 ≠ st.d1 && st.f4 ≠ st.d2 && st.f4 ≠ st.s &&
  st.d1 ≠ st.d2 && st.d1 ≠ st.s && st.d2 ≠ st.s

/-- Lemma 5.2 (packet recursion (K)): for all 36 ambient carrier parameters `c`,
1. The four coordinates in (K) are pairwise distinct.
2. The mass vector produced by `d · p² d · p² d` from `1` equals `(sourceState4 c).toMass`.
3. Every atom's packet identity matches (K):
   - `{0, 6}` (initial fusion) lands at `D2 = π(α(2) + 2)`;
   - `{4, 5}` (first `p² d` fusion) lands at `D1 = α(2)`;
   - the two atoms fused by the second `p² d` land at `F4 = 0`;
   - the unique singleton lands at `s = π(α(3) + 2)`. -/
theorem lemma_5_2_packet_recursion :
    allAmbient.all (fun c =>
      let d := defectOfParam c
      let st := sourceState4 c
      let μ := runMass d carrierEntryWord (uniformMass 7)
      let f := applyWord d carrierEntryWord
      st.distinct &&
      (List.finRange 7).all (fun y => decide (μ y = st.toMass y)) &&
      decide (f 0 = st.d2) &&
      decide (f 6 = st.d2) &&
      (List.finRange 7).all (fun x =>
        if d x == 4 || d x == 5 then decide (f x = st.d1) else true) &&
      decide (maturity 7 μ = 9)) = true := by
  decide

/-! ### Definition 5.3: role states, heavy-comb corridors, and moved-slot relation `W_j` -/

/-- Incoming mass-two packet choice in a heavy-comb (`C4`) first corridor. -/
inductive IncomingRole where
  | d1 : IncomingRole
  | d2 : IncomingRole
  deriving DecidableEq, Repr

/-- Rank-3 role state after fusing `F4` with `D_in` into heavy mass-4 packet `h4`. -/
structure RoleState3 where
  h4 : Fin 7
  dr : Fin 7
  s  : Fin 7
  deriving DecidableEq, Repr

def RoleState3.distinct (st : RoleState3) : Bool :=
  st.h4 ≠ st.dr && st.h4 ≠ st.s && st.dr ≠ st.s

def RoleState3.toMass (st : RoleState3) : Mass 7 :=
  fun y =>
    (if y = st.h4 then 4 else 0) +
    (if y = st.dr then 2 else 0) +
    (if y = st.s  then 1 else 0)

/-- Rank-2 heavy-comb terminal state: mass 6 at `0`, singleton at `s`. -/
def heavyCombTargetMass (s : Fin 7) : Mass 7 :=
  fun y => (if y = 0 then 6 else 0) + (if y = s then 1 else 0)

/-- Step a rank-4 role state by one letter (without checking rank preservation). -/
def stepRole4 (d : Fin 7 → Fin 7) (a : Letter) (st : RoleState4) : RoleState4 :=
  { f4 := applyLetter d a st.f4
    d1 := applyLetter d a st.d1
    d2 := applyLetter d a st.d2
    s  := applyLetter d a st.s }

/-- Step a rank-3 role state by one letter. -/
def stepRole3 (d : Fin 7 → Fin 7) (a : Letter) (st : RoleState3) : RoleState3 :=
  { h4 := applyLetter d a st.h4
    dr := applyLetter d a st.dr
    s  := applyLetter d a st.s }

/-- Execute a rank-preserving prefix on `RoleState4`, returning `none` on early fusion. -/
def runPrefix4 (d : Fin 7 → Fin 7) : Word → RoleState4 → Option RoleState4
  | [], st => if st.distinct then some st else none
  | a :: w, st =>
    if !st.distinct then none
    else runPrefix4 d w (stepRole4 d a st)

/-- Execute a rank-preserving prefix on `RoleState3`, returning `none` on early fusion. -/
def runPrefix3 (d : Fin 7 → Fin 7) : Word → RoleState3 → Option RoleState3
  | [], st => if st.distinct then some st else none
  | a :: w, st =>
    if !st.distinct then none
    else runPrefix3 d w (stepRole3 d a st)

/-- Check whether `(x, y)` occupies the kernel `{0, 6}` of `d`. -/
def isKernelPair (x y : Fin 7) : Bool :=
  (x == 0 && y == 6) || (x == 6 && y == 0)

/-- Execute a strict first heavy-comb corridor `w₁ = u₁ ++ [d]` from `st4`
with incoming packet `inc`, returning the resulting rank-3 state `(0, d_rem, s_out)`
iff `u₁` is rank-preserving and the final `d` fuses `F4` with `inc`. -/
def runFirstHeavyComb (d : Fin 7 → Fin 7) (inc : IncomingRole)
    (w₁ : Word) (st4 : RoleState4) : Option RoleState3 :=
  match w₁.reverse with
  | .d :: revPref =>
    match runPrefix4 d revPref.reverse st4 with
    | none => none
    | some pre =>
      let incCoord := match inc with | .d1 => pre.d1 | .d2 => pre.d2
      let remCoord := match inc with | .d1 => pre.d2 | .d2 => pre.d1
      if isKernelPair pre.f4 incCoord then
        let out : RoleState3 := { h4 := 0, dr := d remCoord, s := d pre.s }
        if out.distinct then some out else none
      else none
  | _ => none

/-- Execute a strict second heavy-comb corridor `w₂ = u₂ ++ [d]` from `st3`,
returning the final singleton coordinate `s_out` iff `u₂` is rank-preserving
and the final `d` fuses `h4` with `dr`. -/
def runSecondHeavyComb (d : Fin 7 → Fin 7) (w₂ : Word) (st3 : RoleState3) : Option (Fin 7) :=
  match w₂.reverse with
  | .d :: revPref =>
    match runPrefix3 d revPref.reverse st3 with
    | none => none
    | some pre =>
      if isKernelPair pre.h4 pre.dr then
        let sOut := d pre.s
        if sOut ≠ 0 then some sOut else none
      else none
  | _ => none

/-- Check whether the incoming packet `inc` traverses the tagged edge
`tagCoord → d(tagCoord)` during a `d`-letter of `w₁`. -/
def touchedFirst (d : Fin 7 → Fin 7) (inc : IncomingRole) (tagCoord : Fin 7) :
    Word → RoleState4 → Bool
  | [], _ => false
  | a :: w, st =>
    let hit := match a with
      | .d =>
        let incCoord := match inc with | .d1 => st.d1 | .d2 => st.d2
        incCoord == tagCoord
      | .p => false
    hit || touchedFirst d inc tagCoord w (stepRole4 d a st)

/-- Check whether `dr` traverses the tagged edge `tagCoord → d(tagCoord)`
during a `d`-letter of `w₂`. -/
def touchedSecond (d : Fin 7 → Fin 7) (tagCoord : Fin 7) :
    Word → RoleState3 → Bool
  | [], _ => false
  | a :: w, st =>
    let hit := match a with
      | .d => st.dr == tagCoord
      | .p => false
    hit || touchedSecond d tagCoord w (stepRole3 d a st)

/-- Fixed-endpoint minimality for a strict corridor from `src` to `target`:
no strictly shorter word reaches the same mass endpoint `target`. -/
def IsEndpointShortest (d : Fin 7 → Fin 7) (src target : Mass 7) (w : Word) : Prop :=
  runMass d w src = target ∧
  ∀ w' : Word, runMass d w' src = target → w.length ≤ w'.length

/-- Complete Definition 5.3 membership in `W_j(c)` with landing offset `sOut`:
a role-compatible, endpoint-normalized Type-II heavy-comb `(w₁, w₂)`
(`ℓ₁ ≥ 8`, `ℓ₁ + ℓ₂ ≤ 20`) whose incoming packet traverses `λ(j) → α(j)`
during its own fusion corridor, landing the singleton at `sOut`. -/
def InMovedSlotRel (c : CarrierParam) (j : Slot3)
    (w₁ w₂ : Word) (sOut : Fin 7) : Prop :=
  let d := defectOfParam c
  let src4 := sourceState4 c
  let tag := lambdaCoord c.h j
  ∃ inc : IncomingRole, ∃ st3 : RoleState3,
    runFirstHeavyComb d inc w₁ src4 = some st3 ∧
    runSecondHeavyComb d w₂ st3 = some sOut ∧
    IsEndpointShortest d src4.toMass st3.toMass w₁ ∧
    IsEndpointShortest d st3.toMass (heavyCombTargetMass sOut) w₂ ∧
    w₁.length ≥ 8 ∧
    w₁.length + w₂.length ≤ 20 ∧
    (touchedFirst d inc tag w₁ src4 = true ∨ touchedSecond d tag w₂ st3 = true)

end Rime.Paper27.N7
