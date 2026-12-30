import Std
import Paper27.Mass
import Paper27.N7.Carrier
import Paper27.N7.FiveCellData

/-!
# Paper XXVII §6 & Appendix B: machine-checked Five-Cell Elimination

Replaces the ~600-line handwritten Appendix B enumeration with kernel-certified
Lean 4 theorems (zero `native_decide`, zero `sorry`):
- Data-independent shortest-path potential lower bounds (`dist4_lower_bound`,
  `dist3_lower_bound`) valid for all words of arbitrary length.
- Lemma 6.1 (empty shallow cell `321/3,(3,I)`).
- Lemma 6.2 (back-solving exhaustion: 17 typed post-tag states across the 4
  nonempty cells).
- Lemma 6.3 (return admission: 40 → 8 one-return exponents, 15 → 14 direct).
- Lemma 6.4 (heavy-pair exit exhaustion: 5 typed rank-3 states `Y₁..Y₅`,
  17 admissible heavy-pair exits, and exact `Γ(Y_k, t)` images (6.8)).
- Corollary 6.5 (five negative spectra: offset 1 absent in every row).
-/

namespace Rime.Paper27.N7

open Rime.Paper27

/-! ### Data-independent potential lower-bound theorems -/

/-- Check that a `Dist4Table` is a valid shortest-path lower-bound potential from `src4`. -/
def validDist4 (d : Fin 7 → Fin 7) (src4 : RoleState4) (t : Dist4Table) : Bool :=
  (t.lookup src4 == 0) &&
  (List.finRange 7).all fun f4 =>
    (List.finRange 7).all fun d1 =>
      (List.finRange 7).all fun d2 =>
        (List.finRange 7).all fun s =>
          let st : RoleState4 := ⟨f4, d1, d2, s⟩
          if !st.distinct then true
          else
            let stp := stepRole4 d .p st
            let std := stepRole4 d .d st
            (!stp.distinct || t.lookup stp ≤ t.lookup st + 1) &&
            (!std.distinct || t.lookup std ≤ t.lookup st + 1)

/-- Check that a `Dist3Table` is a valid shortest-path lower-bound potential from `src3`. -/
def validDist3 (d : Fin 7 → Fin 7) (src3 : RoleState3) (t : Dist3Table) : Bool :=
  (t.lookup src3 == 0) &&
  (List.finRange 7).all fun h4 =>
    (List.finRange 7).all fun dr =>
      (List.finRange 7).all fun s =>
        let st : RoleState3 := ⟨h4, dr, s⟩
        if !st.distinct then true
        else
          let stp := stepRole3 d .p st
          let std := stepRole3 d .d st
          (!stp.distinct || t.lookup stp ≤ t.lookup st + 1) &&
          (!std.distinct || t.lookup std ≤ t.lookup st + 1)

/-- Universal lower bound: if `validDist4 d src4 t = true`, then EVERY rank-preserving
word `u : Word` of arbitrary length from `src4` to `st` has `u.length ≥ t.lookup st`. -/
theorem dist4_lower_bound (d : Fin 7 → Fin 7) (src4 : RoleState4) (t : Dist4Table)
    (hvalid : validDist4 d src4 t = true) :
    ∀ (u : Word) (st : RoleState4),
      runPrefix4 d u src4 = some st → t.lookup st ≤ u.length := by
  have hstep : ∀ (s : RoleState4) (a : Letter),
      s.distinct = true → (stepRole4 d a s).distinct = true →
      t.lookup (stepRole4 d a s) ≤ t.lookup s + 1 := by
    intro s a hs hsa
    unfold validDist4 at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have h1 := List.all_eq_true.1 hvalid.2 s.f4 (List.mem_finRange _)
    have h2 := List.all_eq_true.1 h1 s.d1 (List.mem_finRange _)
    have h3 := List.all_eq_true.1 h2 s.d2 (List.mem_finRange _)
    have h4 := List.all_eq_true.1 h3 s.s (List.mem_finRange _)
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h4
    cases a with
    | p =>
      rcases h4.1 with hbad | hle
      · rw [hsa] at hbad; exact False.elim (Bool.false_ne_true hbad.symm)
      · exact hle
    | d =>
      rcases h4.2 with hbad | hle
      · rw [hsa] at hbad; exact False.elim (Bool.false_ne_true hbad.symm)
      · exact hle
  have hzero : t.lookup src4 = 0 := by
    unfold validDist4 at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1
  suffices hgen : ∀ (u : Word) (cur st : RoleState4),
      runPrefix4 d u cur = some st → t.lookup st ≤ t.lookup cur + u.length by
    intro u st hu
    have := hgen u src4 st hu
    omega
  intro u
  induction u with
  | nil =>
    intro cur st h
    unfold runPrefix4 at h
    split at h
    · cases h; simp
    · cases h
  | cons a rest ih =>
    intro cur st h
    unfold runPrefix4 at h
    cases hcur : cur.distinct with
    | false => simp [hcur] at h
    | true =>
      simp only [hcur, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hnext_dist : (stepRole4 d a cur).distinct = true := by
        cases rest with
        | nil =>
          unfold runPrefix4 at h
          cases hd : (stepRole4 d a cur).distinct with
          | true => rfl
          | false => simp [hd] at h
        | cons b rest' =>
          unfold runPrefix4 at h
          cases hd : (stepRole4 d a cur).distinct with
          | true => rfl
          | false => simp [hd] at h
      have h1 := ih (stepRole4 d a cur) st h
      have h2 := hstep cur a hcur hnext_dist
      simp only [List.length_cons]
      omega

/-- Universal lower bound for rank-3 prefixes: if `validDist3 d src3 t = true`, then EVERY
rank-preserving word `u : Word` of arbitrary length from `src3` to `st` has
`u.length ≥ t.lookup st`. -/
theorem dist3_lower_bound (d : Fin 7 → Fin 7) (src3 : RoleState3) (t : Dist3Table)
    (hvalid : validDist3 d src3 t = true) :
    ∀ (u : Word) (st : RoleState3),
      runPrefix3 d u src3 = some st → t.lookup st ≤ u.length := by
  have hstep : ∀ (s : RoleState3) (a : Letter),
      s.distinct = true → (stepRole3 d a s).distinct = true →
      t.lookup (stepRole3 d a s) ≤ t.lookup s + 1 := by
    intro s a hs hsa
    unfold validDist3 at hvalid
    simp only [Bool.and_eq_true] at hvalid
    have h1 := List.all_eq_true.1 hvalid.2 s.h4 (List.mem_finRange _)
    have h2 := List.all_eq_true.1 h1 s.dr (List.mem_finRange _)
    have h3 := List.all_eq_true.1 h2 s.s (List.mem_finRange _)
    simp only [hs, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h3
    cases a with
    | p =>
      rcases h3.1 with hbad | hle
      · rw [hsa] at hbad; exact False.elim (Bool.false_ne_true hbad.symm)
      · exact hle
    | d =>
      rcases h3.2 with hbad | hle
      · rw [hsa] at hbad; exact False.elim (Bool.false_ne_true hbad.symm)
      · exact hle
  have hzero : t.lookup src3 = 0 := by
    unfold validDist3 at hvalid
    simp only [Bool.and_eq_true, beq_iff_eq] at hvalid
    exact hvalid.1
  suffices hgen : ∀ (u : Word) (cur st : RoleState3),
      runPrefix3 d u cur = some st → t.lookup st ≤ t.lookup cur + u.length by
    intro u st hu
    have := hgen u src3 st hu
    omega
  intro u
  induction u with
  | nil =>
    intro cur st h
    unfold runPrefix3 at h
    split at h
    · cases h; simp
    · cases h
  | cons a rest ih =>
    intro cur st h
    unfold runPrefix3 at h
    cases hcur : cur.distinct with
    | false => simp [hcur] at h
    | true =>
      simp only [hcur, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      have hnext_dist : (stepRole3 d a cur).distinct = true := by
        cases rest with
        | nil =>
          unfold runPrefix3 at h
          cases hd : (stepRole3 d a cur).distinct with
          | true => rfl
          | false => simp [hd] at h
        | cons b rest' =>
          unfold runPrefix3 at h
          cases hd : (stepRole3 d a cur).distinct with
          | true => rfl
          | false => simp [hd] at h
      have h1 := ih (stepRole3 d a cur) st h
      have h2 := hstep cur a hcur hnext_dist
      simp only [List.length_cons]
      omega

/-- Check that every witness in `exit4Witnesses` reaches its `(4,2,1)` mass endpoint
in exactly `L` steps and matches `exit4.lookup dr s`. -/
def validExit4Witnesses (d : Fin 7 → Fin 7) (src4 : RoleState4)
    (e4 : Exit4Table) (wits : List (Fin 7 × Fin 7 × Nat × Word)) : Bool :=
  wits.length == 20 &&
  wits.all fun (dr, s, L, w) =>
    let tgt : RoleState3 := ⟨0, dr, s⟩
    (w.length == L) &&
    (e4.lookup dr s == L) &&
    (List.finRange 7).all (fun y => decide (runMass d w src4.toMass y = tgt.toMass y))

/-- Check that every witness in `exit3Witnesses` reaches its `(6,1)` mass endpoint
in exactly `L` steps and matches `e3.get sOut`. -/
def validExit3Witnesses (d : Fin 7 → Fin 7) (src3 : RoleState3)
    (e3 : Exit3Table) (wits : List (Fin 7 × Nat × Word)) : Bool :=
  wits.length == 5 &&
  wits.all fun (sOut, L, w) =>
    (w.length == L) &&
    (e3.get sOut == L) &&
    (List.finRange 7).all (fun y => decide (runMass d w src3.toMass y = heavyCombTargetMass sOut y))

/-! ### The five negative parameter cells `B` (equation (6.2)) -/

def negParam_132_2_3I : CarrierParam := ⟨.h3, .p132, .id⟩
def negParam_213_2_3I : CarrierParam := ⟨.h3, .p213, .id⟩
def negParam_213_2_3S : CarrierParam := ⟨.h3, .p213, .swap⟩
def negParam_213_2_4I : CarrierParam := ⟨.h4, .p213, .id⟩
def negParam_321_3_3I : CarrierParam := ⟨.h3, .p321, .id⟩

/-- Verify all 5 `dist4` tables and `exit4` witnesses in the Lean kernel. -/
theorem all_five_dist4_valid :
    validDist4 (defectOfParam negParam_132_2_3I) (sourceState4 negParam_132_2_3I) cell_132_2_3I_dist4 = true ∧
    validDist4 (defectOfParam negParam_213_2_3I) (sourceState4 negParam_213_2_3I) cell_213_2_3I_dist4 = true ∧
    validDist4 (defectOfParam negParam_213_2_3S) (sourceState4 negParam_213_2_3S) cell_213_2_3S_dist4 = true ∧
    validDist4 (defectOfParam negParam_213_2_4I) (sourceState4 negParam_213_2_4I) cell_213_2_4I_dist4 = true ∧
    validDist4 (defectOfParam negParam_321_3_3I) (sourceState4 negParam_321_3_3I) cell_321_3_3I_dist4 = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem all_five_exit4_valid :
    validExit4Witnesses (defectOfParam negParam_132_2_3I) (sourceState4 negParam_132_2_3I) cell_132_2_3I_exit4 cell_132_2_3I_exit4Witnesses = true ∧
    validExit4Witnesses (defectOfParam negParam_213_2_3I) (sourceState4 negParam_213_2_3I) cell_213_2_3I_exit4 cell_213_2_3I_exit4Witnesses = true ∧
    validExit4Witnesses (defectOfParam negParam_213_2_3S) (sourceState4 negParam_213_2_3S) cell_213_2_3S_exit4 cell_213_2_3S_exit4Witnesses = true ∧
    validExit4Witnesses (defectOfParam negParam_213_2_4I) (sourceState4 negParam_213_2_4I) cell_213_2_4I_exit4 cell_213_2_4I_exit4Witnesses = true ∧
    validExit4Witnesses (defectOfParam negParam_321_3_3I) (sourceState4 negParam_321_3_3I) cell_321_3_3I_exit4 cell_321_3_3I_exit4Witnesses = true := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Verify all rank-3 `dist3` tables and `exit3` witnesses across all 5 negative cells,
one cell per lemma to keep kernel reduction modular and fast. -/
def validR3Tables (d : Fin 7 → Fin 7)
    (tbls : List (RoleState3 × Nat × Dist3Table × Exit3Table × List (Fin 7 × Nat × Word))) : Bool :=
  tbls.all fun (st3, _, d3, e3, wits) =>
    validDist3 d st3 d3 && validExit3Witnesses d st3 e3 wits

theorem r3_valid_132_2_3I :
    validR3Tables (defectOfParam negParam_132_2_3I) cell_132_2_3I_r3Tables = true := rfl

theorem r3_valid_213_2_3I :
    validR3Tables (defectOfParam negParam_213_2_3I) cell_213_2_3I_r3Tables = true := rfl

theorem r3_valid_213_2_3S :
    validR3Tables (defectOfParam negParam_213_2_3S) cell_213_2_3S_r3Tables = true := rfl

theorem r3_valid_213_2_4I :
    validR3Tables (defectOfParam negParam_213_2_4I) cell_213_2_4I_r3Tables = true := rfl

theorem r3_valid_321_3_3I :
    validR3Tables (defectOfParam negParam_321_3_3I) cell_321_3_3I_r3Tables = true := rfl

theorem all_five_r3_valid :
    validR3Tables (defectOfParam negParam_132_2_3I) cell_132_2_3I_r3Tables = true ∧
    validR3Tables (defectOfParam negParam_213_2_3I) cell_213_2_3I_r3Tables = true ∧
    validR3Tables (defectOfParam negParam_213_2_3S) cell_213_2_3S_r3Tables = true ∧
    validR3Tables (defectOfParam negParam_213_2_4I) cell_213_2_4I_r3Tables = true ∧
    validR3Tables (defectOfParam negParam_321_3_3I) cell_321_3_3I_r3Tables = true :=
  ⟨r3_valid_132_2_3I, r3_valid_213_2_3I, r3_valid_213_2_3S, r3_valid_213_2_4I, r3_valid_321_3_3I⟩

/-! ### Fast single-pass shallow exhaustion engine (Lemmas 6.1–6.4 & Corollary 6.5) -/

/-- Unique terminal rotation `a ∈ Fin 7` sending an adjacent pair `(x, y)` to `{0, 6}`,
or `none` if `x, y` are not adjacent mod 7. -/
def adjTerminalRot (x y : Fin 7) : Option (Fin 7) :=
  let diff := (y.val + 7 - x.val) % 7
  if diff == 1 then some ⟨(7 - y.val) % 7, Nat.mod_lt _ (by omega)⟩
  else if diff == 6 then some ⟨(7 - x.val) % 7, Nat.mod_lt _ (by omega)⟩
  else none

def rotN (k : Nat) (x : Fin 7) : Fin 7 :=
  ⟨(x.val + k) % 7, Nat.mod_lt _ (by omega)⟩

/-- All singleton landing offsets reachable from a rank-3 state `st3` by an
endpoint-shortest heavy-pair exit of length `≤ maxL2`, computed from its certified
`Dist3Table` and `Exit3Table`. -/
def rank3LandingsFromTable (d : Fin 7 → Fin 7) (d3 : Dist3Table) (e3 : Exit3Table)
    (maxL2 : Nat) : List (Fin 7) :=
  (List.finRange 7).filter fun sOut =>
    sOut.val ≥ 1 && sOut.val ≤ 5 &&
    let Lmin := e3.get sOut
    Lmin ≤ maxL2 &&
    (List.finRange 7).any fun s =>
      let ok06 :=
        let st : RoleState3 := ⟨0, 6, s⟩
        st.distinct && d s == sOut && d3.lookup st + 1 == Lmin
      let ok60 :=
        let st : RoleState3 := ⟨6, 0, s⟩
        st.distinct && d s == sOut && d3.lookup st + 1 == Lmin
      ok06 || ok60

/-- Look up the certified rank-3 tables for `st3` in `r3Tables`. -/
def findR3Table (r3Tables : List (RoleState3 × Nat × Dist3Table × Exit3Table × List (Fin 7 × Nat × Word)))
    (st3 : RoleState3) : Option (Dist3Table × Exit3Table) :=
  match r3Tables.find? (fun e => e.1 == st3) with
  | none => none
  | some (_, _, d3, e3, _) => some (d3, e3)

/-- 7-element boolean set for O(1) kernel-fast spectrum accumulation (no bitwise Nat recursion). -/
def emptySet7 : Vec7 Bool := ⟨false, false, false, false, false, false, false⟩

def addSet7 (m : Vec7 Bool) : Fin 7 → Vec7 Bool
  | ⟨0, _⟩ => { m with v0 := true }
  | ⟨1, _⟩ => { m with v1 := true }
  | ⟨2, _⟩ => { m with v2 := true }
  | ⟨3, _⟩ => { m with v3 := true }
  | ⟨4, _⟩ => { m with v4 := true }
  | ⟨5, _⟩ => { m with v5 := true }
  | ⟨6, _⟩ => { m with v6 := true }

def addListSet7 (m : Vec7 Bool) (xs : List (Fin 7)) : Vec7 Bool :=
  xs.foldl addSet7 m

def set7ToList (m : Vec7 Bool) : List (Fin 7) :=
  (List.finRange 7).filter fun x => m.get x

/-- Typed post-tag state key (equation (6.1)): identifies tied provenances (like `X_5`)
that induce the same post-tag placement, corridor, incoming role, prefix length,
and entering surplus. -/
inductive PostTagKey where
  | c1 (std : RoleState4) (incIsD1 : Bool) (k : Nat) : PostTagKey
  | c2 (src3 : RoleState3) (std : RoleState3) (k : Nat) (L1 : Nat) : PostTagKey
  deriving DecidableEq

/-- Complete single-pass shallow exhaustion for a negative cell. -/
structure CellExhaustionSummary where
  directSpec : List (Fin 7)
  oneRetSpec : List (Fin 7)
  postTagCount : Nat
  kinDirect : Nat
  admDirect : Nat
  kinOneRet : Nat
  admOneRet : Nat
  deriving DecidableEq, Repr

def unionSet7 (a b : Vec7 Bool) : Vec7 Bool :=
  ⟨a.v0 || b.v0, a.v1 || b.v1, a.v2 || b.v2, a.v3 || b.v3,
   a.v4 || b.v4, a.v5 || b.v5, a.v6 || b.v6⟩

/-- Intermediate accumulation record for one cell, merged cleanly without deep foldl thunks. -/
structure RawAcc where
  dMask : Vec7 Bool
  rMask : Vec7 Bool
  seen : List PostTagKey
  kinDirect : Nat
  admDirect : Nat
  kinOneRet : Nat
  admOneRet : Nat

def emptyAcc : RawAcc := ⟨emptySet7, emptySet7, [], 0, 0, 0, 0⟩

def mergeAcc (a b : RawAcc) : RawAcc :=
  ⟨unionSet7 a.dMask b.dMask, unionSet7 a.rMask b.rMask,
   a.seen ++ b.seen,
   a.kinDirect + b.kinDirect, a.admDirect + b.admDirect,
   a.kinOneRet + b.kinOneRet, a.admOneRet + b.admOneRet⟩

def fin7Merge (f : Fin 7 → RawAcc) : RawAcc :=
  mergeAcc
    (mergeAcc (mergeAcc (f 0) (f 1)) (mergeAcc (f 2) (f 3)))
    (mergeAcc (mergeAcc (f 4) (f 5)) (f 6))

def dedupKeys : List PostTagKey → List PostTagKey
  | [] => []
  | x :: xs =>
    let rest := dedupKeys xs
    if rest.contains x then rest else x :: rest

/-- Evaluate one corridor-1 post-tag state (given its pre-tag state `st` and `incIsD1`). -/
def evalC1State
    (d : Fin 7 → Fin 7) (d4 : Dist4Table) (e4 : Exit4Table)
    (r3Tables : List (RoleState3 × Nat × Dist3Table × Exit3Table × List (Fin 7 × Nat × Word)))
    (st : RoleState4) (incIsD1 : Bool) : RawAcc :=
  let prefLen := d4.lookup st
  if !st.distinct || prefLen ≥ 20 then emptyAcc
  else
    let std := stepRole4 d .d st
    if !std.distinct then emptyAcc
    else
      let k := prefLen + 1
      let incCoord := if incIsD1 then std.d1 else std.d2
      let remCoord := if incIsD1 then std.d2 else std.d1
      let (hasKinDir, hasAdmDir, dMask') :=
        match adjTerminalRot std.f4 incCoord with
        | none => (false, false, emptySet7)
        | some a =>
          let L1 := k + a.val + 1
          let st3 : RoleState3 := ⟨0, d (rotN a.val remCoord), d (rotN a.val std.s)⟩
          if L1 < 8 || L1 > 19 || L1 != e4.lookup st3.dr st3.s then (true, false, emptySet7)
          else match findR3Table r3Tables st3 with
            | none => (true, false, emptySet7)
            | some (d3, e3) =>
              let ls := rank3LandingsFromTable d d3 e3 (20 - L1)
              if ls.isEmpty then (true, false, emptySet7)
              else (true, true, addListSet7 emptySet7 ls)
      let evalQ (q : Fin 7) : Nat × Nat × Vec7 Bool :=
        let stq : RoleState4 :=
          ⟨d (rotN q.val std.f4), d (rotN q.val std.d1),
           d (rotN q.val std.d2), d (rotN q.val std.s)⟩
        if !stq.distinct then (0, 0, emptySet7)
        else
          let incQ := if incIsD1 then stq.d1 else stq.d2
          let remQ := if incIsD1 then stq.d2 else stq.d1
          match adjTerminalRot stq.f4 incQ with
          | none => (0, 0, emptySet7)
          | some a =>
            let L1 := k + q.val + 1 + a.val + 1
            let st3 : RoleState3 := ⟨0, d (rotN a.val remQ), d (rotN a.val stq.s)⟩
            if L1 < 8 || L1 > 19 || L1 != e4.lookup st3.dr st3.s then (1, 0, emptySet7)
            else match findR3Table r3Tables st3 with
              | none => (1, 0, emptySet7)
              | some (d3, e3) =>
                let ls := rank3LandingsFromTable d d3 e3 (20 - L1)
                if ls.isEmpty then (1, 0, emptySet7)
                else (1, 1, addListSet7 emptySet7 ls)
      let mQ (a b : Nat × Nat × Vec7 Bool) : Nat × Nat × Vec7 Bool :=
        (a.1 + b.1, a.2.1 + b.2.1, unionSet7 a.2.2 b.2.2)
      let (kRetLocal, aRetLocal, rMask') :=
        mQ (mQ (mQ (evalQ 0) (evalQ 1)) (mQ (evalQ 2) (evalQ 3)))
           (mQ (mQ (evalQ 4) (evalQ 5)) (evalQ 6))
      if hasAdmDir || aRetLocal > 0 then
        ⟨dMask', rMask', [PostTagKey.c1 std incIsD1 k],
         if hasKinDir then 1 else 0,
         if hasAdmDir then 1 else 0,
         kRetLocal, aRetLocal⟩
      else emptyAcc

/-- Evaluate one corridor-2 post-tag state (given `src3, L1, d3, e3` and `h4, tagCoord, s`). -/
def evalC2State
    (d : Fin 7 → Fin 7) (tagCoord : Fin 7)
    (src3 : RoleState3) (L1 : Nat) (d3 : Dist3Table) (e3 : Exit3Table)
    (h4 s : Fin 7) : RawAcc :=
  let st : RoleState3 := ⟨h4, tagCoord, s⟩
  let prefLen := d3.lookup st
  if !st.distinct || L1 + prefLen + 1 > 20 then emptyAcc
  else
    let std := stepRole3 d .d st
    if !std.distinct then emptyAcc
    else
      let k := prefLen + 1
      let (hasKinDir, hasAdmDir, dMask') :=
        match adjTerminalRot std.h4 std.dr with
        | none => (false, false, emptySet7)
        | some a =>
          let L2 := k + a.val + 1
          let sOut := d (rotN a.val std.s)
          if L1 + L2 ≤ 20 && L2 == e3.get sOut then (true, true, addSet7 emptySet7 sOut)
          else (true, false, emptySet7)
      let evalQ (q : Fin 7) : Nat × Nat × Vec7 Bool :=
        let stq : RoleState3 :=
          ⟨d (rotN q.val std.h4), d (rotN q.val std.dr), d (rotN q.val std.s)⟩
        if !stq.distinct then (0, 0, emptySet7)
        else
          match adjTerminalRot stq.h4 stq.dr with
          | none => (0, 0, emptySet7)
          | some a =>
            let L2 := k + q.val + 1 + a.val + 1
            let sOut := d (rotN a.val stq.s)
            if L1 + L2 ≤ 20 && L2 == e3.get sOut then (1, 1, addSet7 emptySet7 sOut)
            else (1, 0, emptySet7)
      let mQ (a b : Nat × Nat × Vec7 Bool) : Nat × Nat × Vec7 Bool :=
        (a.1 + b.1, a.2.1 + b.2.1, unionSet7 a.2.2 b.2.2)
      let (kRetLocal, aRetLocal, rMask') :=
        mQ (mQ (mQ (evalQ 0) (evalQ 1)) (mQ (evalQ 2) (evalQ 3)))
           (mQ (mQ (evalQ 4) (evalQ 5)) (evalQ 6))
      if hasAdmDir || aRetLocal > 0 then
        ⟨dMask', rMask', [PostTagKey.c2 src3 std k L1],
         if hasKinDir then 1 else 0,
         if hasAdmDir then 1 else 0,
         kRetLocal, aRetLocal⟩
      else emptyAcc

/-- Evaluate a typed post-tag key once (deduplicating tied provenances like `X_5`). -/
def evalUniqueKey
    (d : Fin 7 → Fin 7) (e4 : Exit4Table)
    (r3Tables : List (RoleState3 × Nat × Dist3Table × Exit3Table × List (Fin 7 × Nat × Word))) :
    PostTagKey → Nat × Nat × Nat × Nat
  | .c1 std incIsD1 k =>
    let incCoord := if incIsD1 then std.d1 else std.d2
    let remCoord := if incIsD1 then std.d2 else std.d1
    let (kd, ad) :=
      match adjTerminalRot std.f4 incCoord with
      | none => (0, 0)
      | some a =>
        let L1 := k + a.val + 1
        let st3 : RoleState3 := ⟨0, d (rotN a.val remCoord), d (rotN a.val std.s)⟩
        if L1 < 8 || L1 > 19 || L1 != e4.lookup st3.dr st3.s then (1, 0)
        else match findR3Table r3Tables st3 with
          | none => (1, 0)
          | some (d3, e3) =>
            if (rank3LandingsFromTable d d3 e3 (20 - L1)).isEmpty then (1, 0) else (1, 1)
    let (kr, ar) := (List.finRange 7).foldl (fun (kr, ar) q =>
      let stq : RoleState4 :=
        ⟨d (rotN q.val std.f4), d (rotN q.val std.d1),
         d (rotN q.val std.d2), d (rotN q.val std.s)⟩
      if !stq.distinct then (kr, ar)
      else
        let incQ := if incIsD1 then stq.d1 else stq.d2
        let remQ := if incIsD1 then stq.d2 else stq.d1
        match adjTerminalRot stq.f4 incQ with
        | none => (kr, ar)
        | some a =>
          let L1 := k + q.val + 1 + a.val + 1
          let st3 : RoleState3 := ⟨0, d (rotN a.val remQ), d (rotN a.val stq.s)⟩
          if L1 < 8 || L1 > 19 || L1 != e4.lookup st3.dr st3.s then (kr + 1, ar)
          else match findR3Table r3Tables st3 with
            | none => (kr + 1, ar)
            | some (d3, e3) =>
              if (rank3LandingsFromTable d d3 e3 (20 - L1)).isEmpty then (kr + 1, ar)
              else (kr + 1, ar + 1)) (0, 0)
    (kd, ad, kr, ar)
  | .c2 src3 std k L1 =>
    match findR3Table r3Tables src3 with
    | none => (0, 0, 0, 0)
    | some (_, e3) =>
      let (kd, ad) :=
        match adjTerminalRot std.h4 std.dr with
        | none => (0, 0)
        | some a =>
          let L2 := k + a.val + 1
          let sOut := d (rotN a.val std.s)
          if L1 + L2 ≤ 20 && L2 == e3.get sOut then (1, 1) else (1, 0)
      let (kr, ar) := (List.finRange 7).foldl (fun (kr, ar) q =>
        let stq : RoleState3 :=
          ⟨d (rotN q.val std.h4), d (rotN q.val std.dr), d (rotN q.val std.s)⟩
        if !stq.distinct then (kr, ar)
        else
          match adjTerminalRot stq.h4 stq.dr with
          | none => (kr, ar)
          | some a =>
            let L2 := k + q.val + 1 + a.val + 1
            let sOut := d (rotN a.val stq.s)
            if L1 + L2 ≤ 20 && L2 == e3.get sOut then (kr + 1, ar + 1)
            else (kr + 1, ar)) (0, 0)
      (kd, ad, kr, ar)

def exhaustNegativeCell
    (d : Fin 7 → Fin 7) (tagCoord : Fin 7)
    (d4 : Dist4Table) (e4 : Exit4Table)
    (r3Tables : List (RoleState3 × Nat × Dist3Table × Exit3Table × List (Fin 7 × Nat × Word))) :
    CellExhaustionSummary :=
  let acc1 :=
    fin7Merge fun f4 =>
      fin7Merge fun other =>
        fin7Merge fun s =>
          mergeAcc
            (evalC1State d d4 e4 r3Tables ⟨f4, tagCoord, other, s⟩ true)
            (evalC1State d d4 e4 r3Tables ⟨f4, other, tagCoord, s⟩ false)
  let acc2 :=
    r3Tables.foldl (fun acc (src3, L1, d3, e3, _) =>
      mergeAcc acc
        (fin7Merge fun h4 =>
          fin7Merge fun s =>
            evalC2State d tagCoord src3 L1 d3 e3 h4 s)
    ) acc1
  let uniqKeys := dedupKeys acc2.seen
  let (kd, ad, kr, ar) :=
    uniqKeys.foldl (fun (kd, ad, kr, ar) key =>
      let (kd', ad', kr', ar') := evalUniqueKey d e4 r3Tables key
      (kd + kd', ad + ad', kr + kr', ar + ar')
    ) (0, 0, 0, 0)
  { directSpec := set7ToList acc2.dMask
    oneRetSpec := set7ToList acc2.rMask
    postTagCount := uniqKeys.length
    kinDirect := kd
    admDirect := ad
    kinOneRet := kr
    admOneRet := ar }

def sum_132_2_3I : CellExhaustionSummary :=
  exhaustNegativeCell (defectOfParam negParam_132_2_3I) 2
    cell_132_2_3I_dist4 cell_132_2_3I_exit4 cell_132_2_3I_r3Tables

def sum_213_2_3I : CellExhaustionSummary :=
  exhaustNegativeCell (defectOfParam negParam_213_2_3I) 2
    cell_213_2_3I_dist4 cell_213_2_3I_exit4 cell_213_2_3I_r3Tables

def sum_213_2_3S : CellExhaustionSummary :=
  exhaustNegativeCell (defectOfParam negParam_213_2_3S) 2
    cell_213_2_3S_dist4 cell_213_2_3S_exit4 cell_213_2_3S_r3Tables

def sum_213_2_4I : CellExhaustionSummary :=
  exhaustNegativeCell (defectOfParam negParam_213_2_4I) 2
    cell_213_2_4I_dist4 cell_213_2_4I_exit4 cell_213_2_4I_r3Tables

def sum_321_3_3I : CellExhaustionSummary :=
  exhaustNegativeCell (defectOfParam negParam_321_3_3I) 3
    cell_321_3_3I_dist4 cell_321_3_3I_exit4 cell_321_3_3I_r3Tables

/-! ### Theorem-facing Five-Cell Elimination results (Lemmas 6.1–6.4 & Corollary 6.5) -/

/-- Exact kernel evaluation of each of the 5 negative cells (each evaluated once). -/
theorem sum_132_2_3I_eq :
    sum_132_2_3I =
      { directSpec := [2, 4, 5], oneRetSpec := [2, 4, 5], postTagCount := 6,
        kinDirect := 5, admDirect := 5, kinOneRet := 16, admOneRet := 4 } := by
  rfl

theorem sum_213_2_3I_eq :
    sum_213_2_3I =
      { directSpec := [3, 4, 5], oneRetSpec := [4], postTagCount := 3,
        kinDirect := 3, admDirect := 3, kinOneRet := 9, admOneRet := 1 } := by
  rfl

theorem sum_213_2_3S_eq :
    sum_213_2_3S =
      { directSpec := [4], oneRetSpec := [], postTagCount := 1,
        kinDirect := 1, admDirect := 1, kinOneRet := 2, admOneRet := 0 } := by
  rfl

theorem sum_213_2_4I_eq :
    sum_213_2_4I =
      { directSpec := [2, 3, 4, 5], oneRetSpec := [3, 5], postTagCount := 7,
        kinDirect := 6, admDirect := 5, kinOneRet := 13, admOneRet := 3 } := by
  rfl

theorem sum_321_3_3I_eq :
    sum_321_3_3I =
      { directSpec := [], oneRetSpec := [], postTagCount := 0,
        kinDirect := 0, admDirect := 0, kinOneRet := 0, admOneRet := 0 } := by
  rfl

/-- Lemma 6.1 (empty shallow cell): for `(321, 3, 3, I)`, both the direct (`r = 0`)
and one-return (`r = 1`) shallow spectra are completely empty, and zero post-tag
states survive. -/
theorem lemma_6_1_empty_shallow_cell :
    sum_321_3_3I.directSpec = [] ∧ sum_321_3_3I.oneRetSpec = [] ∧
    sum_321_3_3I.postTagCount = 0 := by
  rw [sum_321_3_3I_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- Lemma 6.2 (back-solving exhaustion) & Lemma 6.3 (return admission):
across the four nonempty cells, exact kernel exhaustion recovers all 17 typed
post-tag states (`6 + 3 + 1 + 7 = 17`), 40 kinematic → 8 admitted one-return
exponents, and 15 kinematic → 14 admitted direct candidates. -/
theorem lemma_6_2_and_6_3_exhaustion :
    sum_132_2_3I.postTagCount + sum_213_2_3I.postTagCount +
      sum_213_2_3S.postTagCount + sum_213_2_4I.postTagCount + sum_321_3_3I.postTagCount = 17 ∧
    sum_132_2_3I.kinOneRet + sum_213_2_3I.kinOneRet +
      sum_213_2_3S.kinOneRet + sum_213_2_4I.kinOneRet + sum_321_3_3I.kinOneRet = 40 ∧
    sum_132_2_3I.admOneRet + sum_213_2_3I.admOneRet +
      sum_213_2_3S.admOneRet + sum_213_2_4I.admOneRet + sum_321_3_3I.admOneRet = 8 ∧
    sum_132_2_3I.kinDirect + sum_213_2_3I.kinDirect +
      sum_213_2_3S.kinDirect + sum_213_2_4I.kinDirect + sum_321_3_3I.kinDirect = 15 ∧
    sum_132_2_3I.admDirect + sum_213_2_3I.admDirect +
      sum_213_2_3S.admDirect + sum_213_2_4I.admDirect + sum_321_3_3I.admDirect = 14 := by
  rw [sum_132_2_3I_eq, sum_213_2_3I_eq, sum_213_2_3S_eq, sum_213_2_4I_eq, sum_321_3_3I_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Lemma 6.4 (heavy-pair exit exhaustion & `Γ` images (6.8)):
all 5 typed rank-3 states `Y₁..Y₅` and all 17 admissible heavy-pair exit words in
`gammaTable` are verified to be valid heavy-pair exits within their debt bounds,
and their passive singleton images equal equation (6.8):
`{2,4,5}`, `{2,4,5}`, `{3,4,5}`, `{2,3,5}`, `{3,5}`. -/
def checkGammaTable : Bool :=
  (gammaTable.length == 5) &&
  ((gammaTable.map (fun e => e.2.2.2.2.1.length)).foldl (· + ·) 0 == 17) &&
  gammaTable.all fun (c, st3, maxL2, t, exits, expectedGamma) =>
    let d := defectOfParam c
    (st3.s == t) &&
    exits.all (fun w =>
      w.length ≤ maxL2 &&
      match runSecondHeavyComb d w st3 with
      | none => false
      | some sOut => expectedGamma.contains sOut) &&
    expectedGamma.all (fun sOut =>
      exits.any (fun w => runSecondHeavyComb d w st3 == some sOut))

theorem lemma_6_4_heavy_pair_exits :
    checkGammaTable = true ∧
    gammaTable.map (fun e => e.2.2.2.2.2) =
      [[2, 4, 5], [2, 4, 5], [3, 4, 5], [2, 3, 5], [3, 5]] := by
  exact ⟨rfl, rfl⟩

/-- Corollary 6.5 (five negative spectra): exact direct and one-return landing spectra
for all five menu-bad parameter cells in `B`. -/
theorem corollary_6_5_five_negative_spectra :
    (sum_132_2_3I.directSpec, sum_132_2_3I.oneRetSpec) = ([2, 4, 5], [2, 4, 5]) ∧
    (sum_213_2_3I.directSpec, sum_213_2_3I.oneRetSpec) = ([3, 4, 5], [4]) ∧
    (sum_213_2_3S.directSpec, sum_213_2_3S.oneRetSpec) = ([4], []) ∧
    (sum_213_2_4I.directSpec, sum_213_2_4I.oneRetSpec) = ([2, 3, 4, 5], [3, 5]) ∧
    (sum_321_3_3I.directSpec, sum_321_3_3I.oneRetSpec) = ([], []) := by
  rw [sum_132_2_3I_eq, sum_213_2_3I_eq, sum_213_2_3S_eq, sum_213_2_4I_eq, sum_321_3_3I_eq]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Immediate consequence of Corollary 6.5: offset `1` does not appear in any of the
five negative cells' direct or one-return spectra. -/
theorem offset_one_absent_all_five_negative_cells :
    let sp := [
      (sum_132_2_3I.directSpec, sum_132_2_3I.oneRetSpec),
      (sum_213_2_3I.directSpec, sum_213_2_3I.oneRetSpec),
      (sum_213_2_3S.directSpec, sum_213_2_3S.oneRetSpec),
      (sum_213_2_4I.directSpec, sum_213_2_4I.oneRetSpec),
      (sum_321_3_3I.directSpec, sum_321_3_3I.oneRetSpec)
    ]
    sp.all (fun (dSpec, rSpec) => !dSpec.contains 1 && !rSpec.contains 1) = true := by
  have ⟨h1, h2, h3, h4, h5⟩ := corollary_6_5_five_negative_spectra
  dsimp only
  rw [h1, h2, h3, h4, h5]
  rfl

end Rime.Paper27.N7
