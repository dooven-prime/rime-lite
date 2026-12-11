import FusionLogEn.JointRadiusCompression

/-! # Integer lifts of actual atom trajectories

The source-order lift already records the integer dynamics of each raw
letter. This module folds those lifts along a word and connects the result
to the atom map of the actual singleton-seed execution.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogAllR FusionLogCompression

variable {n : ℕ} [NeZero n]

def liftedLetterStep (lift : SourceOrderLift n) : Letter → SourceOrderLift n
  | .p => lift.rotate
  | .d => lift.defect

def liftedWord (n : ℕ) [NeZero n] (word : List Letter) : SourceOrderLift n :=
  word.foldl liftedLetterStep (SourceOrderLift.seed n)

def liftedAtomPosition (n : ℕ) [NeZero n] (word : List Letter) (x : ℤ) : ℤ :=
  (liftedWord n word).map x

def liftedAtomMap (n : ℕ) [NeZero n] (word : List Letter) : ℤ → ℤ :=
  liftedAtomPosition n word

/-- The configuration-frame lift subtracts the number of global rotations from
the physical integer lift. Unlike `SourceOrderLift.map`, this coordinate is
nonincreasing through time: `p` leaves it fixed and a pull lowers it. -/
def configurationAtomPosition (n : ℕ) [NeZero n]
    (word : List Letter) (x : ℤ) : ℤ :=
  liftedAtomPosition n word x - (word.count .p : ℤ)

/-- Cursor residue in the configuration frame after a word. -/
def cursorResidue (word : List Letter) : ZMod n :=
  -(word.count .p : ZMod n)

omit [NeZero n] in
/-- Appending a suffix changes the cursor residue only by the suffix's
positive-rotation count. -/
theorem cursorResidue_append (pre suffix : List Letter) :
    cursorResidue (n := n) (pre ++ suffix) =
      cursorResidue pre - (suffix.count .p : ZMod n) := by
  simp [cursorResidue, List.count_append]
  ring

theorem liftedLetterStep_position (lift : SourceOrderLift n) (letter : Letter)
    (a : ZMod n) :
    (liftedLetterStep lift letter).position a =
      forwardMapStep lift.position letter a := by
  cases letter with
  | p => simp [liftedLetterStep, forwardMapStep, SourceOrderLift.rotate_position]
  | d =>
      simp [liftedLetterStep, forwardMapStep, SourceOrderLift.defect_position,
        collapsePosition]

theorem liftedWord_position_eq_forwardMapRun (lift : SourceOrderLift n)
    (word : List Letter) (a : ZMod n) :
    (word.foldl liftedLetterStep lift).position a =
      forwardMapRun lift.position word a := by
  induction word generalizing lift with
  | nil => rfl
  | cons letter rest ih =>
      change (rest.foldl liftedLetterStep (liftedLetterStep lift letter)).position a =
        forwardMapRun (forwardMapStep lift.position letter) rest a
      rw [ih (liftedLetterStep lift letter)]
      have hmap : (liftedLetterStep lift letter).position =
          forwardMapStep lift.position letter := by
        funext x
        exact liftedLetterStep_position lift letter x
      rw [hmap]

theorem liftedAtomPosition_monotone (word : List Letter) :
    Monotone (liftedAtomPosition n word) :=
  (liftedWord n word).monotone

theorem liftedAtomPosition_periodic (word : List Letter) (x k : ℤ) :
    liftedAtomPosition n word (x + k * n) =
      liftedAtomPosition n word x + k * n :=
  (liftedWord n word).periodic x k

@[simp] theorem configurationAtomPosition_append_p
    (word : List Letter) (x : ℤ) :
    configurationAtomPosition n (word ++ [.p]) x =
      configurationAtomPosition n word x := by
  simp [configurationAtomPosition, liftedAtomPosition, liftedWord,
    liftedLetterStep, SourceOrderLift.rotate]

theorem configurationAtomPosition_append_d
    (word : List Letter) (x : ℤ) :
    configurationAtomPosition n (word ++ [.d]) x =
      if ((liftedWord n word).map x : ZMod n) = 1 then
        configurationAtomPosition n word x - 1
      else configurationAtomPosition n word x := by
  by_cases h : ((liftedWord n word).map x : ZMod n) = 1
  · change ((List.foldl liftedLetterStep (SourceOrderLift.seed n) word).map x :
        ZMod n) = 1 at h
    simp [configurationAtomPosition, liftedAtomPosition, liftedWord,
      liftedLetterStep, SourceOrderLift.defect, sourceDefectLift, h]
    omega
  · change ((List.foldl liftedLetterStep (SourceOrderLift.seed n) word).map x :
        ZMod n) ≠ 1 at h
    simp [configurationAtomPosition, liftedAtomPosition, liftedWord,
      liftedLetterStep, SourceOrderLift.defect, sourceDefectLift, h]

theorem configurationAtomPosition_append_le
    (word : List Letter) (letter : Letter) (x : ℤ) :
    configurationAtomPosition n (word ++ [letter]) x ≤
      configurationAtomPosition n word x := by
  cases letter with
  | p => simp
  | d => rw [configurationAtomPosition_append_d]; split_ifs <;> omega

/-- The configuration coordinate is nonincreasing along every suffix of an
execution. -/
theorem configurationAtomPosition_append_le_of_suffix
    (pre suffix : List Letter) (x : ℤ) :
    configurationAtomPosition n (pre ++ suffix) x ≤
      configurationAtomPosition n pre x := by
  induction suffix generalizing pre with
  | nil => simp
  | cons letter rest ih =>
      calc
        configurationAtomPosition n (pre ++ letter :: rest) x =
            configurationAtomPosition n ((pre ++ [letter]) ++ rest) x := by
          congr 1
          simp
        _ ≤ configurationAtomPosition n (pre ++ [letter]) x := ih (pre ++ [letter])
        _ ≤ configurationAtomPosition n pre x :=
          configurationAtomPosition_append_le pre letter x

/-- The configuration coordinate has the same degree-one periodicity as the
physical integer lift. -/
theorem configurationAtomPosition_periodic
    (word : List Letter) (x k : ℤ) :
    configurationAtomPosition n word (x + k * n) =
      configurationAtomPosition n word x + k * n := by
  unfold configurationAtomPosition
  rw [liftedAtomPosition_periodic]
  ring

theorem liftedAtomPosition_cast (word : List Letter) (a : ZMod n) :
    (liftedAtomPosition n word a.val : ZMod n) =
      forwardMapRun (fun x : ZMod n => x) word a := by
  change (liftedWord n word).position a = _
  change (word.foldl liftedLetterStep (SourceOrderLift.seed n)).position a = _
  rw [liftedWord_position_eq_forwardMapRun (SourceOrderLift.seed n) word a]
  have hseed : (SourceOrderLift.seed n).position = (fun x : ZMod n => x) := by
    funext x
    exact SourceOrderLift.seed_position x
  rw [hseed]

theorem run_singleton_placed_eq_liftedMap (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) :
    (run F (singletonExecution n) word).placed =
      placementOfMap (fun a : ZMod n =>
        (liftedAtomMap n word a.val : ZMod n)) := by
  have hseed : (singletonExecution n).placed =
      placementOfMap (fun a : ZMod n => a) := by
    funext q
    have hfiber : sourceFiber (fun a : ZMod n => a) q = {q} := by
      ext a
      simp [sourceFiber]
    simp [singletonExecution, placementOfMap, hfiber]
  rw [run_placementOfMap F (singletonExecution n)
    (fun a : ZMod n => a) word hn hseed]
  congr 1
  funext a
  exact (liftedAtomPosition_cast word a).symm

theorem run_singleton_sourceOrdered (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (word : List Letter) :
    SourceOrdered (run F (singletonExecution n) word).placed := by
  refine ⟨liftedWord n word, ?_⟩
  exact run_singleton_placed_eq_liftedMap hn F word

/-- The integer lift projects to the ordinary trajectory of an atom. -/
theorem liftedAtomPosition_intCast (word : List Letter) (a : ℤ) :
    (liftedAtomPosition n word a : ZMod n) =
      forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) := by
  calc
    _ = (liftedWord n word).position (a : ZMod n) :=
      (FusionLogCompression.SourceOrderLift.position_intCast
        (liftedWord n word) a).symm
    _ = _ := liftedAtomPosition_cast word (a : ZMod n)

/-- A configuration coordinate is the physical atom site minus the common
rotation count. -/
theorem configurationAtomPosition_intCast (word : List Letter) (a : ℤ) :
    (configurationAtomPosition n word a : ZMod n) =
      forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) -
        (word.count .p : ZMod n) := by
  simp only [configurationAtomPosition, Int.cast_sub]
  rw [liftedAtomPosition_intCast]
  simp

/-- After a pull places an atom at site zero, its configuration coordinate
is the cursor residue. -/
theorem cursorResidue_eq_configurationAtomPosition_of_site_zero
    (word : List Letter) (a : ℤ)
    (hsite : forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) = 0) :
    cursorResidue (n := n) word =
      (configurationAtomPosition n word a : ZMod n) := by
  rw [configurationAtomPosition_intCast, cursorResidue, hsite]
  simp

/-- Exact one-letter update at a list prefix. -/
theorem configurationAtomPosition_take_succ
    (word : List Letter) (t : ℕ) (x : ℤ) :
    configurationAtomPosition n (word.take (t + 1)) x =
      match word[t]? with
      | none => configurationAtomPosition n (word.take t) x
      | some .p => configurationAtomPosition n (word.take t) x
      | some .d =>
          if forwardMapRun (fun a : ZMod n => a) (word.take t) (x : ZMod n) = 1
          then configurationAtomPosition n (word.take t) x - 1
          else configurationAtomPosition n (word.take t) x := by
  cases hletter : word[t]? with
  | none => simp [List.take_add_one, hletter]
  | some letter =>
      cases letter with
      | p => simp [List.take_add_one, hletter]
      | d =>
          simp only [List.take_add_one, hletter, Option.toList_some]
          have hsite :
              ((liftedWord n (word.take t)).map x : ZMod n) =
                forwardMapRun (fun a : ZMod n => a) (word.take t) (x : ZMod n) :=
            liftedAtomPosition_intCast (word.take t) x
          rw [configurationAtomPosition_append_d, hsite]

/-- Distinct final sites force strict separation of the monotone integer lifts. -/
theorem liftedAtomPosition_strict_of_distinct_sites
    (word : List Letter) {a b : ℤ} (hab : a ≤ b)
    (hsite : forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) ≠
      forwardMapRun (fun x : ZMod n => x) word (b : ZMod n)) :
    liftedAtomPosition n word a < liftedAtomPosition n word b := by
  apply lt_of_le_of_ne (liftedAtomPosition_monotone word hab)
  intro heq
  apply hsite
  rw [← liftedAtomPosition_intCast word a, ← liftedAtomPosition_intCast word b, heq]

/-- Membership in a concrete final packet identifies an atom's lifted site. -/
theorem liftedAtomPosition_intCast_of_mem_placed
    (hn : 2 ≤ n) (F : Finset (ZMod n)) (word : List Letter)
    (a : ℤ) (q : ZMod n) (B : Finset (ZMod n))
    (hplaced : (run F (singletonExecution n) word).placed q = some B)
    (ha : (a : ZMod n) ∈ B) :
    (liftedAtomPosition n word a : ZMod n) = q := by
  let f : ZMod n → ZMod n := fun x => (liftedAtomMap n word x.val : ZMod n)
  have hmap : (run F (singletonExecution n) word).placed = placementOfMap f :=
    run_singleton_placed_eq_liftedMap hn F word
  rw [hmap] at hplaced
  have hfiber := ((placementOfMap_some_iff f q B).mp hplaced).1
  have hfa : f (a : ZMod n) = q :=
    (mem_sourceFiber f (a : ZMod n) q).mp (hfiber.symm ▸ ha)
  exact (FusionLogCompression.SourceOrderLift.position_intCast
    (liftedWord n word) a).symm.trans hfa

/-- Atoms in distinct final packets have strictly ordered lifts when their
source representatives are ordered. -/
theorem liftedAtomPosition_strict_of_mem_distinct_placed
    (hn : 2 ≤ n) (F : Finset (ZMod n)) (word : List Letter)
    {a b : ℤ} (hab : a ≤ b) {qA qB : ZMod n} {A B : Finset (ZMod n)}
    (hA : (run F (singletonExecution n) word).placed qA = some A)
    (hB : (run F (singletonExecution n) word).placed qB = some B)
    (hAB : A ≠ B) (ha : (a : ZMod n) ∈ A) (hb : (b : ZMod n) ∈ B) :
    liftedAtomPosition n word a < liftedAtomPosition n word b := by
  apply lt_of_le_of_ne (liftedAtomPosition_monotone word hab)
  intro heq
  have hq : qA = qB := by
    rw [← liftedAtomPosition_intCast_of_mem_placed hn F word a qA A hA ha,
      ← liftedAtomPosition_intCast_of_mem_placed hn F word b qB B hB hb, heq]
  exact hAB (Option.some.inj (hA.symm.trans (hq ▸ hB)))

/-- Subtracting the common rotation count preserves strict order in the
configuration frame. -/
theorem configurationAtomPosition_strict_of_distinct_sites
    (word : List Letter) {a b : ℤ} (hab : a ≤ b)
    (hsite : forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) ≠
      forwardMapRun (fun x : ZMod n => x) word (b : ZMod n)) :
    configurationAtomPosition n word a < configurationAtomPosition n word b := by
  have h := liftedAtomPosition_strict_of_distinct_sites word hab hsite
  unfold configurationAtomPosition
  omega

/-- Distinct placed packets inherit strict configuration-frame order from
their source atom representatives. -/
theorem configurationAtomPosition_strict_of_mem_distinct_placed
    (hn : 2 ≤ n) (F : Finset (ZMod n)) (word : List Letter)
    {a b : ℤ} (hab : a ≤ b) {qA qB : ZMod n} {A B : Finset (ZMod n)}
    (hA : (run F (singletonExecution n) word).placed qA = some A)
    (hB : (run F (singletonExecution n) word).placed qB = some B)
    (hAB : A ≠ B) (ha : (a : ZMod n) ∈ A) (hb : (b : ZMod n) ∈ B) :
    configurationAtomPosition n word a < configurationAtomPosition n word b := by
  have h := liftedAtomPosition_strict_of_mem_distinct_placed
    hn F word hab hA hB hAB ha hb
  unfold configurationAtomPosition
  omega

omit [NeZero n] in
/-- Forward execution factors through a prefix and its suffix. -/
theorem forwardMapRun_append_apply (f : ZMod n → ZMod n)
    (pre suffix : List Letter) (a : ZMod n) :
    forwardMapRun f (pre ++ suffix) a =
      forwardMapRun (forwardMapRun f pre) suffix a := by
  simp [forwardMapRun, List.foldl_append]

omit [NeZero n] in
/-- If two atoms finish at distinct sites, they occupied distinct sites at
every earlier prefix. A deterministic suffix cannot separate equal inputs. -/
theorem prefix_sites_ne_of_final_sites_ne
    (f : ZMod n → ZMod n) (pre suffix : List Letter)
    (a b : ZMod n)
    (hfinal : forwardMapRun f (pre ++ suffix) a ≠
      forwardMapRun f (pre ++ suffix) b) :
    forwardMapRun f pre a ≠ forwardMapRun f pre b := by
  intro hpre
  apply hfinal
  rw [forwardMapRun_append_apply, forwardMapRun_append_apply]
  exact forwardMapRun_preserves_equal (forwardMapRun f pre) suffix a b hpre

/-- Atoms with distinct terminal sites remain strictly ordered in the
configuration frame at every list prefix. -/
theorem configurationAtomPosition_strict_at_prefix_of_final_sites_ne
    (word : List Letter) (t : ℕ) {a b : ℤ} (hab : a ≤ b)
    (hfinal : forwardMapRun (fun x : ZMod n => x) word (a : ZMod n) ≠
      forwardMapRun (fun x : ZMod n => x) word (b : ZMod n)) :
    configurationAtomPosition n (word.take t) a <
      configurationAtomPosition n (word.take t) b := by
  apply configurationAtomPosition_strict_of_distinct_sites (word.take t) hab
  apply prefix_sites_ne_of_final_sites_ne (fun x : ZMod n => x)
    (word.take t) (word.drop t) (a : ZMod n) (b : ZMod n)
  simpa only [List.take_append_drop] using hfinal

end FusionLogEn
