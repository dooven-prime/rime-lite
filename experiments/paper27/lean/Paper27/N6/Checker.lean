import Std
import Paper27.Mass

/-!
# Paper27.N6.Checker — certificate checker for Paper XXVII Theorem 3.5 (`n = 6`)

Masses are 6-lists.  Letters: `0 = p` (rotation `i ↦ i+1`), `1 = d` (the defect).
The checker replays explicit words; for Type-II first corridors it additionally checks
that the corridor is an endpoint-shortest strict exit, by exhaustive enumeration of all
shorter words (the only place where shortestness is not automatic, because the first
corridor of a Type-II macro must have *negative* surplus and surplus grows when the word
is shortened).

`P_≤3` membership is certified by explicit tail macros from the receipt target down to a
rank-1 reset mass, so no `P_≤3` table is trusted.
-/

namespace Rime.Paper27.N6.Cert

abbrev M := List Nat
abbrev Word := List Nat

def rng : List Nat := [0, 1, 2, 3, 4, 5]

def g (m : M) (i : Nat) : Nat := m.getD i 0

def total (m : M) : Nat := m.foldl (· + ·) 0

def rank (m : M) : Nat := m.foldl (fun acc v => if v > 0 then acc + 1 else acc) 0

def sumSq (m : M) : Nat := m.foldl (fun acc v => acc + v * v) 0

def massEq (a b : M) : Bool := a == b

def isPoint (m : M) : Bool := rank m == 1

/-- rotation `p`. -/
def stepP (m : M) : M := m.getD 5 0 :: m.take 5

def letterImg (d : M) (a : Nat) (x : Nat) : Nat :=
  if a == 0 then (x + 1) % 6 else d.getD x 0

/-- pushforward of a mass along letter `a`. -/
def push (d : M) (a : Nat) (m : M) : M :=
  rng.map fun y => rng.foldl (fun s x => if letterImg d a x == y then s + g m x else s) 0

def run (d : M) : Word → M → M
  | [], m => m
  | a :: w, m => run d w (push d a m)

/-- image-fibre mass of the defect itself `d_* 1`. -/
def muD (d : M) : M :=
  rng.map fun y => rng.foldl (fun s x => if d.getD x 0 == y then s + 1 else s) 0

/-- maturity potential `τ(μ) = ‖μ‖² + (r-1)(6-r) - 11` for non-uniform `μ`. -/
def tau (m : M) : Int :=
  let r : Int := (rank m : Int)
  (sumSq m : Int) + (r - 1) * (6 - r) - 11

def surplus (src tgt : M) (len : Nat) : Int := tau tgt - tau src - (len : Int)

/-! ### word enumeration -/

def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLen k).flatMap fun w => [0 :: w, 1 :: w]

def wordsUpto : Nat → List Word
  | 0 => [[]]
  | k + 1 => wordsUpto k ++ wordsOfLen (k + 1)

def isBin (w : Word) : Bool := w.all fun a => a == 0 || a == 1

theorem mem_wordsOfLen : ∀ (w : Word), isBin w = true → w ∈ wordsOfLen w.length
  | [], _ => by simp [wordsOfLen]
  | a :: w, hb => by
    simp only [isBin, List.all_cons, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hb
    have ih := mem_wordsOfLen w hb.2
    simp only [List.length_cons, wordsOfLen, List.mem_flatMap]
    refine ⟨w, ih, ?_⟩
    rcases hb.1 with h | h <;> subst h <;> simp

theorem mem_wordsUpto (w : Word) (hb : isBin w = true) (k : Nat) (hk : w.length ≤ k) :
    w ∈ wordsUpto k := by
  induction k with
  | zero =>
    have : w.length = 0 := by omega
    have hw : w = [] := List.length_eq_zero_iff.mp this
    subst hw; simp [wordsUpto]
  | succ k ih =>
    simp only [wordsUpto, List.mem_append]
    by_cases h : w.length ≤ k
    · exact Or.inl (ih h)
    · right
      have : w.length = k + 1 := by omega
      rw [← this]
      exact mem_wordsOfLen w hb

/-! ### strict exits -/

/-- rank trace: ranks of the states after each letter. -/
def traceRanks (d : M) : Word → M → List Nat
  | [], _ => []
  | a :: w, m => let m' := push d a m; rank m' :: traceRanks d w m'

/-- `strictFromB d r0 m w` : the word `w`, executed from `m`, keeps rank `r0` on all proper
prefixes and drops rank at the last letter. -/
def strictFromB (d : M) (r0 : Nat) : M → Word → Bool
  | _, [] => false
  | m, [a] => decide (rank (push d a m) < r0)
  | m, a :: b :: w =>
    let m' := push d a m
    (rank m' == r0) && strictFromB d r0 m' (b :: w)

def strictExitB (d : M) (src : M) (w : Word) : Bool :=
  strictFromB d (rank src) src w

/-- endpoint-shortest strict exit: no strictly shorter binary word is a strict exit to the same endpoint. -/
def shortestB (d : M) (src : M) (w : Word) : Bool :=
  let e := run d w src
  (wordsUpto (w.length - 1)).all fun v =>
    !(strictExitB d src v && run d v src == e)

/-- A corridor certificate: word plus its type. For Type-II first corridors shortestness is required. -/
structure Corr where
  kind : Nat -- 0 = first corridor of Type-I macro / Type-I corridor, 1 = first corridor of Type-II, 2 = second corridor of Type-II
  w : Word
  deriving Repr, BEq

/-! ### rooted defects and the section σ₆ -/

def countImg (d : M) (y : Nat) : Nat := rng.foldl (fun s x => if d.getD x 0 == y then s + 1 else s) 0

/-- collision-rooted binary rank-5 defect: values `< 6`, exactly one collision, image `0` hit twice,
exactly one missing value. -/
def rootedB (d : M) : Bool :=
  d.length == 6 && d.all (fun x => x < 6) && countImg d 0 == 2 &&
  (rng.all fun y => countImg d y ≤ 2) &&
  ((rng.filter fun y => countImg d y == 0).length == 1) &&
  ((rng.filter fun y => countImg d y == 2).length == 1)

def missing (d : M) : Nat := (rng.filter fun y => countImg d y == 0).getD 0 0

def inKernel (d : M) (x : Nat) : Bool := d.getD x 0 == 0

def predIdemB (d : M) : Bool :=
  (rng.all fun x => d.getD (d.getD x 0) 0 == d.getD x 0) &&
  (rng.all fun x => (d.getD x 0 == 0) == (x == 0 || x == 5))

/-- `a(d) = min {a ∈ {0,1,2} : p^a(m) ∉ K_d}`. -/
def aOf (d : M) : Nat :=
  let m := missing d
  if !inKernel d m then 0 else if !inKernel d ((m + 1) % 6) then 1 else 2

def sigma6 (d : M) : Word :=
  if predIdemB d then [0, 0, 0, 0, 0, 1] else List.replicate (aOf d) 0 ++ [1]

/-! ### macro certificates -/

/-- A macro: `t = 0` Type-I (one corridor), `t = 1` Type-II (two corridors). -/
structure Macro where
  t : Nat
  w1 : Word
  w2 : Word
  deriving Repr, BEq

/-- Execute a macro from `src` and return `(intermediate?, endpoint)`. -/
def macroStates (d : M) (src : M) (mc : Macro) : M × M :=
  let mid := run d mc.w1 src
  (mid, run d mc.w2 mid)

/-- Check one macro from `src`, requiring its endpoint to have rank `≤ rmax`? Returns endpoint. -/
def checkMacro (d : M) (src : M) (mc : Macro) : Bool :=
  let (mid, tgt) := macroStates d src mc
  let s1 := surplus src mid mc.w1.length
  if mc.t == 0 then
    mc.w2 == [] && isBin mc.w1 && strictExitB d src mc.w1 && decide (0 ≤ s1)
  else
    mc.t == 1 && isBin mc.w1 && isBin mc.w2 &&
    strictExitB d src mc.w1 && strictExitB d mid mc.w2 &&
    decide (s1 < 0) && shortestB d src mc.w1 &&
    decide (0 ≤ s1 + surplus mid tgt mc.w2.length)

/-- Check the tail certifying `P_≤3` membership of `tgt`, ending at rank 1.
Shape depends on `rank tgt`: rank 1 ↦ no tail; rank 2 ↦ one Type-I corridor to rank 1;
rank 3 ↦ Type-I to rank 2 followed by Type-I to rank 1, or Type-II `3 → 2 → 1`. -/
def checkTail (d : M) (tgt : M) : List Macro → Bool
  | tail =>
    let r := rank tgt
    if r == 1 then tail == []
    else if r == 2 then
      match tail with
      | [m1] => m1.t == 0 && checkMacro d tgt m1 && isPoint (macroStates d tgt m1).2
      | _ => false
    else if r == 3 then
      match tail with
      | [m1] =>
        m1.t == 1 && checkMacro d tgt m1 && rank (macroStates d tgt m1).1 == 2 &&
          isPoint (macroStates d tgt m1).2
      | [m1, m2] =>
        m1.t == 0 && m2.t == 0 && checkMacro d tgt m1 &&
          rank (macroStates d tgt m1).2 == 2 && checkMacro d (macroStates d tgt m1).2 m2 &&
          isPoint (macroStates d (macroStates d tgt m1).2 m2).2
      | _ => false
    else false

structure Cert where
  defect : M
  entry : Word
  receipt : Macro
  tail : List Macro
  deriving Repr, BEq

def certWord (c : Cert) : Word :=
  c.entry ++ c.receipt.w1 ++ c.receipt.w2 ++ c.tail.flatMap fun m => m.w1 ++ m.w2

def checkCert (c : Cert) : Bool :=
  let d := c.defect
  let mu := muD d
  let cp := run d c.entry mu
  let rt := macroStates d cp c.receipt |>.2
  rootedB d && isBin c.entry && c.entry == sigma6 d &&
  strictExitB d mu c.entry && rank cp == 4 &&
  decide (0 ≤ surplus mu cp c.entry.length) &&
  checkMacro d cp c.receipt && rank rt ≤ 3 &&
  checkTail d rt c.tail &&
  isPoint (run d (certWord c) mu) &&
  (certWord c).length ≤ 25


/-! ### `Fin 6` semantics -/

/-- Letter action on `Fin 6`: `0 = p` (rotation), otherwise `d`. -/
def letterF (d : Fin 6 → Fin 6) (a : Nat) (x : Fin 6) : Fin 6 :=
  if a == 0 then ⟨(x.val + 1) % 6, Nat.mod_lt _ (by omega)⟩ else d x

def runF (d : Fin 6 → Fin 6) : Word → Fin 6 → Fin 6
  | [], x => x
  | a :: w, x => runF d w (letterF d a x)

def fin6 (x : Nat) : Fin 6 := ⟨x % 6, Nat.mod_lt _ (by omega)⟩

def pushF (f : Fin 6 → Fin 6) (μ : Fin 6 → Nat) : Fin 6 → Nat :=
  fun y => List.foldl (fun s x => if (f (fin6 x)).val == y.val then s + μ (fin6 x) else s) 0 rng

def runMassF (d : Fin 6 → Fin 6) : Word → (Fin 6 → Nat) → (Fin 6 → Nat)
  | [], μ => μ
  | a :: w, μ => runMassF d w (pushF (letterF d a) μ)

def rankF (μ : Fin 6 → Nat) : Nat :=
  List.foldl (fun s x => if μ (fin6 x) > 0 then s + 1 else s) 0 rng

def sumSqF (μ : Fin 6 → Nat) : Nat :=
  List.foldl (fun s x => s + μ (fin6 x) * μ (fin6 x)) 0 rng

def tauF (μ : Fin 6 → Nat) : Int :=
  let r : Int := (rankF μ : Int)
  (sumSqF μ : Int) + (r - 1) * (6 - r) - 11

def surplusF (src tgt : Fin 6 → Nat) (len : Nat) : Int := tauF tgt - tauF src - (len : Int)

def uniformF : Fin 6 → Nat := fun _ => 1

/-- list representation of a defect. -/
def dList (d : Fin 6 → Fin 6) : M := rng.map fun x => (d (fin6 x)).val

/-- list representation of a mass. -/
def mList (μ : Fin 6 → Nat) : M := rng.map fun x => μ (fin6 x)

def toF (m : M) : Fin 6 → Nat := fun i => m.getD i.val 0

theorem fin6_val (x : Fin 6) : fin6 x.val = x := by
  apply Fin.ext; simp [fin6, Nat.mod_eq_of_lt x.isLt]

theorem rng_get (i : Nat) (h : i < 6) : rng.getD i 0 = i := by
  have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mList_eq : ∀ μ : Fin 6 → Nat, mList μ = [μ 0, μ 1, μ 2, μ 3, μ 4, μ 5] := by
  intro μ; rfl

theorem mList_getD (μ : Fin 6 → Nat) (x : Fin 6) : (mList μ).getD x.val 0 = μ x := by
  rw [mList_eq]
  obtain ⟨v, hv⟩ := x
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mList_toF (m : M) (h : m.length = 6) : mList (toF m) = m := by
  match m, h with
  | [a, b, c, d, e, f], _ => rfl

theorem toF_mList (μ : Fin 6 → Nat) : toF (mList μ) = μ := by
  funext x; exact mList_getD μ x

theorem dList_eq : ∀ d : Fin 6 → Fin 6, dList d = [(d 0).val, (d 1).val, (d 2).val, (d 3).val, (d 4).val, (d 5).val] := by
  intro d; rfl

theorem dList_getD (d : Fin 6 → Fin 6) (x : Fin 6) : (dList d).getD x.val 0 = (d x).val := by
  rw [dList_eq]
  obtain ⟨v, hv⟩ := x
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem letterImg_dList (d : Fin 6 → Fin 6) (a : Nat) (x : Fin 6) :
    letterImg (dList d) a x.val = (letterF d a x).val := by
  unfold letterImg letterF
  by_cases h : a == 0
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact dList_getD d x

theorem push_mList (d : Fin 6 → Fin 6) (a : Nat) (μ : Fin 6 → Nat) :
    push (dList d) a (mList μ) = mList (pushF (letterF d a) μ) := by
  have L : ∀ x : Fin 6, letterImg (dList d) a x.val = (letterF d a x).val := letterImg_dList d a
  have G : ∀ x : Fin 6, g (mList μ) x.val = μ x := fun x => mList_getD μ x
  have l0 := L 0; have l1 := L 1; have l2 := L 2; have l3 := L 3; have l4 := L 4; have l5 := L 5
  have g0 := G 0; have g1 := G 1; have g2 := G 2; have g3 := G 3; have g4 := G 4; have g5 := G 5
  simp only [Fin.isValue, Fin.val_zero, Fin.val_one] at *
  simp only [push, mList, pushF, rng, List.foldl_cons, List.foldl_nil, List.map_cons,
    List.map]
  simp only [show ∀ (x : Nat), fin6 x = ⟨x % 6, Nat.mod_lt _ (by omega)⟩ from fun _ => rfl]
  simp only [show ((2 : Fin 6)).val = 2 from rfl, show ((3 : Fin 6)).val = 3 from rfl,
    show ((4 : Fin 6)).val = 4 from rfl, show ((5 : Fin 6)).val = 5 from rfl] at l0 l1 l2 l3 l4 l5 g0 g1 g2 g3 g4 g5
  simp (config := { decide := true }) [g, mList_eq] at g0 g1 g2 g3 g4 g5
  simp (config := { decide := true }) only [g, List.getD_cons_zero, List.getD_cons_succ, l0, l1, l2, l3, l4, l5]
  simp (config := { decide := true })

theorem run_mList (d : Fin 6 → Fin 6) (w : Word) (μ : Fin 6 → Nat) :
    run (dList d) w (mList μ) = mList (runMassF d w μ) := by
  induction w generalizing μ with
  | nil => rfl
  | cons a w ih =>
    simp only [run, runMassF]
    rw [push_mList, ih]

theorem muD_eq (d : Fin 6 → Fin 6) : muD (dList d) = mList (pushF d uniformF) := by
  have h := push_mList d 1 uniformF
  have hu : mList uniformF = [1, 1, 1, 1, 1, 1] := rfl
  have hl : letterF d 1 = d := rfl
  rw [hl] at h
  rw [← h]
  unfold muD push
  rw [hu]
  apply List.map_congr_left
  intro y _
  rfl

/-- rank and τ agree between list and `Fin 6` representations. -/
theorem rank_mList (μ : Fin 6 → Nat) : rank (mList μ) = rankF μ := by
  simp (config := { decide := true }) [rank, rankF, mList_eq, rng, fin6]

theorem tau_mList (μ : Fin 6 → Nat) : tau (mList μ) = tauF μ := by
  simp only [tau, tauF, rank_mList]
  congr 2

theorem surplus_mList (μ ν : Fin 6 → Nat) (ℓ : Nat) :
    surplus (mList μ) (mList ν) ℓ = surplusF μ ν ℓ := by
  simp [surplus, surplusF, tau_mList]

/-! ### Propositional semantics of corridors and macros -/

def Binary (w : Word) : Prop := ∀ a ∈ w, a = 0 ∨ a = 1

theorem isBin_iff (w : Word) : isBin w = true ↔ Binary w := by
  simp [isBin, Binary, List.all_eq_true, Bool.or_eq_true, beq_iff_eq]

/-- `w` is a strict exit from `src`: nonempty, proper prefixes keep the rank, the whole word drops it. -/
def StrictExit (d src : M) (w : Word) : Prop :=
  w ≠ [] ∧
  (∀ k, k < w.length → rank (run d (w.take k) src) = rank src) ∧
  rank (run d w src) < rank src

/-- Endpoint-shortest strict exit. -/
def ShortestStrictExit (d src : M) (w : Word) : Prop :=
  ∀ v, Binary v → StrictExit d src v → run d v src = run d w src → w.length ≤ v.length

/-! ### rank traces -/

theorem run_append (d : M) (w₁ w₂ : Word) (m : M) : run d (w₁ ++ w₂) m = run d w₂ (run d w₁ m) := by
  induction w₁ generalizing m with
  | nil => rfl
  | cons a w ih => simp [run, ih]

theorem traceRanks_length (d : M) (w : Word) (m : M) : (traceRanks d w m).length = w.length := by
  induction w generalizing m with
  | nil => rfl
  | cons a w ih => simp [traceRanks, ih]

theorem traceRanks_get (d : M) (w : Word) (m : M) (k : Nat) (hk : k < w.length) :
    (traceRanks d w m).getD k 0 = rank (run d (w.take (k + 1)) m) := by
  induction w generalizing m k with
  | nil => simp at hk
  | cons a w ih =>
    cases k with
    | zero => simp [traceRanks, run]
    | succ k =>
      simp only [traceRanks, List.getD_cons_succ, List.take_succ_cons, run]
      exact ih _ k (by simpa using hk)



/-! ### soundness of the strict-exit checker -/

/-- Generalised statement: `strictFromB d r0 m w` says `w` is a strict exit from `m` for the
reference rank `r0`, and the start state `m` itself has rank `r0` unless `w` has length 1. -/
theorem strictFromB_spec (d : M) (r0 : Nat) :
    ∀ (w : Word) (m : M), strictFromB d r0 m w = true →
      w ≠ [] ∧ (∀ k, k < w.length → rank (run d (w.take k) m) = r0 ∨ k = 0) ∧
      rank (run d w m) < r0
  | [], _, h => by simp [strictFromB] at h
  | [a], m, h => by
    simp only [strictFromB, decide_eq_true_eq] at h
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      right
      simp at hk
      omega
    · simpa [run] using h
  | a :: b :: w, m, h => by
    simp only [strictFromB, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hr, hrest⟩ := h
    obtain ⟨_, hpre, hdrop⟩ := strictFromB_spec d r0 (b :: w) (push d a m) hrest
    refine ⟨by simp, ?_, ?_⟩
    · intro k hk
      cases k with
      | zero => exact Or.inr rfl
      | succ k =>
        cases k with
        | zero =>
          left
          simpa [run] using hr
        | succ k =>
          have hk' : k + 1 < (b :: w).length := by simp at hk ⊢; omega
          have := hpre (k + 1) hk'
          rcases this with h1 | h2
          · left
            simpa [run, List.take_succ_cons] using h1
          · omega
    · simpa [run] using hdrop

theorem strictFromB_complete (d : M) (r0 : Nat) :
    ∀ (w : Word) (m : M), rank m = r0 → w ≠ [] →
      (∀ k, k < w.length → rank (run d (w.take k) m) = r0) →
      rank (run d w m) < r0 →
      strictFromB d r0 m w = true
  | [], _, _, hne, _, _ => absurd rfl hne
  | [a], m, _, _, _, hdrop => by
    simp only [strictFromB, decide_eq_true_eq]
    simpa [run] using hdrop
  | a :: b :: w, m, hm, _, hpre, hdrop => by
    simp only [strictFromB, Bool.and_eq_true, beq_iff_eq]
    have h1 : rank (push d a m) = r0 := by
      have := hpre 1 (by simp)
      simpa [run] using this
    refine ⟨h1, ?_⟩
    apply strictFromB_complete d r0 (b :: w) (push d a m) h1 (by simp)
    · intro k hk
      have := hpre (k + 1) (by simp at hk ⊢; omega)
      simpa [run, List.take_succ_cons] using this
    · simpa [run] using hdrop

theorem strictExitB_iff (d src : M) (w : Word) : strictExitB d src w = true ↔ StrictExit d src w := by
  unfold strictExitB StrictExit
  constructor
  · intro h
    obtain ⟨hne, hpre, hdrop⟩ := strictFromB_spec d (rank src) w src h
    refine ⟨hne, ?_, hdrop⟩
    intro k hk
    rcases hpre k hk with h1 | h0
    · exact h1
    · subst h0; simp [run]
  · rintro ⟨hne, hpre, hdrop⟩
    exact strictFromB_complete d (rank src) w src rfl hne hpre hdrop

theorem shortestB_sound (d src : M) (w : Word) (h : shortestB d src w = true) :
    ShortestStrictExit d src w := by
  unfold shortestB at h
  intro v hb hs he
  by_cases hlt : v.length < w.length
  · exfalso
    have hmem : v ∈ wordsUpto (w.length - 1) :=
      mem_wordsUpto v ((isBin_iff v).mpr hb) _ (by omega)
    have hall := List.all_eq_true.mp h v hmem
    have hsb : strictExitB d src v = true := (strictExitB_iff d src v).mpr hs
    rw [hsb, he] at hall
    simp at hall
  · omega

/-! ### macros, the low-rank base `P_≤3`, and the certificate statement -/

def midOf (d src : M) (mc : Macro) : M := run d mc.w1 src
def endOf (d src : M) (mc : Macro) : M := run d mc.w2 (midOf d src mc)

/-- Legal Type-I macro: one binary strict exit corridor with nonnegative surplus. -/
def TypeI (d src : M) (mc : Macro) : Prop :=
  mc.t = 0 ∧ mc.w2 = [] ∧ Binary mc.w1 ∧ StrictExit d src mc.w1 ∧
  0 ≤ surplus src (endOf d src mc) mc.w1.length

/-- Legal Type-II macro: first corridor is a binary strict exit, endpoint-shortest, with negative
surplus; second corridor is a binary strict exit; total surplus nonnegative. -/
def TypeII (d src : M) (mc : Macro) : Prop :=
  mc.t = 1 ∧ Binary mc.w1 ∧ Binary mc.w2 ∧
  StrictExit d src mc.w1 ∧ StrictExit d (midOf d src mc) mc.w2 ∧
  surplus src (midOf d src mc) mc.w1.length < 0 ∧
  ShortestStrictExit d src mc.w1 ∧
  0 ≤ surplus src (midOf d src mc) mc.w1.length +
      surplus (midOf d src mc) (endOf d src mc) mc.w2.length

def LegalMacro (d src : M) (mc : Macro) : Prop := TypeI d src mc ∨ TypeII d src mc

theorem endOf_of_w2_nil (d src : M) (mc : Macro) (h : mc.w2 = []) :
    endOf d src mc = midOf d src mc := by
  simp [endOf, h, run]

theorem checkMacro_sound (d src : M) (mc : Macro) (h : checkMacro d src mc = true) :
    LegalMacro d src mc := by
  unfold checkMacro at h
  simp only at h
  by_cases ht : mc.t == 0
  · left
    simp only [ht, ↓reduceIte, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h2, hb⟩, hs⟩, hsur⟩ := h
    refine ⟨beq_iff_eq.mp ht, h2, (isBin_iff _).mp hb, (strictExitB_iff _ _ _).mp hs, ?_⟩
    rw [endOf_of_w2_nil d src mc h2]
    exact hsur
  · right
    simp only [ht, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨ht1, hb1⟩, hb2⟩, hs1⟩, hs2⟩, hneg⟩, hshort⟩, hsum⟩ := h
    exact ⟨ht1, (isBin_iff _).mp hb1, (isBin_iff _).mp hb2, (strictExitB_iff _ _ _).mp hs1,
      (strictExitB_iff _ _ _).mp hs2, hneg, shortestB_sound _ _ _ hshort, hsum⟩

/-- `P_1`: rank-one masses. -/
def InP1 (m : M) : Prop := rank m = 1

/-- `P_2`: rank-two masses admitting a legal Type-I corridor to rank one. -/
def InP2 (d m : M) : Prop :=
  rank m = 2 ∧ ∃ mc, TypeI d m mc ∧ rank (endOf d m mc) = 1

/-- `P_3`: rank-three masses admitting a legal Type-I corridor to `P_1 ∪ P_2`, or a legal
Type-II block `3 → 2 → 1`. -/
def InP3 (d m : M) : Prop :=
  rank m = 3 ∧
  ((∃ mc, TypeI d m mc ∧ (InP1 (endOf d m mc) ∨ InP2 d (endOf d m mc))) ∨
   (∃ mc, TypeII d m mc ∧ rank (midOf d m mc) = 2 ∧ rank (endOf d m mc) = 1))

def InBase (d m : M) : Prop := InP1 m ∨ InP2 d m ∨ InP3 d m

theorem typeI_of_check (d src : M) (mc : Macro) (ht : mc.t = 0) (hc : checkMacro d src mc = true) :
    TypeI d src mc := by
  rcases checkMacro_sound d src mc hc with hI | hII
  · exact hI
  · exfalso; have := hII.1; omega

theorem typeII_of_check (d src : M) (mc : Macro) (ht : mc.t = 1) (hc : checkMacro d src mc = true) :
    TypeII d src mc := by
  rcases checkMacro_sound d src mc hc with hI | hII
  · exfalso; have := hI.1; omega
  · exact hII

theorem checkTail_sound (d tgt : M) (tail : List Macro) (h : checkTail d tgt tail = true) :
    InBase d tgt := by
  unfold checkTail at h
  simp only at h
  by_cases h1 : rank tgt = 1
  · exact Or.inl h1
  · by_cases h2 : rank tgt = 2
    · right; left
      simp [h2] at h
      match tail, h with
      | [m1], h =>
        simp only [Bool.and_eq_true, beq_iff_eq] at h
        obtain ⟨⟨ht, hc⟩, hp⟩ := h
        refine ⟨h2, m1, typeI_of_check d tgt m1 ht hc, ?_⟩
        simpa [isPoint, beq_iff_eq, endOf, midOf, macroStates] using hp
    · by_cases h3 : rank tgt = 3
      · right; right
        simp [h3] at h
        match tail, h with
        | [m1], h =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨ht, hc⟩, hmid⟩, hp⟩ := h
          refine ⟨h3, Or.inr ⟨m1, typeII_of_check d tgt m1 ht hc, hmid, ?_⟩⟩
          simpa [isPoint, beq_iff_eq, endOf, midOf, macroStates] using hp
        | [m1, m2], h =>
          simp only [Bool.and_eq_true, beq_iff_eq] at h
          obtain ⟨⟨⟨⟨⟨ht1, ht2⟩, hc1⟩, hr2⟩, hc2⟩, hp⟩ := h
          refine ⟨h3, Or.inl ⟨m1, typeI_of_check d tgt m1 ht1 hc1, Or.inr ⟨hr2, m2,
            typeI_of_check d (endOf d tgt m1) m2 ht2 hc2, ?_⟩⟩⟩
          simpa [isPoint, beq_iff_eq, endOf, midOf, macroStates] using hp
      · simp [h1, h2, h3] at h

/-- What a verified certificate establishes for its defect (list semantics). -/
structure CertOK (c : Cert) : Prop where
  rooted : rootedB c.defect = true
  entry_is_sigma : c.entry = sigma6 c.defect
  entry_binary : Binary c.entry
  entry_strict : StrictExit c.defect (muD c.defect) c.entry
  checkpoint_rank : rank (run c.defect c.entry (muD c.defect)) = 4
  entry_surplus : 0 ≤ surplus (muD c.defect) (run c.defect c.entry (muD c.defect)) c.entry.length
  receipt_legal : LegalMacro c.defect (run c.defect c.entry (muD c.defect)) c.receipt
  target_rank_le3 : rank (endOf c.defect (run c.defect c.entry (muD c.defect)) c.receipt) ≤ 3
  target_in_base : InBase c.defect (endOf c.defect (run c.defect c.entry (muD c.defect)) c.receipt)
  reset : rank (run c.defect (certWord c) (muD c.defect)) = 1
  length_le_25 : (certWord c).length ≤ 25
  /-- the receipt is Type-I or Type-II exactly as recorded in `c.receipt.t` -/
  receipt_type : c.receipt.t = 0 ∨ c.receipt.t = 1

theorem checkCert_sound (c : Cert) (h : checkCert c = true) : CertOK c := by
  unfold checkCert at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hroot, hbin⟩, hsig⟩, hstrict⟩, hrank4⟩, hsur⟩, hmacro⟩, hrt3⟩, htail⟩, hreset⟩,
    hlen⟩ := h
  have hleg := checkMacro_sound c.defect (run c.defect c.entry (muD c.defect)) c.receipt hmacro
  refine ⟨hroot, hsig, (isBin_iff _).mp hbin, (strictExitB_iff _ _ _).mp hstrict, hrank4, hsur,
    hleg, ?_, ?_, ?_, hlen, ?_⟩
  · simpa [endOf, midOf, macroStates] using hrt3
  · apply checkTail_sound
    exact htail
  · simpa [isPoint, beq_iff_eq] using hreset
  · rcases hleg with hI | hII
    · exact Or.inl hI.1
    · exact Or.inr hII.1

/-! ### Transport to the `Fin 6` automaton semantics -/

theorem mList_length (μ : Fin 6 → Nat) : (mList μ).length = 6 := by simp [mList, rng]

theorem rank_toF (m : M) (h : m.length = 6) : rankF (toF m) = rank m := by
  rw [← rank_mList, mList_toF m h]

theorem run_length (d : M) (w : Word) (m : M) (h : m.length = 6) : (run d w m).length = 6 := by
  induction w generalizing m with
  | nil => exact h
  | cons a w ih => exact ih _ (by simp [push, rng])

theorem push_length (d : M) (a : Nat) (m : M) : (push d a m).length = 6 := by simp [push, rng]

theorem muD_length (d : M) : (muD d).length = 6 := by simp [muD, rng]

/-- `Fin 6` strict exit. -/
def StrictExitF (d : Fin 6 → Fin 6) (src : Fin 6 → Nat) (w : Word) : Prop :=
  w ≠ [] ∧
  (∀ k, k < w.length → rankF (runMassF d (w.take k) src) = rankF src) ∧
  rankF (runMassF d w src) < rankF src

theorem strictExit_toF (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (w : Word) :
    StrictExit (dList d) src w ↔ StrictExitF d (toF src) w := by
  have key : ∀ v, rank (run (dList d) v src) = rankF (runMassF d v (toF src)) := by
    intro v
    have h1 : run (dList d) v src = run (dList d) v (mList (toF src)) := by rw [mList_toF src hs]
    rw [h1, run_mList, rank_mList]
  unfold StrictExit StrictExitF
  have hsrc : rankF (toF src) = rank src := rank_toF src hs
  simp only [key, hsrc]

theorem surplus_toF (src tgt : M) (hs : src.length = 6) (ht : tgt.length = 6) (ℓ : Nat) :
    surplusF (toF src) (toF tgt) ℓ = surplus src tgt ℓ := by
  rw [← surplus_mList, mList_toF src hs, mList_toF tgt ht]

/-- Main transport lemma: running the list checker on `dList d` agrees with the `Fin 6` run. -/
theorem run_toF (d : Fin 6 → Fin 6) (w : Word) (src : M) (hs : src.length = 6) :
    toF (run (dList d) w src) = runMassF d w (toF src) := by
  have h1 : run (dList d) w src = mList (runMassF d w (toF src)) := by
    rw [← run_mList d w (toF src), mList_toF src hs]
  rw [h1, toF_mList]

theorem muD_toF (d : Fin 6 → Fin 6) : toF (muD (dList d)) = pushF d uniformF := by
  rw [muD_eq, toF_mList]


/-! ### Non-synchronizing witnesses: preserved block systems -/

/-- `A = {{0,3},{1,4},{2,5}}`: block label `x % 3`. -/
def labelA (x : Nat) : Nat := x % 3
/-- `E = {{0,2,4},{1,3,5}}`: block label `x % 2`. -/
def labelE (x : Nat) : Nat := x % 2

/-- `f` preserves the block system given by `lab`: points with equal labels have images with equal labels. -/
def preservesB (lab : Nat → Nat) (d : M) : Bool :=
  let ok := fun (f : Nat → Nat) =>
    rng.all fun x => rng.all fun y => !(lab x == lab y) || lab (f x) == lab (f y)
  ok (letterImg d 0) && ok (fun x => d.getD x 0)

def nonSyncWitnessB (d : M) : Bool := preservesB labelA d || preservesB labelE d




/-! ### Generic helpers for 6-element folds and `Fin 6` case analysis -/

theorem fin6_cases {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) :
    ∀ x : Fin 6, P x := by
  intro ⟨v, hv⟩
  have : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 ∨ v = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5

theorem foldl_ite_add {α : Type} (l : List α) (P : α → Bool) (f : α → Nat) (a : Nat) :
    l.foldl (fun s x => if P x then s + f x else s) a =
      a + (l.map fun x => if P x then f x else 0).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    by_cases h : P x
    · simp only [h, ↓reduceIte]; rw [ih (a + f x)]; omega
    · simp only [h, Bool.false_eq_true, ↓reduceIte]; rw [ih a]; omega

theorem foldl_ite_add_rng (P : Nat → Bool) (f : Nat → Nat) :
    rng.foldl (fun s x => if P x then s + f x else s) 0 =
      (if P 0 then f 0 else 0) + (if P 1 then f 1 else 0) + (if P 2 then f 2 else 0) +
      (if P 3 then f 3 else 0) + (if P 4 then f 4 else 0) + (if P 5 then f 5 else 0) := by
  rw [foldl_ite_add]
  simp [rng]
  omega

/-! ### Total-mass bounds (for base-8 encoding soundness in `Neg.lean`) -/

theorem total_eq_sum6 (m : M) (h : m.length = 6) :
    total m = g m 0 + g m 1 + g m 2 + g m 3 + g m 4 + g m 5 := by
  match m, h with
  | [a, b, c, d, e, f], _ =>
    simp [total, g]

theorem mem_le_total (m : M) : ∀ x ∈ m, x ≤ total m := by
  have key : ∀ (l : List Nat) (a : Nat), ∀ x ∈ l, x ≤ l.foldl (· + ·) a := by
    intro l
    induction l with
    | nil => intro a x hx; simp at hx
    | cons y ys ih =>
      intro a x hx
      simp only [List.mem_cons] at hx
      simp only [List.foldl_cons]
      rcases hx with rfl | hx
      · have hge : ∀ (zs : List Nat) (b : Nat), b ≤ zs.foldl (· + ·) b := by
          intro zs
          induction zs with
          | nil => intro b; exact Nat.le_refl b
          | cons z zs ihz =>
            intro b
            simp only [List.foldl_cons]
            exact Nat.le_trans (Nat.le_add_right b z) (ihz (b + z))
        exact Nat.le_trans (Nat.le_add_left x a) (hge ys (a + x))
      · exact ih (a + y) x hx
  exact key m 0

theorem mem_lt_eight_of_total_le (m : M) (ht : total m ≤ 6) : ∀ x ∈ m, x < 8 := by
  intro x hx
  have := mem_le_total m x hx
  omega

theorem total_push_le (d : M) (a : Nat) (m : M) (hm : m.length = 6) :
    total (push d a m) ≤ total m := by
  rw [total_eq_sum6 m hm]
  have hcol : ∀ y : Nat,
      rng.foldl (fun s x => if letterImg d a x == y then s + g m x else s) 0 =
        (if letterImg d a 0 == y then g m 0 else 0) +
        (if letterImg d a 1 == y then g m 1 else 0) +
        (if letterImg d a 2 == y then g m 2 else 0) +
        (if letterImg d a 3 == y then g m 3 else 0) +
        (if letterImg d a 4 == y then g m 4 else 0) +
        (if letterImg d a 5 == y then g m 5 else 0) :=
    fun y => foldl_ite_add_rng (fun x => letterImg d a x == y) (fun x => g m x)
  have htot : total (push d a m) =
      rng.foldl (fun s x => if letterImg d a x == 0 then s + g m x else s) 0 +
      rng.foldl (fun s x => if letterImg d a x == 1 then s + g m x else s) 0 +
      rng.foldl (fun s x => if letterImg d a x == 2 then s + g m x else s) 0 +
      rng.foldl (fun s x => if letterImg d a x == 3 then s + g m x else s) 0 +
      rng.foldl (fun s x => if letterImg d a x == 4 then s + g m x else s) 0 +
      rng.foldl (fun s x => if letterImg d a x == 5 then s + g m x else s) 0 := by
    have hp : push d a m =
        [ rng.foldl (fun s x => if letterImg d a x == 0 then s + g m x else s) 0,
          rng.foldl (fun s x => if letterImg d a x == 1 then s + g m x else s) 0,
          rng.foldl (fun s x => if letterImg d a x == 2 then s + g m x else s) 0,
          rng.foldl (fun s x => if letterImg d a x == 3 then s + g m x else s) 0,
          rng.foldl (fun s x => if letterImg d a x == 4 then s + g m x else s) 0,
          rng.foldl (fun s x => if letterImg d a x == 5 then s + g m x else s) 0 ] := rfl
    rw [hp]
    simp [total]
  rw [htot, hcol 0, hcol 1, hcol 2, hcol 3, hcol 4, hcol 5]
  have each : ∀ (l v : Nat),
      (if l == 0 then v else 0) + (if l == 1 then v else 0) + (if l == 2 then v else 0) +
      (if l == 3 then v else 0) + (if l == 4 then v else 0) + (if l == 5 then v else 0) ≤ v := by
    intro l v
    by_cases h0 : l = 0
    · subst h0; simp
    · by_cases h1 : l = 1
      · subst h1; simp
      · by_cases h2 : l = 2
        · subst h2; simp
        · by_cases h3 : l = 3
          · subst h3; simp
          · by_cases h4 : l = 4
            · subst h4; simp
            · by_cases h5 : l = 5
              · subst h5; simp
              · simp [h0, h1, h2, h3, h4, h5]
  have e0 := each (letterImg d a 0) (g m 0)
  have e1 := each (letterImg d a 1) (g m 1)
  have e2 := each (letterImg d a 2) (g m 2)
  have e3 := each (letterImg d a 3) (g m 3)
  have e4 := each (letterImg d a 4) (g m 4)
  have e5 := each (letterImg d a 5) (g m 5)
  omega

theorem total_run_le (d : M) (w : Word) (m : M) (hm : m.length = 6) :
    total (run d w m) ≤ total m := by
  induction w generalizing m with
  | nil => exact Nat.le_refl _
  | cons a w ih =>
    simp only [run]
    exact Nat.le_trans (ih (push d a m) (push_length d a m)) (total_push_le d a m hm)

/-! ### Defect conversion `toDefect` -/

def toDefect (dl : M) : Fin 6 → Fin 6 := fun x => fin6 (dl.getD x.val 0)

theorem dList_toDefect (dl : M) (hlen : dl.length = 6) (hlt : dl.all (fun x => x < 6) = true) :
    dList (toDefect dl) = dl := by
  match dl, hlen with
  | [a0, a1, a2, a3, a4, a5], _ =>
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, decide_eq_true_eq] at hlt
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hlt
    simp [dList, toDefect, rng, fin6, Nat.mod_eq_of_lt h0, Nat.mod_eq_of_lt h1,
      Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h3, Nat.mod_eq_of_lt h4, Nat.mod_eq_of_lt h5]

theorem rootedB_length (dl : M) (h : rootedB dl = true) : dl.length = 6 := by
  unfold rootedB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.1

theorem rootedB_lt6 (dl : M) (h : rootedB dl = true) : dl.all (fun x => x < 6) = true := by
  unfold rootedB at h
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  exact h.1.1.1.1.2

/-! ### Bridge to `Rime.Paper27.Mass` -/

def toLetter : Nat → Rime.Paper27.Letter
  | 0 => .p
  | _ => .d

def toWord (w : Word) : Rime.Paper27.Word := w.map toLetter

def fromLetter : Rime.Paper27.Letter → Nat
  | .p => 0
  | .d => 1

def fromWord (w : Rime.Paper27.Word) : Word := w.map fromLetter

theorem toWord_fromWord (w : Rime.Paper27.Word) : toWord (fromWord w) = w := by
  induction w with
  | nil => rfl
  | cons a w ih => cases a <;> simp [toWord, fromWord, toLetter, fromLetter] at ih ⊢ <;> exact ih

theorem fromWord_binary (w : Rime.Paper27.Word) : Binary (fromWord w) := by
  intro a ha
  simp only [fromWord, List.mem_map] at ha
  obtain ⟨l, _, rfl⟩ := ha
  cases l <;> simp [fromLetter]

theorem fromWord_length (w : Rime.Paper27.Word) : (fromWord w).length = w.length := by
  simp [fromWord]

theorem toWord_length (w : Word) : (toWord w).length = w.length := by
  simp [toWord]

theorem toWord_append (w₁ w₂ : Word) : toWord (w₁ ++ w₂) = toWord w₁ ++ toWord w₂ := by
  simp [toWord]

theorem sumFin6_eq (f : Fin 6 → Nat) :
    Rime.Paper27.sumFin f = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  simp [Rime.Paper27.sumFin, Rime.Paper27.sumFinAux]

theorem pushF_eq_pushforward (f : Fin 6 → Fin 6) (μ : Rime.Paper27.Mass 6) :
    pushF f μ = Rime.Paper27.pushforward f μ := by
  funext y
  rw [Rime.Paper27.pushforward, sumFin6_eq]
  unfold pushF
  rw [foldl_ite_add_rng (fun x => (f (fin6 x)).val == y.val) (fun x => μ (fin6 x))]
  have hf : ∀ x : Fin 6, (if (f x).val == y.val then μ x else 0) = (if f x = y then μ x else 0) := by
    intro x
    by_cases h : f x = y
    · simp [h]
    · have hne : (f x).val ≠ y.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  change (if (f 0).val == y.val then μ 0 else 0) + (if (f 1).val == y.val then μ 1 else 0) +
         (if (f 2).val == y.val then μ 2 else 0) + (if (f 3).val == y.val then μ 3 else 0) +
         (if (f 4).val == y.val then μ 4 else 0) + (if (f 5).val == y.val then μ 5 else 0) = _
  rw [hf 0, hf 1, hf 2, hf 3, hf 4, hf 5]

theorem letterF_eq_applyLetter (d : Fin 6 → Fin 6) (a : Nat) :
    letterF d a = Rime.Paper27.applyLetter d (toLetter a) := by
  funext x
  cases a with
  | zero => rfl
  | succ _ => rfl

theorem runMassF_eq_runMass (d : Fin 6 → Fin 6) (w : Word) (μ : Rime.Paper27.Mass 6) :
    runMassF d w μ = Rime.Paper27.runMass d (toWord w) μ := by
  induction w generalizing μ with
  | nil => rfl
  | cons a w ih =>
    simp only [runMassF, toWord, List.map_cons, Rime.Paper27.runMass]
    rw [letterF_eq_applyLetter, pushF_eq_pushforward, ih]; rfl

theorem rankF_eq_rank (μ : Rime.Paper27.Mass 6) :
    rankF μ = Rime.Paper27.rank μ := by
  rw [Rime.Paper27.rank, sumFin6_eq]
  unfold rankF
  have h := foldl_ite_add_rng (fun x => decide (μ (fin6 x) > 0)) (fun _ => 1)
  have heq : rng.foldl (fun s x => if μ (fin6 x) > 0 then s + 1 else s) 0 =
      rng.foldl (fun s x => if decide (μ (fin6 x) > 0) then s + 1 else s) 0 := by
    simp
  rw [heq, h]
  simp [fin6]

theorem sumSqF_eq_sumSq (μ : Rime.Paper27.Mass 6) :
    sumSqF μ = Rime.Paper27.sumSq μ := by
  rw [Rime.Paper27.sumSq, sumFin6_eq]
  simp [sumSqF, rng, fin6]

theorem isUniform_false_of_rank_lt_six (μ : Rime.Paper27.Mass 6) (hr : Rime.Paper27.rank μ < 6) :
    Rime.Paper27.isUniform μ = false := by
  cases h : Rime.Paper27.isUniform μ with
  | false => rfl
  | true =>
    exfalso
    have hall := (Rime.Paper27.isUniform_iff μ).mp h
    rw [Rime.Paper27.rank, sumFin6_eq] at hr
    simp [hall] at hr

theorem tauF_eq_maturity (μ : Rime.Paper27.Mass 6) (hnu : Rime.Paper27.isUniform μ = false) :
    tauF μ = Rime.Paper27.maturity 6 μ := by
  unfold tauF Rime.Paper27.maturity
  rw [hnu]
  simp only [Bool.false_eq_true, ↓reduceIte, Rime.Paper27.rawMaturity, rankF_eq_rank, sumSqF_eq_sumSq]
  change (Rime.Paper27.sumSq μ : Int) + ((Rime.Paper27.rank μ : Int) - 1) * (6 - (Rime.Paper27.rank μ : Int)) - 11 =
    (Rime.Paper27.sumSq μ : Int) + ((Rime.Paper27.rank μ : Int) - 1) * (6 - (Rime.Paper27.rank μ : Int)) - 2 * 6 + 1
  omega

theorem muD_eq_fiberMass (d : Fin 6 → Fin 6) :
    toF (muD (dList d)) = Rime.Paper27.fiberMass d := by
  rw [muD_toF, pushF_eq_pushforward]
  rfl

/-! ### Soundness Gap #2: Preserved block systems `A` / `E` imply non-synchronizing -/

/-- `f : Fin 6 → Fin 6` preserves block labeling `lab`. -/
def PreservesBlock (lab : Nat → Nat) (f : Fin 6 → Fin 6) : Prop :=
  ∀ x y : Fin 6, lab x.val = lab y.val → lab (f x).val = lab (f y).val

/-- `g : Fin 6 → Fin 6` hits all `m` blocks `0, ..., m - 1`. -/
def HitsAllBlocks (lab : Nat → Nat) (m : Nat) (g : Fin 6 → Fin 6) : Prop :=
  ∀ b : Nat, b < m → ∃ x : Fin 6, lab (g x).val = b

theorem hitsAllBlocks_comp {lab : Nat → Nat} {m : Nat} {f g : Fin 6 → Fin 6}
    (hlab : ∀ x : Fin 6, lab x.val < m)
    (hpres : PreservesBlock lab f) (hf : HitsAllBlocks lab m f) (hg : HitsAllBlocks lab m g) :
    HitsAllBlocks lab m (fun x => f (g x)) := by
  intro b hb
  obtain ⟨y, hy⟩ := hf b hb
  obtain ⟨x, hx⟩ := hg (lab y.val) (hlab y)
  exact ⟨x, (hpres (g x) y hx).trans hy⟩

theorem rot_preserves_labelA : PreservesBlock labelA (Rime.Paper27.rot : Fin 6 → Fin 6) := by
  unfold PreservesBlock; decide

theorem rot_preserves_labelE : PreservesBlock labelE (Rime.Paper27.rot : Fin 6 → Fin 6) := by
  unfold PreservesBlock; decide

theorem rot_hits_labelA : HitsAllBlocks labelA 3 (Rime.Paper27.rot : Fin 6 → Fin 6) := by
  intro b hb
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩
  · exact ⟨1, by decide⟩

theorem rot_hits_labelE : HitsAllBlocks labelE 2 (Rime.Paper27.rot : Fin 6 → Fin 6) := by
  intro b hb
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨5, by decide⟩
  · exact ⟨0, by decide⟩

theorem id_hits_labelA : HitsAllBlocks labelA 3 (fun x : Fin 6 => x) := by
  intro b hb
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩

theorem id_hits_labelE : HitsAllBlocks labelE 2 (fun x : Fin 6 => x) := by
  intro b hb
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · exact ⟨0, rfl⟩
  · exact ⟨1, rfl⟩

theorem fin6_val_mem_rng (x : Fin 6) : x.val ∈ rng := by
  revert x
  exact fin6_cases (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

theorem preservesB_implies_preservesBlock (lab : Nat → Nat) (d : Fin 6 → Fin 6)
    (h : preservesB lab (dList d) = true) : PreservesBlock lab d := by
  unfold preservesB at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    beq_eq_false_iff_ne, beq_iff_eq] at h
  have hd := h.2
  intro x y hxy
  have := hd x.val (fin6_val_mem_rng x) y.val (fin6_val_mem_rng y)
  rcases this with hne | heq
  · exact absurd hxy hne
  · rw [dList_getD, dList_getD] at heq; exact heq

theorem countImg_eq_sum6 (d : Fin 6 → Fin 6) (y : Fin 6) :
    countImg (dList d) y.val =
      (if (d 0).val == y.val then 1 else 0) +
      (if (d 1).val == y.val then 1 else 0) +
      (if (d 2).val == y.val then 1 else 0) +
      (if (d 3).val == y.val then 1 else 0) +
      (if (d 4).val == y.val then 1 else 0) +
      (if (d 5).val == y.val then 1 else 0) := by
  unfold countImg
  rw [foldl_ite_add_rng (fun x => (dList d).getD x 0 == y.val) (fun _ => 1)]
  simp only [dList_eq, List.getD_cons_zero, List.getD_cons_succ]

theorem countImg_pos_iff (d : Fin 6 → Fin 6) (y : Fin 6) :
    countImg (dList d) y.val > 0 ↔ ∃ x : Fin 6, d x = y := by
  rw [countImg_eq_sum6]
  constructor
  · intro hpos
    by_cases e0 : d 0 = y
    · exact ⟨0, e0⟩
    · by_cases e1 : d 1 = y
      · exact ⟨1, e1⟩
      · by_cases e2 : d 2 = y
        · exact ⟨2, e2⟩
        · by_cases e3 : d 3 = y
          · exact ⟨3, e3⟩
          · by_cases e4 : d 4 = y
            · exact ⟨4, e4⟩
            · by_cases e5 : d 5 = y
              · exact ⟨5, e5⟩
              · exfalso
                have n0 : (d 0).val ≠ y.val := fun h => e0 (Fin.ext h)
                have n1 : (d 1).val ≠ y.val := fun h => e1 (Fin.ext h)
                have n2 : (d 2).val ≠ y.val := fun h => e2 (Fin.ext h)
                have n3 : (d 3).val ≠ y.val := fun h => e3 (Fin.ext h)
                have n4 : (d 4).val ≠ y.val := fun h => e4 (Fin.ext h)
                have n5 : (d 5).val ≠ y.val := fun h => e5 (Fin.ext h)
                simp [n0, n1, n2, n3, n4, n5] at hpos
  · rintro ⟨x, rfl⟩
    revert x
    refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

theorem rootedB_at_most_one_missing (d : Fin 6 → Fin 6) (hroot : rootedB (dList d) = true)
    (y₁ y₂ : Fin 6) (hne : y₁ ≠ y₂) :
    (∃ x : Fin 6, d x = y₁) ∨ (∃ x : Fin 6, d x = y₂) := by
  apply Classical.byContradiction
  intro h
  have h1 : ¬ ∃ x : Fin 6, d x = y₁ := fun hx => h (Or.inl hx)
  have h2 : ¬ ∃ x : Fin 6, d x = y₂ := fun hx => h (Or.inr hx)
  have hc1 : countImg (dList d) y₁.val = 0 := by
    have := mt (countImg_pos_iff d y₁).mp h1
    omega
  have hc2 : countImg (dList d) y₂.val = 0 := by
    have := mt (countImg_pos_iff d y₂).mp h2
    omega
  unfold rootedB at hroot
  simp only [Bool.and_eq_true, beq_iff_eq] at hroot
  have hlen : (rng.filter fun y => countImg (dList d) y == 0).length = 1 := hroot.1.2
  have hm1 : y₁.val ∈ rng.filter (fun y => countImg (dList d) y == 0) := by
    rw [List.mem_filter]
    exact ⟨fin6_val_mem_rng y₁, by simp [hc1]⟩
  have hm2 : y₂.val ∈ rng.filter (fun y => countImg (dList d) y == 0) := by
    rw [List.mem_filter]
    exact ⟨fin6_val_mem_rng y₂, by simp [hc2]⟩
  match hfil : rng.filter (fun y => countImg (dList d) y == 0), hlen with
  | [z], _ =>
    rw [hfil] at hm1 hm2
    simp only [List.mem_singleton] at hm1 hm2
    exact hne (Fin.ext (hm1.trans hm2.symm))

theorem rootedB_hits_labelA (d : Fin 6 → Fin 6) (hroot : rootedB (dList d) = true) :
    HitsAllBlocks labelA 3 d := by
  intro b hb
  have : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases this with rfl | rfl | rfl
  · rcases rootedB_at_most_one_missing d hroot 0 3 (by decide) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by rw [hx]; decide⟩
    · exact ⟨x, by rw [hx]; decide⟩
  · rcases rootedB_at_most_one_missing d hroot 1 4 (by decide) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by rw [hx]; decide⟩
    · exact ⟨x, by rw [hx]; decide⟩
  · rcases rootedB_at_most_one_missing d hroot 2 5 (by decide) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by rw [hx]; decide⟩
    · exact ⟨x, by rw [hx]; decide⟩

theorem rootedB_hits_labelE (d : Fin 6 → Fin 6) (hroot : rootedB (dList d) = true) :
    HitsAllBlocks labelE 2 d := by
  intro b hb
  have : b = 0 ∨ b = 1 := by omega
  rcases this with rfl | rfl
  · rcases rootedB_at_most_one_missing d hroot 0 2 (by decide) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by rw [hx]; decide⟩
    · exact ⟨x, by rw [hx]; decide⟩
  · rcases rootedB_at_most_one_missing d hroot 1 3 (by decide) with ⟨x, hx⟩ | ⟨x, hx⟩
    · exact ⟨x, by rw [hx]; decide⟩
    · exact ⟨x, by rw [hx]; decide⟩

theorem applyWord_hitsAllBlocks {lab : Nat → Nat} {m : Nat} (d : Fin 6 → Fin 6)
    (hlab : ∀ x : Fin 6, lab x.val < m)
    (hrot_p : PreservesBlock lab Rime.Paper27.rot) (hrot_h : HitsAllBlocks lab m Rime.Paper27.rot)
    (hd_p : PreservesBlock lab d) (hd_h : HitsAllBlocks lab m d)
    (w : Rime.Paper27.Word) :
    ∀ g : Fin 6 → Fin 6, HitsAllBlocks lab m g →
      HitsAllBlocks lab m (fun x => Rime.Paper27.applyWord d w (g x)) := by
  induction w with
  | nil => intro g hg; exact hg
  | cons a w ih =>
    intro g hg
    apply ih (fun x => Rime.Paper27.applyLetter d a (g x))
    cases a with
    | p => exact hitsAllBlocks_comp hlab hrot_p hrot_h hg
    | d => exact hitsAllBlocks_comp hlab hd_p hd_h hg

theorem pushforward_ge_self (f : Fin 6 → Fin 6) (μ : Rime.Paper27.Mass 6) (x : Fin 6) :
    Rime.Paper27.pushforward f μ (f x) ≥ μ x := by
  rw [Rime.Paper27.pushforward, sumFin6_eq]
  revert x
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> omega

theorem runMass_ge_applyWord (d : Fin 6 → Fin 6) (w : Rime.Paper27.Word) :
    ∀ (μ : Rime.Paper27.Mass 6) (x : Fin 6),
      Rime.Paper27.runMass d w μ (Rime.Paper27.applyWord d w x) ≥ μ x := by
  induction w with
  | nil => intro μ x; exact Nat.le_refl _
  | cons a w ih =>
    intro μ x
    simp only [Rime.Paper27.runMass, Rime.Paper27.applyWord]
    exact Nat.le_trans (pushforward_ge_self (Rime.Paper27.applyLetter d a) μ x)
      (ih (Rime.Paper27.pushforward (Rime.Paper27.applyLetter d a) μ) (Rime.Paper27.applyLetter d a x))

theorem rank_ge_two_of_two_pos (μ : Rime.Paper27.Mass 6) (y₁ y₂ : Fin 6)
    (hne : y₁ ≠ y₂) (h1 : μ y₁ > 0) (h2 : μ y₂ > 0) :
    Rime.Paper27.rank μ ≥ 2 := by
  rw [Rime.Paper27.rank, sumFin6_eq]
  revert h2 h1 hne y₂ y₁
  refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;> refine fin6_cases ?_ ?_ ?_ ?_ ?_ ?_ <;>
    intro hab ha hb <;> first | exact absurd rfl hab | (simp [ha, hb]; try omega)

/-- Soundness Gap #2 closed: any rooted defect preserving block system `A` (`x % 3`) or
`E` (`x % 2`) has `rank (runMass d w (uniformMass 6)) ≥ 2` for every word `w`, hence is
provably non-synchronizing. -/
theorem nonSyncWitnessB_sound (d : Fin 6 → Fin 6)
    (hroot : rootedB (dList d) = true) (hw : nonSyncWitnessB (dList d) = true)
    (w : Rime.Paper27.Word) :
    Rime.Paper27.rank (Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6)) ≥ 2 := by
  unfold nonSyncWitnessB at hw
  simp only [Bool.or_eq_true] at hw
  rcases hw with hA | hE
  · have hhits := applyWord_hitsAllBlocks d (fun x => Nat.mod_lt x.val (by omega))
      rot_preserves_labelA rot_hits_labelA
      (preservesB_implies_preservesBlock labelA d hA) (rootedB_hits_labelA d hroot)
      w (fun x => x) id_hits_labelA
    obtain ⟨x0, hx0⟩ := hhits 0 (by omega)
    obtain ⟨x1, hx1⟩ := hhits 1 (by omega)
    dsimp only at hx0 hx1
    have hne : Rime.Paper27.applyWord d w x0 ≠ Rime.Paper27.applyWord d w x1 := by
      intro heq
      rw [heq] at hx0
      omega
    have hp0 : Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6) (Rime.Paper27.applyWord d w x0) > 0 := by
      have := runMass_ge_applyWord d w (Rime.Paper27.uniformMass 6) x0
      simp [Rime.Paper27.uniformMass] at this
      omega
    have hp1 : Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6) (Rime.Paper27.applyWord d w x1) > 0 := by
      have := runMass_ge_applyWord d w (Rime.Paper27.uniformMass 6) x1
      simp [Rime.Paper27.uniformMass] at this
      omega
    exact rank_ge_two_of_two_pos _ _ _ hne hp0 hp1
  · have hhits := applyWord_hitsAllBlocks d (fun x => Nat.mod_lt x.val (by omega))
      rot_preserves_labelE rot_hits_labelE
      (preservesB_implies_preservesBlock labelE d hE) (rootedB_hits_labelE d hroot)
      w (fun x => x) id_hits_labelE
    obtain ⟨x0, hx0⟩ := hhits 0 (by omega)
    obtain ⟨x1, hx1⟩ := hhits 1 (by omega)
    dsimp only at hx0 hx1
    have hne : Rime.Paper27.applyWord d w x0 ≠ Rime.Paper27.applyWord d w x1 := by
      intro heq
      rw [heq] at hx0
      omega
    have hp0 : Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6) (Rime.Paper27.applyWord d w x0) > 0 := by
      have := runMass_ge_applyWord d w (Rime.Paper27.uniformMass 6) x0
      simp [Rime.Paper27.uniformMass] at this
      omega
    have hp1 : Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6) (Rime.Paper27.applyWord d w x1) > 0 := by
      have := runMass_ge_applyWord d w (Rime.Paper27.uniformMass 6) x1
      simp [Rime.Paper27.uniformMass] at this
      omega
    exact rank_ge_two_of_two_pos _ _ _ hne hp0 hp1

theorem nonSyncWitnessB_not_sync (d : Fin 6 → Fin 6)
    (hroot : rootedB (dList d) = true) (hw : nonSyncWitnessB (dList d) = true) :
    ∀ w : Rime.Paper27.Word,
      Rime.Paper27.rank (Rime.Paper27.runMass d w (Rime.Paper27.uniformMass 6)) ≠ 1 := by
  intro w
  have := nonSyncWitnessB_sound d hroot hw w
  omega

end Rime.Paper27.N6.Cert
