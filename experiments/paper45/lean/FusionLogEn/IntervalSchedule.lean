import FusionLogEn.StageParked
import FusionLogEn.StagedRankOne

/-! # Interval fusion schedules (Lemma 2.1 layout existence)

`LayoutChain` is an inductive AdjacentPorts/StrongParked certificate for a list of
adjacent cyclic-interval merges. One step is `interval_stage_from_strongParked`.
A full-length chain with Prop. 2.3 size bounds has staged cost `≤ R(n)`.

Binary `IntervalTree`s generate merge lists of length `len - 1`.
`intervalTree_layoutChain` builds a `LayoutChain` from the singleton seed for
every full tree; `intervalTree_length_le_R` packages unconditional `≤ R(n)`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-- One adjacent cyclic-interval merge. -/
structure IntervalMerge (n : ℕ) [NeZero n] where
  a : ZMod n
  kU : ℕ
  kV : ℕ
  hkU0 : 0 < kU
  hkUn : kU < n
  hkV0 : 0 < kV
  hsum : kU + kV ≤ n

def IntervalMerge.target (m : IntervalMerge n) (origin : ZMod n) : ZMod n :=
  (m.a - origin) + (m.kU : ZMod n)

def IntervalMerge.U (m : IntervalMerge n) : Finset (ZMod n) :=
  cyclicInterval m.a m.kU

def IntervalMerge.V (m : IntervalMerge n) : Finset (ZMod n) :=
  cyclicInterval (m.a + (m.kU : ZMod n)) m.kV

/-- StrongParked stage for one interval merge with parents present. -/
theorem interval_stage_from_strongParked (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (origin : ZMod n) (m : IntervalMerge n)
    (hS : StrongParked s.placed origin)
    (hU : s.placed (m.a - origin) = some m.U)
    (hV : s.placed (m.a - origin + (m.kU : ZMod n)) = some m.V) :
    StrongParked (run F s (stageWordFrom (m.target origin) m.kU)).placed m.a ∧
      (run F s (stageWordFrom (m.target origin) m.kU)).placed 0 =
        some (cyclicInterval m.a (m.kU + m.kV)) ∧
      completeFusionLog F s (stageWordFrom (m.target origin) m.kU) =
        [⟨m.U, m.V, cyclicInterval m.a (m.kU + m.kV)⟩] := by
  dsimp [IntervalMerge.target, IntervalMerge.U, IntervalMerge.V] at hU hV ⊢
  have hAdj :=
    strongParked_adjacentPorts s.placed origin m.a m.kU m.kV
      m.hkU0 m.hkUn m.hkV0 m.hsum hS hU hV
  exact stage_preserves_strongParked hn F s origin m.a m.kU m.kV
    m.hkU0 m.hkUn m.hkV0 m.hsum hS hAdj

theorem interval_stage_legOk (hn : 2 ≤ n)
    (s : Placement n (Finset (ZMod n))) (origin : ZMod n) (m : IntervalMerge n)
    (hS : StrongParked s origin)
    (hU : s (m.a - origin) = some m.U)
    (hV : s (m.a - origin + (m.kU : ZMod n)) = some m.V)
    (h0occ : s 0 ≠ none) :
    LegOk (m.target origin) m.kU := by
  dsimp [IntervalMerge.target, IntervalMerge.U, IntervalMerge.V] at hU hV ⊢
  have hAdj :=
    strongParked_adjacentPorts s origin m.a m.kU m.kV
      m.hkU0 m.hkUn m.hkV0 m.hsum hS hU hV
  exact legOk_of_adjacentPorts hn hAdj h0occ

/-- Inductive AdjacentPorts / StrongParked certificate for a merge schedule. -/
inductive LayoutChain (F : Finset (ZMod n)) :
    Execution n (ZMod n) → ZMod n → List (IntervalMerge n) → Prop where
  | nil {s origin} :
      StrongParked s.placed origin →
      s.placed 0 ≠ none →
      LayoutChain F s origin []
  | cons {s origin m rest} :
      StrongParked s.placed origin →
      s.placed 0 ≠ none →
      s.placed (m.a - origin) = some m.U →
      s.placed (m.a - origin + (m.kU : ZMod n)) = some m.V →
      LayoutChain F
        (run F s (stageWordFrom (m.target origin) m.kU)) m.a rest →
      LayoutChain F s origin (m :: rest)

def layoutChainWord (origin : ZMod n) : List (IntervalMerge n) → List Letter
  | [] => []
  | m :: rest =>
      stageWordFrom (m.target origin) m.kU ++ layoutChainWord m.a rest

def layoutChainVs (origin : ZMod n) : List (IntervalMerge n) → ℕ → ZMod n
  | [], _ => 0
  | m :: rest, i => if i = 0 then m.target origin else layoutChainVs m.a rest (i - 1)

def layoutChainKs (_origin : ZMod n) : List (IntervalMerge n) → ℕ → ℕ
  | [], _ => 1
  | m :: rest, i => if i = 0 then m.kU else layoutChainKs m.a rest (i - 1)

theorem layoutChainKs_spec (origin : ZMod n) :
    ∀ (ms : List (IntervalMerge n)) i, i < ms.length →
      0 < layoutChainKs origin ms i ∧ layoutChainKs origin ms i < n
  | [], _, hi => by cases hi
  | m :: rest, i, hi => by
      simp only [layoutChainKs, List.length_cons] at hi ⊢
      split_ifs with h
      · exact ⟨m.hkU0, m.hkUn⟩
      · exact layoutChainKs_spec m.a rest (i - 1) (by omega)

/-- `LegOk` along every non-initial stage of a `LayoutChain`. -/
theorem layoutChain_legOk (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)},
      LayoutChain F s origin ms →
      ∀ i, 1 ≤ i → i < ms.length →
        LegOk (layoutChainVs origin ms i) (layoutChainKs origin ms i)
  | _, _, [], _, i, hi, hi' => by
      simp only [List.length_nil] at hi'; omega
  | s, origin, m :: rest, hchain, i, hi, hi' => by
      cases hchain with | cons _hS _h0occ _hU _hV hrest =>
      have hne0 : i ≠ 0 := by omega
      have hlen : i < rest.length + 1 := by simpa using hi'
      have htail : i - 1 < rest.length := by omega
      simp only [layoutChainVs, layoutChainKs, hne0, ite_false]
      by_cases hge : 1 ≤ i - 1
      · exact layoutChain_legOk hn F hrest (i - 1) hge htail
      · have hi1 : i = 1 := by omega
        subst hi1
        -- need LegOk at index 0 of the tail
        cases rest with
        | nil => cases htail
        | cons m2 rest' =>
            cases hrest with
            | cons hS' h0' hU' hV' _ =>
                simp only [layoutChainVs, layoutChainKs, ite_true]
                exact interval_stage_legOk hn _ m.a m2 hS' hU' hV' h0'

/-- Seed: port 0 occupied and StrongParked. -/
theorem seed_layout_nil (F : Finset (ZMod n)) :
    LayoutChain F (singletonExecution n) 0 [] := by
  refine LayoutChain.nil seed_strongParked ?_
  have h := singleton_seed_at (n := n) (0 : ZMod n)
  intro hnone
  simp [hnone] at h

/-- First digon merge `{a}|{a+1}` from seed extends a layout chain. -/
theorem seed_layout_first_digon (hn : 2 ≤ n) (F : Finset (ZMod n)) (a : ZMod n) :
    let m : IntervalMerge n :=
      ⟨a, 1, 1, by omega, by omega, by omega, by omega⟩
    LayoutChain F (singletonExecution n) 0 [m] := by
  intro m
  have hAdj := seed_adjacent_intervals a hn
  obtain ⟨_, _, hU₀, hV₀, _⟩ := hAdj
  have hU' : (singletonExecution n).placed (m.a - 0) = some m.U := by
    dsimp [m, IntervalMerge.U]; simpa [sub_zero, cyclicInterval_one] using hU₀
  have hV' : (singletonExecution n).placed (m.a - 0 + (m.kU : ZMod n)) = some m.V := by
    dsimp [m, IntervalMerge.V]
    simpa [sub_zero, cyclicInterval_one, Nat.cast_one] using hV₀
  have h0occ : (singletonExecution n).placed 0 ≠ none := by
    have h := singleton_seed_at (n := n) (0 : ZMod n)
    intro hnone; simp [hnone] at h
  refine LayoutChain.cons seed_strongParked h0occ hU' hV' ?_
  have ⟨hstrong, h0out, _⟩ :=
    interval_stage_from_strongParked hn F (singletonExecution n) 0 m
      seed_strongParked hU' hV'
  exact LayoutChain.nil hstrong (by simp [h0out])

/-- Staged length `≤ R` for a full-length layout chain with Prop. 2.3 size bounds. -/
theorem layoutChain_length_le_R (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (origin : ZMod n)
    (ms : List (IntervalMerge n)) (e : ZMod n)
    (hchain : LayoutChain F s origin ms)
    (hlen : ms.length = n - 1)
    (hfirst : rotToPort1 (layoutChainVs origin ms 0) + layoutChainKs origin ms 0 - 1 ≤
      n - 1)
    (hk : ∀ i, i < n - 1 → layoutChainKs origin ms i ≤ i + 1) :
    (∑ i ∈ range (n - 1),
        (stageWordFrom (layoutChainVs origin ms i)
          (layoutChainKs origin ms i)).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 := by
  have hks0 : 0 < layoutChainKs origin ms 0 :=
    (layoutChainKs_spec origin ms 0 (by omega)).1
  have hks0n : layoutChainKs origin ms 0 < n :=
    (layoutChainKs_spec origin ms 0 (by omega)).2
  have hleg : ∀ i, 1 ≤ i → i < n - 1 →
      LegOk (layoutChainVs origin ms i) (layoutChainKs origin ms i) := by
    intro i hi hi'
    have : i < ms.length := by omega
    exact layoutChain_legOk (by omega) F hchain i hi this
  refine staged_rank_one_with_endpoint_le_R n hn
    (layoutChainVs origin ms) (layoutChainKs origin ms) e
    hfirst (Nat.succ_le_of_lt hks0) hks0n hleg ?_
  · intro i hi
    have : i < ms.length := by omega
    exact hk i hi

/-- Binary interval fusion tree on a cyclic block. -/
inductive IntervalTree (n : ℕ) [NeZero n] : ZMod n → ℕ → Type where
  | atom (a : ZMod n) : IntervalTree n a 1
  | node (a : ZMod n) (kU kV : ℕ) (hkU0 : 0 < kU) (hkUn : kU < n)
      (hkV0 : 0 < kV) (hsum : kU + kV ≤ n)
      (L : IntervalTree n a kU)
      (R : IntervalTree n (a + (kU : ZMod n)) kV) :
      IntervalTree n a (kU + kV)

def IntervalTree.asMerges :
    ∀ {a len}, IntervalTree n a len → List (IntervalMerge n)
  | _, _, .atom _ => []
  | _, _, .node a kU kV hkU0 hkUn hkV0 hsum L R =>
      L.asMerges ++ R.asMerges ++ [⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩]

theorem IntervalTree.asMerges_length :
    ∀ {a len} (t : IntervalTree n a len), t.asMerges.length = len - 1
  | _, _, .atom _ => by simp [IntervalTree.asMerges]
  | _, _, .node _ kU kV hkU0 _ hkV0 _ L R => by
      have hL := asMerges_length L
      have hR := asMerges_length R
      simp only [IntervalTree.asMerges, List.length_append, List.length_singleton, hL, hR]
      have : 1 ≤ kU := Nat.succ_le_of_lt hkU0
      have : 1 ≤ kV := Nat.succ_le_of_lt hkV0
      omega




/-- Full rank-1 trees have `n-1` merges. -/
theorem IntervalTree.full_merge_count {a : ZMod n} (t : IntervalTree n a n) :
    t.asMerges.length = n - 1 :=
  t.asMerges_length

/-- Origin after running a merge list: last merge's `a`, or the start origin. -/
def mergesFinalOrigin (origin : ZMod n) : List (IntervalMerge n) → ZMod n
  | [] => origin
  | m :: rest => mergesFinalOrigin m.a rest

theorem mergesFinalOrigin_append (origin : ZMod n) (ms₁ ms₂ : List (IntervalMerge n)) :
    mergesFinalOrigin origin (ms₁ ++ ms₂) =
      mergesFinalOrigin (mergesFinalOrigin origin ms₁) ms₂ := by
  induction ms₁ generalizing origin with
  | nil => simp [mergesFinalOrigin]
  | cons m rest ih => simp [mergesFinalOrigin, ih]

theorem mergesFinalOrigin_singleton (origin : ZMod n) (m : IntervalMerge n) :
    mergesFinalOrigin origin [m] = m.a := by
  simp [mergesFinalOrigin]

def IntervalTree.finalOrigin {a len} (t : IntervalTree n a len) (origin : ZMod n) : ZMod n :=
  mergesFinalOrigin origin t.asMerges

theorem IntervalTree.finalOrigin_atom (a origin : ZMod n) :
    (IntervalTree.atom a : IntervalTree n a 1).finalOrigin origin = origin := by
  simp [IntervalTree.finalOrigin, IntervalTree.asMerges, mergesFinalOrigin]

theorem IntervalTree.finalOrigin_node (a : ZMod n) (kU kV : ℕ)
    (hkU0 : 0 < kU) (hkUn : kU < n) (hkV0 : 0 < kV) (hsum : kU + kV ≤ n)
    (L : IntervalTree n a kU) (R : IntervalTree n (a + (kU : ZMod n)) kV)
    (origin : ZMod n) :
    (IntervalTree.node a kU kV hkU0 hkUn hkV0 hsum L R).finalOrigin origin = a := by
  simp only [IntervalTree.finalOrigin, IntervalTree.asMerges, mergesFinalOrigin_append,
    mergesFinalOrigin_singleton]

theorem mem_UV_of_le_kU (m : IntervalMerge n) {i : ℕ} (hi : i ≤ m.kU) :
    m.a + (i : ZMod n) ∈ m.U ∪ m.V := by
  by_cases hik : i < m.kU
  · exact Finset.mem_union.2 (Or.inl ((mem_cyclicInterval).2 ⟨i, hik, rfl⟩))
  · have hi' : i = m.kU := by omega
    subst hi'
    refine Finset.mem_union.2 (Or.inr ?_)
    exact (mem_cyclicInterval).2 ⟨0, m.hkV0, by simp⟩

/-- Off-corridor bag survives one interval stage; port relocates to `x - m.a`. -/
theorem interval_stage_preserves_foreign (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (origin : ZMod n)
    (m : IntervalMerge n)
    (hS : StrongParked s.placed origin)
    (hU : s.placed (m.a - origin) = some m.U)
    (hV : s.placed (m.a - origin + (m.kU : ZMod n)) = some m.V)
    (x : ZMod n) (B : Finset (ZMod n)) (hx : x ∉ m.U ∪ m.V)
    (hsel : s.placed (x - origin) = some B) :
    (run F s (stageWordFrom (m.target origin) m.kU)).placed (x - m.a) = some B := by
  have hAdj :=
    strongParked_adjacentPorts s.placed origin m.a m.kU m.kV
      m.hkU0 m.hkUn m.hkV0 m.hsum hS hU hV
  set v : ZMod n := m.target origin
  have hw : stageWordFrom v m.kU = pWord (rotToPort1 v) ++ rideWord m.kU := rfl
  have hrInv := hAdj.rideInv_after_rotate
  let sRot : Execution n (ZMod n) :=
    { s with placed := rotate (1 - v) s.placed }
  have hrot_run : run F s (pWord (rotToPort1 v)) = sRot := by
    simpa [rotToPort1, sRot] using run_rotation F s (1 - v)
  have hride : RideInv sRot.placed m.U m.V m.kU := by
    simpa [sRot, v, IntervalMerge.target, IntervalMerge.U, IntervalMerge.V] using hrInv
  have hselRot :
      sRot.placed ((x - origin) + (1 - v)) = some B := by
    have : (x - origin) + (1 - v) - (1 - v) = x - origin := by ring
    simp only [sRot, rotate, this, hsel]
  set qx : ZMod n := (x - origin) + (1 - v)
  have hqx : qx = (1 : ZMod n) - (m.kU : ZMod n) + (x - m.a) := by
    dsimp [qx, v, IntervalMerge.target]; ring
  have hnot : ¬ InCorridor m.kU qx := by
    intro ⟨i, hi, heq⟩
    rw [hqx] at heq
    have hxi : (x - m.a : ZMod n) = (i : ZMod n) :=
      add_left_cancel (a := (1 : ZMod n) - (m.kU : ZMod n)) heq
    have hx' : x = m.a + (i : ZMod n) := by
      calc x = m.a + (x - m.a) := by ring
        _ = m.a + (i : ZMod n) := by rw [hxi]
    exact hx (by rw [hx']; exact mem_UV_of_le_kU m hi)
  have hshift :=
    rideWord_preserves_off hn F sRot m.U m.V m.kU hride qx hnot
  have hport : qx + ((m.kU - 1 : ℕ) : ZMod n) = x - m.a := by
    rw [hqx]
    obtain ⟨k', hk'⟩ : ∃ k', m.kU = k' + 1 :=
      ⟨m.kU - 1, (Nat.sub_add_cancel m.hkU0).symm⟩
    rw [hk']
    have : k' + 1 - 1 = k' := Nat.add_sub_cancel k' 1
    simp only [this]
    push_cast
    ring
  have hfinal :
      (run F sRot (rideWord m.kU)).placed (x - m.a) = some B := by
    rw [← hport, hshift, hselRot]
  have hplaced :
      (run F s (stageWordFrom v m.kU)).placed =
        (run F sRot (rideWord m.kU)).placed := by
    rw [hw, run_append, hrot_run]
  rw [hplaced]; exact hfinal

/-- Left/right blocks of a merge are disjoint. -/
theorem cyclicInterval_merge_disjoint (a : ZMod n) (kU kV : ℕ)
    (hkU : kU ≤ n) (hsum : kU + kV ≤ n) :
    Disjoint (cyclicInterval a kU) (cyclicInterval (a + (kU : ZMod n)) kV) := by
  refine Finset.disjoint_left.2 ?_
  intro x hxL hxR
  rcases (mem_cyclicInterval).1 hxL with ⟨i, hi, rfl⟩
  rcases (mem_cyclicInterval).1 hxR with ⟨j, hj, heq⟩
  have heq' : (i : ZMod n) = (kU : ZMod n) + (j : ZMod n) := by
    have h := congrArg (fun z : ZMod n => z - a) heq
    have hL : a + (i : ZMod n) - a = (i : ZMod n) := by ring
    have hR : a + (kU : ZMod n) + (j : ZMod n) - a =
        (kU : ZMod n) + (j : ZMod n) := by ring
    exact hL.symm.trans (h.trans hR)
  have hilt : i < n := Nat.lt_of_lt_of_le hi hkU
  have hsum' : kU + j < n := by omega
  have : i = kU + j := by
    rw [← Nat.cast_add] at heq'
    exact eq_natCast_of_lt hilt hsum' heq'
  omega


theorem layoutChainWord_nil (origin : ZMod n) :
    layoutChainWord origin ([] : List (IntervalMerge n)) = [] := rfl

theorem layoutChainWord_append (origin : ZMod n) :
    ∀ ms₁ ms₂ : List (IntervalMerge n),
      layoutChainWord origin (ms₁ ++ ms₂) =
        layoutChainWord origin ms₁ ++
          layoutChainWord (mergesFinalOrigin origin ms₁) ms₂
  | [], ms₂ => by simp [layoutChainWord, mergesFinalOrigin]
  | m :: rest, ms₂ => by
      simp only [List.cons_append, layoutChainWord, mergesFinalOrigin]
      rw [layoutChainWord_append m.a rest ms₂, List.append_assoc]

theorem run_layoutChainWord_append (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (origin : ZMod n) (ms₁ ms₂ : List (IntervalMerge n)) :
    run F s (layoutChainWord origin (ms₁ ++ ms₂)) =
      run F (run F s (layoutChainWord origin ms₁))
        (layoutChainWord (mergesFinalOrigin origin ms₁) ms₂) := by
  rw [layoutChainWord_append, run_append]


/-- Glue two layout chains end-to-end. -/
theorem LayoutChain.append (F : Finset (ZMod n)) :
    ∀ {s : Execution n (ZMod n)} {origin : ZMod n}
      {ms₁ ms₂ : List (IntervalMerge n)},
      LayoutChain F s origin ms₁ →
      LayoutChain F (run F s (layoutChainWord origin ms₁))
        (mergesFinalOrigin origin ms₁) ms₂ →
      LayoutChain F s origin (ms₁ ++ ms₂)
  | s, origin, [], ms₂, h₁, h₂ => by
      cases h₁ with | nil hS h0 =>
      have hr : run F s (layoutChainWord (origin := origin) ([] : List (IntervalMerge n))) = s := by
        simp [layoutChainWord, run]
      have ho : mergesFinalOrigin origin ([] : List (IntervalMerge n)) = origin := rfl
      rw [hr, ho] at h₂
      exact h₂
  | s, origin, m :: rest, ms₂, h₁, h₂ => by
      cases h₁ with | cons hS h0occ hU hV hrest =>
      have htail : LayoutChain F
          (run F s (stageWordFrom (m.target origin) m.kU)) m.a (rest ++ ms₂) := by
        refine LayoutChain.append F hrest ?_
        have hw : layoutChainWord origin (m :: rest) =
            stageWordFrom (m.target origin) m.kU ++ layoutChainWord m.a rest := rfl
        have horig : mergesFinalOrigin origin (m :: rest) =
            mergesFinalOrigin m.a rest := rfl
        rw [hw, run_append, horig] at h₂
        exact h₂
      exact LayoutChain.cons hS h0occ hU hV htail

/-- Terminal StrongParked state of a layout chain. -/
theorem LayoutChain.final_strongParked (F : Finset (ZMod n)) :
    ∀ {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)},
      LayoutChain F s origin ms →
      StrongParked (run F s (layoutChainWord origin ms)).placed
        (mergesFinalOrigin origin ms) ∧
      (run F s (layoutChainWord origin ms)).placed 0 ≠ none
  | s, origin, [], h => by
      cases h with | nil hS h0 =>
      have hr : run F s (layoutChainWord (origin := origin) ([] : List (IntervalMerge n))) = s := by
        simp [layoutChainWord, run]
      rw [hr]
      exact ⟨hS, h0⟩
  | s, origin, m :: rest, h => by
      cases h with | cons _hS _h0 _hU _hV hrest =>
      simpa [layoutChainWord, mergesFinalOrigin, run_append] using
        LayoutChain.final_strongParked F hrest

/-- `layoutChainKs` reads `kU` off the merge list. -/
theorem layoutChainKs_get (origin : ZMod n) :
    ∀ (ms : List (IntervalMerge n)) i (hi : i < ms.length),
      layoutChainKs origin ms i = ms[i].kU
  | [], _, hi => by cases hi
  | m :: rest, i, hi => by
      simp only [layoutChainKs, List.length_cons] at hi ⊢
      split_ifs with h
      · subst h; rfl
      · have : i - 1 < rest.length := by omega
        rw [layoutChainKs_get m.a rest (i - 1) this]
        have : (m :: rest)[i] = rest[i - 1] := by
          cases i with
          | zero => omega
          | succ i' => simp
        rw [this]

/-- Bound `kU` along a concatenated post-order merge list. -/
theorem merges_kU_le_index_append
    (msL msR : List (IntervalMerge n)) (m : IntervalMerge n)
    (hL : ∀ i (hi : i < msL.length), msL[i].kU ≤ i + 1)
    (hR : ∀ i (hi : i < msR.length), msR[i].kU ≤ i + 1)
    (hroot : m.kU ≤ msL.length + msR.length + 1) :
    ∀ i (hi : i < (msL ++ msR ++ [m]).length),
      (msL ++ msR ++ [m])[i].kU ≤ i + 1 := by
  intro i hi
  simp only [List.length_append, List.length_singleton] at hi
  by_cases h1 : i < msL.length
  · have hlen : i < (msL ++ msR).length := by simp; omega
    have hget : (msL ++ msR ++ [m])[i] = msL[i] := by
      rw [List.getElem_append_left hlen, List.getElem_append_left h1]
    rw [hget]; exact hL i h1
  · by_cases h2 : i < msL.length + msR.length
    · have hle : msL.length ≤ i := by omega
      have hiR : i - msL.length < msR.length := by omega
      have hlen : i < (msL ++ msR).length := by simp; omega
      have hget : (msL ++ msR ++ [m])[i] = msR[i - msL.length] := by
        rw [List.getElem_append_left hlen,
          List.getElem_append_right (as := msL) (bs := msR) hle]
      rw [hget]
      have := hR (i - msL.length) hiR
      omega
    · have hi' : i = msL.length + msR.length := by omega
      subst i
      have hle : (msL ++ msR).length ≤ msL.length + msR.length := by simp
      have hget : (msL ++ msR ++ [m])[msL.length + msR.length] = m := by
        rw [List.getElem_append_right (as := msL ++ msR) (bs := [m]) hle]
        simp
      rw [hget]; exact hroot

/-- Prop. 2.3 size bound along an interval tree's post-order merges. -/
theorem IntervalTree.asMerges_kU_le :
    ∀ {a len} (t : IntervalTree n a len),
      ∀ i (hi : i < t.asMerges.length), t.asMerges[i].kU ≤ i + 1
  | _, _, .atom _, i, hi => by simp [IntervalTree.asMerges] at hi
  | _, _, .node a kU kV hkU0 hkUn hkV0 hsum L R, i, hi => by
      have hL := asMerges_kU_le L
      have hR := asMerges_kU_le R
      have hlenL := L.asMerges_length
      have hlenR := R.asMerges_length
      have hroot : kU ≤ L.asMerges.length + R.asMerges.length + 1 := by
        have : 1 ≤ kV := Nat.succ_le_of_lt hkV0
        omega
      have hbound := merges_kU_le_index_append L.asMerges R.asMerges
        ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩ hL hR hroot
      simpa [IntervalTree.asMerges] using hbound i (by simpa [IntervalTree.asMerges] using hi)

/-- The first merge of any non-empty interval tree is a digon. -/
theorem IntervalTree.first_merge_is_digon :
    ∀ {a len} (t : IntervalTree n a len),
      t.asMerges ≠ [] →
        ∃ m rest, t.asMerges = m :: rest ∧ m.kU = 1 ∧ m.kV = 1
  | _, _, .atom _, h => by simp [IntervalTree.asMerges] at h
  | _, _, .node a kU kV hkU0 hkUn hkV0 hsum L R, _ => by
      simp only [IntervalTree.asMerges]
      by_cases hL : L.asMerges = []
      · by_cases hR : R.asMerges = []
        · have hLk : kU = 1 := by
            have := L.asMerges_length; simp [hL] at this; omega
          have hRk : kV = 1 := by
            have := R.asMerges_length; simp [hR] at this; omega
          refine ⟨⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩, [], ?_, hLk, hRk⟩
          simp [hL, hR]
        · obtain ⟨m, rest, hm, hk1, hk2⟩ := first_merge_is_digon R hR
          refine ⟨m, rest ++ [⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩], ?_, hk1, hk2⟩
          simp [hL, hm]
      · obtain ⟨m, rest, hm, hk1, hk2⟩ := first_merge_is_digon L hL
        refine ⟨m,
          rest ++ R.asMerges ++ [⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩], ?_, hk1, hk2⟩
        simp [hm]


/-- Preserve foreign bags along an entire layout chain of a subtree. -/
theorem layoutChain_preserves_foreign (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)},
      LayoutChain F s origin ms →
      ∀ (x : ZMod n) (B : Finset (ZMod n)),
        (∀ m ∈ ms, x ∉ m.U ∪ m.V) →
        s.placed (x - origin) = some B →
        (run F s (layoutChainWord origin ms)).placed
          (x - mergesFinalOrigin origin ms) = some B
  | _, _, [], h, x, B, _, hsel => by
      cases h with | nil _ _ =>
      simp [layoutChainWord, mergesFinalOrigin, run, hsel]
  | s, origin, m :: rest, h, x, B, hnotin, hsel => by
      cases h with | cons hS h0occ hU hV hrest =>
      have hxUV : x ∉ m.U ∪ m.V := hnotin m (by simp)
      have hstep :=
        interval_stage_preserves_foreign hn F s origin m hS hU hV x B hxUV hsel
      have hrest' :
          (run F (run F s (stageWordFrom (m.target origin) m.kU))
              (layoutChainWord m.a rest)).placed
            (x - mergesFinalOrigin m.a rest) = some B := by
        refine layoutChain_preserves_foreign hn F hrest x B ?_ hstep
        intro m' hm'
        exact hnotin m' (List.mem_cons_of_mem m hm')
      simpa [layoutChainWord, mergesFinalOrigin, run_append] using hrest'


/-- Every merge of a tree covers a subblock of the tree's interval. -/
theorem IntervalTree.merge_subset :
    ∀ {a len} (t : IntervalTree n a len),
      ∀ m ∈ t.asMerges, m.U ∪ m.V ⊆ cyclicInterval a len
  | _, _, .atom _, m, hm => by simp [IntervalTree.asMerges] at hm
  | _, _, .node a kU kV hkU0 hkUn hkV0 hsum L R, m, hm => by
      have hunion :
          cyclicInterval a kU ∪ cyclicInterval (a + (kU : ZMod n)) kV =
            cyclicInterval a (kU + kV) := cyclicInterval_union a kU kV
      have hm' : m ∈ L.asMerges ++ R.asMerges ++
          [⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩] := by
        simpa [IntervalTree.asMerges] using hm
      have hm'' : m ∈ L.asMerges ∨ m ∈ R.asMerges ∨
          m = ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩ := by
        simpa [List.mem_append, List.mem_singleton] using hm'
      rcases hm'' with hL | hR | rfl
      · have hsub := merge_subset L m hL
        intro x hx
        exact hunion ▸ Finset.mem_union.2 (Or.inl (hsub hx))
      · have hsub := merge_subset R m hR
        intro x hx
        exact hunion ▸ Finset.mem_union.2 (Or.inr (hsub hx))
      · intro x hx
        simpa [IntervalMerge.U, IntervalMerge.V, hunion] using hx

/-- Points outside a tree block lie outside every merge of that tree. -/
theorem IntervalTree.foreign_of_not_mem {a len}
    (t : IntervalTree n a len) {x : ZMod n}
    (hx : x ∉ cyclicInterval a len) :
    ∀ m ∈ t.asMerges, x ∉ m.U ∪ m.V := by
  intro m hm hx'
  exact hx (t.merge_subset m hm hx')

/-- Left and right child blocks are disjoint. -/
theorem IntervalTree.children_disjoint (a : ZMod n) (kU kV : ℕ)
    (hkUn : kU < n) (hsum : kU + kV ≤ n) :
    Disjoint (cyclicInterval a kU) (cyclicInterval (a + (kU : ZMod n)) kV) :=
  cyclicInterval_merge_disjoint a kU kV (Nat.le_of_lt hkUn) hsum


/-- Core φ(B)-port induction: from StrongParked seed state with all atoms of the
block present as singletons, the post-order merge list of `t` forms a
`LayoutChain`, ends StrongParked at the tree root with the full block at port 0
(or still at relative port for atoms), and preserves foreign bags. -/
theorem intervalTree_build (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ {a len} (t : IntervalTree n a len) (s : Execution n (ZMod n)) (origin : ZMod n),
      StrongParked s.placed origin →
      s.placed 0 ≠ none →
      (∀ x ∈ cyclicInterval a len,
        s.placed (x - origin) = some (cyclicInterval x 1)) →
      LayoutChain F s origin t.asMerges ∧
        let s' := run F s (layoutChainWord origin t.asMerges)
        let origin' := mergesFinalOrigin origin t.asMerges
        StrongParked s'.placed origin' ∧
        s'.placed (a - origin') = some (cyclicInterval a len) ∧
        (∀ (x : ZMod n) (B : Finset (ZMod n)),
          x ∉ cyclicInterval a len →
          s.placed (x - origin) = some B →
          s'.placed (x - origin') = some B) := by
  intro a len t s origin hS h0occ hatoms
  induction t generalizing s origin with
  | atom a =>
      refine ⟨LayoutChain.nil hS h0occ, ?_⟩
      simp only [IntervalTree.asMerges, layoutChainWord, mergesFinalOrigin, run]
      refine ⟨hS, ?_, ?_⟩
      · -- singleton at a - origin
        simpa [cyclicInterval_one] using hatoms a (self_mem_cyclicInterval a (by omega))
      · intro x B hx hsel; exact hsel
  | node a kU kV hkU0 hkUn hkV0 hsum L R ihL ihR =>
      have hunion :
          cyclicInterval a kU ∪ cyclicInterval (a + (kU : ZMod n)) kV =
            cyclicInterval a (kU + kV) := cyclicInterval_union a kU kV
      have hdisj := IntervalTree.children_disjoint a kU kV hkUn hsum
      -- Atoms of L
      have hatomsL : ∀ x ∈ cyclicInterval a kU,
          s.placed (x - origin) = some (cyclicInterval x 1) := by
        intro x hx
        exact hatoms x (hunion ▸ Finset.mem_union.2 (Or.inl hx))
      -- Atoms of R
      have hatomsR0 : ∀ x ∈ cyclicInterval (a + (kU : ZMod n)) kV,
          s.placed (x - origin) = some (cyclicInterval x 1) := by
        intro x hx
        exact hatoms x (hunion ▸ Finset.mem_union.2 (Or.inr hx))
      -- Build L
      obtain ⟨hchainL, hSL, hUL, hforeignL⟩ := ihL s origin hS h0occ hatomsL
      set sL := run F s (layoutChainWord origin L.asMerges)
      set originL := mergesFinalOrigin origin L.asMerges
      have h0L : sL.placed 0 ≠ none := (LayoutChain.final_strongParked F hchainL).2
      -- R atoms survive L
      have hatomsR : ∀ x ∈ cyclicInterval (a + (kU : ZMod n)) kV,
          sL.placed (x - originL) = some (cyclicInterval x 1) := by
        intro x hx
        have hxL : x ∉ cyclicInterval a kU :=
          Finset.disjoint_right.1 hdisj hx
        exact hforeignL x (cyclicInterval x 1) hxL (hatomsR0 x hx)
      -- Build R from sL
      obtain ⟨hchainR, hSR, hVR, hforeignR⟩ := ihR sL originL hSL h0L hatomsR
      set sR := run F sL (layoutChainWord originL R.asMerges)
      set originR := mergesFinalOrigin originL R.asMerges
      have h0R : sR.placed 0 ≠ none := (LayoutChain.final_strongParked F hchainR).2
      -- U survives R (foreign to R)
      have hUat : sR.placed (a - originR) = some (cyclicInterval a kU) := by
        have haR : a ∉ cyclicInterval (a + (kU : ZMod n)) kV := by
          intro ha
          have : a ∈ cyclicInterval a kU := self_mem_cyclicInterval a hkU0
          exact Finset.disjoint_left.1 hdisj this ha
        exact hforeignR a (cyclicInterval a kU) haR hUL
      -- V at expected port
      have hVat : sR.placed (a + (kU : ZMod n) - originR) =
          some (cyclicInterval (a + (kU : ZMod n)) kV) := hVR
      -- Root merge
      set m : IntervalMerge n := ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩
      have hU' : sR.placed (m.a - originR) = some m.U := by
        simpa [m, IntervalMerge.U] using hUat
      have hV' : sR.placed (m.a - originR + (m.kU : ZMod n)) = some m.V := by
        dsimp [m, IntervalMerge.V]
        convert hVat using 2
        ring
      have ⟨hSroot, h0root, _hlog⟩ :=
        interval_stage_from_strongParked hn F sR originR m hSR hU' hV'
      have hchainRoot : LayoutChain F sR originR [m] :=
        LayoutChain.cons hSR h0R hU' hV'
          (LayoutChain.nil hSroot (by simp [h0root]))
      -- Concatenate L ++ R ++ [m]
      have hchainLR : LayoutChain F s origin (L.asMerges ++ R.asMerges) :=
        LayoutChain.append F hchainL (by
          simpa [sL, originL] using hchainR)
      have hchain : LayoutChain F s origin (L.asMerges ++ R.asMerges ++ [m]) := by
        refine LayoutChain.append F hchainLR ?_
        have hword : run F s (layoutChainWord origin (L.asMerges ++ R.asMerges)) = sR := by
          dsimp only [sR, sL]
          exact run_layoutChainWord_append F s origin L.asMerges R.asMerges
        have horig : mergesFinalOrigin origin (L.asMerges ++ R.asMerges) = originR := by
          dsimp only [originR, originL]
          exact mergesFinalOrigin_append origin L.asMerges R.asMerges
        rw [hword, horig]
        exact hchainRoot
      have hmerges :
          (IntervalTree.node a kU kV hkU0 hkUn hkV0 hsum L R).asMerges =
            L.asMerges ++ R.asMerges ++ [m] := by
        simp [IntervalTree.asMerges, m]
      refine ⟨by simpa [hmerges] using hchain, ?_⟩
      have hword_eq :
          run F s (layoutChainWord origin
              ((IntervalTree.node a kU kV hkU0 hkUn hkV0 hsum L R).asMerges)) =
            run F sR (stageWordFrom (m.target originR) m.kU) := by
        rw [hmerges]
        have hLR : run F s (layoutChainWord origin (L.asMerges ++ R.asMerges)) = sR := by
          dsimp only [sR, sL]
          exact run_layoutChainWord_append F s origin L.asMerges R.asMerges
        have horig : mergesFinalOrigin origin (L.asMerges ++ R.asMerges) = originR := by
          dsimp only [originR, originL]
          exact mergesFinalOrigin_append origin L.asMerges R.asMerges
        rw [run_layoutChainWord_append, hLR, horig]
        simp only [layoutChainWord, List.append_nil]
      have horig_eq :
          mergesFinalOrigin origin
              ((IntervalTree.node a kU kV hkU0 hkUn hkV0 hsum L R).asMerges) = a := by
        rw [hmerges, mergesFinalOrigin_append, mergesFinalOrigin_singleton]
        -- m.a reduces to a
      rw [hword_eq, horig_eq]
      refine ⟨hSroot, ?_, ?_⟩
      · have hab : a - a = (0 : ZMod n) := by ring
        rw [hab]
        simpa [m, IntervalMerge.U, IntervalMerge.V, cyclicInterval_union] using h0root
      · intro x B hx hsel
        have hxL : x ∉ cyclicInterval a kU := by
          intro h; exact hx (hunion ▸ Finset.mem_union.2 (Or.inl h))
        have hxR : x ∉ cyclicInterval (a + (kU : ZMod n)) kV := by
          intro h; exact hx (hunion ▸ Finset.mem_union.2 (Or.inr h))
        have hLport := hforeignL x B hxL hsel
        have hRport := hforeignR x B hxR hLport
        have hxUV : x ∉ m.U ∪ m.V := by
          simpa [m, IntervalMerge.U, IntervalMerge.V, hunion] using hx
        simpa [m] using
          interval_stage_preserves_foreign hn F sR originR m hSR hU' hV'
            x B hxUV hRport

/-- Seed atoms: every site holds its singleton. -/
theorem seed_all_atoms (x : ZMod n) :
    (singletonExecution n).placed (x - 0) = some (cyclicInterval x 1) := by
  simpa [sub_zero, cyclicInterval_one] using singleton_seed_at (n := n) x

/-- Lemma 2.1 layout existence for every full interval fusion tree. -/
theorem intervalTree_layoutChain (hn : 2 ≤ n) (F : Finset (ZMod n))
    {a : ZMod n} (t : IntervalTree n a n) :
    LayoutChain F (singletonExecution n) 0 t.asMerges ∧
      (∀ i, i < n - 1 →
        layoutChainKs (0 : ZMod n) t.asMerges i ≤ i + 1) ∧
      (t.asMerges ≠ [] →
        rotToPort1 (layoutChainVs (0 : ZMod n) t.asMerges 0) +
          layoutChainKs (0 : ZMod n) t.asMerges 0 - 1 ≤ n - 1) := by
  have hatoms : ∀ x ∈ cyclicInterval a n,
      (singletonExecution n).placed (x - 0) = some (cyclicInterval x 1) := by
    intro x _; exact seed_all_atoms x
  have h0occ : (singletonExecution n).placed 0 ≠ none := by
    have h := singleton_seed_at (n := n) (0 : ZMod n)
    intro hnone; simp [hnone] at h
  obtain ⟨hchain, _⟩ :=
    intervalTree_build hn F t (singletonExecution n) 0 seed_strongParked h0occ hatoms
  refine ⟨hchain, ?_, ?_⟩
  · intro i hi
    have hi' : i < t.asMerges.length := by rw [t.full_merge_count]; exact hi
    rw [layoutChainKs_get 0 t.asMerges i hi']
    exact t.asMerges_kU_le i hi'
  · intro hne
    obtain ⟨m, rest, hm, hk1, _hk2⟩ := t.first_merge_is_digon hne
    have hvs : layoutChainVs (0 : ZMod n) t.asMerges 0 = m.target 0 := by
      simp [hm, layoutChainVs]
    have hks : layoutChainKs (0 : ZMod n) t.asMerges 0 = m.kU := by
      simp [hm, layoutChainKs]
    rw [hvs, hks, hk1]
    -- rotToPort1 (m.target 0) + 1 - 1 ≤ n - 1
    have : rotToPort1 (m.target 0) + 1 - 1 = rotToPort1 (m.target 0) := by omega
    rw [this]
    exact Nat.le_sub_one_of_lt (rotToPort1_lt (m.target 0))

/-- Unconditional staged cost ≤ R for every full interval fusion tree. -/
theorem intervalTree_length_le_R (hn : 3 ≤ n) (F : Finset (ZMod n))
    {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    (∑ i ∈ range (n - 1),
        (stageWordFrom (layoutChainVs (0 : ZMod n) t.asMerges i)
          (layoutChainKs (0 : ZMod n) t.asMerges i)).length) + e.val ≤
      (3 * n - 4) * (n + 1) / 2 := by
  have hn2 : 2 ≤ n := by omega
  have hlen : t.asMerges.length = n - 1 := t.full_merge_count
  obtain ⟨hchain, hk, hfirst⟩ := intervalTree_layoutChain hn2 F t
  have hne : t.asMerges ≠ [] := by
    intro heq; simp [heq] at hlen; omega
  refine layoutChain_length_le_R n hn F (singletonExecution n) 0 t.asMerges e
    hchain hlen (hfirst hne) hk

end FusionLogEn
