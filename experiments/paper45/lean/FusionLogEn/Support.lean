import FusionLogAllR

/-! # Occupied-site abstraction of the frozen fusion-log semantics

`supp P` is the set of occupied sites of a placement.  The occupied set
evolves by an explicit set map `sStep` that ignores packet contents.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Occupied sites of a placement. -/
def supp {α : Type*} (P : Placement n (Finset α)) : Finset (ZMod n) :=
  Finset.univ.filter (fun q => (P q).isSome)

/-- Action of a letter on occupied-site sets. -/
def sStep (S : Finset (ZMod n)) : Letter → Finset (ZMod n)
  | .p => S.map (Equiv.addRight (1 : ZMod n)).toEmbedding
  | .d => if (1 : ZMod n) ∈ S then insert 0 (S.erase 1) else S

/-- Chronological action of a word on occupied-site sets. -/
def sRun (S : Finset (ZMod n)) (w : List Letter) : Finset (ZMod n) :=
  w.foldl sStep S

theorem sRun_nil (S : Finset (ZMod n)) : sRun S [] = S := rfl

theorem sRun_cons (S : Finset (ZMod n)) (a : Letter) (w : List Letter) :
    sRun S (a :: w) = sRun (sStep S a) w := rfl

theorem sRun_append (S : Finset (ZMod n)) (u v : List Letter) :
    sRun S (u ++ v) = sRun (sRun S u) v := by
  simp [sRun, List.foldl_append]

theorem mem_sStep_p (S : Finset (ZMod n)) (q : ZMod n) :
    q ∈ sStep S .p ↔ q - 1 ∈ S := by
  simp [sStep, Finset.mem_map_equiv, sub_eq_add_neg]

theorem card_sStep_p (S : Finset (ZMod n)) : (sStep S .p).card = S.card := by
  simp [sStep]

theorem sStep_p_singleton (x : ZMod n) : sStep {x} .p = {x + 1} := by
  ext q
  rw [mem_sStep_p]
  simp [sub_eq_iff_eq_add]

variable {α : Type*} [DecidableEq α]

theorem mem_supp {P : Placement n (Finset α)} {q : ZMod n} :
    q ∈ supp P ↔ (P q).isSome := by
  simp [supp]

theorem supp_step (hn : 2 ≤ n) (F : Finset α) (s : Execution n α) (a : Letter) :
    supp (step F s a).placed = sStep (supp s.placed) a := by
  have h01 : (0 : ZMod n) ≠ 1 := by
    have : Fact (1 < n) := ⟨by omega⟩
    exact zero_ne_one
  cases a with
  | p =>
      ext q
      rw [mem_sStep_p, mem_supp, mem_supp]
      simp [step, rotate]
  | d =>
      have hplaced : (stepDefect F s).placed = fusionPlacement s.placed := by
        unfold stepDefect
        cases h0 : s.placed 0 <;> cases h1 : s.placed 1 <;> simp
      ext q
      change q ∈ supp (stepDefect F s).placed ↔ _
      rw [hplaced, mem_supp]
      by_cases hq0 : q = 0
      · subst hq0
        have hfp : (fusionPlacement s.placed 0).isSome =
            ((s.placed 0).isSome || (s.placed 1).isSome) := by
          unfold fusionPlacement
          cases h0 : s.placed 0 <;> cases h1 : s.placed 1 <;> simp
        rw [hfp]
        by_cases h1 : (1 : ZMod n) ∈ supp s.placed
        · simp [sStep, h1]
          rw [mem_supp] at h1
          simp [h1]
        · simp only [sStep, h1, if_false]
          rw [mem_supp] at h1 ⊢
          simp [h1]
      · by_cases hq1 : q = 1
        · subst hq1
          have hfp : fusionPlacement s.placed 1 = none := by
            simp [fusionPlacement, h01.symm]
          rw [hfp]
          by_cases h1 : (1 : ZMod n) ∈ supp s.placed
          · simp [sStep, h1, h01.symm]
          · simp only [sStep, h1, if_false]
            simp
        · have hfp : fusionPlacement s.placed q = s.placed q := by
            simp [fusionPlacement, hq0, hq1]
          rw [hfp]
          by_cases h1 : (1 : ZMod n) ∈ supp s.placed
          · simp [sStep, h1, hq0, hq1, mem_supp]
          · simp [sStep, h1, mem_supp]

theorem supp_run (hn : 2 ≤ n) (F : Finset α) (s : Execution n α) (w : List Letter) :
    supp (run F s w).placed = sRun (supp s.placed) w := by
  induction w generalizing s with
  | nil => rfl
  | cons a w ih =>
      change supp (run F (step F s a) w).placed = _
      rw [ih, supp_step hn]
      rfl

theorem supp_singletonExecution : supp (singletonExecution n).placed = Finset.univ := by
  ext q
  simp [supp, singletonExecution]

end FusionLogEn
