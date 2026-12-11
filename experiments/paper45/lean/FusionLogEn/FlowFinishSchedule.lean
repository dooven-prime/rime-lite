import FusionLogEn.TheoremA
import FusionLogEn.GreedyStage
import FusionLogEn.ParseIntervalLog

/-! # Multi-ride flow finish schedule (Lemma 3.1)

A finish schedule is a list of fusion-free rides `(rot, f)` plus a final rotation.
Each ride is `pWord rot ++ rideWord f`. Letter accounting:
* p-count of a ride = `rot + (f − 1)` (approach + corridor `p`s);
* d-count = `f`.

Lemma 3.1 budget: at most `s` legs of p-count `≤ n−1` and
`Σ f ≤ (s−1)(n−s)` pulls ⇒ total length `≤ s(n−1)+(s−1)(n−s)`.

Semantic: `flowRide_run_of_openSlide`, `OpenRideChain`, `openRideChain_fusionFree`,
`flowFinish_openChain_fusionFree`.

Glue: `staged_with_flow_finish_le_twoM` / `attainable_staged_rank_s_distance_le_twoM`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open FusionLogEn.RadiusArith
open Finset

variable {n : ℕ} [NeZero n]

structure FlowRide (n : ℕ) where
  rot : ℕ
  f : ℕ
  hf0 : 1 ≤ f

def FlowRide.pCount (r : FlowRide n) : ℕ := r.rot + (r.f - 1)
def FlowRide.dCount (r : FlowRide n) : ℕ := r.f
def FlowRide.word (r : FlowRide n) : List Letter := pWord r.rot ++ rideWord r.f
def FlowRide.LegOk (r : FlowRide n) : Prop := r.pCount ≤ n - 1

theorem FlowRide.length_eq (r : FlowRide n) :
    r.word.length = r.pCount + r.dCount := by
  simp only [FlowRide.word, FlowRide.pCount, FlowRide.dCount,
    List.length_append, pWord_length]
  have hr := rideWord_length r.f r.hf0
  omega

structure FlowFinishSchedule (n : ℕ) where
  rides : List (FlowRide n)
  finalRot : ℕ

def FlowFinishSchedule.word (σ : FlowFinishSchedule n) : List Letter :=
  σ.rides.flatMap FlowRide.word ++ pWord σ.finalRot

def FlowFinishSchedule.pCount (σ : FlowFinishSchedule n) : ℕ :=
  (σ.rides.map FlowRide.pCount).sum + σ.finalRot

def FlowFinishSchedule.dCount (σ : FlowFinishSchedule n) : ℕ :=
  (σ.rides.map FlowRide.dCount).sum

private theorem flatMap_ride_length_eq :
    ∀ rides : List (FlowRide n),
      (rides.flatMap FlowRide.word).length =
        (rides.map FlowRide.pCount).sum + (rides.map FlowRide.dCount).sum
  | [] => by simp
  | r :: rest => by
      simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_append]
      have hr := r.length_eq
      have ih := flatMap_ride_length_eq rest
      omega

theorem FlowFinishSchedule.length_eq (σ : FlowFinishSchedule n) :
    σ.word.length = σ.pCount + σ.dCount := by
  simp only [FlowFinishSchedule.word, FlowFinishSchedule.pCount,
    FlowFinishSchedule.dCount, List.length_append, pWord_length]
  have h := flatMap_ride_length_eq σ.rides
  omega

private theorem sum_map_le_length_mul {α : Type*} (l : List α) (f : α → ℕ) (b : ℕ)
    (h : ∀ x ∈ l, f x ≤ b) :
    (l.map f).sum ≤ l.length * b := by
  induction l with
  | nil => simp
  | cons x rest ih =>
      have hx : f x ≤ b := h x (List.Mem.head _)
      have hr : (rest.map f).sum ≤ rest.length * b :=
        ih (fun y hy => h y (List.Mem.tail _ hy))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        f x + (rest.map f).sum ≤ b + rest.length * b := Nat.add_le_add hx hr
        _ = (rest.length + 1) * b := by ring

structure FlowFinishBudget (n s : ℕ) (σ : FlowFinishSchedule n) : Prop where
  hs : 1 ≤ s
  hsn : s ≤ n
  hcard : σ.rides.length ≤ s - 1
  hlegs : ∀ r ∈ σ.rides, FlowRide.LegOk (n := n) r
  hfin : σ.finalRot ≤ n - 1
  hpull : σ.dCount ≤ (s - 1) * (n - s)

private theorem succ_mul_split (s m : ℕ) (hs : 1 ≤ s) :
    (s - 1) * m + m = s * m := by
  cases s with
  | zero => cases hs
  | succ s =>
      change s * m + m = (s + 1) * m
      ring

theorem flowFinishSchedule_pCount_le_budget
    {n : ℕ} [NeZero n] (s : ℕ) (σ : FlowFinishSchedule n)
    (h : FlowFinishBudget n s σ) :
    σ.pCount ≤ s * (n - 1) := by
  have hrides :
      (σ.rides.map FlowRide.pCount).sum ≤ σ.rides.length * (n - 1) :=
    sum_map_le_length_mul _ _ _ h.hlegs
  have hcard' : σ.rides.length * (n - 1) ≤ (s - 1) * (n - 1) :=
    Nat.mul_le_mul_right _ h.hcard
  have hp_rides : (σ.rides.map FlowRide.pCount).sum ≤ (s - 1) * (n - 1) :=
    le_trans hrides hcard'
  unfold FlowFinishSchedule.pCount
  rw [← succ_mul_split s (n - 1) h.hs]
  exact Nat.add_le_add hp_rides h.hfin

theorem flowFinishSchedule_length_le_budget
    {n : ℕ} [NeZero n] (s : ℕ) (σ : FlowFinishSchedule n)
    (h : FlowFinishBudget n s σ) :
    σ.word.length ≤ s * (n - 1) + (s - 1) * (n - s) := by
  rw [σ.length_eq]
  exact Nat.add_le_add (flowFinishSchedule_pCount_le_budget s σ h) h.hpull

theorem flowRide_run_of_openSlide (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (B : Finset (ZMod n)) (r : FlowRide n)
    (hopen : OpenSlideInv (run F s (pWord r.rot)).placed B r.f) :
    completeFusionLog F s r.word = [] ∧
      (run F s r.word).placed 0 = some B ∧
      (run F s r.word).placed 1 = none := by
  simp only [FlowRide.word]
  rw [completeFusionLog_append, run_append]
  have hrot_log : completeFusionLog F s (pWord r.rot) = [] := by
    simpa [pWord_eq_replicate] using completeFusionLog_pWord F s r.rot
  have ⟨hlog, h0, h1⟩ :=
    openSlide_rideWord_spec hn F (run F s (pWord r.rot)) B r.f hopen
  refine ⟨?_, ?_, h1⟩
  · simp [hrot_log, hlog]
  · simpa using h0

theorem staged_with_flow_finish_le_twoM (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (legs ks : ℕ → ℕ) (σ : FlowFinishSchedule n)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hbud : FlowFinishBudget n s σ) :
    2 * ((∑ i ∈ range (n - s), (legs i + ks i)) + σ.word.length) ≤ twoM n s := by
  have hfin : σ.word.length ≤ s * (n - 1) + (s - 1) * (n - s) :=
    flowFinishSchedule_length_le_budget s σ hbud
  exact theorem_A_arithmetic_doubled n s hs hsn legs ks σ.word.length h0 hl hk hfin

theorem staged_with_flow_finish_le_twoR (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (legs ks : ℕ → ℕ) (σ : FlowFinishSchedule n)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hbud : FlowFinishBudget n s σ) :
    2 * ((∑ i ∈ range (n - s), (legs i + ks i)) + σ.word.length) ≤ twoR n :=
  (staged_with_flow_finish_le_twoM n s hs hsn legs ks σ h0 hl hk hbud).trans
    (twoM_le_twoR n s hs (by omega))

def RankS (s : Placement n (Finset (ZMod n))) (k : ℕ) : Prop :=
  ∃ qs : List (ZMod n),
    qs.length = k ∧
    qs.Nodup ∧
    (∀ q ∈ qs, s q ≠ none) ∧
    (∀ q, s q ≠ none → q ∈ qs)

theorem endpointAt_rankS (e : ZMod n) : RankS (endpointAt e) 1 := by
  refine ⟨[e], rfl, List.nodup_singleton e, ?_, ?_⟩
  · intro q hq
    simp only [List.mem_singleton] at hq
    subst q
    simp [endpointAt]
  · intro q hq
    by_cases he : q = e
    · subst he; simp
    · have : endpointAt e q = none := by simp [endpointAt, he]
      exact (hq this).elim

def rankOneFinishSchedule (finalRot : ℕ) : FlowFinishSchedule n :=
  ⟨[], finalRot⟩

theorem rankOneFinishSchedule_budget (n : ℕ) [NeZero n] (finalRot : ℕ)
    (hfin : finalRot ≤ n - 1) :
    FlowFinishBudget n 1 (rankOneFinishSchedule (n := n) finalRot) where
  hs := by omega
  hsn := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
  hcard := by simp [rankOneFinishSchedule]
  hlegs := by intro r hr; cases hr
  hfin := hfin
  hpull := by simp [rankOneFinishSchedule, FlowFinishSchedule.dCount]

theorem staged_rank_one_with_finish_schedule_le_twoR (n : ℕ) [NeZero n] (hn : 3 ≤ n)
    (legs ks : ℕ → ℕ) (finalRot : ℕ)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - 1 → legs i ≤ n)
    (hk : ∀ i < n - 1, ks i ≤ i + 1)
    (hfin : finalRot ≤ n - 1) :
    2 * ((∑ i ∈ range (n - 1), (legs i + ks i)) +
      (rankOneFinishSchedule (n := n) finalRot).word.length) ≤ twoR n := by
  have hbud := rankOneFinishSchedule_budget n finalRot hfin
  simpa [rankOneFinishSchedule, FlowFinishSchedule.word] using
    staged_with_flow_finish_le_twoR n 1 (by omega) (by omega) legs ks
      (rankOneFinishSchedule (n := n) finalRot) h0
      (by intro i hi hik; exact hl i hi (by omega))
      (by intro i hi; exact hk i (by omega)) hbud

theorem attainable_staged_rank_s_distance_le_twoM (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (stageWordLens : ℕ → ℕ) (σ : FlowFinishSchedule n)
    (legs ks : ℕ → ℕ)
    (hlen : ∀ i < n - s, stageWordLens i = legs i + ks i)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hbud : FlowFinishBudget n s σ) :
    2 * ((∑ i ∈ range (n - s), stageWordLens i) + σ.word.length) ≤ twoM n s := by
  have hsum :
      ∑ i ∈ range (n - s), stageWordLens i =
        ∑ i ∈ range (n - s), (legs i + ks i) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact hlen i (Finset.mem_range.mp hi)
  rw [hsum]
  exact staged_with_flow_finish_le_twoM n s hs hsn legs ks σ h0 hl hk hbud

/-- Sequential open rides from a starting execution. -/
def OpenRideChain (F : Finset (ZMod n)) :
    Execution n (ZMod n) → List (FlowRide n) → Prop
  | _, [] => True
  | s, r :: rest =>
      (∃ B, OpenSlideInv (run F s (pWord r.rot)).placed B r.f) ∧
        OpenRideChain F (run F s r.word) rest

theorem openRideChain_fusionFree (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ (s : Execution n (ZMod n)) (rides : List (FlowRide n)),
      OpenRideChain F s rides →
      completeFusionLog F s (rides.flatMap FlowRide.word) = []
  | _, [], _ => by simp [completeFusionLog]
  | s, r :: rest, ⟨⟨B, hopen⟩, hrest⟩ => by
      simp only [List.flatMap_cons]
      rw [completeFusionLog_append]
      have ⟨hlog1, _, _⟩ := flowRide_run_of_openSlide hn F s B r hopen
      have hlog2 := openRideChain_fusionFree hn F (run F s r.word) rest hrest
      simp [hlog1, hlog2]

theorem flowFinish_openChain_fusionFree (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (σ : FlowFinishSchedule n)
    (h : OpenRideChain F s σ.rides) :
    completeFusionLog F s σ.word = [] := by
  simp only [FlowFinishSchedule.word]
  rw [completeFusionLog_append]
  have h1 := openRideChain_fusionFree hn F s σ.rides h
  have h2 : completeFusionLog F (run F s (σ.rides.flatMap FlowRide.word))
      (pWord σ.finalRot) = [] := by
    simpa [pWord_eq_replicate] using
      completeFusionLog_pWord F (run F s (σ.rides.flatMap FlowRide.word)) σ.finalRot
  simp [h1, h2]

/-- Single-ride schedule budget when `1 ≤ f ≤ n−s` and leg-ok. -/
theorem singleRide_budget (n s : ℕ) [NeZero n]
    (hs : 2 ≤ s) (hsn : s ≤ n)
    (r : FlowRide n) (finalRot : ℕ)
    (hleg : FlowRide.LegOk (n := n) r)
    (hf : r.f ≤ n - s)
    (hfin : finalRot ≤ n - 1) :
    FlowFinishBudget n s ⟨[r], finalRot⟩ where
  hs := by omega
  hsn := hsn
  hcard := by simp; omega
  hlegs := by
    intro r' hr'
    simp only [List.mem_singleton] at hr'
    subst r'; exact hleg
  hfin := hfin
  hpull := by
    simp only [FlowFinishSchedule.dCount, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, FlowRide.dCount, add_zero]
    have h1 : 1 ≤ s - 1 := by omega
    have hmul : n - s ≤ (s - 1) * (n - s) :=
      Nat.le_mul_of_pos_left (n - s) h1
    exact le_trans hf hmul


/-- Multi-ride Lemma 3.1 budget: ≤ `s−1` rides, each leg-ok, pull sum ≤ `(s−1)(n−s)`. -/
theorem multiRide_budget (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s ≤ n)
    (rides : List (FlowRide n)) (finalRot : ℕ)
    (hcard : rides.length ≤ s - 1)
    (hlegs : ∀ r ∈ rides, FlowRide.LegOk (n := n) r)
    (hpull : (rides.map FlowRide.dCount).sum ≤ (s - 1) * (n - s))
    (hfin : finalRot ≤ n - 1) :
    FlowFinishBudget n s ⟨rides, finalRot⟩ where
  hs := hs
  hsn := hsn
  hcard := hcard
  hlegs := hlegs
  hfin := hfin
  hpull := by simpa [FlowFinishSchedule.dCount] using hpull

theorem flowFinishSchedule_length_le_lemma_3_1
    {n : ℕ} [NeZero n] (s : ℕ) (σ : FlowFinishSchedule n)
    (h : FlowFinishBudget n s σ) :
    σ.word.length ≤ s * (n - 1) + (s - 1) * (n - s) :=
  flowFinishSchedule_length_le_budget s σ h

/-- Rank-`s` ⇔ exactly `s` occupied ports. -/
theorem RankS_iff_supp_card (s : Placement n (Finset (ZMod n))) (k : ℕ) :
    RankS s k ↔ (supp s).card = k := by
  constructor
  · rintro ⟨qs, hlen, hnodup, hocc, hall⟩
    have hset : supp s = qs.toFinset := by
      ext q
      constructor
      · intro hq
        rw [mem_supp, Option.isSome_iff_exists] at hq
        obtain ⟨B, hB⟩ := hq
        have hne : s q ≠ none := by simp [hB]
        exact List.mem_toFinset.mpr (hall q hne)
      · intro hq
        have hq' : q ∈ qs := List.mem_toFinset.mp hq
        have hne : s q ≠ none := hocc q hq'
        rw [mem_supp, Option.isSome_iff_exists]
        cases h : s q with
        | none => exact (hne h).elim
        | some B => exact ⟨B, rfl⟩
    rw [hset, List.toFinset_card_of_nodup hnodup, hlen]
  · intro hcard
    refine ⟨(supp s).toList, ?_, Finset.nodup_toList _, ?_, ?_⟩
    · simpa [Finset.length_toList] using hcard
    · intro q hq
      have hmem : q ∈ supp s := (Finset.mem_toList).mp hq
      rw [mem_supp, Option.isSome_iff_exists] at hmem
      obtain ⟨_, hB⟩ := hmem
      simp [hB]
    · intro q hq
      apply (Finset.mem_toList).mpr
      rw [mem_supp, Option.isSome_iff_exists]
      cases h : s q with
      | none => exact (hq h).elim
      | some B => exact ⟨B, rfl⟩

theorem RankS_supp_card {s : Placement n (Finset (ZMod n))} {k : ℕ}
    (h : RankS s k) : (supp s).card = k :=
  (RankS_iff_supp_card s k).mp h

/-- Packaged glue: Prop. 2.3 staged lengths + Lemma 3.1 finish schedule ⇒ `≤ M(s)`. -/
theorem staged_layout_with_finish_le_twoM (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (stageLens : ℕ → ℕ) (σ : FlowFinishSchedule n)
    (legs ks : ℕ → ℕ)
    (hlen : ∀ i < n - s, stageLens i = legs i + ks i)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hbud : FlowFinishBudget n s σ) :
    2 * ((∑ i ∈ range (n - s), stageLens i) + σ.word.length) ≤ twoM n s :=
  attainable_staged_rank_s_distance_le_twoM n s hs hsn stageLens σ legs ks
    hlen h0 hl hk hbud

theorem staged_layout_with_finish_le_twoR (n s : ℕ) [NeZero n]
    (hs : 1 ≤ s) (hsn : s + 1 ≤ n)
    (stageLens : ℕ → ℕ) (σ : FlowFinishSchedule n)
    (legs ks : ℕ → ℕ)
    (hlen : ∀ i < n - s, stageLens i = legs i + ks i)
    (h0 : legs 0 ≤ n - 1)
    (hl : ∀ i, 1 ≤ i → i < n - s → legs i ≤ n)
    (hk : ∀ i < n - s, ks i ≤ i + 1)
    (hbud : FlowFinishBudget n s σ) :
    2 * ((∑ i ∈ range (n - s), stageLens i) + σ.word.length) ≤ twoR n :=
  (staged_layout_with_finish_le_twoM n s hs hsn stageLens σ legs ks
    hlen h0 hl hk hbud).trans (twoM_le_twoR n s hs (by omega))

/-- Build a ride from rotation + pull count. -/
def mkFlowRide (rot f : ℕ) (hf0 : 1 ≤ f) : FlowRide n :=
  ⟨rot, f, hf0⟩

theorem mkFlowRide_dCount (rot f : ℕ) (hf0 : 1 ≤ f) :
    (mkFlowRide (n := n) rot f hf0).dCount = f := rfl

theorem mkFlowRide_pCount (rot f : ℕ) (hf0 : 1 ≤ f) :
    (mkFlowRide (n := n) rot f hf0).pCount = rot + (f - 1) := rfl

/-- Sum of pull counts of constructed rides. -/
theorem map_dCount_mk (pairs : List (ℕ × ℕ))
    (hpos : ∀ p ∈ pairs, 1 ≤ p.2) :
    (pairs.pmap (fun p hp => mkFlowRide (n := n) p.1 p.2 hp) hpos |>.map
      FlowRide.dCount).sum =
      (pairs.map (fun p => p.2)).sum := by
  induction pairs with
  | nil => simp
  | cons p rest ih =>
      have hp : 1 ≤ p.2 := hpos p (List.Mem.head _)
      have hrest : ∀ q ∈ rest, 1 ≤ q.2 := fun q hq => hpos q (List.Mem.tail _ hq)
      simp only [List.pmap_cons, List.map_cons, List.sum_cons, mkFlowRide_dCount]
      exact congrArg (fun t => p.2 + t) (ih hrest)

end FusionLogEn
