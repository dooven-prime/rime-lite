import ActualRankBudget
import TwoPacketRealization
import WitnessGeometry.BranchingVariance

/-! Independent three-site experiments in the actual complete-log quotient. -/

namespace WitnessGeometry.ActualBranchingVariance

open RegisteredAbsorptionChains FusionLogReplay HistoryContextAlgebra
open ActualComparisonGrid ActualRankBudget BranchingVariance

noncomputable section

variable {n m : ℕ} [NeZero n]

private def tripleIndex (j : Fin (2 * m)) : Fin m :=
  ⟨j.val / 2, by have := j.isLt; omega⟩

private def leftName (i : Fin m) : Fin (2 * m) := ⟨2 * i.val, by have := i.isLt; omega⟩

private def rightName (i : Fin m) : Fin (2 * m) := ⟨2 * i.val + 1, by have := i.isLt; omega⟩

/-- After `k` experiments, the right packet of a true bit has merged
with its left packet exactly when its triple is among the first `k`. -/
private def site (room : 3 * m ≤ n) (x : Bits m) (k : ℕ) (j : Fin (2 * m)) : Fin n :=
  ⟨3 * (tripleIndex j).val +
    (if j.val % 2 = 0 then 0 else
      if x (tripleIndex j) then if (tripleIndex j).val < k then 0 else 1 else 2), by
    have := (tripleIndex j).isLt
    split_ifs <;> omega⟩

omit [NeZero n] in
private theorem site_initial_strict (room : 3 * m ≤ n) (x : Bits m) :
    StrictMono (site room x 0) := by
  intro i j hij
  change i.val < j.val at hij
  by_cases h : i.val / 2 = j.val / 2
  · have hi : i.val % 2 = 0 := by omega
    have hj : j.val % 2 ≠ 0 := by omega
    change (site room x 0 i).val < (site room x 0 j).val
    simp only [site, hi, if_true, hj, if_false, Nat.not_lt_zero, tripleIndex]
    split_ifs <;> omega
  · change (site room x 0 i).val < (site room x 0 j).val
    simp only [site, tripleIndex, Nat.not_lt_zero, if_false]
    split_ifs <;> omega

private def port (room : 3 * m ≤ n) (i : Fin m) (b : Fin 3) : Fin n :=
  ⟨3 * i.val + b.val, by have := i.isLt; have := b.isLt; omega⟩

omit [NeZero n] in
private theorem port_one (room : 3 * m ≤ n) (i : Fin m) :
    siteCast (port room i 1) = siteCast (port room i 0) + 1 := by
  change ((3 * i.val + 1 : ℕ) : ZMod n) = ((3 * i.val + 0 : ℕ) : ZMod n) + 1
  push_cast
  ring

omit [NeZero n] in
private theorem site_at_left (room : 3 * m ≤ n) (x : Bits m) (i : Fin m)
    (j : Fin (2 * m)) : site room x i.val j = port room i 0 ↔ j = leftName i := by
  constructor
  · intro h
    have h := congrArg Fin.val h
    change 3 * (tripleIndex j).val +
      (if j.val % 2 = 0 then 0 else if x (tripleIndex j) then
        if (tripleIndex j).val < i.val then 0 else 1 else 2) = 3 * i.val at h
    split_ifs at h
    all_goals
      apply Fin.ext
      change j.val = 2 * i.val
      simp only [tripleIndex] at *
      omega
  · rintro rfl
    apply Fin.ext
    have h : (2 * i.val) / 2 = i.val := by omega
    have h' : (2 * i.val) % 2 = 0 := by omega
    simp [site, port, leftName, tripleIndex, h, h']

omit [NeZero n] in
private theorem site_at_right (room : 3 * m ≤ n) (x : Bits m) (i : Fin m)
    (j : Fin (2 * m)) :
    site room x i.val j = port room i 1 ↔ j = rightName i ∧ x i = true := by
  have hindex : tripleIndex (rightName i) = i := by
    apply Fin.ext
    change (2 * i.val + 1) / 2 = i.val
    omega
  constructor
  · intro h
    have hv := congrArg Fin.val h
    change 3 * (tripleIndex j).val +
      (if j.val % 2 = 0 then 0 else if x (tripleIndex j) then
        if (tripleIndex j).val < i.val then 0 else 1 else 2) = 3 * i.val + 1 at hv
    split_ifs at hv with he hb hi
    all_goals try (exfalso; omega)
    have hj : j = rightName i := by
      apply Fin.ext
      change j.val = 2 * i.val + 1
      change 3 * (j.val / 2) + 1 = 3 * i.val + 1 at hv
      omega
    exact ⟨hj, by simpa only [hj, hindex] using hb⟩
  · rintro ⟨rfl, hb⟩
    apply Fin.ext
    have hm : (rightName i).val % 2 ≠ 0 := by change (2 * i.val + 1) % 2 ≠ 0; omega
    simp only [site, if_neg hm, hindex, if_pos hb, lt_irrefl, if_false]
    rfl

private def experiment (i : ℕ) : Word := localLetters ((3 * i : ℕ) : ZMod n)

private def experiments : ℕ → Word
  | 0 => []
  | i + 1 => experiments i ++ experiment (n := n) i

private theorem site_step (room : 3 * m ≤ n) (x : Bits m) (i : Fin m) (j : Fin (2 * m)) :
    wordMap (experiment (n := n) i.val) (siteCast (site room x i.val j)) =
      siteCast (site room x (i.val + 1) j) := by
  have hport : siteCast (port room i 0) = ((3 * i.val : ℕ) : ZMod n) := by
    simp [siteCast, port]
  rw [experiment, ← hport, localLetters_wordMap, ← port_one]
  by_cases h : j = rightName i ∧ x i = true
  · rw [if_pos (siteCast_injective.eq_iff.mpr ((site_at_right room x i j).mpr h))]
    obtain ⟨rfl, hb⟩ := h
    congr 1
    apply Fin.ext
    have hindex : tripleIndex (rightName i) = i := by
      apply Fin.ext
      change (2 * i.val + 1) / 2 = i.val
      omega
    have hm : (rightName i).val % 2 ≠ 0 := by change (2 * i.val + 1) % 2 ≠ 0; omega
    simp only [site, if_neg hm, hindex, if_pos hb, if_pos (Nat.lt_succ_self i.val)]
    rfl
  · rw [if_neg (fun e => h ((site_at_right room x i j).mp (siteCast_injective e)))]
    congr 1
    apply Fin.ext
    simp only [site]
    split_ifs with he hb hbefore hafter
    all_goals try rfl
    all_goals
      have hindex : (tripleIndex j).val = i.val := by omega
      have hname : j = rightName i := by
        apply Fin.ext
        change j.val / 2 = i.val at hindex
        change j.val = 2 * i.val + 1
        omega
      have hb' : x i = true := by
        have e : tripleIndex j = i := Fin.ext hindex
        rwa [← e]
      exact (h ⟨hname, hb'⟩).elim

private theorem eventTrace_experiment (F : Finset (ZMod n)) (s : Execution n (ZMod n))
    (j : ZMod n) :
    eventTrace F s (localLetters j) =
      match s.placed j, s.placed (j + 1) with
      | some A, some B => [⟨A, B, A ∪ B⟩]
      | _, _ => [] := by
  simp only [localLetters, eventTrace_append,
    (eventTrace_eq_nil_iff _ _ _).mpr (fusionFree_pWord _ _ _),
    List.nil_append, List.append_nil, eventTrace, run_rotation, effectiveEvent, rotate]
  have harg : (1 : ZMod n) - -j = j + 1 := by abel
  simp [harg]
  cases s.placed j <;> cases s.placed (j + 1) <;> rfl

private def nameBlock [NeZero (2 * m)] (base : NamedCyclicPlacement n (2 * m) (ZMod n))
    (j : Fin (2 * m)) : Finset (ZMod n) :=
  Finset.univ.filter (fun a => gridLabel base a = j)

private theorem nameBlock_nonempty [NeZero (2 * m)]
    (base : NamedCyclicPlacement n (2 * m) (ZMod n)) (j : Fin (2 * m)) :
    (nameBlock base j).Nonempty := by
  obtain ⟨a, ha⟩ := gridLabel_surjective base j
  exact ⟨a, by simp [nameBlock, ha]⟩

private theorem placed_at_ports [NeZero (2 * m)]
    (base : NamedCyclicPlacement n (2 * m) (ZMod n))
    (room : 3 * m ≤ n) (x : Bits m) (i : Fin m) :
    let P := fiberPlacement (site room x i.val ∘ gridLabel base)
    P (siteCast (port room i 0)) = some (nameBlock base (leftName i)) ∧
    P (siteCast (port room i 1)) =
      (if x i then some (nameBlock base (rightName i)) else none) := by
  dsimp only
  have hl : fiber (site room x i.val ∘ gridLabel base) (siteCast (port room i 0)) =
      nameBlock base (leftName i) := by
    ext a
    simp [nameBlock, siteCast_injective.eq_iff, site_at_left]
  have hr : fiber (site room x i.val ∘ gridLabel base) (siteCast (port room i 1)) =
      (if x i then nameBlock base (rightName i) else ∅) := by
    ext a
    simp only [mem_fiber, Function.comp_apply, siteCast_injective.eq_iff, site_at_right]
    cases x i <;> simp [nameBlock]
  unfold fiberPlacement
  rw [hl, hr]
  constructor
  · simp [normalizePacket, (nameBlock_nonempty base _).ne_empty]
  · cases x i <;> simp [normalizePacket, (nameBlock_nonempty base _).ne_empty]

private theorem stage_position [NeZero (2 * m)]
    (F : Finset (ZMod n))
    (base : NamedCyclicPlacement n (2 * m) (ZMod n)) (room : 3 * m ≤ n)
    (start : Bits m → Word) (x : Bits m)
    (hstart : (summarize F (start x)).position = siteCast ∘ site room x 0 ∘ gridLabel base)
    (k : ℕ) (hk : k ≤ m) :
    (summarize F (start x ++ experiments (n := n) k)).position =
      siteCast ∘ site room x k ∘ gridLabel base := by
  induction k with
  | zero => simpa [experiments] using hstart
  | succ k ih =>
      simp only [experiments, ← List.append_assoc]
      change wordMap ((start x ++ experiments (n := n) k) ++ experiment (n := n) k) = _
      rw [wordMap_append, show wordMap (start x ++ experiments (n := n) k) = _ from
        ih (by omega)]
      funext a
      exact site_step room x ⟨k, by omega⟩ (gridLabel base a)

private theorem stage_history [NeZero (2 * m)]
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (base : NamedCyclicPlacement n (2 * m) (ZMod n)) (room : 3 * m ≤ n)
    (start : Bits m → Word) (x : Bits m)
    (hstart : (summarize F (start x)).position = siteCast ∘ site room x 0 ∘ gridLabel base)
    (i : Fin m) :
    let A := nameBlock base (leftName i)
    let B := nameBlock base (rightName i)
    (summarize F (start x ++ experiments (n := n) (i.val + 1))).history =
      (summarize F (start x ++ experiments (n := n) i.val)).history ++
        (if x i then [⟨A, B, A ∪ B⟩] else []) := by
  let s := run F (singletonExecution n) (start x ++ experiments (n := n) i.val)
  have hp : s.placed = fiberPlacement (site room x i.val ∘ gridLabel base) := by
    dsimp [s]
    rw [summarize_placed F _ (by omega), stage_position F base room start x hstart i.val i.isLt.le,
      fiberPlacement_eq_placementOfMap]
  have hports := placed_at_ports base room x i
  simp only [← hp, port_one] at hports
  have hport : siteCast (port room i 0) = ((3 * i.val : ℕ) : ZMod n) := by simp [siteCast, port]
  rw [hport] at hports
  simp only [experiments, ← List.append_assoc]
  change eventTrace F (singletonExecution n)
      ((start x ++ experiments (n := n) i.val) ++ experiment (n := n) i.val) = _
  rw [eventTrace_append]
  change _ ++ eventTrace F s (experiment (n := n) i.val) = _
  rw [experiment, eventTrace_experiment, hports.1, hports.2]
  cases x i <;> simp [summarize]

section Affine

variable {V U : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

private theorem fairExperiment_of_stages [NeZero (2 * m)]
    (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (base : NamedCyclicPlacement n (2 * m) (ZMod n)) (room : 3 * m ≤ n)
    (start : Bits m → Word)
    (hstart : ∀ x, (summarize F (start x)).position = siteCast ∘ site room x 0 ∘ gridLabel base)
    (E : ActualMinimalSummary F → V) (he : ActualGrid.RightNonexpansive F E)
    (A : V →L[ℝ] U) (b : U) (readout : Log n → U)
    (g K : ℝ) (hK : 0 < K) (hA : ‖A‖ ≤ K)
    (hread : ∀ x, A (E x) + b = readout (history x))
    (hgap : ∀ (L L' : ActualLogs F), L ≠ L' → g ≤ dist (readout L.val) (readout L'.val))
    (r k : ℕ) (hr : k + r = m) (expand : Bits r → Bits m)
    (hexpand : ∀ x (j : Fin r), expand x ⟨k + j.val, by have := j.isLt; omega⟩ = x j)
    (hlog : ∀ x y, (summarize F (start (expand x) ++ experiments (n := n) k)).history =
      (summarize F (start (expand y) ++ experiments (n := n) k)).history) :
    FairExperiment (g / K) r (fun x =>
      E (actualWord F (start (expand x) ++ experiments (n := n) k))) := by
  induction r generalizing k with
  | zero => trivial
  | succ r ih =>
      let i : Fin m := ⟨k, by omega⟩
      let word (l : ℕ) (x : Bits (r + 1)) := start (expand x) ++ experiments (n := n) l
      let ℓ := (summarize F (word k (fun _ => false))).history
      let record : FusionRecord (ZMod n) :=
        ⟨nameBlock base (leftName i), nameBlock base (rightName i),
          nameBlock base (leftName i) ∪ nameBlock base (rightName i)⟩
      have hchild (b' : Bool) (x : Bits r) :
          (summarize F (word (k + 1) (Fin.cons b' x))).history =
            ℓ ++ if b' then [record] else [] := by
        have h := stage_history F hn base room start (expand (Fin.cons b' x))
          (hstart _) i
        change (summarize F (word (k + 1) (Fin.cons b' x))).history =
          (summarize F (word k (Fin.cons b' x))).history ++
            (if expand (Fin.cons b' x) i then [record] else []) at h
        rw [show expand (Fin.cons b' x) i = b' by
          simpa only [i, Nat.add_zero, Fin.val_zero, Fin.cons_zero] using
            hexpand (Fin.cons b' x) 0, hlog (Fin.cons b' x) (fun _ => false)] at h
        exact h
      let Y (x : Bits (r + 1)) := E (actualWord F (word (k + 1) x))
      let μ (b' : Bool) := mean (uniform (Bits r)) (fun x => Y (Fin.cons b' x))
      have hmean (b' : Bool) : A (μ b') + b = readout (ℓ ++ if b' then [record] else []) := by
        apply affine_mean_of_constant A b
        intro x
        rw [hread, history_actualWord, hchild]
      refine ⟨Y, ?_, ?_, ?_⟩
      · intro x y
        simpa only [Y, word, experiments, List.append_assoc] using
          ActualGrid.right_word_nonexpansive E he (word k x) (word k y) (experiment k)
      · have hne : ℓ ++ (if false then [record] else []) ≠ ℓ ++ (if true then [record] else []) := by
          intro h
          have hlen := congrArg List.length h
          simp at hlen
        let observed (b' : Bool) : ActualLogs F :=
          ⟨ℓ ++ if b' then [record] else [],
            actualWord F (word (k + 1) (Fin.cons b' (fun _ => false))),
            (history_actualWord _ _).trans (hchild b' (fun _ => false))⟩
        have hd := hgap (observed false) (observed true)
          (fun h => hne (congrArg Subtype.val h))
        change g ≤ dist (readout (ℓ ++ if false then [record] else []))
          (readout (ℓ ++ if true then [record] else [])) at hd
        rw [← hmean false, ← hmean true, dist_eq_norm, add_sub_add_right_eq_sub, ← map_sub] at hd
        apply (div_le_iff₀ hK).mpr
        calc
          g ≤ ‖A (μ false - μ true)‖ := hd
          _ ≤ ‖A‖ * ‖μ false - μ true‖ := A.le_opNorm _
          _ ≤ dist (μ false) (μ true) * K := by
            rw [dist_eq_norm, mul_comm _ K]
            exact mul_le_mul_of_nonneg_right hA (norm_nonneg (μ false - μ true))
      · intro b'
        apply ih (k + 1) (by omega) (fun x => expand (Fin.cons b' x))
        · intro x j
          simpa only [Fin.cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 j.val] using
            hexpand (Fin.cons b' x) j.succ
        · intro x y
          exact (hchild b' x).trans (hchild b' y).symm

/-- The normalized affine log-readout margin in every dimension. The encoding
only has to satisfy the actual right-action inequalities on its code points. -/
theorem actual_affine_readout_bound (F : Finset (ZMod n)) (hn : 3 ≤ n)
    (E : ActualMinimalSummary F → V) (he : ActualGrid.RightNonexpansive F E)
    (hball : ∀ x, ‖E x‖ ≤ 1)
    (A : V →L[ℝ] U) (b : U) (readout : Log n → U)
    (g K : ℝ) (hg : 0 < g) (hK : 0 < K) (hA : ‖A‖ ≤ K)
    (hread : ∀ x, A (E x) + b = readout (history x))
    (hgap : ∀ (L L' : ActualLogs F), L ≠ L' → g ≤ dist (readout L.val) (readout L'.val)) :
    g / K ≤ 2 / Real.sqrt ((n / 3 : ℕ) : ℝ) := by
  classical
  let m := n / 3
  have hroom : 3 * m ≤ n := by dsimp [m]; omega
  have hm : 0 < m := by dsimp [m]; omega
  have : NeZero (2 * m) := ⟨by omega⟩
  obtain ⟨u, base, hbase⟩ := exists_ranked_seed (k := 2 * m) F hn (by omega)
  have hr (x : Bits m) := seed_route_to_sites F _ base hbase
    (site hroom x 0) (site_initial_strict hroom x) hn
  let start (x : Bits m) := u ++ Classical.choose (hr x)
  have hstart (x : Bits m) :
      (summarize F (start x)).position = siteCast ∘ site hroom x 0 ∘ gridLabel base := by
    apply placementOfMap_injective
    rw [← fiberPlacement_eq_placementOfMap, ← summarize_placed F _ (by omega)]
    exact (run_append F (singletonExecution n) u _).symm ▸ (Classical.choose_spec (hr x)).2
  have hl (x : Bits m) : (summarize F (start x)).history = (summarize F u).history :=
    append_history_silent F _ _ (Classical.choose_spec (hr x)).1
  have H := fairExperiment_of_stages F hn base hroom start hstart E he A b readout g K hK hA
    hread hgap m 0 (Nat.zero_add m) id
    (fun x j => congrArg x (Fin.ext (Nat.zero_add j.val)))
    (fun x y => by simpa [experiments] using (hl x).trans (hl y).symm)
  have hv := H.margin_budget (div_nonneg hg.le hK.le) (fun _ => hball _)
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsqrt := Real.sqrt_pos.2 hmR
  change g / K ≤ 2 / Real.sqrt (m : ℝ)
  rw [le_div_iff₀ hsqrt]
  apply (sq_le_sq₀ (by positivity) (by norm_num)).mp
  rw [mul_pow, Real.sq_sqrt hmR.le]
  nlinarith only [hv]

#print axioms stage_history
#print axioms actual_affine_readout_bound

end Affine

end

end WitnessGeometry.ActualBranchingVariance
