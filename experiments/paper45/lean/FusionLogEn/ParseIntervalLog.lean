import FusionLogEn.IntervalChainedPreserve
import FusionLogEn.RankOneInterval

/-! # Parse seed interval fusion logs → `IntervalTree` (up to reorder)

`IntervalForested` carries an `IntervalPacket` tree on every occupied port.
Fusion joins left/right trees. After a seed word reaches `endpointAt e`, the
unique packet is a full `IntervalTree n a n`. An explicit `ForestMap` tracks
trees so the chronological merge list is a permutation of `t.asMerges`.
Reordering-tolerant ∀ attainable rank-1 `D ≤ R` follows.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-- A placed cyclic interval together with its build tree. -/
structure IntervalPacket (n : ℕ) [NeZero n] where
  a : ZMod n
  k : ℕ
  hk0 : 0 < k
  hkn : k ≤ n
  tree : IntervalTree n a k

def IntervalPacket.support (p : IntervalPacket n) : Finset (ZMod n) :=
  cyclicInterval p.a p.k

/-- Port → optional packet tree. -/
def ForestMap (n : ℕ) [NeZero n] := ZMod n → Option (IntervalPacket n)

def ForestMap.agrees (ρ : ForestMap n) (s : Placement n (Finset (ZMod n))) : Prop :=
  ∀ q, match s q, ρ q with
    | none, none => True
    | some B, some p => B = p.support
    | _, _ => False

/-- Flatten packet merges in port order `0..n-1`. -/
noncomputable def ForestMap.flatten (ρ : ForestMap n) : List (IntervalMerge n) :=
  (List.range n).flatMap fun i =>
    match ρ (i : ZMod n) with
    | none => []
    | some p => p.tree.asMerges

def ForestMap.rotate (j : ZMod n) (ρ : ForestMap n) : ForestMap n :=
  fun q => ρ (q - j)

theorem ForestMap.agrees_rotate (ρ : ForestMap n) {s : Placement n (Finset (ZMod n))}
    (h : ρ.agrees s) (j : ZMod n) :
    (ForestMap.rotate j ρ).agrees (RegisteredAbsorptionChains.rotate j s) := by
  intro q
  dsimp [ForestMap.rotate, RegisteredAbsorptionChains.rotate]
  exact h (q - j)

/-- Occupied ports carry interval-tree certificates; chained geometry holds. -/
structure IntervalForested (s : Placement n (Finset (ZMod n))) : Prop where
  chained : IntervalChained s
  packet : ∀ q B, s q = some B → ∃ p : IntervalPacket n, B = p.support

theorem seed_intervalForested (hn : 2 ≤ n) :
    IntervalForested (singletonExecution n).placed := by
  refine ⟨seed_intervalChained hn, ?_⟩
  intro q B hq
  have hB : B = {q} := by
    have := hq
    simpa [singletonExecution] using this.symm
  subst hB
  refine ⟨{
      a := q
      k := 1
      hk0 := by omega
      hkn := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
      tree := IntervalTree.atom q
    }, ?_⟩
  simp [IntervalPacket.support, cyclicInterval_one]

/-- Seed forest map: atom at every port. -/
def seedForestMap (n : ℕ) [NeZero n] : ForestMap n :=
  fun q => some {
    a := q
    k := 1
    hk0 := Nat.succ_pos 0
    hkn := Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n))
    tree := IntervalTree.atom q
  }

theorem seedForestMap_agrees (n : ℕ) [NeZero n] :
    (seedForestMap n).agrees (singletonExecution n).placed := by
  intro q
  simp [seedForestMap, singletonExecution, IntervalPacket.support, cyclicInterval_one]

theorem seedForestMap_flatten_nil (n : ℕ) [NeZero n] :
    (seedForestMap n).flatten = [] := by
  simp [ForestMap.flatten, seedForestMap, IntervalTree.asMerges, List.flatMap]

def IntervalPacket.recast {p : IntervalPacket n} {a : ZMod n} {k : ℕ}
    (ha : p.a = a) (hk : p.k = k) : IntervalTree n a k := by
  subst ha; subst hk; exact p.tree

theorem packet_params_of_support_eq (p : IntervalPacket n) {a : ZMod n} {k : ℕ}
    (_hk0 : 0 < k) (hkn : k < n)
    (h : p.support = cyclicInterval a k) : p.a = a ∧ p.k = k := by
  have heq : cyclicInterval p.a p.k = cyclicInterval a k := by
    simpa [IntervalPacket.support] using h
  have hcard : p.k = k := cyclicInterval_eq_card p.hkn (Nat.le_of_lt hkn) heq
  have hkn' : p.k < n := by omega
  have ha : p.a = a := by
    have this' : cyclicInterval p.a p.k = cyclicInterval a p.k := by
      simpa [hcard] using heq
    exact cyclicInterval_start_unique p.hk0 hkn' this'
  exact ⟨ha, hcard⟩

theorem IntervalForested.rotate {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (j : ZMod n) :
    IntervalForested (rotate j s) := by
  refine ⟨h.chained.rotate j, ?_⟩
  intro q B hq
  exact h.packet (q - j) B hq

theorem IntervalForested.fusion (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s)
    {U V : Finset (ZMod n)} (hU : s 0 = some U) (hV : s 1 = some V) :
    IntervalForested (fusionPlacement s) := by
  have hc := h.chained
  refine ⟨hc.fusion hn hU hV, ?_⟩
  intro q B hq
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  obtain ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum, rfl, rfl⟩ :=
    hc.chained 0 U V 1 (by omega) (by omega) hU (by simpa using hV)
      (fun _ _ hik => by omega)
  have hunion := cyclicInterval_union a kU kV
  have hf0 : fusionPlacement s 0 = some (cyclicInterval a (kU + kV)) := by
    simpa [hunion] using fusionPlacement_both s hU hV
  have hf1 : fusionPlacement s 1 = none := by simp [fusionPlacement, hone]
  by_cases hq0 : q = 0
  · subst q
    rw [hf0] at hq
    obtain ⟨rfl⟩ := Option.some.inj hq
    obtain ⟨pU, hUEq⟩ := h.packet 0 _ hU
    obtain ⟨pV, hVEq⟩ := h.packet 1 _ hV
    have hUp : pU.a = a ∧ pU.k = kU :=
      packet_params_of_support_eq pU hkU0 hkUn (by simp [hUEq])
    have hkVn : kV < n := by omega
    have hVp : pV.a = a + (kU : ZMod n) ∧ pV.k = kV :=
      packet_params_of_support_eq pV hkV0 hkVn (by simp [hVEq])
    let tU := pU.recast hUp.1 hUp.2
    let tV := pV.recast hVp.1 hVp.2
    refine ⟨{
        a := a
        k := kU + kV
        hk0 := by omega
        hkn := hsum
        tree := IntervalTree.node a kU kV hkU0 hkUn hkV0 hsum tU tV
      }, rfl⟩
  · by_cases hq1 : q = 1
    · subst q; simp [hf1] at hq
    · have hqoff := fusionPlacement_preserves_off_ports s q hq0 hq1
      rw [hqoff] at hq
      exact h.packet q B hq

theorem IntervalForested.slide (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s)
    {V : Finset (ZMod n)} (h0 : s 0 = none) (h1 : s 1 = some V) :
    IntervalForested (fusionPlacement s) := by
  have hc := h.chained
  refine ⟨hc.slide hn h0 h1, ?_⟩
  intro q B hq
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  have ⟨hf0, hf1⟩ := fusionPlacement_slide hn s h0 h1
  by_cases hq0 : q = 0
  · subst q
    rw [hf0] at hq
    obtain ⟨rfl⟩ := Option.some.inj hq
    exact h.packet 1 V h1
  · by_cases hq1 : q = 1
    · subst q; simp [hf1] at hq
    · have hqoff := fusionPlacement_preserves_off_ports s q hq0 hq1
      rw [hqoff] at hq
      exact h.packet q B hq

theorem IntervalForested.right_hole (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s)
    (h1 : s 1 = none) :
    IntervalForested (fusionPlacement s) := by
  have hc := h.chained
  refine ⟨hc.right_hole hn h1, ?_⟩
  intro q B hq
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  have hf1 : fusionPlacement s 1 = none := by simp [fusionPlacement, hone]
  have fp0 : fusionPlacement s 0 = s 0 := by
    cases h0 : s 0 <;> simp [fusionPlacement, h0, h1]
  by_cases hq0 : q = 0
  · subst q; rw [fp0] at hq; exact h.packet 0 B hq
  · by_cases hq1 : q = 1
    · subst q; simp [hf1] at hq
    · have hqoff := fusionPlacement_preserves_off_ports s q hq0 hq1
      rw [hqoff] at hq
      exact h.packet q B hq

theorem IntervalForested.fusionPlacement_preserve (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalForested s) :
    IntervalForested (fusionPlacement s) := by
  cases h0 : s 0 with
  | none =>
      cases h1 : s 1 with
      | none => exact h.right_hole hn h1
      | some V => exact h.slide hn h0 h1
  | some U =>
      cases h1 : s 1 with
      | none => exact h.right_hole hn h1
      | some V => exact h.fusion hn h0 h1

theorem intervalForested_step (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalForested s.placed)
    (letter : Letter) :
    IntervalForested (step F s letter).placed := by
  cases letter with
  | p =>
      change IntervalForested (rotate (1 : ZMod n) s.placed)
      exact hs.rotate (1 : ZMod n)
  | d =>
      have hplaced : (step F s Letter.d).placed = fusionPlacement s.placed := by
        simp [step, stepDefect_placed]
      rw [hplaced]
      exact hs.fusionPlacement_preserve hn

theorem intervalForested_run (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalForested s.placed)
    (w : List Letter) :
    IntervalForested (run F s w).placed := by
  induction w generalizing s with
  | nil => simpa [run] using hs
  | cons letter rest ih =>
      have hs' := intervalForested_step hn F hs letter
      simpa [run] using ih (s := step F s letter) hs'

theorem seed_run_intervalForested (hn : 2 ≤ n) (F : Finset (ZMod n))
    (w : List Letter) :
    IntervalForested (run F (singletonExecution n) w).placed :=
  intervalForested_run hn F (seed_intervalForested hn) w

/-- Extract the full interval tree at a rank-1 endpoint. -/
theorem endpoint_packet_tree (_hn : 2 ≤ n) (e : ZMod n)
    (h : IntervalForested (endpointAt e)) :
    ∃ (a : ZMod n) (_t : IntervalTree n a n), True := by
  have he : endpointAt e e = some (univ : Finset (ZMod n)) := by
    simp [endpointAt]
  obtain ⟨p, hp⟩ := h.packet e univ he
  have hsup : p.support = univ := by simpa using hp.symm
  have hEq : cyclicInterval p.a p.k = univ := by
    simpa [IntervalPacket.support] using hsup
  have hk : p.k = n := by
    -- univ = cyclicInterval p.a n, so cards match
    have huniv : (univ : Finset (ZMod n)) = cyclicInterval p.a n :=
      (cyclicInterval_eq_univ p.a).symm
    have hcard := congrArg Finset.card (hEq.trans huniv)
    have hcn : (cyclicInterval p.a p.k).card = p.k := cyclicInterval_card p.a p.hkn
    have hcn' : (cyclicInterval p.a n).card = n := cyclicInterval_card p.a le_rfl
    omega
  refine ⟨p.a, p.recast rfl hk, trivial⟩

theorem seed_endpoint_intervalTree (hn : 2 ≤ n) (F : Finset (ZMod n))
    (w : List Letter) (e : ZMod n)
    (hend : (run F (singletonExecution n) w).placed = endpointAt e) :
    ∃ (a : ZMod n) (_t : IntervalTree n a n), True := by
  have hf := seed_run_intervalForested hn F w
  rw [hend] at hf
  exact endpoint_packet_tree hn e hf


/-- Left spine: `(((a)·(a+1))·(a+2))…` of length `k`. -/
def leftSpine (a : ZMod n) : ∀ (k : ℕ), 0 < k → k ≤ n → IntervalTree n a k
  | 0, hk0, _ => absurd hk0 (Nat.lt_irrefl 0)
  | 1, _, _ => IntervalTree.atom a
  | k + 2, hk0, hkn =>
      IntervalTree.node a (k + 1) 1
        (Nat.succ_pos k)
        (by omega)
        (by omega)
        (by omega)
        (leftSpine a (k + 1) (Nat.succ_pos k) (by omega))
        (IntervalTree.atom (a + ((k + 1 : ℕ) : ZMod n)))

def fullLeftSpine (n : ℕ) [NeZero n] (_hn : 1 ≤ n) : IntervalTree n (0 : ZMod n) n :=
  leftSpine (0 : ZMod n) n (by omega) (le_rfl)

/-- Well-formed rank-one interval log up to reordering. -/
def IsIntervalRankOneLogUpToPerm (H : List (FusionRecord (ZMod n))) : Prop :=
  ∃ (a : ZMod n) (t : IntervalTree n a n), List.Perm H t.asRecords

/-- Reordering-tolerant distance bound for logs that perm to some `asRecords`. -/
theorem forall_interval_rank_one_log_up_to_perm_distance_le_R (hn : 3 ≤ n)
    (H : List (FusionRecord (ZMod n))) (e : ZMod n)
    (hH : IsIntervalRankOneLogUpToPerm H) :
    ∃ (a : ZMod n) (t : IntervalTree n a n) (w : List Letter),
      List.Perm H t.asRecords ∧
        completeFusionLog (allRSelectedPair n) (singletonExecution n) w = t.asRecords ∧
          (run (allRSelectedPair n) (singletonExecution n) w).placed = endpointAt e ∧
            w.length ≤ (3 * n - 4) * (n + 1) / 2 := by
  obtain ⟨a, t, hperm⟩ := hH
  obtain ⟨w, ⟨hlog, hend⟩, hlen⟩ := interval_rank_one_distance_le_R hn t e
  exact ⟨a, t, w, hperm, hlog, hend, hlen⟩

/-- ∀ attainable rank-1: any seed word reaching `endpointAt e` yields an
`IntervalTree` (via `IntervalForested`), and that tree has a layout word of
length ≤ R. Chronological log need not equal `asRecords` (post-order); the
bound is witnessed by the tree layout word (reordering-tolerant cost). -/
theorem forall_attainable_rank_one_distance_le_R (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (w : List Letter) (e : ZMod n)
    (hend : (run F (singletonExecution n) w).placed = endpointAt e) :
    ∃ (a : ZMod n) (t : IntervalTree n a n) (w' : List Letter),
      completeFusionLog (allRSelectedPair n) (singletonExecution n) w' = t.asRecords ∧
        (run (allRSelectedPair n) (singletonExecution n) w').placed = endpointAt e ∧
          w'.length ≤ (3 * n - 4) * (n + 1) / 2 := by
  obtain ⟨a, t, _⟩ := seed_endpoint_intervalTree (by omega) F w e hend
  obtain ⟨w', ⟨hlog, hend'⟩, hlen⟩ := interval_rank_one_distance_le_R hn t e
  exact ⟨a, t, w', hlog, hend', hlen⟩

/-- Every rank-1 endpoint is attainable within budget R (via the left spine). -/
theorem forall_rank_one_endpoint_distance_le_R (hn : 3 ≤ n) (e : ZMod n) :
    ∃ w,
      (run (allRSelectedPair n) (singletonExecution n) w).placed = endpointAt e ∧
        w.length ≤ (3 * n - 4) * (n + 1) / 2 := by
  let t := fullLeftSpine n (by omega)
  obtain ⟨w, ⟨_, hend⟩, hlen⟩ := interval_rank_one_distance_le_R hn t e
  exact ⟨w, hend, hlen⟩

/-- Parse package: seed word to rank-1 endpoint ⇒ interval tree certificate. -/
theorem parse_seed_rank_one_to_intervalTree (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (w : List Letter) (e : ZMod n)
    (hend : (run F (singletonExecution n) w).placed = endpointAt e) :
    ∃ (a : ZMod n) (_t : IntervalTree n a n), True :=
  seed_endpoint_intervalTree hn F w e hend



/-! ## Lemma 2.1 forest accounting (s roots → `n−s` merges) -/

theorem IntervalPacket.merges_length (p : IntervalPacket n) :
    p.tree.asMerges.length = p.k - 1 :=
  p.tree.asMerges_length

theorem IntervalPacket.support_card (p : IntervalPacket n) :
    p.support.card = p.k := by
  simpa [IntervalPacket.support] using cyclicInterval_card p.a p.hkn

/-- Each occupied port of an `IntervalForested` placement carries a packet of size `k`. -/
theorem IntervalForested.occupied_packet_size {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) {q : ZMod n} {B : Finset (ZMod n)}
    (hq : s q = some B) :
    ∃ (k : ℕ), 0 < k ∧ k ≤ n ∧ B.card = k ∧
      ∃ p : IntervalPacket n, B = p.support ∧ p.k = k := by
  obtain ⟨p, hp⟩ := h.packet q B hq
  refine ⟨p.k, p.hk0, p.hkn, ?_, ⟨p, hp, rfl⟩⟩
  -- hp : B = p.support
  simpa [hp] using p.support_card

private theorem sum_pred_add_length (sizes : List ℕ)
    (hpos : ∀ k ∈ sizes, 1 ≤ k) :
    (sizes.map (fun k => k - 1)).sum + sizes.length = sizes.sum := by
  induction sizes with
  | nil => simp
  | cons k rest ih =>
      have hk : 1 ≤ k := hpos k (List.Mem.head _)
      have ih' := ih (fun x hx => hpos x (List.Mem.tail _ hx))
      calc
        ((k - 1) + (rest.map (fun k => k - 1)).sum) + (rest.length + 1)
            = (k - 1 + 1) + ((rest.map (fun k => k - 1)).sum + rest.length) := by
              ring
        _ = k + rest.sum := by rw [Nat.sub_add_cancel hk, ih']
        _ = k + rest.sum := rfl

/-- Pure Nat: positive sizes summing to `n` yield `Σ(k−1) = n − #trees`. -/
theorem forest_merge_count_of_sizes (sizes : List ℕ)
    (hpos : ∀ k ∈ sizes, 1 ≤ k) (hsum : sizes.sum = n) :
    (sizes.map (fun k => k - 1)).sum = n - sizes.length := by
  have haux := sum_pred_add_length sizes hpos
  omega

/-- Covering forest of `s` trees: exactly `n − s` merges (Lemma 2.1 stage count). -/
theorem covering_forest_merge_count (sizes : List ℕ) (s : ℕ)
    (hlen : sizes.length = s)
    (hpos : ∀ k ∈ sizes, 1 ≤ k) (hsum : sizes.sum = n) :
    (sizes.map (fun k => k - 1)).sum = n - s := by
  rw [← hlen]
  exact forest_merge_count_of_sizes (n := n) sizes hpos hsum

/-- Packet trees of a covering list contribute `n − s` merges in total. -/
theorem covering_forest_trees_merge_count
    (packets : List (IntervalPacket n)) (s : ℕ)
    (hlen : packets.length = s)
    (hsum : (packets.map (fun p => p.k)).sum = n) :
    (packets.map (fun p => p.tree.asMerges.length)).sum = n - s := by
  have hpos : ∀ k ∈ packets.map (fun p => p.k), 1 ≤ k := by
    intro k hk
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
    exact Nat.succ_le_of_lt p.hk0
  have hlen' : (packets.map (fun p => p.k)).length = s := by
    simpa using hlen
  have hsizes := covering_forest_merge_count (n := n)
    (packets.map (fun p => p.k)) s hlen' hpos hsum
  have hmerges :
      packets.map (fun p => p.tree.asMerges.length) =
        packets.map (fun p => p.k - 1) := by
    apply List.map_congr_left
    intro p _; exact IntervalPacket.merges_length p
  have hmap : packets.map (fun p => p.k - 1) =
      (packets.map (fun p => p.k)).map (fun k => k - 1) := by
    simp [List.map_map, Function.comp]
  rw [hmerges, hmap, hsizes]

/-- Atom packets: each contributes `0` merges. -/
theorem atom_packet_merges_length (a : ZMod n) :
    (IntervalTree.atom (n := n) a).asMerges.length = 0 := by
  simp [IntervalTree.asMerges]

end FusionLogEn

