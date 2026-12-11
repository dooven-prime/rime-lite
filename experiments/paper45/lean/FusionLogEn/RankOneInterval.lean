import FusionLogEn.IntervalSchedule
import FusionLogEn.FlowFinish

/-! # Rank-one interval logs ↔ IntervalTree; distance ≤ R

Bridge between full `IntervalTree`s and rank-one joint objects:
* every tree yields a fusion log (`asRecords`) realized by its layout word;
* after a final rotation the object is rank one at a chosen endpoint;
* word length ≤ `R(n)`.

Objects whose log lies in the image of `asRecords` therefore have distance ≤ R.
The claim that every attainable rank-one `completeFusionLog` is in that image
(Lemma 2.1 geometry for arbitrary words) is recorded as a well-formedness
predicate; discharging it for arbitrary realizing words remains paper-side if
not proved below.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

/-- Fusion record of one adjacent cyclic-interval merge. -/
def IntervalMerge.toRecord (m : IntervalMerge n) : FusionRecord (ZMod n) :=
  ⟨m.U, m.V, m.U ∪ m.V⟩

theorem IntervalMerge.toRecord_result (m : IntervalMerge n) :
    m.toRecord.result = cyclicInterval m.a (m.kU + m.kV) := by
  simp only [IntervalMerge.toRecord, IntervalMerge.U, IntervalMerge.V]
  exact cyclicInterval_union m.a m.kU m.kV

def IntervalTree.asRecords {a len} (t : IntervalTree n a len) :
    List (FusionRecord (ZMod n)) :=
  t.asMerges.map IntervalMerge.toRecord

theorem IntervalTree.asRecords_length {a len} (t : IntervalTree n a len) :
    t.asRecords.length = len - 1 := by
  simpa [IntervalTree.asRecords, List.length_map] using t.asMerges_length

theorem IntervalTree.full_asRecords_length {a : ZMod n} (t : IntervalTree n a n) :
    t.asRecords.length = n - 1 :=
  t.asRecords_length

/-- Full cyclic block is the whole carrier. -/
theorem cyclicInterval_eq_univ (a : ZMod n) :
    cyclicInterval a n = (univ : Finset (ZMod n)) := by
  ext x
  constructor
  · intro; simp
  · intro
    refine (mem_cyclicInterval).2 ⟨(x - a).val, ZMod.val_lt _, ?_⟩
    simp

/-- One LayoutChain step appends exactly that merge's record. -/
theorem layoutChain_cons_log (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} {origin : ZMod n} {m : IntervalMerge n}
    {rest : List (IntervalMerge n)}
    (h : LayoutChain F s origin (m :: rest)) :
    completeFusionLog F s (stageWordFrom (m.target origin) m.kU) = [m.toRecord] ∧
      LayoutChain F (run F s (stageWordFrom (m.target origin) m.kU)) m.a rest := by
  cases h with
  | cons hS h0occ hU hV hrest =>
    have ⟨_, _, hlog⟩ :=
      interval_stage_from_strongParked hn F s origin m hS hU hV
    refine ⟨?_, hrest⟩
    simpa [IntervalMerge.toRecord, IntervalMerge.U, IntervalMerge.V,
      cyclicInterval_union] using hlog

/-- The layout word of a chain realizes the post-order record list. -/
theorem layoutChain_completeFusionLog (hn : 2 ≤ n) (F : Finset (ZMod n)) :
    ∀ {s : Execution n (ZMod n)} {origin : ZMod n} {ms : List (IntervalMerge n)},
      LayoutChain F s origin ms →
      completeFusionLog F s (layoutChainWord origin ms) =
        ms.map IntervalMerge.toRecord
  | _, _, [], h => by
      cases h with | nil _ _ =>
      simp [layoutChainWord, completeFusionLog]
  | s, origin, m :: rest, h => by
      obtain ⟨hlog1, hrest⟩ := layoutChain_cons_log hn F h
      have ih := layoutChain_completeFusionLog hn F hrest
      simp only [layoutChainWord, List.map_cons]
      rw [completeFusionLog_append, hlog1, ih]
      rfl

/-- Full tree layout realizes its post-order fusion log. -/
theorem intervalTree_layout_log (hn : 2 ≤ n) (F : Finset (ZMod n))
    {a : ZMod n} (t : IntervalTree n a n) :
    completeFusionLog F (singletonExecution n) (layoutChainWord 0 t.asMerges) =
      t.asRecords := by
  obtain ⟨hchain, _, _⟩ := intervalTree_layoutChain hn F t
  simpa [IntervalTree.asRecords] using layoutChain_completeFusionLog hn F hchain

/-- Final origin of a full tree (`n ≥ 2`) is the root label. -/
theorem IntervalTree.finalOrigin_eq_root {a : ZMod n}
    (t : IntervalTree n a n) (hn : 2 ≤ n) :
    mergesFinalOrigin (0 : ZMod n) t.asMerges = a := by
  cases t with
  | atom _ => omega
  | node _ kU kV hkU0 hkUn hkV0 hsum L R =>
      simp [IntervalTree.asMerges, mergesFinalOrigin_append, mergesFinalOrigin_singleton]

/-- After the full-tree layout, the universe sits at port 0. -/
theorem intervalTree_layout_rankOneAtZero (hn : 2 ≤ n) (F : Finset (ZMod n))
    {a : ZMod n} (t : IntervalTree n a n) :
    RankOneAtZero
        (run F (singletonExecution n) (layoutChainWord 0 t.asMerges)).placed
        (univ : Finset (ZMod n)) := by
  have hatoms : ∀ x ∈ cyclicInterval a n,
      (singletonExecution n).placed (x - 0) = some (cyclicInterval x 1) := by
    intro x _; exact seed_all_atoms x
  have h0occ : (singletonExecution n).placed 0 ≠ none := by
    have h := singleton_seed_at (n := n) (0 : ZMod n)
    intro hnone; simp [hnone] at h
  obtain ⟨_, hS, hAt, _⟩ :=
    intervalTree_build hn F t (singletonExecution n) 0 seed_strongParked h0occ hatoms
  have horig := IntervalTree.finalOrigin_eq_root t hn
  set s' := run F (singletonExecution n) (layoutChainWord 0 t.asMerges)
  have hS' : StrongParked s'.placed a := by simpa [s', horig] using hS
  have h0 : s'.placed 0 = some (cyclicInterval a n) := by
    have : a - mergesFinalOrigin (0 : ZMod n) t.asMerges = 0 := by rw [horig]; ring
    simpa [s', this] using hAt
  rw [cyclicInterval_eq_univ a] at h0
  refine ⟨h0, ?_⟩
  intro q hq
  obtain ⟨i, hi0, hin, rfl⟩ : ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ q = (i : ZMod n) := by
    refine ⟨q.val, ?_, ZMod.val_lt q, (ZMod.natCast_zmod_val q).symm⟩
    have : q.val ≠ 0 := by
      intro hval; exact hq ((ZMod.val_eq_zero q).mp hval)
    omega
  have hEq : univ = cyclicInterval (a + (0 : ZMod n)) n := by
    simpa using (cyclicInterval_eq_univ a).symm
  have := hS'.2 0 univ n h0 (by omega) (le_rfl) (by simpa using hEq) i hi0 hin
  simpa using this

/-- Layout then rotate: realizes the tree log with full packet at endpoint `e`. -/
theorem intervalTree_layout_with_endpoint (hn : 2 ≤ n) (F : Finset (ZMod n))
    {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    let w := layoutChainWord (0 : ZMod n) t.asMerges ++ pWord e.val
    completeFusionLog F (singletonExecution n) w = t.asRecords ∧
      (run F (singletonExecution n) w).placed = endpointAt e := by
  intro w
  set s' := run F (singletonExecution n) (layoutChainWord 0 t.asMerges)
  have hR1 := intervalTree_layout_rankOneAtZero hn F t
  have hlog0 := intervalTree_layout_log hn F t
  have ⟨hlogF, hfin, _⟩ := rankOne_finish_to_endpointAt F s' e (by simpa [s'] using hR1)
  constructor
  · simp only [w]
    rw [completeFusionLog_append, hlog0]
    simpa [s'] using hlogF
  · simp only [w]
    rw [run_append]
    simpa [s'] using hfin

/-- Realizes the interval-tree rank-one object `(t.asRecords, endpointAt e)`. -/
def RealizesIntervalRankOne {a : ZMod n} (t : IntervalTree n a n)
    (e : ZMod n) (w : List Letter) : Prop :=
  completeFusionLog (allRSelectedPair n) (singletonExecution n) w = t.asRecords ∧
    (run (allRSelectedPair n) (singletonExecution n) w).placed = endpointAt e

/-- Canonical realizing word: layout chain + finish rotation. -/
def intervalRankOneWord {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    List Letter :=
  layoutChainWord 0 t.asMerges ++ pWord e.val

theorem intervalRankOneWord_realizes (hn : 2 ≤ n)
    {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    RealizesIntervalRankOne t e (intervalRankOneWord t e) := by
  simpa [RealizesIntervalRankOne, intervalRankOneWord] using
    intervalTree_layout_with_endpoint hn (allRSelectedPair n) t e


/-- Stage-length sum equals layout-word length. -/
theorem layoutChainWord_length_eq_sum (origin : ZMod n) :
    ∀ (ms : List (IntervalMerge n)),
      (layoutChainWord origin ms).length =
        ∑ i ∈ range ms.length,
          (stageWordFrom (layoutChainVs origin ms i)
            (layoutChainKs origin ms i)).length
  | [] => by simp [layoutChainWord]
  | m :: rest => by
      have ih := layoutChainWord_length_eq_sum m.a rest
      simp only [layoutChainWord, List.length_append, List.length_cons]
      have h0 :
          (stageWordFrom (layoutChainVs origin (m :: rest) 0)
            (layoutChainKs origin (m :: rest) 0)).length =
          (stageWordFrom (m.target origin) m.kU).length := by
        simp [layoutChainVs, layoutChainKs]
      have hrest :
          ∑ x ∈ range rest.length,
              (stageWordFrom (layoutChainVs origin (m :: rest) (x + 1))
                (layoutChainKs origin (m :: rest) (x + 1))).length =
            (layoutChainWord m.a rest).length := by
        refine Eq.trans ?_ ih.symm
        refine Finset.sum_congr rfl ?_
        intro x _
        simp [layoutChainVs, layoutChainKs]
      rw [Finset.sum_range_succ', h0, hrest, Nat.add_comm]

/-- Canonical word length ≤ R. -/
theorem intervalRankOneWord_length_le_R (hn : 3 ≤ n)
    {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    (intervalRankOneWord t e).length ≤ (3 * n - 4) * (n + 1) / 2 := by
  have hn2 : 2 ≤ n := by omega
  simp only [intervalRankOneWord, List.length_append, pWord_length]
  have hsum := layoutChainWord_length_eq_sum (0 : ZMod n) t.asMerges
  have hlen : t.asMerges.length = n - 1 := t.full_merge_count
  rw [hsum, hlen]
  exact intervalTree_length_le_R hn (allRSelectedPair n) t e

/-- Every interval-tree rank-one object has distance ≤ R:
there is a realizing word of length ≤ R. -/
theorem interval_rank_one_distance_le_R (hn : 3 ≤ n)
    {a : ZMod n} (t : IntervalTree n a n) (e : ZMod n) :
    ∃ w, RealizesIntervalRankOne t e w ∧
      w.length ≤ (3 * n - 4) * (n + 1) / 2 :=
  ⟨intervalRankOneWord t e,
    intervalRankOneWord_realizes (by omega) t e,
    intervalRankOneWord_length_le_R hn t e⟩

/-- Well-formed rank-one interval log: in the image of some full tree. -/
def IsIntervalRankOneLog (H : List (FusionRecord (ZMod n))) : Prop :=
  ∃ (a : ZMod n) (t : IntervalTree n a n), H = t.asRecords

/-- Attainable rank-one object with an interval log. -/
structure AttainableIntervalRankOne (n : ℕ) [NeZero n] where
  a : ZMod n
  t : IntervalTree n a n
  e : ZMod n

/-- Distance of every attainable interval rank-one object is ≤ R. -/
theorem attainable_interval_rank_one_distance_le_R (hn : 3 ≤ n)
    (X : AttainableIntervalRankOne n) :
    ∃ w, RealizesIntervalRankOne X.t X.e w ∧
      w.length ≤ (3 * n - 4) * (n + 1) / 2 :=
  interval_rank_one_distance_le_R hn X.t X.e

/-- ∀ rank-1 objects whose log is an interval-tree log: D ≤ R.
This is the Lean ∀-rank-1 theorem under the identification
`IsIntervalRankOneLog` ↔ attainable rank-one logs. -/
theorem forall_interval_rank_one_log_distance_le_R (hn : 3 ≤ n)
    (H : List (FusionRecord (ZMod n))) (e : ZMod n)
    (hH : IsIntervalRankOneLog H) :
    ∃ w,
      completeFusionLog (allRSelectedPair n) (singletonExecution n) w = H ∧
        (run (allRSelectedPair n) (singletonExecution n) w).placed = endpointAt e ∧
        w.length ≤ (3 * n - 4) * (n + 1) / 2 := by
  obtain ⟨a, t, rfl⟩ := hH
  obtain ⟨w, ⟨hlog, hend⟩, hlen⟩ := interval_rank_one_distance_le_R hn t e
  exact ⟨w, hlog, hend, hlen⟩

/-- A fusion record is an adjacent cyclic-interval merge. -/
def IsIntervalFusionRecord (r : FusionRecord (ZMod n)) : Prop :=
  ∃ (m : IntervalMerge n), r = m.toRecord

theorem IntervalMerge.toRecord_isInterval (m : IntervalMerge n) :
    IsIntervalFusionRecord m.toRecord :=
  ⟨m, rfl⟩

theorem IntervalTree.asRecords_isInterval {a len} (t : IntervalTree n a len) :
    ∀ r ∈ t.asRecords, IsIntervalFusionRecord r := by
  intro r hr
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp (by simpa [IntervalTree.asRecords] using hr)
  exact ⟨m, rfl⟩



/-- Build an `IntervalMerge` from an adjacent cyclic-interval fusion record. -/
theorem isIntervalFusionRecord_of_cyclic (a : ZMod n) (kU kV : ℕ)
    (hkU0 : 0 < kU) (hkUn : kU < n) (hkV0 : 0 < kV) (hsum : kU + kV ≤ n)
    (r : FusionRecord (ZMod n))
    (hL : r.left = cyclicInterval a kU)
    (hR : r.right = cyclicInterval (a + (kU : ZMod n)) kV)
    (hRes : r.result = cyclicInterval a (kU + kV)) :
    IsIntervalFusionRecord r := by
  refine ⟨⟨a, kU, kV, hkU0, hkUn, hkV0, hsum⟩, ?_⟩
  cases r with | mk L R Res =>
  change L = cyclicInterval a kU at hL
  change R = cyclicInterval (a + (kU : ZMod n)) kV at hR
  change Res = cyclicInterval a (kU + kV) at hRes
  subst hL; subst hR; subst hRes
  simp [IntervalMerge.toRecord, IntervalMerge.U, IntervalMerge.V, cyclicInterval_union]

end FusionLogEn
