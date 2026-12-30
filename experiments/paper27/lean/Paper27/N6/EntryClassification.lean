import Paper27.Mass
import Paper27.Corridor
import Paper27.N6.Symbolic
import Paper27.N6.Checker
import Paper27.N6.ScopeCheck
import Paper27.N6.NegData
import Paper27.N6.Certs01
import Paper27.N6.Certs02
import Paper27.N6.Certs03
import Paper27.N6.Certs04
import Paper27.N6.Certs05
import Paper27.N6.Certs06
import Paper27.N6.Certs07
import Paper27.N6.Certs08
import Paper27.N6.Certs09
import Paper27.N6.Certs10
import Paper27.N6.Certs11
import Paper27.N6.Certs12
import Paper27.N6.Certs13
import Paper27.N6.Certs14
import Paper27.N6.Certs15
import Paper27.N6.Certs16

/-!
# Entry classification at `n = 6`

Combines the rooted-defect partition, block-system obstructions for the 96
nonsynchronizing defects, and entry certificates for the 1,704 synchronizing
defects. The negative certificates exclude Type I for the four Type-II-only
defects. The resulting classification is stated in the mass semantics.
-/

namespace Rime.Paper27.N6

open Rime.Paper27
open Rime.Paper27.N6.Cert

/-! ### Aggregating all 1,704 synchronizing certificates across 16 shards -/

def allCerts1704 : List Cert :=
  shard01 ++ shard02 ++ shard03 ++ shard04 ++
  shard05 ++ shard06 ++ shard07 ++ shard08 ++
  shard09 ++ shard10 ++ shard11 ++ shard12 ++
  shard13 ++ shard14 ++ shard15 ++ shard16

theorem allCerts1704_sound : ∀ c ∈ allCerts1704, CertOK c := by
  intro c hc
  simp only [allCerts1704, List.mem_append] at hc
  rcases hc with (((((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
  · exact shard01_sound c h
  · exact shard02_sound c h
  · exact shard03_sound c h
  · exact shard04_sound c h
  · exact shard05_sound c h
  · exact shard06_sound c h
  · exact shard07_sound c h
  · exact shard08_sound c h
  · exact shard09_sound c h
  · exact shard10_sound c h
  · exact shard11_sound c h
  · exact shard12_sound c h
  · exact shard13_sound c h
  · exact shard14_sound c h
  · exact shard15_sound c h
  · exact shard16_sound c h

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem allCerts1704_defects_eq : allCerts1704.map Cert.defect = sync1704 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem allCerts1704_type_counts :
    (allCerts1704.filter (fun c => c.receipt.t == 0)).length = 1700 ∧
    (allCerts1704.filter (fun c => c.receipt.t == 1)).length = 4 := by decide

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem allCerts1704_typeII_defects :
    (allCerts1704.filter (fun c => c.receipt.t == 1)).map Cert.defect =
      [[0, 1, 4, 3, 2, 0], [0, 3, 2, 1, 4, 0], [1, 0, 2, 5, 0, 3], [4, 0, 3, 2, 0, 5]] := by decide

theorem exists_cert_of_mem_sync1704 (dl : M) (hdl : dl ∈ sync1704) :
    ∃ c ∈ allCerts1704, c.defect = dl := by
  rw [← allCerts1704_defects_eq, List.mem_map] at hdl
  exact hdl

/-! ### Finite mass semantics for corridors and the terminal base -/

/-- Strict exit in `Rime.Paper27.Mass 6`. -/
def StrictExit6 (d : Fin 6 → Fin 6) (src : Mass 6) (w : Rime.Paper27.Word) : Prop :=
  w ≠ [] ∧
  (∀ k, k < w.length → Rime.Paper27.rank (runMass d (w.take k) src) = Rime.Paper27.rank src) ∧
  Rime.Paper27.rank (runMass d w src) < Rime.Paper27.rank src

/-- Endpoint-shortest strict exit in `Rime.Paper27.Mass 6`. -/
def ShortestStrictExit6 (d : Fin 6 → Fin 6) (src : Mass 6) (w : Rime.Paper27.Word) : Prop :=
  ∀ v : Rime.Paper27.Word, StrictExit6 d src v → runMass d v src = runMass d w src → w.length ≤ v.length

/-- Corridor surplus in `Rime.Paper27.Mass 6`. -/
def Surplus6 (src tgt : Mass 6) (len : Nat) : Int :=
  maturity 6 tgt - maturity 6 src - (len : Int)

/-- Legal Type-I macro in `Rime.Paper27.Mass 6`. -/
def TypeI6 (d : Fin 6 → Fin 6) (src : Mass 6) (w : Rime.Paper27.Word) : Prop :=
  StrictExit6 d src w ∧ 0 ≤ Surplus6 src (runMass d w src) w.length

/-- Legal Type-II macro in `Rime.Paper27.Mass 6`. -/
def TypeII6 (d : Fin 6 → Fin 6) (src : Mass 6) (w₁ w₂ : Rime.Paper27.Word) : Prop :=
  let mid := runMass d w₁ src
  let tgt := runMass d w₂ mid
  StrictExit6 d src w₁ ∧ StrictExit6 d mid w₂ ∧
  Surplus6 src mid w₁.length < 0 ∧
  ShortestStrictExit6 d src w₁ ∧
  0 ≤ Surplus6 src mid w₁.length + Surplus6 mid tgt w₂.length

def InP1_6 (μ : Mass 6) : Prop := Rime.Paper27.rank μ = 1

def InP2_6 (d : Fin 6 → Fin 6) (μ : Mass 6) : Prop :=
  Rime.Paper27.rank μ = 2 ∧ ∃ w, TypeI6 d μ w ∧ Rime.Paper27.rank (runMass d w μ) = 1

def InP3_6 (d : Fin 6 → Fin 6) (μ : Mass 6) : Prop :=
  Rime.Paper27.rank μ = 3 ∧
  ((∃ w, TypeI6 d μ w ∧ (InP1_6 (runMass d w μ) ∨ InP2_6 d (runMass d w μ))) ∨
   (∃ w₁ w₂, TypeII6 d μ w₁ w₂ ∧
      Rime.Paper27.rank (runMass d w₁ μ) = 2 ∧
      Rime.Paper27.rank (runMass d w₂ (runMass d w₁ μ)) = 1))

def InBase6 (d : Fin 6 → Fin 6) (μ : Mass 6) : Prop :=
  InP1_6 μ ∨ InP2_6 d μ ∨ InP3_6 d μ

/-! ### Exact equivalence between list semantics and `Fin 6` / `Rime.Paper27.Mass` semantics -/

theorem run_toF_mass (d : Fin 6 → Fin 6) (w : Cert.Word) (src : M) (hs : src.length = 6) :
    toF (run (dList d) w src) = runMass d (toWord w) (toF src) := by
  rw [run_toF d w src hs, runMassF_eq_runMass]

theorem rank_toF_mass (m : M) (hm : m.length = 6) :
    Rime.Paper27.rank (toF m) = Cert.rank m := by
  rw [← rankF_eq_rank, rank_toF m hm]

theorem surplus6_toF (src tgt : M) (hs : src.length = 6) (ht : tgt.length = 6)
    (hrs : Cert.rank src < 6) (hrt : Cert.rank tgt < 6) (len : Nat) :
    Surplus6 (toF src) (toF tgt) len = Cert.surplus src tgt len := by
  unfold Surplus6
  have hnus : isUniform (toF src) = false :=
    isUniform_false_of_rank_lt_six (toF src) (by rw [rank_toF_mass src hs]; exact hrs)
  have hnut : isUniform (toF tgt) = false :=
    isUniform_false_of_rank_lt_six (toF tgt) (by rw [rank_toF_mass tgt ht]; exact hrt)
  rw [← tauF_eq_maturity (toF src) hnus, ← tauF_eq_maturity (toF tgt) hnut]
  exact surplus_toF src tgt hs ht len

theorem strictExit_iff_strictExit6 (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (w : Cert.Word) :
    StrictExit (dList d) src w ↔ StrictExit6 d (toF src) (toWord w) := by
  rw [strictExit_toF d src hs w]
  unfold StrictExitF StrictExit6
  have hne : w ≠ [] ↔ toWord w ≠ [] := by
    cases w <;> simp [toWord]
  have hlen : (toWord w).length = w.length := toWord_length w
  have htake : ∀ k, (toWord w).take k = toWord (w.take k) := by
    intro k; simp [toWord, List.map_take]
  simp only [hne, hlen, htake, ← runMassF_eq_runMass, ← rankF_eq_rank]

theorem shortestStrictExit_iff_6 (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (w : Cert.Word) :
    ShortestStrictExit (dList d) src w ↔ ShortestStrictExit6 d (toF src) (toWord w) := by
  unfold ShortestStrictExit ShortestStrictExit6
  constructor
  · intro h v hv hrun
    have hvf : StrictExit (dList d) src (fromWord v) := by
      rw [strictExit_iff_strictExit6 d src hs (fromWord v), toWord_fromWord]
      exact hv
    have hrun' : run (dList d) (fromWord v) src = run (dList d) w src := by
      have h1 : toF (run (dList d) (fromWord v) src) = toF (run (dList d) w src) := by
        rw [run_toF_mass d (fromWord v) src hs, toWord_fromWord, hrun, ← run_toF_mass d w src hs]
      have h2 := congrArg mList h1
      rwa [mList_toF _ (run_length _ _ _ hs), mList_toF _ (run_length _ _ _ hs)] at h2
    have hle := h (fromWord v) (fromWord_binary v) hvf hrun'
    rw [fromWord_length] at hle
    rwa [toWord_length]
  · intro h v _ hv hrun
    have hv6 : StrictExit6 d (toF src) (toWord v) := (strictExit_iff_strictExit6 d src hs v).mp hv
    have hrun6 : runMass d (toWord v) (toF src) = runMass d (toWord w) (toF src) := by
      rw [← run_toF_mass d v src hs, ← run_toF_mass d w src hs, hrun]
    have hle := h (toWord v) hv6 hrun6
    simpa [toWord_length] using hle

theorem typeI_to_6 (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (hrs : Cert.rank src < 6)
    (mc : Cert.Macro) (h : TypeI (dList d) src mc) :
    TypeI6 d (toF src) (toWord mc.w1) := by
  obtain ⟨_, hw2, _, hstrict, hsur⟩ := h
  have hstrict6 := (strictExit_iff_strictExit6 d src hs mc.w1).mp hstrict
  refine ⟨hstrict6, ?_⟩
  rw [← run_toF_mass d mc.w1 src hs, toWord_length]
  rw [surplus6_toF src (run (dList d) mc.w1 src) hs (run_length _ _ _ hs) hrs (by have := hstrict.2.2; omega)]
  rw [endOf_of_w2_nil (dList d) src mc hw2] at hsur
  exact hsur

theorem typeI6_to_list (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (hrs : Cert.rank src < 6)
    (w : Rime.Paper27.Word) (h : TypeI6 d (toF src) w) :
    TypeI (dList d) src { t := 0, w1 := fromWord w, w2 := [] } := by
  obtain ⟨hstrict6, hsur6⟩ := h
  have hstrict : StrictExit (dList d) src (fromWord w) := by
    rw [strictExit_iff_strictExit6 d src hs (fromWord w), toWord_fromWord]
    exact hstrict6
  refine ⟨rfl, rfl, fromWord_binary w, hstrict, ?_⟩
  have heq : endOf (dList d) src { t := 0, w1 := fromWord w, w2 := [] } = run (dList d) (fromWord w) src := rfl
  rw [heq]
  have hrt : Cert.rank (run (dList d) (fromWord w) src) < 6 := by have := hstrict.2.2; omega
  rw [← surplus6_toF src (run (dList d) (fromWord w) src) hs (run_length _ _ _ hs) hrs hrt]
  rw [run_toF_mass d (fromWord w) src hs, toWord_fromWord, fromWord_length]
  exact hsur6

theorem typeII_to_6 (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (hrs : Cert.rank src < 6)
    (mc : Cert.Macro) (h : TypeII (dList d) src mc) :
    TypeII6 d (toF src) (toWord mc.w1) (toWord mc.w2) := by
  obtain ⟨_, _, _, hstrict1, hstrict2, hneg1, hshort1, hsum⟩ := h
  let mid := run (dList d) mc.w1 src
  let tgt := run (dList d) mc.w2 mid
  have hmid_len : mid.length = 6 := run_length _ _ _ hs
  have htgt_len : tgt.length = 6 := run_length _ _ _ hmid_len
  have hmid_rk : Cert.rank mid < 6 := by dsimp only [mid]; have := hstrict1.2.2; omega
  have htgt_rk : Cert.rank tgt < 6 := by dsimp only [tgt, mid] at hmid_rk ⊢; have := hstrict2.2.2; unfold midOf at this; omega
  have hmid_eq : runMass d (toWord mc.w1) (toF src) = toF mid := (run_toF_mass d mc.w1 src hs).symm
  have htgt_eq : runMass d (toWord mc.w2) (toF mid) = toF tgt := (run_toF_mass d mc.w2 mid hmid_len).symm
  unfold TypeII6
  dsimp only
  rw [hmid_eq, htgt_eq, toWord_length, toWord_length]
  rw [surplus6_toF src mid hs hmid_len hrs hmid_rk, surplus6_toF mid tgt hmid_len htgt_len hmid_rk htgt_rk]
  refine ⟨(strictExit_iff_strictExit6 d src hs mc.w1).mp hstrict1,
          (strictExit_iff_strictExit6 d mid hmid_len mc.w2).mp hstrict2,
          hneg1,
          (shortestStrictExit_iff_6 d src hs mc.w1).mp hshort1,
          hsum⟩

theorem typeII6_to_list (d : Fin 6 → Fin 6) (src : M) (hs : src.length = 6) (hrs : Cert.rank src < 6)
    (w₁ w₂ : Rime.Paper27.Word) (h : TypeII6 d (toF src) w₁ w₂) :
    TypeII (dList d) src { t := 1, w1 := fromWord w₁, w2 := fromWord w₂ } := by
  obtain ⟨hstrict1, hstrict2, hneg1, hshort1, hsum⟩ := h
  have hs1 : StrictExit (dList d) src (fromWord w₁) := by
    rw [strictExit_iff_strictExit6 d src hs (fromWord w₁), toWord_fromWord]; exact hstrict1
  let mid := run (dList d) (fromWord w₁) src
  have hmid_len : mid.length = 6 := run_length _ _ _ hs
  have hmid_rk : Cert.rank mid < 6 := by dsimp only [mid]; have := hs1.2.2; omega
  have hmid_eq : toF mid = runMass d w₁ (toF src) := by
    rw [run_toF_mass d (fromWord w₁) src hs, toWord_fromWord]
  have hs2 : StrictExit (dList d) mid (fromWord w₂) := by
    rw [strictExit_iff_strictExit6 d mid hmid_len (fromWord w₂), toWord_fromWord, hmid_eq]; exact hstrict2
  let tgt := run (dList d) (fromWord w₂) mid
  have htgt_len : tgt.length = 6 := run_length _ _ _ hmid_len
  have htgt_rk : Cert.rank tgt < 6 := by dsimp only [tgt]; have := hs2.2.2; omega
  have htgt_eq : toF tgt = runMass d w₂ (runMass d w₁ (toF src)) := by
    rw [run_toF_mass d (fromWord w₂) mid hmid_len, toWord_fromWord, hmid_eq]
  have hsh1 : ShortestStrictExit (dList d) src (fromWord w₁) := by
    rw [shortestStrictExit_iff_6 d src hs (fromWord w₁), toWord_fromWord]; exact hshort1
  refine ⟨rfl, fromWord_binary w₁, fromWord_binary w₂, hs1, hs2, ?_, hsh1, ?_⟩
  · change Cert.surplus src mid (fromWord w₁).length < 0
    rw [← surplus6_toF src mid hs hmid_len hrs hmid_rk, hmid_eq, fromWord_length]
    exact hneg1
  · change 0 ≤ Cert.surplus src mid (fromWord w₁).length + Cert.surplus mid tgt (fromWord w₂).length
    rw [← surplus6_toF src mid hs hmid_len hrs hmid_rk,
        ← surplus6_toF mid tgt hmid_len htgt_len hmid_rk htgt_rk,
        hmid_eq, htgt_eq, fromWord_length, fromWord_length]
    exact hsum

theorem inP1_iff_6 (m : M) (hm : m.length = 6) : InP1 m ↔ InP1_6 (toF m) := by
  unfold InP1 InP1_6
  rw [rank_toF_mass m hm]

theorem inP2_iff_6 (d : Fin 6 → Fin 6) (m : M) (hm : m.length = 6) :
    InP2 (dList d) m ↔ InP2_6 d (toF m) := by
  unfold InP2 InP2_6
  rw [rank_toF_mass m hm]
  constructor
  · rintro ⟨hr2, mc, hI, hend⟩
    refine ⟨hr2, toWord mc.w1, typeI_to_6 d m hm (by omega) mc hI, ?_⟩
    rw [← run_toF_mass d mc.w1 m hm, rank_toF_mass _ (run_length _ _ _ hm)]
    rw [endOf_of_w2_nil (dList d) m mc hI.2.1] at hend
    exact hend
  · rintro ⟨hr2, w, hI6, hend⟩
    refine ⟨hr2, { t := 0, w1 := fromWord w, w2 := [] }, typeI6_to_list d m hm (by omega) w hI6, ?_⟩
    change Cert.rank (run (dList d) (fromWord w) m) = 1
    rw [← rank_toF_mass _ (run_length _ _ _ hm), run_toF_mass d (fromWord w) m hm, toWord_fromWord]
    exact hend

theorem inP3_iff_6 (d : Fin 6 → Fin 6) (m : M) (hm : m.length = 6) :
    InP3 (dList d) m ↔ InP3_6 d (toF m) := by
  unfold InP3 InP3_6
  rw [rank_toF_mass m hm]
  constructor
  · rintro ⟨hr3, ⟨mc, hI, hbase⟩ | ⟨mc, hII, hmid2, hend1⟩⟩
    · refine ⟨hr3, Or.inl ⟨toWord mc.w1, typeI_to_6 d m hm (by omega) mc hI, ?_⟩⟩
      rw [← run_toF_mass d mc.w1 m hm]
      rw [endOf_of_w2_nil (dList d) m mc hI.2.1] at hbase
      rcases hbase with hp1 | hp2
      · exact Or.inl ((inP1_iff_6 _ (run_length _ _ _ hm)).mp hp1)
      · exact Or.inr ((inP2_iff_6 d _ (run_length _ _ _ hm)).mp hp2)
    · refine ⟨hr3, Or.inr ⟨toWord mc.w1, toWord mc.w2, typeII_to_6 d m hm (by omega) mc hII, ?_, ?_⟩⟩
      · rw [← run_toF_mass d mc.w1 m hm, rank_toF_mass _ (run_length _ _ _ hm)]; exact hmid2
      · rw [← run_toF_mass d mc.w1 m hm, ← run_toF_mass d mc.w2 _ (run_length _ _ _ hm),
            rank_toF_mass _ (run_length _ _ _ (run_length _ _ _ hm))]
        exact hend1
  · rintro ⟨hr3, ⟨w, hI6, hbase6⟩ | ⟨w₁, w₂, hII6, hmid2, hend1⟩⟩
    · refine ⟨hr3, Or.inl ⟨{ t := 0, w1 := fromWord w, w2 := [] },
        typeI6_to_list d m hm (by omega) w hI6, ?_⟩⟩
      change InP1 (run (dList d) (fromWord w) m) ∨ InP2 (dList d) (run (dList d) (fromWord w) m)
      have heq : toF (run (dList d) (fromWord w) m) = runMass d w (toF m) := by
        rw [run_toF_mass d (fromWord w) m hm, toWord_fromWord]
      rcases hbase6 with hp1 | hp2
      · left; rw [inP1_iff_6 _ (run_length _ _ _ hm), heq]; exact hp1
      · right; rw [inP2_iff_6 d _ (run_length _ _ _ hm), heq]; exact hp2
    · refine ⟨hr3, Or.inr ⟨{ t := 1, w1 := fromWord w₁, w2 := fromWord w₂ },
        typeII6_to_list d m hm (by omega) w₁ w₂ hII6, ?_, ?_⟩⟩
      · change Cert.rank (run (dList d) (fromWord w₁) m) = 2
        rw [← rank_toF_mass _ (run_length _ _ _ hm), run_toF_mass d (fromWord w₁) m hm, toWord_fromWord]
        exact hmid2
      · change Cert.rank (run (dList d) (fromWord w₂) (run (dList d) (fromWord w₁) m)) = 1
        rw [← rank_toF_mass _ (run_length _ _ _ (run_length _ _ _ hm)),
            run_toF_mass d (fromWord w₂) _ (run_length _ _ _ hm),
            run_toF_mass d (fromWord w₁) m hm, toWord_fromWord, toWord_fromWord]
        exact hend1

theorem inBase_iff_6 (d : Fin 6 → Fin 6) (m : M) (hm : m.length = 6) :
    InBase (dList d) m ↔ InBase6 d (toF m) := by
  unfold InBase InBase6
  rw [inP1_iff_6 m hm, inP2_iff_6 d m hm, inP3_iff_6 d m hm]

/-! ### Helper: transporting `CertOK` and `noTypeI_*_sound` to `Fin 6` -/

theorem dList_toDefect_of_rooted (dl : M) (h : rootedB dl = true) :
    dList (toDefect dl) = dl :=
  dList_toDefect dl (rootedB_length dl h) (rootedB_lt6 dl h)

theorem certOK_to_Fin6 (c : Cert) (hc : CertOK c) :
    let d := toDefect c.defect
    let μ := fiberMass d
    let e := toWord (Cert.sigma6 c.defect)
    let cp := runMass d e μ
    StrictExit6 d μ e ∧
    Rime.Paper27.rank cp = 4 ∧
    0 ≤ Surplus6 μ cp e.length ∧
    ((c.receipt.t = 0 ∧ TypeI6 d cp (toWord c.receipt.w1) ∧ InBase6 d (runMass d (toWord c.receipt.w1) cp)) ∨
     (c.receipt.t = 1 ∧ TypeII6 d cp (toWord c.receipt.w1) (toWord c.receipt.w2) ∧
        InBase6 d (runMass d (toWord c.receipt.w2) (runMass d (toWord c.receipt.w1) cp)))) ∧
    (∃ w : Rime.Paper27.Word, w.length ≤ 25 ∧ Rime.Paper27.rank (runMass d w μ) = 1) := by
  let d := toDefect c.defect
  have hd : dList d = c.defect := dList_toDefect_of_rooted c.defect hc.rooted
  have hmu_len : (muD c.defect).length = 6 := muD_length c.defect
  have hmu_eq : toF (muD c.defect) = fiberMass d := by
    rw [← hd]; exact muD_eq_fiberMass d
  have hcp_len : (run c.defect c.entry (muD c.defect)).length = 6 := run_length _ _ _ hmu_len
  have hcp_eq : toF (run c.defect c.entry (muD c.defect)) = runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d) := by
    rw [← hmu_eq, ← hc.entry_is_sigma, ← hd]
    exact run_toF_mass d c.entry (muD (dList d)) (muD_length (dList d))
  have hstrict_e : StrictExit6 d (fiberMass d) (toWord (Cert.sigma6 c.defect)) := by
    rw [← hc.entry_is_sigma, ← hmu_eq]
    have h := hc.entry_strict
    rw [← hd] at h
    have h' := (strictExit_iff_strictExit6 d (muD (dList d)) (muD_length _) c.entry).mp h
    rwa [hd] at h'
  have hrk_cp : Rime.Paper27.rank (runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d)) = 4 := by
    rw [← hcp_eq, rank_toF_mass _ hcp_len]
    exact hc.checkpoint_rank
  have hmu_rk : Cert.rank (muD c.defect) < 6 := by
    have h5 : Cert.rank (muD (dList d)) ≤ 5 := by
      -- Since rootedB holds, at least one value is missing, so rank ≤ 5; even simpler:
      -- from entry_strict, rank (run ...) = 4 < rank (muD), Wait: rank muD could be 5.
      -- Actually, any rooted defect has a missing value, so muD has a 0 entry.
      have hroot : rootedB (dList d) = true := by rw [hd]; exact hc.rooted
      unfold rootedB at hroot
      simp only [Bool.and_eq_true, beq_iff_eq] at hroot
      have hlen := hroot.1.2
      have hex : ∃ y ∈ rng, countImg (dList d) y = 0 := by
        match hfil : rng.filter (fun y => countImg (dList d) y == 0), hlen with
        | [y], _ =>
          have hmem : y ∈ rng.filter (fun y => countImg (dList d) y == 0) := by rw [hfil]; simp
          rw [List.mem_filter] at hmem
          exact ⟨y, hmem.1, beq_iff_eq.mp hmem.2⟩
      obtain ⟨y, hyrng, hy0⟩ := hex
      rw [← rank_toF_mass _ (muD_length _), muD_eq_fiberMass, Rime.Paper27.rank, sumFin6_eq]
      have hval : ∀ z : Fin 6, fiberMass d z = countImg (dList d) z.val := by
        intro z
        rw [← muD_eq_fiberMass]
        change (muD (dList d)).getD z.val 0 = countImg (dList d) z.val
        have hmu : muD (dList d) = [countImg (dList d) 0, countImg (dList d) 1, countImg (dList d) 2,
          countImg (dList d) 3, countImg (dList d) 4, countImg (dList d) 5] := rfl
        rw [hmu]
        revert z
        exact fin6_cases rfl rfl rfl rfl rfl rfl
      have hmem6 : y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 := by
        simp [rng] at hyrng; exact hyrng
      have hle1 : ∀ n : Nat, (if n > 0 then 1 else 0) ≤ 1 := fun n => by split <;> omega
      have b0 := hle1 (fiberMass d 0); have b1 := hle1 (fiberMass d 1)
      have b2 := hle1 (fiberMass d 2); have b3 := hle1 (fiberMass d 3)
      have b4 := hle1 (fiberMass d 4); have b5 := hle1 (fiberMass d 5)
      rcases hmem6 with rfl | rfl | rfl | rfl | rfl | rfl
      · have : fiberMass d 0 = 0 := by rw [hval 0]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
      · have : fiberMass d 1 = 0 := by rw [hval 1]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
      · have : fiberMass d 2 = 0 := by rw [hval 2]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
      · have : fiberMass d 3 = 0 := by rw [hval 3]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
      · have : fiberMass d 4 = 0 := by rw [hval 4]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
      · have : fiberMass d 5 = 0 := by rw [hval 5]; exact hy0
        simp only [this, Nat.lt_irrefl, ↓reduceIte]; omega
    rw [← hd]; omega
  have hsur_e : 0 ≤ Surplus6 (fiberMass d) (runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d))
      (toWord (Cert.sigma6 c.defect)).length := by
    rw [← hcp_eq, ← hmu_eq, ← hc.entry_is_sigma, toWord_length]
    rw [surplus6_toF (muD c.defect) (run c.defect c.entry (muD c.defect)) hmu_len hcp_len
          hmu_rk (by have := hc.checkpoint_rank; omega)]
    exact hc.entry_surplus
  refine ⟨hstrict_e, hrk_cp, hsur_e, ?_, ?_⟩
  · have hleg := hc.receipt_legal
    have hbase := hc.target_in_base
    rw [← hd] at hleg hbase
    rcases hleg with hI | hII
    · left
      have hI6 := typeI_to_6 d (run (dList d) c.entry (muD (dList d))) (run_length _ _ _ (muD_length _))
        (by rw [hd]; have := hc.checkpoint_rank; omega) c.receipt hI
      rw [show toF (run (dList d) c.entry (muD (dList d))) =
            runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d) from by rwa [hd]] at hI6
      refine ⟨hI.1, hI6, ?_⟩
      rw [endOf_of_w2_nil (dList d) _ c.receipt hI.2.1] at hbase
      have hb6 := (inBase_iff_6 d _ (run_length _ _ _ (run_length _ _ _ (muD_length _)))).mp hbase
      rw [run_toF_mass d c.receipt.w1 _ (run_length _ _ _ (muD_length _))] at hb6
      rwa [show toF (run (dList d) c.entry (muD (dList d))) =
            runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d) from by rwa [hd]] at hb6
    · right
      have hII6 := typeII_to_6 d (run (dList d) c.entry (muD (dList d))) (run_length _ _ _ (muD_length _))
        (by rw [hd]; have := hc.checkpoint_rank; omega) c.receipt hII
      rw [show toF (run (dList d) c.entry (muD (dList d))) =
            runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d) from by rwa [hd]] at hII6
      refine ⟨hII.1, hII6, ?_⟩
      have hb6 := (inBase_iff_6 d _ (run_length _ _ _ (run_length _ _ _ (run_length _ _ _ (muD_length _))))).mp hbase
      unfold endOf at hb6
      rw [run_toF_mass d c.receipt.w2 _ (run_length _ _ _ (run_length _ _ _ (muD_length _))),
          run_toF_mass d c.receipt.w1 _ (run_length _ _ _ (muD_length _))] at hb6
      rwa [show toF (run (dList d) c.entry (muD (dList d))) =
            runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d) from by rwa [hd]] at hb6
  · refine ⟨toWord (certWord c), by rw [toWord_length]; exact hc.length_le_25, ?_⟩
    change Rime.Paper27.rank (runMass d (toWord (certWord c)) (fiberMass d)) = 1
    rw [← muD_eq_fiberMass d, ← run_toF_mass d (certWord c) (muD (dList d)) (muD_length _),
        rank_toF_mass _ (run_length _ _ _ (muD_length _)), hd]
    exact hc.reset

theorem noTypeI_to_Fin6 (dl : M) (hroot : rootedB dl = true)
    (hcp4 : Cert.rank (run dl (Cert.sigma6 dl) (muD dl)) = 4)
    (hno : ∀ mc : Cert.Macro, TypeI dl (run dl (Cert.sigma6 dl) (muD dl)) mc →
      ¬ InBase dl (endOf dl (run dl (Cert.sigma6 dl) (muD dl)) mc)) :
    let d := toDefect dl
    let cp := runMass d (toWord (Cert.sigma6 dl)) (fiberMass d)
    ∀ w : Rime.Paper27.Word, TypeI6 d cp w → ¬ InBase6 d (runMass d w cp) := by
  let d := toDefect dl
  have hd : dList d = dl := dList_toDefect_of_rooted dl hroot
  let cpM := run (dList d) (Cert.sigma6 dl) (muD (dList d))
  have hcp_len : cpM.length = 6 := run_length _ _ _ (muD_length _)
  have hcp_eq : toF cpM = runMass d (toWord (Cert.sigma6 dl)) (fiberMass d) := by
    rw [← muD_eq_fiberMass d]
    exact run_toF_mass d (Cert.sigma6 dl) (muD (dList d)) (muD_length _)
  dsimp only
  intro w hI6 hin6
  rw [← hcp_eq] at hI6 hin6
  have hI : TypeI (dList d) cpM { t := 0, w1 := fromWord w, w2 := [] } :=
    typeI6_to_list d cpM hcp_len (by dsimp [cpM]; rw [hd]; omega) w hI6
  have hin : InBase (dList d) (run (dList d) (fromWord w) cpM) := by
    rw [inBase_iff_6 d _ (run_length _ _ _ hcp_len),
        run_toF_mass d (fromWord w) cpM hcp_len, toWord_fromWord]
    exact hin6
  dsimp only [cpM] at hI hin
  rw [hd] at hI hin
  exact hno { t := 0, w1 := fromWord w, w2 := [] } hI hin

/-! ### Entry classification (Paper XXVII, Theorem 3.5) -/

/-- Master Theorem 1 (Scope partition):
exact `1,800 = 1,704 + 96` disjoint partition of collision-rooted binary rank-5 defects at `n = 6`. -/
theorem theorem_3_5_scope_partition :
    rooted1800.length = 1800 ∧
    nonsync96.length = 96 ∧
    sync1704.length = 1704 ∧
    rooted1800.Nodup ∧
    nonsync96.Nodup ∧
    sync1704.Nodup ∧
    rooted1800.all rootedB = true ∧
    (∀ dl, dl ∈ rooted1800 ↔ dl ∈ nonsync96 ∨ dl ∈ sync1704) ∧
    (∀ dl, dl ∈ nonsync96 → dl ∉ sync1704) :=
  ⟨scope_counts.2.2, scope_counts.1, scope_counts.2.1,
   rooted1800_nodup, nonsync96_nodup, sync1704_nodup,
   rooted1800_all_rooted, scope_mem_iff, scope_disjoint⟩

/-- Master Theorem 2 (96 non-synchronizing defects):
every one of the 96 defects preserves block system `A` or `E`, hence every word `w` applied to
the uniform mass `1` on `Fin 6` has rank `≥ 2` (provably non-synchronizing). -/
theorem theorem_3_5_nonsync_96 :
    ∀ dl ∈ nonsync96,
      let d := toDefect dl
      ∀ w : Rime.Paper27.Word,
        Rime.Paper27.rank (runMass d w (uniformMass 6)) ≥ 2 := by
  intro dl hdl
  dsimp only
  intro w
  have hroot := nonsync96_all_rooted dl hdl
  have hw := List.all_eq_true.mp nonsync96_witness dl hdl
  have hd : dList (toDefect dl) = dl := dList_toDefect_of_rooted dl hroot
  exact nonSyncWitnessB_sound (toDefect dl) (by rwa [hd]) (by rwa [hd]) w

/-- Master Theorem 3 (all 1,704 synchronizing defects):
every one of the 1,704 synchronizing rooted defects at `n = 6` has a verified `Fin 6` entry `σ₆(d)`,
a legal Type-I or Type-II receipt into `P_≤3` (certified by an explicit layered tail, no unverified table),
and a combined reset word of length `≤ 25` reaching rank 1. -/
theorem theorem_3_5_sync_1704 :
    ∀ dl ∈ sync1704,
      let d := toDefect dl
      let μ := fiberMass d
      let e := toWord (Cert.sigma6 dl)
      let cp := runMass d e μ
      StrictExit6 d μ e ∧
      Rime.Paper27.rank cp = 4 ∧
      0 ≤ Surplus6 μ cp e.length ∧
      ((∃ w, TypeI6 d cp w ∧ InBase6 d (runMass d w cp)) ∨
       (∃ w₁ w₂, TypeII6 d cp w₁ w₂ ∧ InBase6 d (runMass d w₂ (runMass d w₁ cp)))) ∧
      (∃ w : Rime.Paper27.Word, w.length ≤ 25 ∧ Rime.Paper27.rank (runMass d w μ) = 1) := by
  intro dl hdl
  obtain ⟨c, hcmem, rfl⟩ := exists_cert_of_mem_sync1704 dl hdl
  have ⟨h1, h2, h3, h4, h5⟩ := certOK_to_Fin6 c (allCerts1704_sound c hcmem)
  refine ⟨h1, h2, h3, ?_, h5⟩
  rcases h4 with ⟨_, hI, hb⟩ | ⟨_, hII, hb⟩
  · exact Or.inl ⟨toWord c.receipt.w1, hI, hb⟩
  · exact Or.inr ⟨toWord c.receipt.w1, toWord c.receipt.w2, hII, hb⟩

/-- Master Theorem 4 (Exact `1,700 Type-I + 4 Type-II-only` split):
the 4 defects `014320`, `032140`, `102503`, `403205` have verified Type-II receipts into `P_≤3`
AND provably admit NO legal Type-I receipt from their `σ₆` checkpoint into `P_≤3`, while the
remaining 1,700 synchronizing defects admit verified Type-I receipts into `P_≤3`. -/
theorem theorem_3_5_typeII_only_4 :
    (∀ dl ∈ [[0, 1, 4, 3, 2, 0], [0, 3, 2, 1, 4, 0], [1, 0, 2, 5, 0, 3], [4, 0, 3, 2, 0, 5]],
      let d := toDefect dl
      let cp := runMass d (toWord (Cert.sigma6 dl)) (fiberMass d)
      (∃ w₁ w₂, TypeII6 d cp w₁ w₂ ∧ InBase6 d (runMass d w₂ (runMass d w₁ cp))) ∧
      (∀ w : Rime.Paper27.Word, TypeI6 d cp w → ¬ InBase6 d (runMass d w cp))) ∧
    (allCerts1704.filter (fun c => c.receipt.t == 0)).length = 1700 ∧
    (allCerts1704.filter (fun c => c.receipt.t == 1)).length = 4 ∧
    (∀ c ∈ allCerts1704, c.receipt.t = 0 →
      let d := toDefect c.defect
      let cp := runMass d (toWord (Cert.sigma6 c.defect)) (fiberMass d)
      TypeI6 d cp (toWord c.receipt.w1) ∧ InBase6 d (runMass d (toWord c.receipt.w1) cp)) := by
  refine ⟨?_, allCerts1704_type_counts.1, allCerts1704_type_counts.2, ?_⟩
  · intro dl hdl
    have hno : ∀ w : Rime.Paper27.Word,
        TypeI6 (toDefect dl) (runMass (toDefect dl) (toWord (Cert.sigma6 dl)) (fiberMass (toDefect dl))) w →
        ¬ InBase6 (toDefect dl) (runMass (toDefect dl) w
            (runMass (toDefect dl) (toWord (Cert.sigma6 dl)) (fiberMass (toDefect dl)))) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdl
      rcases hdl with rfl | rfl | rfl | rfl
      · exact noTypeI_to_Fin6 _ (by decide) (by decide) noTypeI_014320_sound
      · exact noTypeI_to_Fin6 _ (by decide) (by decide) noTypeI_032140_sound
      · exact noTypeI_to_Fin6 _ (by decide) (by decide) noTypeI_102503_sound
      · exact noTypeI_to_Fin6 _ (by decide) (by decide) noTypeI_403205_sound
    have hmem_t2 : dl ∈ (allCerts1704.filter (fun c => c.receipt.t == 1)).map Cert.defect := by
      rw [allCerts1704_typeII_defects]; exact hdl
    rw [List.mem_map] at hmem_t2
    obtain ⟨c, hcf, rfl⟩ := hmem_t2
    rw [List.mem_filter] at hcf
    obtain ⟨hcmem, ht1⟩ := hcf
    have ht1' : c.receipt.t = 1 := beq_iff_eq.mp ht1
    have ⟨_, _, _, h4, _⟩ := certOK_to_Fin6 c (allCerts1704_sound c hcmem)
    rcases h4 with ⟨ht0, _, _⟩ | ⟨_, hII, hb⟩
    · omega
    · exact ⟨⟨toWord c.receipt.w1, toWord c.receipt.w2, hII, hb⟩, hno⟩
  · intro c hcmem ht0
    have ⟨_, _, _, h4, _⟩ := certOK_to_Fin6 c (allCerts1704_sound c hcmem)
    rcases h4 with ⟨_, hI, hb⟩ | ⟨ht1, _, _⟩
    · exact ⟨hI, hb⟩
    · omega

end Rime.Paper27.N6
