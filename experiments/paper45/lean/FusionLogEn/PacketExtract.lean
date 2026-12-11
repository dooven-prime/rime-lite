import FusionLogEn.ForestGlue

/-! # Extract covering packet lists from `IntervalForested`

`IntervalForested.packetList` chooses a tree at each occupied port.
Under `Covers` + `(supp).card = s`, the list is a covering forest input:
length `s`, `PacketSupportsDisjoint`, `Σ k = n`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def IntervalForested.choosePacket {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (q : ZMod n) (B : Finset (ZMod n))
    (hq : s q = some B) : IntervalPacket n :=
  Classical.choose (h.packet q B hq)

theorem IntervalForested.choosePacket_support {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (q : ZMod n) (B : Finset (ZMod n))
    (hq : s q = some B) :
    B = (h.choosePacket q B hq).support :=
  Classical.choose_spec (h.packet q B hq)

noncomputable def IntervalForested.packetAt {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (q : ZMod n) (hq : q ∈ supp s) : IntervalPacket n :=
  match hB : s q with
  | none =>
      False.elim <| by
        have : (s q).isSome := (mem_supp (P := s)).mp hq
        simp [hB] at this
  | some B => h.choosePacket q B hB

theorem IntervalForested.packetAt_placed {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (q : ZMod n) (hq : q ∈ supp s) :
    s q = some (h.packetAt q hq).support := by
  dsimp only [IntervalForested.packetAt]
  split
  · next hnone =>
      have : (s q).isSome := (mem_supp (P := s)).mp hq
      simp [hnone] at this
  · next B hB =>
      have := h.choosePacket_support q B hB
      simpa [← this] using hB

/-- Packets at occupied ports, via `pmap` on `supp.toList`. -/
noncomputable def IntervalForested.packetList {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) : List (IntervalPacket n) :=
  (supp s).toList.pmap
    (fun q hq => h.packetAt q (Finset.mem_toList.mp hq))
    (fun _ hq => hq)

theorem IntervalForested.packetList_length {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) :
    h.packetList.length = (supp s).card := by
  simp [IntervalForested.packetList, List.length_pmap]

theorem IntervalForested.packetList_get {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (i : ℕ) (hi : i < h.packetList.length) :
    ∃ (q : ZMod n) (hq : q ∈ (supp s).toList),
      h.packetList[i] = h.packetAt q (Finset.mem_toList.mp hq) ∧
        (supp s).toList[i]'(by
          simpa [IntervalForested.packetList, List.length_pmap, Finset.length_toList]
            using hi) = q := by
  have hi' : i < (supp s).toList.length := by
    simpa [IntervalForested.packetList, List.length_pmap, Finset.length_toList] using hi
  refine ⟨(supp s).toList[i]'hi', List.getElem_mem hi', ?_, rfl⟩
  -- pmap getElem
  simp only [IntervalForested.packetList]
  rw [List.getElem_pmap]

theorem IntervalForested.packetList_supports_disjoint {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) :
    PacketSupportsDisjoint h.packetList := by
  intro i j hi hj hne
  obtain ⟨qi, hqiL, hpi, hqiEq⟩ := h.packetList_get i hi
  obtain ⟨qj, hqjL, hpj, hqjEq⟩ := h.packetList_get j hj
  have hqi : qi ∈ supp s := Finset.mem_toList.mp hqiL
  have hqj : qj ∈ supp s := Finset.mem_toList.mp hqjL
  have hnePort : qi ≠ qj := by
    intro heq
    have hi' : i < (supp s).toList.length := by
      simpa [IntervalForested.packetList, List.length_pmap, Finset.length_toList] using hi
    have hj' : j < (supp s).toList.length := by
      simpa [IntervalForested.packetList, List.length_pmap, Finset.length_toList] using hj
    have : (supp s).toList[i]'hi' = (supp s).toList[j]'hj' := by
      simpa [hqiEq, hqjEq] using heq
    exact hne ((List.Nodup.getElem_inj_iff (Finset.nodup_toList (supp s))).mp this)
  have hBi := h.packetAt_placed qi hqi
  have hBj := h.packetAt_placed qj hqj
  have hd := h.chained.disjoint qi qj _ _ hnePort hBi hBj
  simpa [hpi, hpj] using hd

def supportUnion : List (IntervalPacket n) → Finset (ZMod n)
  | [] => ∅
  | p :: rest => p.support ∪ supportUnion rest

theorem mem_supportUnion {packets : List (IntervalPacket n)} {x : ZMod n} :
    x ∈ supportUnion packets ↔ ∃ p ∈ packets, x ∈ p.support := by
  induction packets with
  | nil => simp [supportUnion]
  | cons p rest ih =>
      simp only [supportUnion, mem_union, List.mem_cons, ih]
      constructor
      · rintro (hx | ⟨q, hq, hx⟩)
        · exact ⟨p, Or.inl rfl, hx⟩
        · exact ⟨q, Or.inr hq, hx⟩
      · rintro ⟨q, hq, hx⟩
        rcases hq with rfl | hq
        · exact Or.inl hx
        · exact Or.inr ⟨q, hq, hx⟩

theorem supportUnion_card_of_disjoint (packets : List (IntervalPacket n))
    (hdisj : PacketSupportsDisjoint packets) :
    (supportUnion packets).card = (packets.map (fun p => p.k)).sum := by
  induction packets with
  | nil => simp [supportUnion]
  | cons p rest ih =>
      have hdisjRest : PacketSupportsDisjoint rest := by
        intro i j hi hj hne
        exact hdisj (i + 1) (j + 1)
          (by simp [List.length_cons]; omega)
          (by simp [List.length_cons]; omega) (by omega)
      have ih' := ih hdisjRest
      have hdisjP : ∀ q ∈ rest, Disjoint p.support q.support := by
        intro q hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hq
        exact hdisj 0 (j + 1) (by simp) (by simp [List.length_cons]; omega) (by omega)
      have hdisjU : Disjoint p.support (supportUnion rest) := by
        refine disjoint_left.2 ?_
        intro x hxp hxU
        obtain ⟨q, hq, hxq⟩ := (mem_supportUnion).mp hxU
        exact (disjoint_left.mp (hdisjP q hq)) hxp hxq
      simp only [supportUnion, List.map_cons, List.sum_cons]
      rw [card_union_of_disjoint hdisjU, IntervalPacket.support_card, ih']

theorem IntervalForested.packetAt_mem_packetList {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (q : ZMod n) (hq : q ∈ supp s) :
    h.packetAt q hq ∈ h.packetList := by
  have hqL : q ∈ (supp s).toList := Finset.mem_toList.mpr hq
  simp only [IntervalForested.packetList]
  -- pmap membership
  exact List.mem_pmap.mpr ⟨q, hqL, rfl⟩

theorem IntervalForested.covers_subset_supportUnion {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (hc : Covers s) :
    (univ : Finset (ZMod n)) ⊆ supportUnion h.packetList := by
  intro x _
  obtain ⟨q, A, hq, hx⟩ := hc x
  have hq' : q ∈ supp s := by rw [mem_supp, hq]; rfl
  have hpl := h.packetAt_placed q hq'
  have hA : A = (h.packetAt q hq').support := Option.some.inj (hq.symm.trans hpl)
  refine (mem_supportUnion).mpr
    ⟨h.packetAt q hq', h.packetAt_mem_packetList q hq', by simpa [← hA] using hx⟩

theorem IntervalForested.packetList_sum_k_eq_n {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (hc : Covers s) :
    (h.packetList.map (fun p => p.k)).sum = n := by
  have hdisj := h.packetList_supports_disjoint
  have hcardU := supportUnion_card_of_disjoint h.packetList hdisj
  have hsub := h.covers_subset_supportUnion hc
  have hle : n ≤ (supportUnion h.packetList).card := by
    have := card_le_card hsub
    simpa [ZMod.card] using this
  have hge : (supportUnion h.packetList).card ≤ n := by
    have := card_le_univ (supportUnion h.packetList)
    simpa [ZMod.card] using this
  omega

theorem IntervalForested.covering_packets {s : Placement n (Finset (ZMod n))}
    (h : IntervalForested s) (hc : Covers s) (sRank : ℕ)
    (hrank : (supp s).card = sRank) :
    h.packetList.length = sRank ∧
      PacketSupportsDisjoint h.packetList ∧
      (h.packetList.map (fun p => p.k)).sum = n :=
  ⟨by simpa [h.packetList_length] using hrank,
    h.packetList_supports_disjoint, h.packetList_sum_k_eq_n hc⟩

theorem seed_run_covering_packets (hn : 2 ≤ n) (F : Finset (ZMod n))
    (w : List Letter) (sRank : ℕ)
    (hc : Covers (run F (singletonExecution n) w).placed)
    (hrank : (supp (run F (singletonExecution n) w).placed).card = sRank) :
    let h := seed_run_intervalForested hn F w
    h.packetList.length = sRank ∧
      PacketSupportsDisjoint h.packetList ∧
      (h.packetList.map (fun p => p.k)).sum = n :=
  (seed_run_intervalForested hn F w).covering_packets hc sRank hrank

end FusionLogEn
