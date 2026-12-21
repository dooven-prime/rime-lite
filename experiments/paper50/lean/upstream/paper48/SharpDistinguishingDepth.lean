import TwoPacketRealization

namespace HistoryContextAlgebra

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

/-- A pair of actual histories of the same rank-two log forces the lower
bound for every right separator. -/
theorem sharp_depth_witness (F : Finset (ZMod n)) (hn : 3 ≤ n) :
    ∃ x y : Word, ¬ LogCompatible (summarize F x) (summarize F y) ∧
      (∀ w : Word, RightSeparates F x y w → sharpDepth n ≤ w.length) := by
  obtain ⟨a, b, hab, hcost⟩ := exists_sharp_two_packet hn
  obtain ⟨x, hx, hlx⟩ := reachable_twoPlacedMap F a b hab hn
  obtain ⟨y, hy, hly⟩ := reachable_twoPlacedMap F b a hab.symm hn
  have h10 := (zero_ne_one_of_ring_size (n := n) (by omega)).symm
  refine ⟨x, y, ?_, ?_⟩
  · rintro ⟨_, h | ⟨h, _⟩⟩
    · have h0 := congrFun ((hx.symm.trans h).trans hy) 0
      exact hab (by simpa [twoPlacedMap] using h0)
    · have h01 := h 0 1
      rw [hx] at h01
      exact hab (by simpa [twoPlacedMap, h10] using h01)
  · intro w hw
    by_contra! hsmall
    apply hw
    rw [short_actual_suffix_nil F x a b (by omega) hx w (by rwa [hcost]),
      short_actual_suffix_nil F y b a (by omega) hy w (by rwa [firstFusionCost_comm, hcost]),
      hlx, hly]

def UniversalRightBudget (F : Finset (ZMod n)) (b : ℕ) : Prop :=
  ∀ x y : Word, ¬ LogCompatible (summarize F x) (summarize F y) →
    ∃ v : Word, v.length ≤ b ∧ RightSeparates F x y v

def UniversalTwoSidedBudget (F : Finset (ZMod n)) (b : ℕ) : Prop :=
  ∀ x y : Word, ¬ LogCompatible (summarize F x) (summarize F y) →
    ∃ u v : Word, u.length + v.length ≤ b ∧ TwoSidedSeparates F x y u v

/-- This is an exact least-budget statement on the generated summaries,
not just a uniform upper bound on a preselected probe family. -/
theorem sharp_right_depth (F : Finset (ZMod n)) (hn : 3 ≤ n) (b : ℕ) :
    UniversalRightBudget F b ↔ sharpDepth n ≤ b := by
  constructor
  · intro hu
    obtain ⟨x, y, hxy, hl⟩ := sharp_depth_witness F hn
    obtain ⟨w, hw, hs⟩ := hu x y hxy
    exact (hl w hs).trans hw
  · intro hb x y h
    obtain ⟨w, hw, hs⟩ := sharp_log_separating_suffix F x y hn h
    exact ⟨w, hw.trans hb, hs⟩

theorem sharp_twoSided_depth (F : Finset (ZMod n)) (hn : 3 ≤ n) (b : ℕ) :
    UniversalTwoSidedBudget F b ↔ sharpDepth n ≤ b := by
  rw [← sharp_right_depth F hn b]
  constructor
  · intro h x y hxy
    exact (budget_prefix_elimination F x y b (by omega)).mp (h x y hxy)
  · intro h x y hxy
    exact (budget_prefix_elimination F x y b (by omega)).mpr (h x y hxy)

end HistoryContextAlgebra
