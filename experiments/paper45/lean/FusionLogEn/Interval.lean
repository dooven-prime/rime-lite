import FusionLogEn.GreedyStage

/-! # Cyclic intervals on `ZMod n`

`cyclicInterval a k = {a, a+1, …, a+(k-1)}`. Adjacent intervals fuse by concatenation.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains

variable {n : ℕ} [NeZero n]

/-- The cyclic interval of length `k` starting at `a`. -/
def cyclicInterval (a : ZMod n) (k : ℕ) : Finset (ZMod n) :=
  (Finset.range k).image fun i : ℕ => a + (i : ZMod n)

theorem mem_cyclicInterval {a : ZMod n} {k : ℕ} {x : ZMod n} :
    x ∈ cyclicInterval a k ↔ ∃ i < k, x = a + (i : ZMod n) := by
  simp [cyclicInterval, eq_comm]

theorem self_mem_cyclicInterval (a : ZMod n) {k : ℕ} (hk : 0 < k) :
    a ∈ cyclicInterval a k := by
  refine (mem_cyclicInterval).2 ⟨0, hk, ?_⟩
  simp

theorem cyclicInterval_one (a : ZMod n) :
    cyclicInterval a 1 = {a} := by
  ext x
  simp [mem_cyclicInterval, Finset.mem_singleton]

theorem cyclicInterval_card (a : ZMod n) {k : ℕ} (hk : k ≤ n) :
    (cyclicInterval a k).card = k := by
  classical
  have hinj : Set.InjOn (fun i : ℕ => a + (i : ZMod n)) (Finset.range k) := by
    intro i hi j hj hij
    have hi' : i < k := Finset.mem_range.mp hi
    have hj' : j < k := Finset.mem_range.mp hj
    have hcast : (i : ZMod n) = (j : ZMod n) := add_left_cancel hij
    have := congrArg ZMod.val hcast
    rwa [ZMod.val_natCast_of_lt (lt_of_lt_of_le hi' hk),
      ZMod.val_natCast_of_lt (lt_of_lt_of_le hj' hk)] at this
  rw [cyclicInterval, Finset.card_image_of_injOn hinj, Finset.card_range]

theorem cyclicInterval_union (a : ZMod n) (k m : ℕ) :
    cyclicInterval a k ∪ cyclicInterval (a + (k : ZMod n)) m =
      cyclicInterval a (k + m) := by
  ext x
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · rcases (mem_cyclicInterval).1 h with ⟨i, hi, rfl⟩
      exact (mem_cyclicInterval).2 ⟨i, by omega, rfl⟩
    · rcases (mem_cyclicInterval).1 h with ⟨j, hj, rfl⟩
      refine (mem_cyclicInterval).2 ⟨k + j, by omega, ?_⟩
      push_cast; ring
  · intro hx
    rcases (mem_cyclicInterval).1 hx with ⟨i, hi, rfl⟩
    by_cases hik : i < k
    · exact Finset.mem_union.2 (Or.inl ((mem_cyclicInterval).2 ⟨i, hik, rfl⟩))
    · obtain ⟨j, rfl⟩ : ∃ j, i = k + j := ⟨i - k, by omega⟩
      have hj : j < m := by omega
      refine Finset.mem_union.2 (Or.inr ((mem_cyclicInterval).2 ⟨j, hj, ?_⟩))
      push_cast; ring

/-- Left parent at port `u`, right parent at `u+k`, holes strictly between. -/
def AdjacentPorts (s : Placement n (Finset (ZMod n)))
    (U V : Finset (ZMod n)) (u : ZMod n) (k : ℕ) : Prop :=
  0 < k ∧ k < n ∧
  s u = some U ∧
  s (u + (k : ZMod n)) = some V ∧
  (∀ i : ℕ, 1 ≤ i → i < k → s (u + (i : ZMod n)) = none)

/-- Rotating so the right parent lands at port 1 yields a `RideInv` state. -/
theorem AdjacentPorts.rideInv_after_rotate
    {s : Placement n (Finset (ZMod n))} {U V : Finset (ZMod n)}
    {u : ZMod n} {k : ℕ} (h : AdjacentPorts s U V u k) :
    RideInv (rotate (1 - (u + (k : ZMod n))) s) U V k := by
  obtain ⟨hk0, hkn, hU, hV, hholes⟩ := h
  set v : ZMod n := u + (k : ZMod n)
  set j : ZMod n := 1 - v
  have hvj : (1 : ZMod n) - j = v := sub_sub_cancel _ _
  have hp1 : rotate j s 1 = some V := by
    have : rotate j s 1 = s v := by simp [rotate, hvj]
    rw [this, show v = u + (k : ZMod n) from rfl, hV]
  have hu : (1 : ZMod n) - (k : ZMod n) - j = u := by
    dsimp [j, v]; ring
  have hpU : rotate j s (1 - (k : ZMod n)) = some U := by
    have : rotate j s (1 - (k : ZMod n)) = s u := by
      simp only [rotate]; exact congrArg s hu
    rwa [this]
  refine ⟨hk0, hkn, hp1, hpU, ?_⟩
  intro i hi hik
  have hidx : (1 : ZMod n) - (k : ZMod n) + (i : ZMod n) - j =
      u + (i : ZMod n) := by
    dsimp [j, v]; ring
  have : rotate j s (1 - (k : ZMod n) + (i : ZMod n)) =
      s (u + (i : ZMod n)) := by
    simp only [rotate]; exact congrArg s hidx
  rw [this]
  exact hholes i hi hik


/-- Predecessor of the start lies outside a proper cyclic interval. -/
theorem pred_not_mem_cyclicInterval (a : ZMod n) {k : ℕ} (hkn : k < n) :
    a - 1 ∉ cyclicInterval a k := by
  intro h
  rcases (mem_cyclicInterval).1 h with ⟨j, hj, heq⟩
  have : (j : ZMod n) = -1 := by
    have h' := congrArg (fun x => x - a) heq
    exact Eq.symm (by simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using h')
  have hrep : (-(1 : ZMod n) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, ZMod.natCast_self]
    abel
  have hjlt : j < n := lt_trans hj hkn
  have hjval : j = n - 1 := by
    have valj := congrArg ZMod.val this
    rw [ZMod.val_natCast_of_lt hjlt, hrep, ZMod.val_natCast_of_lt (by omega)] at valj
    exact valj
  omega

/-- Equal proper cyclic intervals of equal length share a start. -/
theorem cyclicInterval_start_unique {a b : ZMod n} {k : ℕ}
    (hk0 : 0 < k) (hkn : k < n)
    (h : cyclicInterval a k = cyclicInterval b k) : a = b := by
  have ha : a ∈ cyclicInterval b k := by rw [← h]; exact self_mem_cyclicInterval a hk0
  rcases (mem_cyclicInterval).1 ha with ⟨i, hi, hia⟩
  by_cases hi0 : i = 0
  · subst hi0
    simpa using hia
  · have hmem : a - 1 ∈ cyclicInterval a k := by
      obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      have hrep : a - 1 = b + (i' : ZMod n) := by
        rw [hia]; push_cast; ring
      have : a - 1 ∈ cyclicInterval b k :=
        (mem_cyclicInterval).2 ⟨i', by omega, hrep⟩
      rwa [← h] at this
    exact (pred_not_mem_cyclicInterval a hkn hmem).elim

/-- Length of a cyclic interval is recovered from its cardinality. -/
theorem cyclicInterval_eq_card {a b : ZMod n} {k m : ℕ}
    (hk : k ≤ n) (hm : m ≤ n)
    (h : cyclicInterval a k = cyclicInterval b m) : k = m := by
  have := congrArg Finset.card h
  rwa [cyclicInterval_card a hk, cyclicInterval_card b hm] at this


/-- Adjacent cyclic intervals with combined length `≤ n` are disjoint. -/
theorem cyclicInterval_adjacent_disjoint (a : ZMod n) {k m : ℕ}
    (hsum : k + m ≤ n) :
    Disjoint (cyclicInterval a k) (cyclicInterval (a + (k : ZMod n)) m) := by
  rw [Finset.disjoint_iff_ne]
  intro x hxU y hxV
  rcases (mem_cyclicInterval).1 hxU with ⟨i, hi, rfl⟩
  rcases (mem_cyclicInterval).1 hxV with ⟨j, hj, rfl⟩
  intro hxy
  have : (i : ZMod n) = (k : ZMod n) + (j : ZMod n) := by
    have hxy' : a + (i : ZMod n) = a + (k : ZMod n) + (j : ZMod n) := hxy
    linear_combination hxy'
  have hival : i < n := lt_of_lt_of_le hi (Nat.le_trans (Nat.le_add_right k m) hsum)
  have hkjlt : k + j < n := by omega
  have : i = k + j := by
    have val := congrArg ZMod.val this
    rwa [ZMod.val_natCast_of_lt hival, ← Nat.cast_add, ZMod.val_natCast_of_lt hkjlt] at val
  omega

end FusionLogEn
