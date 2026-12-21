import Mathlib

/-!
# Ordered path contraction

The graph-theoretic core of the interval-maximum filtering argument.
A deleted-boundary component on a path is represented by the interval of
edges joining two vertices. The main theorem characterizes when deleting
one edge merges two components that both contain marked vertices.
-/

namespace ComposableWitnessGeometry.OrderedPathContraction

/-- Two vertices lie in the same component of the path after deleting D.
Edge i joins i to i+1. -/
def connectedByDeleted (D : Finset ℕ) (x y : ℕ) : Prop :=
  if x ≤ y then (∀ e, x ≤ e → e < y → e ∈ D)
  else (∀ e, y ≤ e → e < x → e ∈ D)

/-- The path component containing v meets the marked vertex set. -/
def componentHasMarker (D marks : Finset ℕ) (v : ℕ) : Prop :=
  ∃ m, m ∈ marks ∧ connectedByDeleted D m v

theorem connectedByDeleted_symm (D : Finset ℕ) (x y : ℕ)
    (h : connectedByDeleted D x y) : connectedByDeleted D y x := by
  by_cases hxy : x ≤ y
  · by_cases hyx : y ≤ x
    · have hEq : x = y := Nat.le_antisymm hxy hyx
      subst y
      rw [connectedByDeleted, if_pos (le_rfl : x ≤ x)]
      intro e hle hlt
      omega
    · have hforward : ∀ e, x ≤ e → e < y → e ∈ D := by
        simpa [connectedByDeleted, hxy] using h
      simpa [connectedByDeleted, hyx] using hforward
  · have hyx : y ≤ x := by omega
    have hbackward : ∀ e, y ≤ e → e < x → e ∈ D := by
      simpa [connectedByDeleted, hxy] using h
    simpa [connectedByDeleted, hyx] using hbackward

/-- For consecutive marked vertices a < b, the component immediately to
the left of the still-present edge k meets a mark exactly when it is
connected to a. -/
theorem left_component_has_marker_iff (D marks : Finset ℕ) (a b k : ℕ)
    (ha : a ∈ marks)
    (hconsecutive : ∀ m, m ∈ marks → a < m → m < b → False)
    (hak : a ≤ k) (hkb : k < b) (hkeep : k ∉ D) :
    componentHasMarker D marks k ↔ connectedByDeleted D a k := by
  constructor
  · rintro ⟨m, hm, hmk⟩
    by_cases hma : m ≤ a
    · have hmk' : ∀ e, m ≤ e → e < k → e ∈ D := by
        simpa [connectedByDeleted, le_trans hma hak] using hmk
      have htarget : ∀ e, a ≤ e → e < k → e ∈ D := by
        intro e hae hek
        exact hmk' e (le_trans hma hae) hek
      simpa [connectedByDeleted, hak] using htarget
    · have ham : a < m := by omega
      by_cases hmb : m < b
      · exact (hconsecutive m hm ham hmb).elim
      · have hbm : b ≤ m := by omega
        have hkm : k < m := lt_of_lt_of_le hkb hbm
        have hconnected : ∀ e, k ≤ e → e < m → e ∈ D := by
          simpa [connectedByDeleted, not_le_of_gt hkm] using hmk
        exact (hkeep (hconnected k (le_rfl) hkm)).elim
  · intro h
    exact ⟨a, ha, h⟩

/-- Symmetric right-side characterization for the same still-present edge. -/
theorem right_component_has_marker_iff (D marks : Finset ℕ) (a b k : ℕ)
    (hb : b ∈ marks)
    (hconsecutive : ∀ m, m ∈ marks → a < m → m < b → False)
    (hak : a ≤ k) (hkb : k < b) (hkeep : k ∉ D) :
    componentHasMarker D marks (k + 1) ↔
      connectedByDeleted D (k + 1) b := by
  have hks : k + 1 ≤ b := by omega
  constructor
  · rintro ⟨m, hm, hmk⟩
    by_cases hbm : b ≤ m
    · by_cases heq : m = k + 1
      · subst m
        have hbEq : b = k + 1 := Nat.le_antisymm hbm hks
        subst b
        rw [connectedByDeleted, if_pos (le_rfl : k + 1 ≤ k + 1)]
        intro e hle hlt
        omega
      · have hstrict : k + 1 < m := by omega
        have hmk' : ∀ e, k + 1 ≤ e → e < m → e ∈ D := by
          simpa [connectedByDeleted, not_le_of_gt hstrict] using hmk
        have htarget : ∀ e, k + 1 ≤ e → e < b → e ∈ D := by
          intro e he1 he2
          exact hmk' e he1 (lt_of_lt_of_le he2 hbm)
        simpa [connectedByDeleted, hks] using htarget
    · have hmb : m < b := by omega
      by_cases ham : a < m
      · exact (hconsecutive m hm ham hmb).elim
      · have hma : m ≤ a := by omega
        have hmk' : ∀ e, m ≤ e → e < k + 1 → e ∈ D := by
          have hmkbound : m ≤ k + 1 := le_trans hma (by omega)
          rw [connectedByDeleted, if_pos hmkbound] at hmk
          exact hmk
        have hk : m ≤ k := le_trans hma hak
        have hsucc : k < k + 1 := by omega
        exact (hkeep (hmk' k hk hsucc)).elim
  · intro h
    exact ⟨b, hb, connectedByDeleted_symm D _ _ h⟩

/-- Deleting an edge between consecutive marks is retained by the
marked-component filter exactly when it is the last undeleted edge in
that marked interval. -/
theorem retained_event_iff_last_interval_edge (D marks : Finset ℕ)
    (a b k : ℕ) (ha : a ∈ marks) (hb : b ∈ marks)
    (hconsecutive : ∀ m, m ∈ marks → a < m → m < b → False)
    (hak : a ≤ k) (hkb : k < b) (hkeep : k ∉ D) :
    (componentHasMarker D marks k ∧
      componentHasMarker D marks (k + 1)) ↔
        ∀ e, a ≤ e → e < b → e ≠ k → e ∈ D := by
  rw [left_component_has_marker_iff D marks a b k ha hconsecutive hak hkb hkeep,
    right_component_has_marker_iff D marks a b k hb hconsecutive hak hkb hkeep]
  constructor
  · rintro ⟨hleft, hright⟩ e hae heb hne
    by_cases hek : e < k
    · have hleft' : ∀ x, a ≤ x → x < k → x ∈ D := by
        simpa [connectedByDeleted, hak] using hleft
      exact hleft' e hae hek
    · have hke : k < e := by omega
      have hright' : ∀ x, k + 1 ≤ x → x < b → x ∈ D := by
        simpa [connectedByDeleted, show k + 1 ≤ b by omega] using hright
      exact hright' e (by omega) heb
  · intro h
    constructor
    · have hleft : ∀ e, a ≤ e → e < k → e ∈ D := by
        intro e hae hek
        exact h e hae (lt_trans hek hkb) (by omega)
      simpa [connectedByDeleted, hak] using hleft
    · have hright : ∀ e, k + 1 ≤ e → e < b → e ∈ D := by
        intro e he1 he2
        exact h e (le_trans (by omega) he1) he2 (by omega)
      simpa [connectedByDeleted, show k + 1 ≤ b by omega] using hright

/-- If D is exactly the set of edges deleted before the event at k, retention
is equivalent to k having the latest deletion time in its marked interval. -/
theorem retained_event_iff_time_maximum (D marks : Finset ℕ)
    (a b k : ℕ) (time : ℕ → ℕ) (ha : a ∈ marks) (hb : b ∈ marks)
    (hconsecutive : ∀ m, m ∈ marks → a < m → m < b → False)
    (hak : a ≤ k) (hkb : k < b) (hkeep : k ∉ D)
    (hbefore : ∀ e, e ∈ D ↔ time e < time k) :
    (componentHasMarker D marks k ∧
      componentHasMarker D marks (k + 1)) ↔
        ∀ e, a ≤ e → e < b → e ≠ k → time e < time k := by
  rw [retained_event_iff_last_interval_edge D marks a b k ha hb hconsecutive
    hak hkb hkeep]
  constructor
  · intro h e hae heb hne
    exact (hbefore e).mp (h e hae heb hne)
  · intro h e hae heb hne
    exact (hbefore e).mpr (h e hae heb hne)

#print axioms left_component_has_marker_iff
#print axioms right_component_has_marker_iff
#print axioms retained_event_iff_last_interval_edge
#print axioms retained_event_iff_time_maximum

end ComposableWitnessGeometry.OrderedPathContraction

