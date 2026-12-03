import QMSG.FiniteAreaLift

/-! The actual integer lift can be used without a shortest-lift or
no-wrapping assumption: a shorter word with the same *integer*
endpoint would also shorten the finite word. -/

namespace QMSG.Heisenberg

open Letter

theorem counts_xy {w : List Letter} {a b u v : ℕ} (hc : HasCounts a b u v w) :
    x w = a ∧ y w = b := by
  obtain ⟨hp, hn, hq, hm⟩ := hc
  constructor
  · rw [x_counts, hp, hn]; push_cast; ring
  · rw [y_counts, hq, hm]; push_cast; ring

private theorem geodesic_excludes_smaller_band (m : ℕ) [NeZero m]
    (w : List Letter) (hgeo : w.length = (finiteAlphabet m).wordLength (finiteValue m w))
    (a b p q : ℕ) (hx : x w = a) (hy : y w = b)
    (hlen : a + b + 2 * (p + q) < w.length) :
    ((a + p : ℕ) : ℤ) * (b + q : ℕ) < max (area w) ((a : ℤ) * b - area w) := by
  by_contra! h
  obtain ⟨t, ht, ha⟩ := (fixed_counts_area_iff a b p q (area w)).mpr (by
    obtain ⟨hu, hv⟩ := max_le_iff.mp h
    push_cast at hu hv
    exact ⟨by linarith, hu⟩)
  obtain ⟨htx, hty⟩ := counts_xy ht
  have hsame : finiteValue m t = finiteValue m w := by
    simp only [finiteValue_coordinates, htx, hty, hx, hy, ha]
  have hle := (finiteAlphabet m).wordLength_le hsame
  rw [← hgeo] at hle
  have htlen := fixed_counts_length ht
  omega

/-- Shortestness makes both deletion tests fail. Here u and v count
the west and south steps of a lift already oriented to a,b >= 0. -/
theorem geodesic_double_reverse_low_defect (m : ℕ) [NeZero m] (w : List Letter)
    (hgeo : w.length = (finiteAlphabet m).wordLength (finiteValue m w))
    {a b u v : ℕ} (hc : HasCounts a b u v w) (hu : 0 < u) (hv : 0 < v) :
    let I := (a + u : ℤ)
    let J := (b + v : ℤ)
    let C := max (area w) ((a : ℤ) * b - area w)
    0 ≤ I * J - C ∧ I * J - C < I ∧ I * J - C < J := by
  obtain ⟨hx, hy⟩ := counts_xy hc
  have hlen := fixed_counts_length hc
  have hwest := geodesic_excludes_smaller_band m w hgeo a b (u - 1) v hx hy (by omega)
  have hsouth := geodesic_excludes_smaller_band m w hgeo a b u (v - 1) hx hy (by omega)
  push_cast [Nat.cast_sub (by omega : 1 ≤ u), Nat.cast_sub (by omega : 1 ≤ v)] at hwest hsouth
  obtain ⟨hlo, hhi⟩ := fixed_counts_bounds hc
  have hcmax : max (area w) ((a : ℤ) * b - area w) ≤ (a + u : ℤ) * (b + v : ℤ) :=
    max_le hhi (by linarith)
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Reversal changes area from A to ab-A without changing the endpoint.
After choosing the positive orientation, west then south closes with
no further area shift. This need not be a central geodesic. -/
def geodesicCornerClosure (a b : ℕ) (w : List Letter) : List Letter :=
  (if (a : ℤ) * b - area w ≤ area w then w else w.reverse) ++
    List.replicate a xm ++ List.replicate b ym

theorem geodesicCornerClosure_spec {a b u v : ℕ} {w : List Letter}
    (hc : HasCounts a b u v w) :
    HasCounts 0 0 (a + u) (b + v) (geodesicCornerClosure a b w) ∧
      area (geodesicCornerClosure a b w) = max (area w) ((a : ℤ) * b - area w) := by
  obtain ⟨hx, hy⟩ := counts_xy hc
  unfold geodesicCornerClosure
  split_ifs with h
  · constructor
    · obtain ⟨hp, hn, hq, hm⟩ := hc
      simp [HasCounts, List.count_append, List.count_replicate, hp, hn, hq, hm, Nat.add_comm]
    · rw [max_eq_left h]
      simp [area_append, area_replicate, x_replicate, y_replicate, hx, dx, dy]
  · have hr : HasCounts a b u v w.reverse := by simpa [HasCounts] using hc
    obtain ⟨hrx, _⟩ := counts_xy hr
    constructor
    · obtain ⟨hp, hn, hq, hm⟩ := hc
      simp [HasCounts, List.count_append, List.count_replicate, hp, hn, hq, hm, Nat.add_comm]
    · rw [max_eq_right (by omega)]
      simp [area_append, area_replicate, x_replicate, y_replicate, hrx, area_reverse, hx, hy, dx, dy]

theorem geodesic_defect_dichotomy (m : ℕ) [NeZero m] (w : List Letter)
    (hgeo : w.length = (finiteAlphabet m).wordLength (finiteValue m w))
    {a b u v : ℕ} (hc : HasCounts a b u v w) :
    (u = 0 ∨ v = 0) ∨
      let W := geodesicCornerClosure a b w
      let I := (a + u : ℤ)
      let J := (b + v : ℤ)
      0 < u ∧ 0 < v ∧ HasCounts 0 0 (a + u) (b + v) W ∧
        0 ≤ I * J - area W ∧ I * J - area W < I ∧ I * J - area W < J := by
  by_cases h : u = 0 ∨ v = 0
  · exact Or.inl h
  · apply Or.inr
    obtain ⟨hcounts, harea⟩ := geodesicCornerClosure_spec hc
    dsimp only
    rw [harea]
    exact ⟨by omega, by omega, hcounts,
      geodesic_double_reverse_low_defect m w hgeo hc (by omega) (by omega)⟩

end QMSG.Heisenberg
