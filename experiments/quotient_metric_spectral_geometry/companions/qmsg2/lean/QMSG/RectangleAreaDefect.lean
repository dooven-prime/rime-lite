import QMSG.AreaInterval

/-! The deficit of a literal path is the span loss plus the cost of
placing its vertical steps away from their maximizing sides. -/

namespace QMSG.Heisenberg

open Letter

def stripDefect (lo hi : ℤ) (start : ℤ) : List Letter → ℤ
  | [] => 0
  | c :: w =>
      (match c with
      | yp => hi - start
      | ym => start - lo
      | _ => 0) + stripDefect lo hi (start + dx c) w

theorem stripDefect_eq (w : List Letter) (lo hi start : ℤ) :
    stripDefect lo hi start w =
      (w.count yp : ℤ) * (hi - start) + (w.count ym : ℤ) * (start - lo) - area w := by
  induction w generalizing start with
  | nil => simp [stripDefect]
  | cons c w ih =>
    cases c <;> simp [stripDefect, ih, dx, y_counts] <;> ring

theorem rectangle_defect_split (w : List Letter) (lo hi : ℤ) (hy : y w = 0) :
    (w.count xp : ℤ) * w.count yp - area w =
      ((w.count xp : ℤ) - (hi - lo)) * w.count yp + stripDefect lo hi 0 w := by
  have hcounts : (w.count yp : ℤ) = w.count ym := by rw [y_counts] at hy; omega
  rw [stripDefect_eq, ← hcounts]
  ring

theorem stripDefect_nonneg (w : List Letter) (lo hi : ℤ)
    (hstrip : ∀ u, u <+: w → lo ≤ x u ∧ x u ≤ hi) :
    0 ≤ stripDefect lo hi 0 w := by
  have h := area_le_strip w lo hi hstrip
  rw [stripDefect_eq]
  linarith

/-- Below one column's worth of deficit, the prefix span uses all right steps. -/
theorem low_defect_forces_full_span (w u v : List Letter)
    (hu : u <+: w) (hv : v <+: w)
    (hstrip : ∀ s, s <+: w → x u ≤ x s ∧ x s ≤ x v)
    (hx : 0 ≤ x w) (hy : y w = 0)
    (hδ : (w.count xp : ℤ) * w.count yp - area w < w.count yp) :
    x v - x u = w.count xp := by
  have hspan := prefix_range w u v hu hv hx
  have hsplit := rectangle_defect_split w (x u) (x v) hy
  have hnonneg := stripDefect_nonneg w (x u) (x v) hstrip
  by_contra hne
  have hgap : 0 ≤ (w.count xp : ℤ) - (x v - x u) - 1 := by omega
  have hp := mul_nonneg hgap (show 0 ≤ (w.count yp : ℤ) by positivity)
  linarith

end QMSG.Heisenberg
