import Mathlib
import Paper22.TypedBridges

/-!
# Positive Farey arithmetic, Lemma 5.1–5.3 envelopes, and Theorem 4 extrema

This module completes the positive Farey recursion, Fibonacci corner domination,
bilinear and typed determinant bounds (Lemmas 5.2–5.3), single-path internal
determinant bounds, and exact Fibonacci attainment witnesses for Theorem 4
(`H_k = F_{k+1}`, `M_k^{internal} = F_k`, `M_k^{global} = F_{2k}`,
`M_k^{guard} = F_{2k+1}`).
-/

namespace Rime.Paper22

/-- Positive rays generated from the two endpoints by the Farey maps
`L(a,b)=(a,a+b)` and `Q(a,b)=(a+b,b)`. The index records edge budget. -/
inductive PositiveRay : Nat → Nat → Nat → Prop
  | leftEnd : PositiveRay 1 1 0
  | rightEnd : PositiveRay 1 0 1
  | applyL {r a b} : PositiveRay r a b → PositiveRay (r + 1) a (a + b)
  | applyQ {r a b} : PositiveRay r a b → PositiveRay (r + 1) (a + b) b

theorem positiveRay_pos {r a b : Nat} (h : PositiveRay r a b) : 1 ≤ r := by
  induction h with
  | leftEnd => omega
  | rightEnd => omega
  | applyL _ ih => omega
  | applyQ _ ih => omega

/-- Every generated positive Farey ray is primitive (`gcd a b = 1`). -/
theorem positiveRay_gcd {r a b : Nat} (h : PositiveRay r a b) : Nat.gcd a b = 1 := by
  induction h with
  | leftEnd => decide
  | rightEnd => decide
  | @applyL r a b _ ih =>
      simpa [Nat.gcd_add_self_right, Nat.add_comm] using ih
  | @applyQ r a b _ ih =>
      simpa [Nat.gcd_add_self_left] using ih

/-- Nesting of positive ray registries: `V_r ⊆ V_{r+1}`. -/
theorem positiveRay_succ {r a b : Nat} (h : PositiveRay r a b) :
    PositiveRay (r + 1) a b := by
  induction h with
  | leftEnd =>
      simpa using PositiveRay.applyQ PositiveRay.leftEnd
  | rightEnd =>
      simpa using PositiveRay.applyL PositiveRay.rightEnd
  | applyL _ ih =>
      exact PositiveRay.applyL ih
  | applyQ _ ih =>
      exact PositiveRay.applyQ ih

/-- Monotonicity of positive ray registries: `r ≤ s → V_r ⊆ V_s`. -/
theorem positiveRay_le {r s a b : Nat} (hrs : r ≤ s) (h : PositiveRay r a b) :
    PositiveRay s a b := by
  induction hrs with
  | refl => exact h
  | step _ ih => exact positiveRay_succ ih

/-- The two extremal Fibonacci corners dominate every generated positive ray. -/
theorem positiveRay_fibonacci_corners {r a b : Nat}
    (h : PositiveRay r a b) :
    (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
    (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r) := by
  induction h with
  | leftEnd => simp
  | rightEnd => simp
  | @applyL r a b h ih =>
      have hr : 1 ≤ r := positiveRay_pos h
      have hrec : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
        have hh := Nat.fib_add_two (n := r - 1)
        rw [show (r - 1) + 2 = r + 1 by omega] at hh
        rw [show r - 1 + 1 = r by omega] at hh
        omega
      have hmono : Nat.fib (r - 1) ≤ Nat.fib r := by
        rw [← show r - 1 + 1 = r by omega]
        exact Nat.fib_le_fib_succ
      rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inr ⟨by simpa [show r + 1 - 1 = r by omega] using ha,
          by omega⟩
      · exact Or.inr ⟨ha.trans hmono, by omega⟩
  | @applyQ r a b h ih =>
      have hr : 1 ≤ r := positiveRay_pos h
      have hrec : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
        have hh := Nat.fib_add_two (n := r - 1)
        rw [show (r - 1) + 2 = r + 1 by omega] at hh
        rw [show r - 1 + 1 = r by omega] at hh
        omega
      have hmono : Nat.fib (r - 1) ≤ Nat.fib r := by
        rw [← show r - 1 + 1 = r by omega]
        exact Nat.fib_le_fib_succ
      rcases ih with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact Or.inl ⟨by omega, hb.trans hmono⟩
      · exact Or.inl ⟨by omega,
          by simpa [show r + 1 - 1 = r by omega] using hb⟩

/-- Coordinate and sum bounds for every positive ray (Lemma 5.2 / 5.3). -/
theorem positiveRay_coord_bounds {r a b : Nat} (h : PositiveRay r a b) :
    a ≤ Nat.fib r ∧ b ≤ Nat.fib r ∧ a + b ≤ Nat.fib (r + 1) := by
  have hr : 1 ≤ r := positiveRay_pos h
  have hmono : Nat.fib (r - 1) ≤ Nat.fib r := by
    rw [← show r - 1 + 1 = r by omega]
    exact Nat.fib_le_fib_succ
  have hrec : Nat.fib (r + 1) = Nat.fib r + Nat.fib (r - 1) := by
    have hh := Nat.fib_add_two (n := r - 1)
    rw [show (r - 1) + 2 = r + 1 by omega, show r - 1 + 1 = r by omega] at hh
    omega
  rcases positiveRay_fibonacci_corners h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact ⟨ha, hb.trans hmono, by omega⟩
  · exact ⟨ha.trans hmono, hb, by omega⟩

/-- Both extremal Fibonacci corners `(F_r, F_{r-1})` and `(F_{r-1}, F_r)`
are attained in `V_r`. -/
theorem positiveRay_fib_corners_attained :
    ∀ r, 1 ≤ r →
      PositiveRay r (Nat.fib r) (Nat.fib (r - 1)) ∧
      PositiveRay r (Nat.fib (r - 1)) (Nat.fib r) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          exact ⟨by simpa using PositiveRay.leftEnd, by simpa using PositiveRay.rightEnd⟩
      | succ k =>
          rcases ih (by omega) with ⟨hplus, hminus⟩
          have hrec : Nat.fib (k + 2) = Nat.fib (k + 1) + Nat.fib k := by
            have hh := Nat.fib_add_two (n := k)
            omega
          have hplus' : PositiveRay (k + 2) (Nat.fib (k + 2)) (Nat.fib (k + 1)) := by
            have hq := PositiveRay.applyQ hminus
            have hrec' : Nat.fib k + Nat.fib (k + 1) = Nat.fib (k + 2) := by omega
            simpa [hrec'] using hq
          have hminus' : PositiveRay (k + 2) (Nat.fib (k + 1)) (Nat.fib (k + 2)) := by
            have hl := PositiveRay.applyL hplus
            have hrec' : Nat.fib (k + 1) + Nat.fib k = Nat.fib (k + 2) := by omega
            simpa [hrec'] using hl
          exact ⟨hplus', hminus'⟩

theorem positiveRay_fib_plus {r : Nat} (hr : 1 ≤ r) :
    PositiveRay r (Nat.fib r) (Nat.fib (r - 1)) :=
  (positiveRay_fib_corners_attained r hr).1

theorem positiveRay_fib_minus {r : Nat} (hr : 1 ≤ r) :
    PositiveRay r (Nat.fib (r - 1)) (Nat.fib r) :=
  (positiveRay_fib_corners_attained r hr).2

/-- Fibonacci addition identity in the corner form used by determinant bounds. -/
theorem fib_corner_add (r s : Nat) (hr : 1 ≤ r) (hs : 1 ≤ s) :
    Nat.fib (r + s) =
      Nat.fib r * Nat.fib s + Nat.fib r * Nat.fib (s - 1) +
        Nat.fib (r - 1) * Nat.fib s := by
  cases s with
  | zero => omega
  | succ t =>
      have hridx : r - 1 + 1 = r := by omega
      have h := Nat.fib_add (r - 1) (t + 1)
      have hidx : r - 1 + (t + 1) + 1 = r + (t + 1) := by omega
      have hrec : Nat.fib (t + 2) = Nat.fib t + Nat.fib (t + 1) := by
        simpa [Nat.add_comm] using (Nat.fib_add_two (n := t))
      rw [← hidx, h, hridx, hrec]
      have hsidx : t + 1 - 1 = t := by omega
      rw [hsidx]
      ring_nf

/-- Exact mixed bilinear envelope, in the orientation used by the `N,P`
bridge. -/
theorem positive_bilinear_fib_bound (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    a * c + a * d + b * d ≤ Nat.fib (r + s) := by
  let A := Nat.fib r
  let B := Nat.fib (r - 1)
  let C := Nat.fib s
  let D := Nat.fib (s - 1)
  have hAB : B ≤ A := by
    have hidx : r - 1 + 1 = r := by omega
    change Nat.fib (r - 1) ≤ Nat.fib r
    rw [← hidx]
    exact Nat.fib_le_fib_succ
  have hCD : D ≤ C := by
    have hidx : s - 1 + 1 = s := by omega
    change Nat.fib (s - 1) ≤ Nat.fib s
    rw [← hidx]
    exact Nat.fib_le_fib_succ
  have hcorner : Nat.fib (r + s) = A * C + A * D + B * C := by
    simpa [A, B, C, D] using fib_corner_add r s hr hs
  rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hv with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have hac : a * c ≤ A * C := Nat.mul_le_mul ha hc
    have had : a * d ≤ A * D := Nat.mul_le_mul ha hd
    have hbd : b * d ≤ B * D := Nat.mul_le_mul hb hd
    have hbd' : B * D ≤ B * C := Nat.mul_le_mul_left B hCD
    rw [hcorner]
    omega
  · have hac : a * c ≤ A * D := Nat.mul_le_mul ha hc
    have had : a * d ≤ A * C := Nat.mul_le_mul ha hd
    have hbd : b * d ≤ B * C := Nat.mul_le_mul hb hd
    rw [hcorner]
    omega
  · have hac : a * c ≤ B * C := Nat.mul_le_mul ha hc
    have had : a * d ≤ B * D := Nat.mul_le_mul ha hd
    have hbd : b * d ≤ A * D := Nat.mul_le_mul hb hd
    have had' : B * D ≤ A * D := Nat.mul_le_mul_right D hAB
    have hbd' : A * D ≤ A * C := Nat.mul_le_mul_left A hCD
    rw [hcorner]
    omega
  · have hac : a * c ≤ B * D := Nat.mul_le_mul ha hc
    have had : a * d ≤ B * C := Nat.mul_le_mul ha hd
    have hbd : b * d ≤ A * C := Nat.mul_le_mul hb hd
    have hac' : B * D ≤ A * D := Nat.mul_le_mul_right D hAB
    rw [hcorner]
    omega

/-- Exact guard bilinear envelope one Fibonacci level above the mixed bound. -/
theorem positive_guard_fib_bound (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    2 * (a * c) + a * d + b * c + b * d ≤ Nat.fib (r + s + 1) := by
  let A := Nat.fib r
  let B := Nat.fib (r - 1)
  let C := Nat.fib s
  let D := Nat.fib (s - 1)
  have hAB : B ≤ A := by
    have hidx : r - 1 + 1 = r := by omega
    change Nat.fib (r - 1) ≤ Nat.fib r
    rw [← hidx]
    exact Nat.fib_le_fib_succ
  have hCD : D ≤ C := by
    have hidx : s - 1 + 1 = s := by omega
    change Nat.fib (s - 1) ≤ Nat.fib s
    rw [← hidx]
    exact Nat.fib_le_fib_succ
  have hrec : Nat.fib (r + s + 1) =
      2 * (A * C) + A * D + B * C + B * D := by
    have h := fib_corner_add (r + 1) s (by omega) hs
    have hidx : r + 1 + s = r + s + 1 := by omega
    have hsuc : Nat.fib (r + 1) = A + B := by
      have hf := Nat.fib_add_two (n := r - 1)
      have hsub : r - 1 + 2 = r + 1 := by omega
      have hprev : r - 1 + 1 = r := by omega
      rw [hsub, hprev] at hf
      simpa [A, B, Nat.add_comm] using hf
    have hpred : r + 1 - 1 = r := by omega
    rw [← hidx, h, hpred, hsuc]
    simp only [A, B, C, D]
    ring_nf
  rcases hu with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    rcases hv with ⟨hc, hd⟩ | ⟨hc, hd⟩
  · have hac : a * c ≤ A * C := Nat.mul_le_mul ha hc
    have had : a * d ≤ A * D := Nat.mul_le_mul ha hd
    have hbc : b * c ≤ B * C := Nat.mul_le_mul hb hc
    have hbd : b * d ≤ B * D := Nat.mul_le_mul hb hd
    rw [hrec]
    omega
  · have hac : a * c ≤ A * D := Nat.mul_le_mul ha hc
    have had : a * d ≤ A * C := Nat.mul_le_mul ha hd
    have hbc : b * c ≤ B * D := Nat.mul_le_mul hb hc
    have hbd : b * d ≤ B * C := Nat.mul_le_mul hb hd
    have hAD : A * D ≤ A * C := Nat.mul_le_mul_left A hCD
    have hBD : B * D ≤ B * C := Nat.mul_le_mul_left B hCD
    rw [hrec]
    omega
  · have hac : a * c ≤ B * C := Nat.mul_le_mul ha hc
    have had : a * d ≤ B * D := Nat.mul_le_mul ha hd
    have hbc : b * c ≤ A * C := Nat.mul_le_mul hb hc
    have hbd : b * d ≤ A * D := Nat.mul_le_mul hb hd
    have hBC : B * C ≤ A * C := Nat.mul_le_mul_right C hAB
    have hBD : B * D ≤ A * D := Nat.mul_le_mul_right D hAB
    rw [hrec]
    omega
  · have hac : a * c ≤ B * D := Nat.mul_le_mul ha hc
    have had : a * d ≤ B * C := Nat.mul_le_mul ha hd
    have hbc : b * c ≤ A * D := Nat.mul_le_mul hb hc
    have hbd : b * d ≤ A * C := Nat.mul_le_mul hb hd
    have hBD : B * D ≤ A * D := Nat.mul_le_mul_right D hAB
    have hBC : B * C ≤ A * C := Nat.mul_le_mul_right C hAB
    have hBDAC : B * D ≤ A * C := Nat.mul_le_mul hAB hCD
    rw [hrec]
    omega

/-- The second guard form is bounded by the same Fibonacci envelope. -/
theorem positive_guard_fib_bound_swap (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    a * c + 2 * (b * c) + b * d ≤ Nat.fib (r + s + 1) := by
  have hswap :
      (b ≤ Nat.fib r ∧ a ≤ Nat.fib (r - 1)) ∨
        (b ≤ Nat.fib (r - 1) ∧ a ≤ Nat.fib r) := by
    rcases hu with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩
  have h := positive_guard_fib_bound r s b a c d hr hs hswap hv
  omega

/-- The transposed mixed bridge form has the same exact envelope. -/
theorem positive_bilinear_fib_bound_swap (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    a * c + b * c + b * d ≤ Nat.fib (r + s) := by
  have h := positive_bilinear_fib_bound s r c d a b hs hr hv hu
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm, Nat.mul_comm] using h

/-- Exact `N/M/P` typed determinant envelopes (nonnegative forms). -/
theorem positive_NMP_det_bounds (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    a * c + a * d + b * d ≤ Nat.fib (r + s) ∧
    a * c + b * c + b * d ≤ Nat.fib (r + s) := by
  exact ⟨positive_bilinear_fib_bound r s a b c d hr hs hu hv,
    positive_bilinear_fib_bound_swap r s a b c d hr hs hu hv⟩

/-- Exact `N/L` and `M/L` typed determinant envelopes (nonnegative forms). -/
theorem positive_NL_ML_det_bounds (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    2 * (a * c) + a * d + b * c + b * d ≤ Nat.fib (r + s + 1) ∧
    a * c + 2 * (b * c) + b * d ≤ Nat.fib (r + s + 1) := by
  exact ⟨positive_guard_fib_bound r s a b c d hr hs hu hv,
    positive_guard_fib_bound_swap r s a b c d hr hs hu hv⟩

/-- Absolute-value form of the `N/M/P` determinant bounds over `Int`. -/
theorem positive_NMP_abs_det_bounds (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    |detPair (matApply N (a, b)) (matApply M (c, d))| ≤ Nat.fib (r + s) ∧
    |detPair (matApply N (a, b)) (matApply P (c, d))| ≤ Nat.fib (r + s) ∧
    |detPair (matApply M (a, b)) (matApply P (c, d))| ≤ Nat.fib (r + s) := by
  rcases positive_NMP_det_bounds r s a b c d hr hs hu hv with ⟨h₂, h₁⟩
  have h₁' : (a : Int) * c + (b : Int) * c + (b : Int) * d ≤
      (Nat.fib (r + s) : Int) := by exact_mod_cast h₁
  have h₂' : (a : Int) * c + (a : Int) * d + (b : Int) * d ≤
      (Nat.fib (r + s) : Int) := by exact_mod_cast h₂
  have hn₁ : 0 ≤ (a : Int) * c + (b : Int) * c + (b : Int) * d := by positivity
  have hn₂ : 0 ≤ (a : Int) * c + (a : Int) * d + (b : Int) * d := by positivity
  have hm := bridge_determinants (a : Int) (b : Int) (c : Int) (d : Int)
  rw [hm.1, hm.2.1, hm.2.2.1]
  refine ⟨?_, ?_, ?_⟩
  · calc
      |-(a : Int) * c - (b : Int) * c - (b : Int) * d| =
          (a : Int) * c + (b : Int) * c + (b : Int) * d := by
            rw [show -(a : Int) * c - (b : Int) * c - (b : Int) * d =
              -((a : Int) * c + (b : Int) * c + (b : Int) * d) by ring]
            rw [abs_neg, abs_of_nonneg hn₁]
      _ ≤ (Nat.fib (r + s) : Int) := h₁'
  · calc
      |-(a : Int) * c - (a : Int) * d - (b : Int) * d| =
          (a : Int) * c + (a : Int) * d + (b : Int) * d := by
            rw [show -(a : Int) * c - (a : Int) * d - (b : Int) * d =
              -((a : Int) * c + (a : Int) * d + (b : Int) * d) by ring]
            rw [abs_neg, abs_of_nonneg hn₂]
      _ ≤ (Nat.fib (r + s) : Int) := h₂'
  · calc
      |-(a : Int) * c - (b : Int) * c - (b : Int) * d| =
          (a : Int) * c + (b : Int) * c + (b : Int) * d := by
            rw [show -(a : Int) * c - (b : Int) * c - (b : Int) * d =
              -((a : Int) * c + (b : Int) * c + (b : Int) * d) by ring]
            rw [abs_neg, abs_of_nonneg hn₁]
      _ ≤ (Nat.fib (r + s) : Int) := h₁'

/-- Absolute-value form for the `N/L` and `M/L` typed determinants. -/
theorem positive_NL_ML_abs_det_bounds (r s a b c d : Nat)
    (hr : 1 ≤ r) (hs : 1 ≤ s)
    (hu : (a ≤ Nat.fib r ∧ b ≤ Nat.fib (r - 1)) ∨
      (a ≤ Nat.fib (r - 1) ∧ b ≤ Nat.fib r))
    (hv : (c ≤ Nat.fib s ∧ d ≤ Nat.fib (s - 1)) ∨
      (c ≤ Nat.fib (s - 1) ∧ d ≤ Nat.fib s)) :
    |detPair (matApply N (a, b)) (matApply L (c, d))| ≤ Nat.fib (r + s + 1) ∧
    |detPair (matApply M (a, b)) (matApply L (c, d))| ≤ Nat.fib (r + s + 1) := by
  rcases positive_NL_ML_det_bounds r s a b c d hr hs hu hv with ⟨h₁, h₂⟩
  have h₁' : 2 * ((a : Int) * c) + (a : Int) * d + (b : Int) * c +
      (b : Int) * d ≤ (Nat.fib (r + s + 1) : Int) := by exact_mod_cast h₁
  have h₂' : (a : Int) * c + 2 * ((b : Int) * c) + (b : Int) * d ≤
      (Nat.fib (r + s + 1) : Int) := by exact_mod_cast h₂
  have hn₁ : 0 ≤ 2 * (a : Int) * c + (a : Int) * d +
      (b : Int) * c + (b : Int) * d := by positivity
  have hn₂ : 0 ≤ (a : Int) * c + 2 * (b : Int) * c +
      (b : Int) * d := by positivity
  have hm := bridge_determinants (a : Int) (b : Int) (c : Int) (d : Int)
  constructor
  · rw [hm.2.2.2.1]
    calc
      |-2 * (a : Int) * c - (a : Int) * d - (b : Int) * c - (b : Int) * d| =
          2 * ((a : Int) * c) + (a : Int) * d + (b : Int) * c + (b : Int) * d := by
            rw [show -2 * (a : Int) * c - (a : Int) * d - (b : Int) * c -
              (b : Int) * d = -(2 * (a : Int) * c + (a : Int) * d +
              (b : Int) * c + (b : Int) * d) by ring]
            rw [abs_neg, abs_of_nonneg hn₁]
            ring
      _ ≤ (Nat.fib (r + s + 1) : Int) := h₁'
  · rw [hm.2.2.2.2.1]
    calc
      |-(a : Int) * c - 2 * (b : Int) * c - (b : Int) * d| =
          (a : Int) * c + 2 * ((b : Int) * c) + (b : Int) * d := by
            rw [show -(a : Int) * c - 2 * (b : Int) * c - (b : Int) * d =
              -((a : Int) * c + 2 * (b : Int) * c + (b : Int) * d) by ring]
            rw [abs_neg, abs_of_nonneg hn₂]
            ring
      _ ≤ (Nat.fib (r + s + 1) : Int) := h₂'

/-- Antisymmetry of `detPair`. -/
theorem detPair_swap (u v : Int × Int) : detPair u v = -detPair v u := by
  simp [detPair]; ring

/-- Symmetry of `|detPair u v|`. -/
theorem abs_detPair_swap (u v : Int × Int) : |detPair u v| = |detPair v u| := by
  rw [detPair_swap, abs_neg]

/-- `SL_2(Z)` invariance of `detPair`. -/
theorem detPair_matApply {A : Mat2} (hdet : matDet A = 1) (u v : Int × Int) :
    detPair (matApply A u) (matApply A v) = detPair u v := by
  have h : detPair (matApply A u) (matApply A v) = matDet A * detPair u v := by
    simp [detPair, matApply, matDet]
    ring
  rw [h, hdet, one_mul]

/-- Explicit enumeration of `V_1`. -/
theorem positiveRay_one_cases {a b : Nat} (h : PositiveRay 1 a b) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
  cases h with
  | leftEnd => exact Or.inl ⟨rfl, rfl⟩
  | rightEnd => exact Or.inr ⟨rfl, rfl⟩
  | applyL h' => exact absurd (positiveRay_pos h') (by omega)
  | applyQ h' => exact absurd (positiveRay_pos h') (by omega)

/-- Explicit enumeration of `V_2`: `(1,0)`, `(0,1)`, and `(1,1)`. -/
theorem positiveRay_two_cases {a b : Nat} (h : PositiveRay 2 a b) :
    (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 1) := by
  cases h with
  | applyL h' =>
      rcases positiveRay_one_cases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  | applyQ h' =>
      rcases positiveRay_one_cases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)

/-- Base bound for `r = 2` against any positive ray of budget `s ≥ 1`. -/
private theorem positiveRay_two_abs_det {s a b c d : Nat}
    (hu : PositiveRay 2 a b) (hv : PositiveRay s c d) :
    |detPair ((a : Int), (b : Int)) ((c : Int), (d : Int))| ≤ (Nat.fib s : Int) := by
  rcases positiveRay_coord_bounds hv with ⟨hc, hd, _⟩
  have hc' : (c : Int) ≤ (Nat.fib s : Int) := by exact_mod_cast hc
  have hd' : (d : Int) ≤ (Nat.fib s : Int) := by exact_mod_cast hd
  rcases positiveRay_two_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [detPair]
    exact hd
  · simp [detPair]
    exact hc
  · simp only [detPair, Nat.cast_one, one_mul]
    rw [abs_le]
    constructor <;> omega

/-- Same-type positive Farey determinant bound (Lemma 5.3): for `r, s ≥ 2`,
`|det(u, v)| ≤ F_{r+s-2}`. -/
theorem positiveRay_same_type_abs_det :
    ∀ {r s a b c d : Nat}, 2 ≤ r → 2 ≤ s →
      PositiveRay r a b → PositiveRay s c d →
      |detPair ((a : Int), (b : Int)) ((c : Int), (d : Int))| ≤
        (Nat.fib (r + s - 2) : Int) := by
  suffices hmain : ∀ n r s a b c d, r + s = n → 2 ≤ r → 2 ≤ s →
      PositiveRay r a b → PositiveRay s c d →
      |detPair ((a : Int), (b : Int)) ((c : Int), (d : Int))| ≤
        (Nat.fib (r + s - 2) : Int) by
    intro r s a b c d hr hs hu hv
    exact hmain (r + s) r s a b c d rfl hr hs hu hv
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro r s a b c d hsum hr hs hu hv
      by_cases hr2 : r = 2
      · subst hr2
        simpa [show 2 + s - 2 = s by omega] using positiveRay_two_abs_det hu hv
      · by_cases hs2 : s = 2
        · subst hs2
          rw [abs_detPair_swap]
          simpa [show r + 2 - 2 = r by omega] using positiveRay_two_abs_det hv hu
        · have hr3 : 3 ≤ r := by omega
          have hs3 : 3 ≤ s := by omega
          cases hu with
          | leftEnd => omega
          | rightEnd => omega
          | applyL hu' =>
              rename_i r' b'
              cases hv with
              | leftEnd => omega
              | rightEnd => omega
              | applyL hv' =>
                  rename_i s' d'
                  have hdetL :
                      detPair ((a : Int), ((a + b' : Nat) : Int))
                        ((c : Int), ((c + d' : Nat) : Int)) =
                      detPair ((a : Int), (b' : Int)) ((c : Int), (d' : Int)) := by
                    simp [detPair]; ring
                  rw [hdetL]
                  have hih := ih (r' + s') (by omega) r' s' a b' c d' rfl
                    (by omega) (by omega) hu' hv'
                  have hmono : (Nat.fib (r' + s' - 2) : Int) ≤
                      (Nat.fib (r' + 1 + (s' + 1) - 2) : Int) := by
                    exact_mod_cast Nat.fib_mono (by omega)
                  exact hih.trans hmono
              | applyQ hv' =>
                  rename_i s' c'
                  have hdetLQ :
                      detPair ((a : Int), ((a + b' : Nat) : Int))
                        (((c' + d : Nat) : Int), (d : Int)) =
                      -((a : Int) * c' + (b' : Int) * c' + (b' : Int) * d) := by
                    simp [detPair]; ring
                  rw [hdetLQ, abs_neg]
                  have hnn : 0 ≤ (a : Int) * c' + (b' : Int) * c' + (b' : Int) * d := by
                    positivity
                  rw [abs_of_nonneg hnn]
                  have hbnd := positive_bilinear_fib_bound_swap r' s' a b' c' d
                    (positiveRay_pos hu') (positiveRay_pos hv')
                    (positiveRay_fibonacci_corners hu')
                    (positiveRay_fibonacci_corners hv')
                  have hidx : r' + 1 + (s' + 1) - 2 = r' + s' := by omega
                  rw [hidx]
                  exact_mod_cast hbnd
          | applyQ hu' =>
              rename_i r' a'
              cases hv with
              | leftEnd => omega
              | rightEnd => omega
              | applyL hv' =>
                  rename_i s' d'
                  have hdetQL :
                      detPair (((a' + b : Nat) : Int), (b : Int))
                        ((c : Int), ((c + d' : Nat) : Int)) =
                      (a' : Int) * c + (a' : Int) * d' + (b : Int) * d' := by
                    simp [detPair]; ring
                  rw [hdetQL]
                  have hnn : 0 ≤ (a' : Int) * c + (a' : Int) * d' + (b : Int) * d' := by
                    positivity
                  rw [abs_of_nonneg hnn]
                  have hbnd := positive_bilinear_fib_bound r' s' a' b c d'
                    (positiveRay_pos hu') (positiveRay_pos hv')
                    (positiveRay_fibonacci_corners hu')
                    (positiveRay_fibonacci_corners hv')
                  have hidx : r' + 1 + (s' + 1) - 2 = r' + s' := by omega
                  rw [hidx]
                  exact_mod_cast hbnd
              | applyQ hv' =>
                  rename_i s' c'
                  have hdetQ :
                      detPair (((a' + b : Nat) : Int), (b : Int))
                        (((c' + d : Nat) : Int), (d : Int)) =
                      detPair ((a' : Int), (b : Int)) ((c' : Int), (d : Int)) := by
                    simp [detPair]; ring
                  rw [hdetQ]
                  have hih := ih (r' + s') (by omega) r' s' a' b c' d rfl
                    (by omega) (by omega) hu' hv'
                  have hmono : (Nat.fib (r' + s' - 2) : Int) ≤
                      (Nat.fib (r' + 1 + (s' + 1) - 2) : Int) := by
                    exact_mod_cast Nat.fib_mono (by omega)
                  exact hih.trans hmono

/-- Same-type bound for any determinant-1 typed matrix `T ∈ {N, M, P, L}`. -/
theorem positive_same_type_typed_abs_det {T : Mat2} (hdet : matDet T = 1)
    {r s a b c d : Nat} (hr : 2 ≤ r) (hs : 2 ≤ s)
    (hu : PositiveRay r a b) (hv : PositiveRay s c d) :
    |detPair (matApply T (a, b)) (matApply T (c, d))| ≤ (Nat.fib (r + s - 2) : Int) := by
  rw [detPair_matApply hdet]
  exact positiveRay_same_type_abs_det hr hs hu hv

/-- Sharp `P, L` determinant bound (Lemma 5.3): for `r ≥ 2, s ≥ 1`,
`|det(Pu, Lv)| ≤ F_{r+s-1}`. -/
theorem positive_PL_abs_det_bound {r s a b c d : Nat}
    (hr : 2 ≤ r) (hu : PositiveRay r a b) (hv : PositiveRay s c d) :
    |detPair (matApply P (a, b)) (matApply L (c, d))| ≤ (Nat.fib (r + s - 1) : Int) := by
  have hs : 1 ≤ s := positiveRay_pos hv
  have hvL : PositiveRay (s + 1) c (c + d) := PositiveRay.applyL hv
  have hPL : matApply P ((a : Int), (b : Int)) = ((a : Int), (b : Int)) := by
    simp [matApply, P]
  have hLv : matApply L ((c : Int), (d : Int)) = ((c : Int), ((c + d : Nat) : Int)) := by
    simp [matApply, L]
  rw [hPL, hLv]
  have h := positiveRay_same_type_abs_det hr (by omega) hu hvL
  simpa [show r + (s + 1) - 2 = r + s - 1 by omega] using h

/-- `P, L` determinant bound valid for all `r, s ≥ 1` (`≤ F_{r+s}`). -/
theorem positive_PL_abs_det_bound_all {r s a b c d : Nat}
    (hu : PositiveRay r a b) (hv : PositiveRay s c d) :
    |detPair (matApply P (a, b)) (matApply L (c, d))| ≤ (Nat.fib (r + s) : Int) := by
  by_cases hr : 2 ≤ r
  · have h := positive_PL_abs_det_bound hr hu hv
    have hmono : (Nat.fib (r + s - 1) : Int) ≤ (Nat.fib (r + s) : Int) := by
      exact_mod_cast Nat.fib_mono (by omega)
    exact h.trans hmono
  · have hr1 : r = 1 := by have := positiveRay_pos hu; omega
    subst hr1
    rcases positiveRay_coord_bounds hv with ⟨hc, _, hcd⟩
    rcases positiveRay_one_cases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [matApply, P, L, detPair, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, sub_zero]
      rw [abs_of_nonneg (by positivity)]
      have : (c : Int) + (d : Int) ≤ (Nat.fib (s + 1) : Int) := by exact_mod_cast hcd
      simpa [Nat.add_comm] using this
    · simp only [matApply, P, L, detPair, Nat.cast_one, Nat.cast_zero, one_mul, zero_mul,
        add_zero, zero_add, zero_sub, abs_neg]
      rw [abs_of_nonneg (by positivity)]
      have h1 : (c : Int) ≤ (Nat.fib s : Int) := by exact_mod_cast hc
      have h2 : (Nat.fib s : Int) ≤ (Nat.fib (1 + s) : Int) := by
        exact_mod_cast Nat.fib_mono (by omega)
      exact h1.trans h2

/-- Height of a primitive integer vector: `max |x| |y|`. -/
def vecHeight (v : Int × Int) : Nat := max v.1.natAbs v.2.natAbs

/-- Typed coordinate height bounds (Lemma 5.3 / Theorem 4): every typed image
`T(u)` for `T ∈ {N, M, P, L}` and `u ∈ V_r` has height `≤ F_{r+1}`. -/
theorem typed_height_bounds {r a b : Nat} (h : PositiveRay r a b) :
    vecHeight (matApply N (a, b)) ≤ Nat.fib (r + 1) ∧
    vecHeight (matApply M (a, b)) ≤ Nat.fib (r + 1) ∧
    vecHeight (matApply P (a, b)) ≤ Nat.fib r ∧
    vecHeight (matApply L (a, b)) ≤ Nat.fib (r + 1) := by
  rcases positiveRay_coord_bounds h with ⟨ha, hb, hab⟩
  have hmono : Nat.fib r ≤ Nat.fib (r + 1) := Nat.fib_le_fib_succ
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [vecHeight, matApply, N, neg_mul, one_mul, zero_mul, add_zero]
    have h1 : (-(a : Int) + -(b : Int)).natAbs = a + b := by
      have : -(a : Int) + -(b : Int) = -((a + b : Nat) : Int) := by push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, Int.natAbs_natCast]
    exact max_le hab (ha.trans hmono)
  · simp only [vecHeight, matApply, M, neg_mul, one_mul, zero_mul, zero_add]
    have h2 : ((a : Int) + (b : Int)).natAbs = a + b := by
      have : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [Int.natAbs_neg, Int.natAbs_natCast, h2]
    exact max_le (hb.trans hmono) hab
  · simp only [vecHeight, matApply, P, one_mul, zero_mul, add_zero, zero_add, Int.natAbs_natCast]
    exact max_le ha hb
  · simp only [vecHeight, matApply, L, one_mul, zero_mul, add_zero, Int.natAbs_natCast]
    have h2 : ((a : Int) + (b : Int)).natAbs = a + b := by
      have : (a : Int) + (b : Int) = ((a + b : Nat) : Int) := by push_cast; ring
      rw [this, Int.natAbs_natCast]
    rw [h2]
    exact max_le (ha.trans hmono) hab

/-- Positive Farey paths of `r` edges, inductively built by splitting at cusp `1`. -/
inductive PositivePath : Nat → List (Nat × Nat) → Prop
  | base : PositivePath 1 [(1, 0), (0, 1)]
  | split {a b p₁ p₂} :
      PositivePath a p₁ → PositivePath b p₂ →
      PositivePath (a + b)
        (p₁.map (fun v => (v.1, v.1 + v.2)) ++ p₂.map (fun v => (v.1 + v.2, v.2)))

theorem positivePath_pos {r : Nat} {p : List (Nat × Nat)} (h : PositivePath r p) : 1 ≤ r := by
  induction h with
  | base => omega
  | split _ _ iha ihb => omega

theorem positivePath_mem_positiveRay {r : Nat} {p : List (Nat × Nat)}
    (hp : PositivePath r p) :
    ∀ v ∈ p, PositiveRay r v.1 v.2 := by
  induction hp with
  | base =>
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl
      · exact PositiveRay.leftEnd
      · exact PositiveRay.rightEnd
  | @split a b p₁ p₂ h₁ h₂ ih₁ ih₂ =>
      intro v hv
      have ha : 1 ≤ a := positivePath_pos h₁
      have hb : 1 ≤ b := positivePath_pos h₂
      rw [List.mem_append] at hv
      rcases hv with hv₁ | hv₂
      · rw [List.mem_map] at hv₁
        rcases hv₁ with ⟨u, hu, rfl⟩
        exact positiveRay_le (by omega) (PositiveRay.applyL (ih₁ u hu))
      · rw [List.mem_map] at hv₂
        rcases hv₂ with ⟨u, hu, rfl⟩
        exact positiveRay_le (by omega) (PositiveRay.applyQ (ih₂ u hu))

/-- Every positive Farey path contains both endpoints `(1, 0)` and `(0, 1)`. -/
theorem positivePath_contains_endpoints {r : Nat} {p : List (Nat × Nat)}
    (hp : PositivePath r p) :
    (1, 0) ∈ p ∧ (0, 1) ∈ p := by
  induction hp with
  | base => simp
  | split _ _ ih₁ ih₂ =>
      constructor
      · apply List.mem_append_right
        exact List.mem_map.mpr ⟨(1, 0), ih₂.1, by simp⟩
      · apply List.mem_append_left
        exact List.mem_map.mpr ⟨(0, 1), ih₁.2, by simp⟩

/-- Single-path internal determinant bound (Lemma 5.3): any two vertices of
an `r`-edge positive Farey path have `|det| ≤ F_r`. -/
theorem positivePath_internal_abs_det {r : Nat} {p : List (Nat × Nat)}
    (hp : PositivePath r p) :
    ∀ u ∈ p, ∀ v ∈ p,
      |detPair ((u.1 : Int), (u.2 : Int)) ((v.1 : Int), (v.2 : Int))| ≤ (Nat.fib r : Int) := by
  induction hp with
  | base =>
      intro u hu v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [detPair]
  | @split a b p₁ p₂ h₁ h₂ ih₁ ih₂ =>
      intro u hu v hv
      have ha : 1 ≤ a := positivePath_pos h₁
      have hb : 1 ≤ b := positivePath_pos h₂
      rw [List.mem_append] at hu hv
      rcases hu with hu₁ | hu₂ <;> rcases hv with hv₁ | hv₂
      · rw [List.mem_map] at hu₁ hv₁
        rcases hu₁ with ⟨u₀, hu₀, rfl⟩
        rcases hv₁ with ⟨v₀, hv₀, rfl⟩
        have hL :
            detPair ((u₀.1 : Int), ((u₀.1 + u₀.2 : Nat) : Int))
              ((v₀.1 : Int), ((v₀.1 + v₀.2 : Nat) : Int)) =
            detPair ((u₀.1 : Int), (u₀.2 : Int)) ((v₀.1 : Int), (v₀.2 : Int)) := by
          simp [detPair]; ring
        rw [hL]
        exact (ih₁ u₀ hu₀ v₀ hv₀).trans (by exact_mod_cast Nat.fib_mono (by omega))
      · rw [List.mem_map] at hu₁ hv₂
        rcases hu₁ with ⟨u₀, hu₀, rfl⟩
        rcases hv₂ with ⟨v₀, hv₀, rfl⟩
        have hLQ :
            detPair ((u₀.1 : Int), ((u₀.1 + u₀.2 : Nat) : Int))
              (((v₀.1 + v₀.2 : Nat) : Int), (v₀.2 : Int)) =
            -((u₀.1 : Int) * v₀.1 + (u₀.2 : Int) * v₀.1 + (u₀.2 : Int) * v₀.2) := by
          simp [detPair]; ring
        rw [hLQ, abs_neg, abs_of_nonneg (by positivity)]
        have hbnd := positive_bilinear_fib_bound_swap a b u₀.1 u₀.2 v₀.1 v₀.2 ha hb
          (positiveRay_fibonacci_corners (positivePath_mem_positiveRay h₁ u₀ hu₀))
          (positiveRay_fibonacci_corners (positivePath_mem_positiveRay h₂ v₀ hv₀))
        exact_mod_cast hbnd
      · rw [List.mem_map] at hu₂ hv₁
        rcases hu₂ with ⟨u₀, hu₀, rfl⟩
        rcases hv₁ with ⟨v₀, hv₀, rfl⟩
        have hQL :
            detPair (((u₀.1 + u₀.2 : Nat) : Int), (u₀.2 : Int))
              ((v₀.1 : Int), ((v₀.1 + v₀.2 : Nat) : Int)) =
            (u₀.1 : Int) * v₀.1 + (u₀.1 : Int) * v₀.2 + (u₀.2 : Int) * v₀.2 := by
          simp [detPair]; ring
        rw [hQL, abs_of_nonneg (by positivity)]
        have hbnd := positive_bilinear_fib_bound b a u₀.1 u₀.2 v₀.1 v₀.2 hb ha
          (positiveRay_fibonacci_corners (positivePath_mem_positiveRay h₂ u₀ hu₀))
          (positiveRay_fibonacci_corners (positivePath_mem_positiveRay h₁ v₀ hv₀))
        simpa [Nat.add_comm] using (show ((u₀.1 : Int) * v₀.1 + (u₀.1 : Int) * v₀.2 +
          (u₀.2 : Int) * v₀.2) ≤ (Nat.fib (b + a) : Int) by exact_mod_cast hbnd)
      · rw [List.mem_map] at hu₂ hv₂
        rcases hu₂ with ⟨u₀, hu₀, rfl⟩
        rcases hv₂ with ⟨v₀, hv₀, rfl⟩
        have hQ :
            detPair (((u₀.1 + u₀.2 : Nat) : Int), (u₀.2 : Int))
              (((v₀.1 + v₀.2 : Nat) : Int), (v₀.2 : Int)) =
            detPair ((u₀.1 : Int), (u₀.2 : Int)) ((v₀.1 : Int), (v₀.2 : Int)) := by
          simp [detPair]; ring
        rw [hQ]
        exact (ih₂ u₀ hu₀ v₀ hv₀).trans (by exact_mod_cast Nat.fib_mono (by omega))

/-- Existence of Fibonacci-comb positive paths attaining `(F_r, F_{r-1})`
and `(F_{r-1}, F_r)`. -/
theorem positivePath_fib_comb :
    ∀ r, 1 ≤ r →
      (∃ p, PositivePath r p ∧ (Nat.fib r, Nat.fib (r - 1)) ∈ p) ∧
      (∃ p, PositivePath r p ∧ (Nat.fib (r - 1), Nat.fib r) ∈ p) := by
  intro r hr
  induction r with
  | zero => omega
  | succ m ih =>
      cases m with
      | zero =>
          exact ⟨⟨[(1, 0), (0, 1)], PositivePath.base, by simp⟩,
                 ⟨[(1, 0), (0, 1)], PositivePath.base, by simp⟩⟩
      | succ k =>
          rcases ih (by omega) with ⟨⟨p₁, hp₁, hmem₁⟩, ⟨p₂, hp₂, hmem₂⟩⟩
          have hrec : Nat.fib (k + 1 + 1) = Nat.fib (k + 1) + Nat.fib k := by
            rw [show k + 1 + 1 = k + 2 by omega, Nat.fib_add_two]; omega
          refine ⟨?_, ?_⟩
          · refine ⟨[(1, 0), (0, 1)].map (fun v => (v.1, v.1 + v.2)) ++
              p₂.map (fun v => (v.1 + v.2, v.2)), ?_, ?_⟩
            · have hsp := PositivePath.split PositivePath.base hp₂
              rwa [show 1 + (k + 1) = k + 2 by omega] at hsp
            · apply List.mem_append_right
              refine List.mem_map.mpr ⟨(Nat.fib k, Nat.fib (k + 1)), hmem₂, ?_⟩
              exact Prod.ext (by dsimp; omega) rfl
          · refine ⟨p₁.map (fun v => (v.1, v.1 + v.2)) ++
              [(1, 0), (0, 1)].map (fun v => (v.1 + v.2, v.2)), ?_, ?_⟩
            · exact PositivePath.split hp₁ PositivePath.base
            · apply List.mem_append_left
              refine List.mem_map.mpr ⟨(Nat.fib (k + 1), Nat.fib k), hmem₁, ?_⟩
              simp [hrec]

/-! ### Theorem 4: Fibonacci identities and unified extrema on typed registries -/

/-- `F_k (F_{k+1} + F_{k-1}) = F_{2k}` for `k ≥ 1`. -/
theorem fib_global_witness_identity {k : Nat} (hk : 1 ≤ k) :
    Nat.fib k * (Nat.fib (k + 1) + Nat.fib (k - 1)) = Nat.fib (2 * k) := by
  have h := fib_corner_add k k hk hk
  have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
    have hh := Nat.fib_add_two (n := k - 1)
    rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hh
    omega
  rw [show 2 * k = k + k by omega, h, hrec]
  ring

/-- `F_{k+1}^2 + F_k^2 = F_{2k+1}`. -/
theorem fib_guard_witness_identity (k : Nat) :
    Nat.fib (k + 1) ^ 2 + Nat.fib k ^ 2 = Nat.fib (2 * k + 1) := by
  have h := Nat.fib_add k (k + 1)
  have hidx : k + (k + 1) + 1 = 2 * k + 2 := by omega
  have h2 := Nat.fib_add k k
  have hidx2 : k + k + 1 = 2 * k + 1 := by omega
  rw [hidx2] at h2
  rw [h2]
  ring

/-- Cumulative typed registry `U_{≤ k}` (Lemma 5.4):
for `k = 1`, `N(V_1) ∪ P(V_1)`; for `k ≥ 2`, `N(V_k) ∪ M(V_{k-1}) ∪ P(V_k)`. -/
def InGlobalRegistry (k : Nat) (v : Int × Int) : Prop :=
  (∃ a b, PositiveRay k a b ∧ v = matApply N (a, b)) ∨
  (2 ≤ k ∧ ∃ a b, PositiveRay (k - 1) a b ∧ v = matApply M (a, b)) ∨
  (∃ a b, PositiveRay k a b ∧ v = matApply P (a, b))

/-- One-step guard typed registry `U_k^{guard} = N(V_k) ∪ M(V_k) ∪ P(V_k) ∪ L(V_k)`. -/
def InGuardRegistry (k : Nat) (v : Int × Int) : Prop :=
  ∃ a b, PositiveRay k a b ∧
    (v = matApply N (a, b) ∨ v = matApply M (a, b) ∨
     v = matApply P (a, b) ∨ v = matApply L (a, b))

/-- Helper: same-type bound valid for all `r, s ≥ 1` (`≤ F_{r+s}`, and `≤ F_{r+s-2}` when `r,s ≥ 2`). -/
private theorem positiveRay_same_type_abs_det_all {r s a b c d : Nat}
    (hu : PositiveRay r a b) (hv : PositiveRay s c d) :
    |detPair ((a : Int), (b : Int)) ((c : Int), (d : Int))| ≤ (Nat.fib (r + s) : Int) := by
  by_cases hr : 2 ≤ r
  · by_cases hs : 2 ≤ s
    · exact (positiveRay_same_type_abs_det hr hs hu hv).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · have hs1 : s = 1 := by have := positiveRay_pos hv; omega
      subst hs1
      have hv2 : PositiveRay 2 c d := positiveRay_succ hv
      rw [abs_detPair_swap]
      exact (positiveRay_two_abs_det hv2 hu).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
  · have hr1 : r = 1 := by have := positiveRay_pos hu; omega
    subst hr1
    have hu2 : PositiveRay 2 a b := positiveRay_succ hu
    exact (positiveRay_two_abs_det hu2 hv).trans
      (by exact_mod_cast Nat.fib_mono (by omega))

/-- Theorem 4 (height): `H_k = F_{k+1}` for every `k ≥ 1`. -/
theorem theorem4_height_envelope {k : Nat} (hk : 1 ≤ k) :
    (∀ v, InGlobalRegistry k v → vecHeight v ≤ Nat.fib (k + 1)) ∧
    (∃ v, InGlobalRegistry k v ∧ vecHeight v = Nat.fib (k + 1)) := by
  constructor
  · intro v hv
    rcases hv with ⟨a, b, h, rfl⟩ | ⟨hk2, a, b, h, rfl⟩ | ⟨a, b, h, rfl⟩
    · exact (typed_height_bounds h).1
    · exact (typed_height_bounds h).2.1.trans (Nat.fib_mono (by omega))
    · exact (typed_height_bounds h).2.2.1.trans Nat.fib_le_fib_succ
  · refine ⟨matApply N (Nat.fib k, Nat.fib (k - 1)),
      Or.inl ⟨Nat.fib k, Nat.fib (k - 1), positiveRay_fib_plus hk, rfl⟩, ?_⟩
    have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
      have hh := Nat.fib_add_two (n := k - 1)
      rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hh
      omega
    have hmono : Nat.fib k ≤ Nat.fib (k + 1) := Nat.fib_le_fib_succ
    simp only [vecHeight, matApply, N, neg_mul, one_mul, zero_mul, add_zero]
    have h1 : (-(Nat.fib k : Int) + -(Nat.fib (k - 1) : Int)).natAbs = Nat.fib (k + 1) := by
      have : -(Nat.fib k : Int) + -(Nat.fib (k - 1) : Int) = -((Nat.fib (k + 1) : Nat) : Int) := by
        rw [hrec]; push_cast; ring
      rw [this, Int.natAbs_neg, Int.natAbs_natCast]
    rw [h1, Int.natAbs_natCast]
    exact max_eq_left hmono

/-- Theorem 4 (internal): `M_k^{internal} = F_k` for every `k ≥ 1`. -/
theorem theorem4_internal_envelope {k : Nat} (hk : 1 ≤ k) :
    (∀ r p, r ≤ k → PositivePath r p → ∀ u ∈ p, ∀ v ∈ p,
      |detPair ((u.1 : Int), (u.2 : Int)) ((v.1 : Int), (v.2 : Int))| ≤ (Nat.fib k : Int)) ∧
    (∃ p, PositivePath k p ∧ ∃ u ∈ p, ∃ v ∈ p,
      |detPair ((u.1 : Int), (u.2 : Int)) ((v.1 : Int), (v.2 : Int))| = (Nat.fib k : Int)) := by
  constructor
  · intro r p hrk hp u hu v hv
    exact (positivePath_internal_abs_det hp u hu v hv).trans
      (by exact_mod_cast Nat.fib_mono hrk)
  · rcases (positivePath_fib_comb k hk).1 with ⟨p, hp, hmem⟩
    refine ⟨p, hp, (0, 1), (positivePath_contains_endpoints hp).2,
      (Nat.fib k, Nat.fib (k - 1)), hmem, ?_⟩
    simp [detPair]

/-- Theorem 4 (global): `M_k^{global} = F_{2k}` for every `k ≥ 1`. -/
theorem theorem4_global_envelope {k : Nat} (hk : 1 ≤ k) :
    (∀ u v, InGlobalRegistry k u → InGlobalRegistry k v →
      |detPair u v| ≤ (Nat.fib (2 * k) : Int)) ∧
    (∃ u v, InGlobalRegistry k u ∧ InGlobalRegistry k v ∧
      |detPair u v| = (Nat.fib (2 * k) : Int)) := by
  have hdetN : matDet N = 1 := by decide
  have hdetM : matDet M = 1 := by decide
  have hdetP : matDet P = 1 := by decide
  constructor
  · intro u v hu hv
    rcases hu with ⟨a, b, ha, rfl⟩ | ⟨hk2u, a, b, ha, rfl⟩ | ⟨a, b, ha, rfl⟩ <;>
    rcases hv with ⟨c, d, hc, rfl⟩ | ⟨hk2v, c, d, hc, rfl⟩ | ⟨c, d, hc, rfl⟩
    · rw [detPair_matApply hdetN]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds k (k - 1) a b c d hk (by omega)
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).2.1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds k (k - 1) c d a b hk (by omega)
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [detPair_matApply hdetM]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds (k - 1) k a b c d (by omega) hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).2.2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).2.1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds (k - 1) k c d a b (by omega) hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).2.2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [detPair_matApply hdetP]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
  · refine ⟨matApply N (Nat.fib k, Nat.fib (k - 1)),
            matApply P (Nat.fib (k - 1), Nat.fib k),
      Or.inl ⟨Nat.fib k, Nat.fib (k - 1), positiveRay_fib_plus hk, rfl⟩,
      Or.inr (Or.inr ⟨Nat.fib (k - 1), Nat.fib k, positiveRay_fib_minus hk, rfl⟩), ?_⟩
    have hm := (bridge_determinants (Nat.fib k : Int) (Nat.fib (k - 1) : Int)
      (Nat.fib (k - 1) : Int) (Nat.fib k : Int)).2.1
    rw [hm]
    have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
      have hh := Nat.fib_add_two (n := k - 1)
      rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hh
      omega
    have hid := fib_global_witness_identity hk
    have hcalc : -(Nat.fib k : Int) * Nat.fib (k - 1) - (Nat.fib k : Int) * Nat.fib k -
        (Nat.fib (k - 1) : Int) * Nat.fib k = -(Nat.fib (2 * k) : Int) := by
      have hid' : (Nat.fib k : Int) * ((Nat.fib (k + 1) : Int) + (Nat.fib (k - 1) : Int)) =
          (Nat.fib (2 * k) : Int) := by exact_mod_cast hid
      have hrec' : (Nat.fib (k + 1) : Int) = (Nat.fib k : Int) + (Nat.fib (k - 1) : Int) := by
        exact_mod_cast hrec
      rw [← hid', hrec']
      ring
    rw [hcalc, abs_neg, abs_of_nonneg (by positivity)]

/-- Theorem 4 (guard): `M_k^{guard} = F_{2k+1}` for every `k ≥ 1`. -/
theorem theorem4_guard_envelope {k : Nat} (hk : 1 ≤ k) :
    (∀ u v, InGuardRegistry k u → InGuardRegistry k v →
      |detPair u v| ≤ (Nat.fib (2 * k + 1) : Int)) ∧
    (∃ u v, InGuardRegistry k u ∧ InGuardRegistry k v ∧
      |detPair u v| = (Nat.fib (2 * k + 1) : Int)) := by
  have hdetN : matDet N = 1 := by decide
  have hdetM : matDet M = 1 := by decide
  have hdetP : matDet P = 1 := by decide
  have hdetL : matDet L = 1 := by decide
  constructor
  · intro u v hu hv
    rcases hu with ⟨a, b, ha, rfl | rfl | rfl | rfl⟩ <;>
    rcases hv with ⟨c, d, hc, rfl | rfl | rfl | rfl⟩
    · rw [detPair_matApply hdetN]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).2.1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NL_ML_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [detPair_matApply hdetM]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NMP_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).2.2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_NL_ML_abs_det_bounds k k a b c d hk hk
        (positiveRay_fibonacci_corners ha) (positiveRay_fibonacci_corners hc)).2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).2.1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NMP_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).2.2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [detPair_matApply hdetP]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · exact (positive_PL_abs_det_bound_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NL_ML_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).1.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_NL_ML_abs_det_bounds k k c d a b hk hk
        (positiveRay_fibonacci_corners hc) (positiveRay_fibonacci_corners ha)).2.trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [abs_detPair_swap]
      exact (positive_PL_abs_det_bound_all hc ha).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
    · rw [detPair_matApply hdetL]
      exact (positiveRay_same_type_abs_det_all ha hc).trans
        (by exact_mod_cast Nat.fib_mono (by omega))
  · refine ⟨matApply N (Nat.fib k, Nat.fib (k - 1)),
            matApply L (Nat.fib k, Nat.fib (k - 1)),
      ⟨Nat.fib k, Nat.fib (k - 1), positiveRay_fib_plus hk, Or.inl rfl⟩,
      ⟨Nat.fib k, Nat.fib (k - 1), positiveRay_fib_plus hk, Or.inr (Or.inr (Or.inr rfl))⟩, ?_⟩
    have hm := (bridge_determinants (Nat.fib k : Int) (Nat.fib (k - 1) : Int)
      (Nat.fib k : Int) (Nat.fib (k - 1) : Int)).2.2.2.1
    rw [hm]
    have hrec : Nat.fib (k + 1) = Nat.fib k + Nat.fib (k - 1) := by
      have hh := Nat.fib_add_two (n := k - 1)
      rw [show k - 1 + 2 = k + 1 by omega, show k - 1 + 1 = k by omega] at hh
      omega
    have hid := fib_guard_witness_identity k
    have hcalc : -2 * (Nat.fib k : Int) * Nat.fib k -
        (Nat.fib k : Int) * Nat.fib (k - 1) -
        (Nat.fib (k - 1) : Int) * Nat.fib k -
        (Nat.fib (k - 1) : Int) * Nat.fib (k - 1) = -(Nat.fib (2 * k + 1) : Int) := by
      have hid' : (Nat.fib (k + 1) : Int) ^ 2 + (Nat.fib k : Int) ^ 2 =
          (Nat.fib (2 * k + 1) : Int) := by exact_mod_cast hid
      have hrec' : (Nat.fib (k + 1) : Int) = (Nat.fib k : Int) + (Nat.fib (k - 1) : Int) := by
        exact_mod_cast hrec
      rw [← hid', hrec']
      ring
    rw [hcalc, abs_neg, abs_of_nonneg (by positivity)]

end Rime.Paper22
