import Formalization.PairDistance
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

/-!
# Paper XXVI v2.0: equality combinatorics

A pair is tight when exactly one letter decreases its distance by one and
every other letter restores the maximal distance. Global reset-word equality
uses a separator letter: concatenating avoiding mergers with a fixed letter
different from the repeated reset letter cannot create the forbidden constant
factor.
-/

namespace Rime.Paper26

def TightSuccessors {k : ℕ} (succ : Fin k → ℕ) (j D : ℕ) : Prop :=
  ∃ a : Fin k, succ a = j - 1 ∧ ∀ b : Fin k, b ≠ a → succ b = D

/-- Both letters of a two-state automaton absorb the unique transient pair.
The corrected tightness predicate rejects this configuration. -/
theorem not_tightSuccessors_two_absorbing_letters :
    ¬ TightSuccessors (k := 2) (fun _ => 0) 1 1 := by
  rintro ⟨a, _ha, hrest⟩
  have hval : a.val = 0 ∨ a.val = 1 := by
    have := a.isLt
    omega
  rcases hval with h0 | h1
  · have ha : a = 0 := Fin.ext h0
    have hne : (1 : Fin 2) ≠ a := by
      rw [ha]
      decide
    exact Nat.zero_ne_one (hrest 1 hne)
  · have ha : a = 1 := Fin.ext h1
    have hne : (0 : Fin 2) ≠ a := by
      rw [ha]
      decide
    exact Nat.zero_ne_one (hrest 0 hne)

def AvoidsFactor {k : ℕ} (factor w : List (Fin k)) : Prop :=
  ∀ i, i + factor.length ≤ w.length → (w.drop i).take factor.length ≠ factor

theorem getElem_separator {k : ℕ} (u v : List (Fin k)) (b : Fin k) :
    (u ++ b :: v)[u.length]'(by simp [List.length_append]) = b := by
  simp

theorem avoidsFactor_append_of_separator {k : ℕ} {a b : Fin k} {r : ℕ}
    (hb : b ≠ a) (u v : List (Fin k))
    (hu : AvoidsFactor (List.replicate r a) u)
    (hv : AvoidsFactor (List.replicate r a) v) :
    AvoidsFactor (List.replicate r a) (u ++ b :: v) := by
  intro i hi htake
  have hlen : (List.replicate r a).length = r := List.length_replicate
  rw [hlen] at hi htake
  have htotal : (u ++ b :: v).length = u.length + v.length + 1 := by
    simp [List.length_append, Nat.add_assoc]
  by_cases hleft : i + r ≤ u.length
  · have hi_le : i ≤ u.length := le_trans (Nat.le_add_right i r) hleft
    have hdrop : List.take r (List.drop i (u ++ b :: v)) = List.take r (List.drop i u) := by
      rw [List.drop_append_of_le_length hi_le]
      exact List.take_append_of_le_length (by simp [List.length_drop]; omega)
    have hbad : List.take r (List.drop i u) = List.replicate r a := by
      simpa [hdrop] using htake
    exact hu i (by simpa [hlen] using hleft) (by simpa [hlen] using hbad)
  · by_cases hright : u.length < i
    · have hs : i - u.length - 1 + r ≤ v.length := by
        have : i + r ≤ u.length + v.length + 1 := by
          simpa [htotal] using hi
        omega
      have hdrop :
          List.take r (List.drop i (u ++ b :: v)) =
            List.take r (List.drop (i - u.length - 1) v) := by
        rw [List.drop_append]
        have hdropu : List.drop i u = [] :=
          List.drop_eq_nil_of_le (Nat.le_of_lt hright)
        rw [hdropu, List.nil_append]
        have hsub : i - u.length = i - u.length - 1 + 1 := by omega
        rw [hsub, List.drop_succ_cons]
        simp
      have hbad :
          List.take r (List.drop (i - u.length - 1) v) = List.replicate r a := by
        simpa [hdrop] using htake
      exact hv _ (by simpa [hlen] using hs) (by simpa [hlen] using hbad)
    · have hi_le : i ≤ u.length := Nat.le_of_not_gt hright
      have hoff : u.length - i < r := by omega
      have hidx : i + (u.length - i) = u.length := Nat.add_sub_of_le hi_le
      have hdropLen : u.length - i < (List.drop i (u ++ b :: v)).length := by
        simp [List.length_drop, htotal]
        omega
      have hgetDrop :
          (List.drop i (u ++ b :: v))[u.length - i]'hdropLen = b := by
        rw [List.getElem_drop]
        simp [hidx]
      have htakeLen : u.length - i < (List.take r (List.drop i (u ++ b :: v))).length := by
        simp [List.length_take, List.length_drop, htotal]
        omega
      have hgetTake :
          (List.take r (List.drop i (u ++ b :: v)))[u.length - i]'htakeLen = b := by
        rw [List.getElem_take]
        exact hgetDrop
      have hbmem : b ∈ List.take r (List.drop i (u ++ b :: v)) :=
        List.mem_iff_getElem.mpr ⟨u.length - i, htakeLen, hgetTake⟩
      have hbrep : b ∈ List.replicate r a := by
        simpa [htake] using hbmem
      exact hb (List.eq_of_mem_replicate hbrep)

end Rime.Paper26
