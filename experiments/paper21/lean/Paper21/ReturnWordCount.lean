import Mathlib
import Paper21.IntegralPoles

/-!
# Paper XXI v2.0 — Return-word counts and the generic pole-count bridge

* `avoidCount k` (`a_k`): labelled words of length `k` whose walk from `∞`
  does not return to `∞` in the first `k` steps, with `a_0 = 1`.
* `returnCount k` (`r_k`): labelled words of length `k` that send `∞` to `∞`.
* A prefix pole is new precisely when the reversed inverse prefix is a
  non-returning word.
* **Bridge theorem**: `∑_w c(w) = ∑_k 3^{d-k} a_k`.
* Last-return decomposition: `∑_j r_j a_{k-j} = 3^k`.
-/

namespace Paper21

open Formalization.UniformModularZeroRoute
open scoped Classical

/-- Reverse a word and invert every letter. -/
def reverseInvWord {k : ℕ} (w : Word k) : Word k :=
  fun i => invLabel (w i.rev)

@[simp] theorem reverseInvWord_reverseInvWord {k : ℕ} (w : Word k) :
    reverseInvWord (reverseInvWord w) = w := by
  funext i
  simp [reverseInvWord, Fin.rev_rev]

theorem reverseInvWord_bijective (k : ℕ) :
    Function.Bijective (@reverseInvWord k) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨reverseInvWord, reverseInvWord_reverseInvWord, reverseInvWord_reverseInvWord⟩

/-- A word is non-returning when the walk from `∞` stays finite through step `k`. -/
def NonReturning {k : ℕ} (w : Word k) : Prop :=
  ∀ m : Fin k, evalPrefixAux ℚ w (m.val + 1) (Nat.succ_le_of_lt m.isLt) none ≠ none

instance {k : ℕ} : DecidablePred (@NonReturning k) := by
  intro w
  unfold NonReturning
  infer_instance

/-- A word returns to infinity after exactly `k` steps. -/
def ReturnsAtEnd {k : ℕ} (w : Word k) : Prop :=
  evalPrefixAux ℚ w k (le_refl k) none = none

instance {k : ℕ} : DecidablePred (@ReturnsAtEnd k) := by
  intro w
  unfold ReturnsAtEnd
  infer_instance

/-- Number of non-returning words of length `k`. -/
def avoidCount (k : ℕ) : ℕ :=
  (Finset.univ.filter (@NonReturning k)).card

/-- Number of words of length `k` that send `∞` to `∞`. -/
def returnCount (k : ℕ) : ℕ :=
  (Finset.univ.filter (@ReturnsAtEnd k)).card

theorem card_label : Fintype.card Label = 3 := by
  decide

theorem card_word (d : ℕ) : Fintype.card (Word d) = 3 ^ d := by
  simp [Word, card_label]

@[simp] theorem avoidCount_zero : avoidCount 0 = 1 := by
  have hnr : ∀ w : Word 0, NonReturning w := fun _ m => nomatch m
  have huniv : Finset.univ.filter (@NonReturning 0) = Finset.univ := by
    ext w; simp [hnr]
  rw [avoidCount, huniv, Finset.card_univ, card_word]
  simp

@[simp] theorem returnCount_zero : returnCount 0 = 1 := by
  have hr : ∀ w : Word 0, ReturnsAtEnd w := fun _ => rfl
  have huniv : Finset.univ.filter (@ReturnsAtEnd 0) = Finset.univ := by
    ext w; simp [hr]
  rw [returnCount, huniv, Finset.card_univ, card_word]
  simp

/-- Restrict a depth-`d` word to its length-`k` prefix. -/
def takePrefix {d : ℕ} (w : Word d) (k : ℕ) (hk : k ≤ d) : Word k :=
  fun i => w ⟨i.val, Nat.lt_of_lt_of_le i.isLt hk⟩

/-- The final `t` letters of a length-`k` word. -/
def takeSuffix {k : ℕ} (w : Word k) (t : ℕ) (ht : t ≤ k) : Word t :=
  fun i => w ⟨k - t + i.val, by
    have hi : i.val < t := i.isLt
    omega⟩

/-- Drop the first letter of a nonempty word. -/
def tailWord {n : ℕ} (w : Word (n + 1)) : Word n :=
  fun i => w i.succ

/-- Drop the last letter of a nonempty word. -/
def initWord {n : ℕ} (w : Word (n + 1)) : Word n :=
  fun i => w i.castSucc

/-- Letters after the length-`k` prefix. -/
def dropPrefix {d : ℕ} (w : Word d) (k : ℕ) (hk : k ≤ d) : Word (d - k) :=
  fun i => w ⟨k + i.val, by
    have hi : i.val < d - k := i.isLt
    omega⟩

/-- Concatenate two labelled words. -/
def appendWord {j m : ℕ} (u : Word j) (v : Word m) : Word (j + m) :=
  fun i =>
    if h : i.val < j then u ⟨i.val, h⟩
    else v ⟨i.val - j, by
      have : i.val < j + m := i.isLt
      omega⟩

theorem evalPrefixAux_takePrefix {d : ℕ} (w : Word d) (k : ℕ) (hk : k ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ k) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ (takePrefix w k hk) m hm x =
        evalPrefixAux ℚ w m (Nat.le_trans hm hk) x
  | 0, _, _ => rfl
  | m + 1, hm, x => by
      simp only [evalPrefixAux]
      rw [evalPrefixAux_takePrefix w k hk m (Nat.le_of_succ_le hm)]
      rfl

theorem evalPrefixInvAux_takePrefix {d : ℕ} (w : Word d) (k : ℕ) (hk : k ≤ d) :
    ∀ (m : ℕ) (hm : m ≤ k) (x : ProjectivePoint ℚ),
      evalPrefixInvAux ℚ (takePrefix w k hk) m hm x =
        evalPrefixInvAux ℚ w m (Nat.le_trans hm hk) x
  | 0, _, _ => rfl
  | m + 1, hm, x => by
      simp only [evalPrefixInvAux]
      rw [evalPrefixInvAux_takePrefix w k hk m (Nat.le_of_succ_le hm)]
      rfl

theorem prefixPole_takePrefix {d : ℕ} (w : Word d) (k : Fin (d + 1)) :
    prefixPole ℚ w k =
      prefixPole ℚ (takePrefix w k.val (Nat.le_of_lt_succ k.isLt))
        ⟨k.val, Nat.lt_succ_self _⟩ := by
  simp only [prefixPole, evalPrefixInv]
  exact (evalPrefixInvAux_takePrefix w k.val (Nat.le_of_lt_succ k.isLt)
    k.val le_rfl none).symm

private theorem evalPrefixAux_first {n : ℕ} (w : Word (n + 1)) :
    ∀ (t : ℕ) (ht : t ≤ n) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ w (t + 1) (Nat.succ_le_succ ht) x =
        evalPrefixAux ℚ (tailWord w) t ht (evalGen ℚ (w 0) x)
  | 0, _, _ => rfl
  | t + 1, ht, x => by
      have ht' : t ≤ n := Nat.le_of_succ_le ht
      change
        evalGen ℚ (w ⟨t + 1, Nat.succ_le_succ ht⟩)
            (evalPrefixAux ℚ w (t + 1) (Nat.succ_le_succ ht') x) =
          evalGen ℚ (tailWord w ⟨t, ht⟩)
            (evalPrefixAux ℚ (tailWord w) t ht' (evalGen ℚ (w 0) x))
      rw [evalPrefixAux_first w t ht' x]
      rfl

private theorem reverseInv_zero {k : ℕ} (u : Word (k + 1)) :
    reverseInvWord u 0 = invLabel (u (Fin.last k)) := by
  simp [reverseInvWord, Fin.rev_zero]

private theorem reverseInv_tail {k : ℕ} (u : Word (k + 1)) :
    tailWord (reverseInvWord u) = reverseInvWord (initWord u) := by
  funext i
  have hidx : i.succ.rev = i.rev.castSucc := by
    apply Fin.ext
    simp [Fin.val_rev, Fin.val_succ, Fin.val_castSucc]
  simp [tailWord, reverseInvWord, initWord, hidx]

private theorem init_takeSuffix_succ {k t : ℕ} (u : Word (k + 1))
    (ht : t + 1 ≤ k + 1) :
    initWord (takeSuffix u (t + 1) ht) =
      takeSuffix (initWord u) t (Nat.succ_le_succ_iff.mp ht) := by
  funext i
  apply congrArg u
  apply Fin.ext
  simp [Fin.val_castSucc]

private theorem takeSuffix_succ_last {k t : ℕ} (u : Word (k + 1))
    (ht : t + 1 ≤ k + 1) :
    takeSuffix u (t + 1) ht (Fin.last t) = u (Fin.last k) := by
  apply congrArg u
  apply Fin.ext
  simp [Fin.val_last]
  omega

private theorem evalPrefixInvAux_init {n : ℕ} (w : Word (n + 1)) :
    ∀ (s : ℕ) (hs : s ≤ n) (y : ProjectivePoint ℚ),
      evalPrefixInvAux ℚ w s (Nat.le_trans hs (Nat.le_succ n)) y =
        evalPrefixInvAux ℚ (initWord w) s hs y
  | 0, _, _ => rfl
  | s + 1, hs, y => by
      have hs' : s ≤ n := Nat.le_of_succ_le hs
      change
        evalPrefixInvAux ℚ w s (Nat.le_trans hs' (Nat.le_succ n))
            (evalGen ℚ (invLabel (w ⟨s, Nat.lt_succ_of_le hs'⟩)) y) =
          evalPrefixInvAux ℚ (initWord w) s hs'
            (evalGen ℚ (invLabel (initWord w ⟨s, hs⟩)) y)
      rw [evalPrefixInvAux_init w s hs']
      rfl

/-- After `t` steps, the reversed inverse walk is the inverse of the length-`t` suffix. -/
theorem reverseInv_eval_eq_suffix_inv :
    ∀ (t k : ℕ) (u : Word k) (ht : t ≤ k) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ (reverseInvWord u) t ht x =
        evalPrefixInvAux ℚ (takeSuffix u t ht) t (le_refl t) x
  | 0, _, _, _, _ => rfl
  | t + 1, k, u, ht, x => by
      cases k with
      | zero => exact (Nat.not_succ_le_zero t ht).elim
      | succ k =>
          have ht' : t ≤ k := Nat.succ_le_succ_iff.mp ht
          have hfirst := evalPrefixAux_first (reverseInvWord u) t ht' x
          rw [hfirst, reverseInv_zero, reverseInv_tail,
            reverseInv_eval_eq_suffix_inv t k (initWord u) ht' _]
          change
            evalPrefixInvAux ℚ (takeSuffix (initWord u) t ht') t (le_refl t)
                (evalGen ℚ (invLabel (u (Fin.last k))) x) =
              evalPrefixInvAux ℚ (takeSuffix u (t + 1) ht) t (Nat.le_succ t)
                (evalGen ℚ (invLabel (takeSuffix u (t + 1) ht ⟨t, Nat.lt_succ_self t⟩)) x)
          rw [show takeSuffix u (t + 1) ht ⟨t, Nat.lt_succ_self t⟩ =
              u (Fin.last k) from takeSuffix_succ_last u ht]
          rw [← init_takeSuffix_succ u ht]
          exact (evalPrefixInvAux_init (takeSuffix u (t + 1) ht) t (le_refl t) _).symm

/-- The length-`k` prefix pole is new iff every earlier prefix pole is different. -/
def NewPoleAt {d : ℕ} (w : Word d) (k : Fin (d + 1)) : Prop :=
  ∀ i : Fin (d + 1), i < k → prefixPole ℚ w i ≠ prefixPole ℚ w k

instance {d : ℕ} (w : Word d) (k : Fin (d + 1)) : Decidable (NewPoleAt w k) := by
  unfold NewPoleAt
  infer_instance

theorem prefixPole_eq_iff_eval_none {d : ℕ} (w : Word d)
    (i k : Fin (d + 1)) :
    prefixPole ℚ w i = prefixPole ℚ w k ↔
      evalPrefix ℚ w k (prefixPole ℚ w i) = none := by
  rw [evalPrefix_eq_none_iff, eq_comm]

private theorem takeSuffix_takePrefix_letter {d i t : ℕ} (w : Word d)
    (hi : i + (t + 1) ≤ d) :
    takeSuffix (takePrefix w (i + (t + 1)) hi) (t + 1) (Nat.le_add_left _ _)
        ⟨t, Nat.lt_succ_self t⟩ =
      w ⟨i + t, Nat.lt_of_succ_le (by
        simpa [Nat.add_assoc, Nat.add_comm t 1] using hi)⟩ := by
  apply congrArg w
  apply Fin.ext
  simp

private theorem takeSuffix_takePrefix_init {d i t : ℕ} (w : Word d)
    (hi : i + (t + 1) ≤ d) :
    initWord (takeSuffix (takePrefix w (i + (t + 1)) hi) (t + 1)
        (Nat.le_add_left _ _)) =
      takeSuffix (takePrefix w (i + t) (Nat.le_of_succ_le (by
        simpa [Nat.add_assoc] using hi))) t (Nat.le_add_left t i) := by
  funext s
  apply congrArg w
  apply Fin.ext
  simp [Fin.val_castSucc]

private theorem evalPrefixAux_init {n : ℕ} (w : Word (n + 1)) :
    ∀ (s : ℕ) (hs : s ≤ n) (y : ProjectivePoint ℚ),
      evalPrefixAux ℚ w s (Nat.le_trans hs (Nat.le_succ n)) y =
        evalPrefixAux ℚ (initWord w) s hs y
  | 0, _, _ => rfl
  | s + 1, hs, y => by
      have hs' : s ≤ n := Nat.le_of_succ_le hs
      change
        evalGen ℚ (w ⟨s, Nat.lt_succ_of_le hs'⟩)
            (evalPrefixAux ℚ w s (Nat.le_trans hs' (Nat.le_succ n)) y) =
          evalGen ℚ (initWord w ⟨s, hs⟩)
            (evalPrefixAux ℚ (initWord w) s hs' y)
      rw [evalPrefixAux_init w s hs']
      rfl

theorem evalPrefixAux_append_left {d : ℕ} (w : Word d) :
    ∀ (i t : ℕ) (hi : i + t ≤ d) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ w (i + t) hi x =
        evalPrefixAux ℚ (takeSuffix (takePrefix w (i + t) hi) t (Nat.le_add_left t i))
          t (le_refl t)
          (evalPrefixAux ℚ w i (Nat.le_trans (Nat.le_add_right i t) hi) x)
  | _, 0, _, _ => rfl
  | i, t + 1, hi, x => by
      have hi' : i + t ≤ d := Nat.le_of_succ_le (by simpa [Nat.add_assoc] using hi)
      have hletter := takeSuffix_takePrefix_letter (i := i) (t := t) w hi
      have hinit := takeSuffix_takePrefix_init (i := i) (t := t) w hi
      change
        evalGen ℚ (w ⟨i + t, Nat.lt_of_succ_le (by
            simpa [Nat.add_assoc, Nat.add_comm t 1] using hi)⟩)
            (evalPrefixAux ℚ w (i + t) hi' x) =
          evalGen ℚ
              (takeSuffix (takePrefix w (i + (t + 1)) hi) (t + 1)
                (Nat.le_add_left _ _) ⟨t, Nat.lt_succ_self t⟩)
            (evalPrefixAux ℚ
              (takeSuffix (takePrefix w (i + (t + 1)) hi) (t + 1)
                (Nat.le_add_left _ _)) t (Nat.le_succ t)
              (evalPrefixAux ℚ w i
                (Nat.le_trans (Nat.le_add_right i (t + 1)) hi) x))
      rw [hletter, evalPrefixAux_append_left w i t hi' x]
      rw [evalPrefixAux_init
        (takeSuffix (takePrefix w (i + (t + 1)) hi) (t + 1) (Nat.le_add_left _ _))
        t (le_refl t)]
      rw [hinit]

theorem suffix_fixes_infinity_iff_inv_returns {k : ℕ} (u : Word k)
    (t : ℕ) (ht : t ≤ k) :
    evalPrefixAux ℚ (takeSuffix u t ht) t (le_refl t) none = none ↔
      evalPrefixInvAux ℚ (takeSuffix u t ht) t (le_refl t) none = none := by
  constructor
  · intro h
    have := congrArg (evalPrefixInvAux ℚ (takeSuffix u t ht) t (le_refl t)) h
    simpa [evalPrefixAux_inv_left] using this.symm
  · intro h
    have := congrArg (evalPrefixAux ℚ (takeSuffix u t ht) t (le_refl t)) h
    simpa [evalPrefixAux_inv_right] using this.symm

private theorem takeSuffix_of_prefix {d : ℕ} (w : Word d) (k t : ℕ)
    (hk : k ≤ d) (ht : t ≤ k) :
    takeSuffix (takePrefix w k hk) t ht =
      takeSuffix (takePrefix w (k - t + t) (by omega)) t (Nat.le_add_left t (k - t)) := by
  funext s
  apply congrArg w
  apply Fin.ext
  simp

/-- The `k`-th prefix pole is new iff the reversed inverse prefix never returns to `∞`. -/
theorem newPoleAt_iff_reverseInv_nonReturning {d : ℕ} (w : Word d)
    (k : Fin (d + 1)) :
    NewPoleAt w k ↔
      NonReturning
        (reverseInvWord (takePrefix w k.val (Nat.le_of_lt_succ k.isLt))) := by
  let u := takePrefix w k.val (Nat.le_of_lt_succ k.isLt)
  constructor
  · intro hnew m hret
    let t := m.val + 1
    have ht : t ≤ k.val := Nat.succ_le_of_lt m.isLt
    let i : Fin (d + 1) := ⟨k.val - t, by omega⟩
    have hik : i < k := by
      change k.val - t < k.val
      omega
    have hret' :
        evalPrefixInvAux ℚ (takeSuffix u t ht) t (le_refl t) none = none := by
      have := reverseInv_eval_eq_suffix_inv t k.val u ht none
      exact this ▸ hret
    have hfix :
        evalPrefixAux ℚ (takeSuffix u t ht) t (le_refl t) none = none :=
      (suffix_fixes_infinity_iff_inv_returns u t ht).mpr hret'
    have hpole : prefixPole ℚ w i = prefixPole ℚ w k := by
      rw [prefixPole_eq_iff_eval_none]
      have hi_inf : evalPrefix ℚ w i (prefixPole ℚ w i) = none :=
        evalPrefix_inv_right ℚ w i none
      have hsum : i.val + t = k.val := Nat.sub_add_cancel ht
      have hk_le : k.val ≤ d := Nat.le_of_lt_succ k.isLt
      have hcomp :=
        evalPrefixAux_append_left w i.val t (by simpa [hsum] using hk_le)
          (prefixPole ℚ w i)
      have hsuff :
          takeSuffix (takePrefix w (i.val + t) (by simpa [hsum] using hk_le)) t
              (Nat.le_add_left t i.val) =
            takeSuffix u t ht := by
        funext s
        apply congrArg w
        apply Fin.ext
        simp [hsum]
      calc
        evalPrefix ℚ w k (prefixPole ℚ w i)
            = evalPrefixAux ℚ w k.val hk_le (prefixPole ℚ w i) := rfl
        _ = evalPrefixAux ℚ w (i.val + t) (by simpa [hsum] using hk_le)
              (prefixPole ℚ w i) := by simp [hsum]
        _ = evalPrefixAux ℚ (takeSuffix u t ht) t (le_refl t)
              (evalPrefixAux ℚ w i.val
                (Nat.le_trans (Nat.le_of_lt hik) hk_le)
                (prefixPole ℚ w i)) := by
              simpa [hsuff] using hcomp
        _ = none := by
              rw [show evalPrefixAux ℚ w i.val
                  (Nat.le_trans (Nat.le_of_lt hik) hk_le)
                  (prefixPole ℚ w i) = none from hi_inf]
              exact hfix
    exact hnew i hik hpole
  · intro hret i hik hpole
    let t := k.val - i.val
    have htpos : 0 < t := Nat.sub_pos_of_lt hik
    have ht : t ≤ k.val := Nat.sub_le _ _
    let m : Fin k.val := ⟨t - 1, by omega⟩
    have hfix : evalPrefix ℚ w k (prefixPole ℚ w i) = none :=
      (prefixPole_eq_iff_eval_none w i k).mp hpole
    have hi_inf : evalPrefix ℚ w i (prefixPole ℚ w i) = none :=
      evalPrefix_inv_right ℚ w i none
    have hsum : i.val + t = k.val := Nat.add_sub_of_le (le_of_lt hik)
    have hk_le : k.val ≤ d := Nat.le_of_lt_succ k.isLt
    have hcomp :=
      evalPrefixAux_append_left w i.val t (by simpa [hsum] using hk_le)
        (prefixPole ℚ w i)
    have hsuff :
        takeSuffix (takePrefix w (i.val + t) (by simpa [hsum] using hk_le)) t
            (Nat.le_add_left t i.val) =
          takeSuffix u t ht := by
      funext s
      apply congrArg w
      apply Fin.ext
      simp [hsum]
    have hsuffix_fix :
        evalPrefixAux ℚ (takeSuffix u t ht) t (le_refl t) none = none := by
      have hmid :
          evalPrefixAux ℚ w (i.val + t) (by simpa [hsum] using hk_le)
            (prefixPole ℚ w i) = none := by
        simpa [evalPrefix, hsum] using hfix
      have hs := hcomp
      rw [hmid] at hs
      have hinter :
          evalPrefixAux ℚ w i.val (Nat.le_trans (le_of_lt hik) hk_le)
            (prefixPole ℚ w i) = none := hi_inf
      rw [hinter] at hs
      simpa [hsuff] using hs.symm
    have hinv :
        evalPrefixInvAux ℚ (takeSuffix u t ht) t (le_refl t) none = none :=
      (suffix_fixes_infinity_iff_inv_returns u t ht).mp hsuffix_fix
    have hretm :
        evalPrefixAux ℚ (reverseInvWord u) (m.val + 1)
          (Nat.succ_le_of_lt m.isLt) none = none := by
      have ht' : m.val + 1 = t := by
        simp [m]
        omega
      have := reverseInv_eval_eq_suffix_inv t k.val u ht none
      simpa [ht'] using this.trans hinv
    exact hret m hretm

/-- First-occurrence count equals the number of distinct values. -/
theorem card_image_eq_firstOccurrences {α : Type*} [DecidableEq α] {d : ℕ}
    (f : Fin (d + 1) → α) :
    (Finset.univ.image f).card =
      (Finset.univ.filter fun k : Fin (d + 1) => ∀ i, i < k → f i ≠ f k).card := by
  refine Eq.symm (Finset.card_bij (fun k _ => f k) ?_ ?_ ?_)
  · intro k hk
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨k, rfl⟩
  · intro k1 hk1 k2 hk2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
    rcases lt_trichotomy k1 k2 with h | h | h
    · exact (hk2 k1 h heq).elim
    · exact h
    · exact (hk1 k2 h heq.symm).elim
  · intro y hy
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hy
    let s : Finset (Fin (d + 1)) := Finset.univ.filter fun k => f k = y
    have hs : s.Nonempty := by
      rcases hy with ⟨k, hk⟩
      exact ⟨k, by simp [s, hk]⟩
    let k := s.min' hs
    refine ⟨k, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro i hik hfi
      have hk : f k = y := by
        have : k ∈ s := Finset.min'_mem s hs
        simpa [s] using this
      have hi : i ∈ s := by simp [s, hfi, hk]
      exact (not_le_of_gt hik) (Finset.min'_le s i hi)
    · have : k ∈ s := Finset.min'_mem s hs
      simpa [s] using this

theorem distinctRatPoleCount_eq_newPoleCount {d : ℕ} (w : Word d) :
    distinctRatPoleCount w =
      (Finset.univ.filter fun k : Fin (d + 1) => NewPoleAt w k).card := by
  simpa [distinctRatPoleCount, NewPoleAt] using
    card_image_eq_firstOccurrences (prefixPole ℚ w)

/-- Every length-`k` prefix extends to exactly `3^{d-k}` words of length `d`. -/
theorem card_words_with_prefix {d k : ℕ} (hk : k ≤ d) (u : Word k) :
    (Finset.univ.filter fun w : Word d => takePrefix w k hk = u).card =
      3 ^ (d - k) := by
  let e : {w : Word d // takePrefix w k hk = u} ≃ Word (d - k) :=
    { toFun := fun w => dropPrefix w.1 k hk
      invFun := fun v =>
        ⟨appendWord (j := k) (m := d - k) u v ∘ Fin.cast (Nat.add_sub_of_le hk).symm,
          by
            funext i
            have hi : i.val < k := i.isLt
            simp [takePrefix, appendWord, hi]⟩
      left_inv := by
        intro w
        apply Subtype.ext
        funext i
        by_cases h : i.val < k
        · have := congrFun w.2 ⟨i.val, h⟩
          simp [appendWord, Fin.cast, h]
          exact this.symm
        · have hi : i.val - k < d - k := by
            have : i.val < d := i.isLt
            omega
          simp [appendWord, dropPrefix, Fin.cast, h]
          apply congrArg w.1
          apply Fin.ext
          simp
          omega
      right_inv := by
        intro v
        funext i
        have : ¬ k + i.val < k := by omega
        simp [dropPrefix, appendWord, Fin.cast, this] }
  have hcard :
      (Finset.univ.filter fun w : Word d => takePrefix w k hk = u).card =
        Fintype.card {w : Word d // takePrefix w k hk = u} := by
    simp [Fintype.card_subtype]
  rw [hcard, Fintype.card_congr e, card_word]

theorem newPoleAt_depends_on_prefix {d : ℕ} (w : Word d) (k : Fin (d + 1)) :
    NewPoleAt w k ↔
      NewPoleAt (takePrefix w k.val (Nat.le_of_lt_succ k.isLt))
        ⟨k.val, Nat.lt_succ_self _⟩ := by
  have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  constructor
  · intro h i hik
    have hi_d : i.val < d + 1 :=
      Nat.lt_of_lt_of_le i.isLt (Nat.succ_le_succ hk)
    have hik' : (⟨i.val, hi_d⟩ : Fin (d + 1)) < k := hik
    have := h ⟨i.val, hi_d⟩ hik'
    have hp_i :
        prefixPole ℚ (takePrefix w k.val hk) i =
          prefixPole ℚ w ⟨i.val, hi_d⟩ := by
      simp only [prefixPole, evalPrefixInv]
      exact evalPrefixInvAux_takePrefix w k.val hk
        i.val (Nat.le_of_lt_succ i.isLt) none
    have hp_k := prefixPole_takePrefix w k
    intro heq
    apply this
    calc
      prefixPole ℚ w ⟨i.val, hi_d⟩
          = prefixPole ℚ (takePrefix w k.val hk) i := hp_i.symm
      _ = prefixPole ℚ (takePrefix w k.val hk) ⟨k.val, Nat.lt_succ_self _⟩ := heq
      _ = prefixPole ℚ w k := hp_k.symm
  · intro h i hik
    have hi_k : i.val < k.val + 1 := Nat.lt_succ_of_lt hik
    have hp_i :
        prefixPole ℚ w i =
          prefixPole ℚ (takePrefix w k.val hk) ⟨i.val, hi_k⟩ := by
      simp only [prefixPole, evalPrefixInv]
      exact (evalPrefixInvAux_takePrefix w k.val hk
        i.val (Nat.le_of_lt hik) none).symm
    have hp_k := prefixPole_takePrefix w k
    intro heq
    apply h ⟨i.val, hi_k⟩ hik
    calc
      prefixPole ℚ (takePrefix w k.val hk) ⟨i.val, hi_k⟩
          = prefixPole ℚ w i := hp_i.symm
      _ = prefixPole ℚ w k := heq
      _ = prefixPole ℚ (takePrefix w k.val hk) ⟨k.val, _⟩ := hp_k

theorem card_newPole_prefixes (k : ℕ) :
    (Finset.univ.filter fun u : Word k =>
      NewPoleAt u ⟨k, Nat.lt_succ_self k⟩).card = avoidCount k := by
  refine Finset.card_bij (fun u _ => reverseInvWord u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have := (newPoleAt_iff_reverseInv_nonReturning u ⟨k, Nat.lt_succ_self k⟩).mp hu
    have htake : takePrefix u k le_rfl = u := by
      funext i; rfl
    simpa [htake] using this
  · intro u1 _ u2 _ heq
    exact (reverseInvWord_bijective k).1 heq
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    refine ⟨reverseInvWord r, ?_, reverseInvWord_reverseInvWord r⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have htake : takePrefix (reverseInvWord r) k le_rfl = reverseInvWord r := by
      funext i; rfl
    exact (newPoleAt_iff_reverseInv_nonReturning
      (reverseInvWord r) ⟨k, Nat.lt_succ_self k⟩).mpr (by simpa [htake] using hr)

theorem sum_newPoleAt (d : ℕ) (k : Fin (d + 1)) :
    ∑ w : Word d, (if NewPoleAt w k then 1 else 0) =
      3 ^ (d - k.val) * avoidCount k.val := by
  have hk : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  let P := Finset.univ.filter fun u : Word k.val =>
    NewPoleAt u ⟨k.val, Nat.lt_succ_self _⟩
  have hsplit :
      (Finset.univ.filter fun w : Word d => NewPoleAt w k) =
        P.biUnion fun u =>
          Finset.univ.filter fun w : Word d => takePrefix w k.val hk = u := by
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, P]
    constructor
    · intro hw
      refine ⟨takePrefix w k.val hk, ?_, rfl⟩
      exact (newPoleAt_depends_on_prefix w k).mp hw
    · rintro ⟨u, hu, hpref⟩
      exact (newPoleAt_depends_on_prefix w k).mpr (by simpa [hpref] using hu)
  have hdisj :
      ∀ u ∈ P, ∀ v ∈ P, u ≠ v →
        Disjoint
          (Finset.univ.filter fun w : Word d => takePrefix w k.val hk = u)
          (Finset.univ.filter fun w : Word d => takePrefix w k.val hk = v) := by
    intro u _ v _ huv
    refine Finset.disjoint_left.mpr ?_
    intro w hwu hwv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hwu hwv
    exact huv (hwu.symm.trans hwv)
  have hcard :
      (Finset.univ.filter fun w : Word d => NewPoleAt w k).card =
        P.card * 3 ^ (d - k.val) := by
    rw [hsplit, Finset.card_biUnion hdisj]
    simp_rw [card_words_with_prefix hk]
    simp [Finset.sum_const, mul_comm]
  have hsum :
      ∑ w : Word d, (if NewPoleAt w k then 1 else 0) =
        (Finset.univ.filter fun w : Word d => NewPoleAt w k).card :=
    Finset.sum_boole _ _
  rw [hsum, hcard, card_newPole_prefixes, mul_comm]

/-- **Bridge theorem**: `∑_w c(w) = ∑_{k=0}^d 3^{d-k} a_k`. -/
theorem sum_distinctRatPoleCount_eq_avoid (d : ℕ) :
    ∑ w : Word d, distinctRatPoleCount w =
      ∑ k : Fin (d + 1), 3 ^ (d - k.val) * avoidCount k.val := by
  calc
    ∑ w : Word d, distinctRatPoleCount w
        = ∑ w : Word d, ∑ k : Fin (d + 1), (if NewPoleAt w k then 1 else 0) := by
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [distinctRatPoleCount_eq_newPoleCount, Finset.card_filter]
    _ = ∑ k : Fin (d + 1), ∑ w : Word d, (if NewPoleAt w k then 1 else 0) := by
          rw [Finset.sum_comm]
    _ = ∑ k : Fin (d + 1), 3 ^ (d - k.val) * avoidCount k.val := by
          refine Finset.sum_congr rfl fun k _ => sum_newPoleAt d k

/-- Generic nonzero count in terms of non-returning words. -/
theorem generic_nonzero_count_eq_avoid (d : ℕ) :
    ∑ w : Word d, (distinctRatPoleCount w + 1) =
      3 ^ d + ∑ k : Fin (d + 1), 3 ^ (d - k.val) * avoidCount k.val := by
  rw [Finset.sum_add_distrib, sum_distinctRatPoleCount_eq_avoid, ← card_word]
  simp [Finset.sum_const, Finset.card_univ, add_comm]

/-! ## Last-return decomposition -/

/-- Join a length-`j` prefix to a complementary suffix. -/
def joinWord {k j : ℕ} (hj : j ≤ k) (u : Word j) (v : Word (k - j)) : Word k :=
  fun i =>
    if h : i.val < j then u ⟨i.val, h⟩
    else v ⟨i.val - j, by
      have : i.val < k := i.isLt
      omega⟩

theorem takePrefix_joinWord {k j : ℕ} (hj : j ≤ k) (u : Word j) (v : Word (k - j)) :
    takePrefix (joinWord hj u v) j hj = u := by
  funext i
  have : i.val < j := i.isLt
  simp [takePrefix, joinWord, this]

theorem dropPrefix_joinWord {k j : ℕ} (hj : j ≤ k) (u : Word j) (v : Word (k - j)) :
    dropPrefix (joinWord hj u v) j hj = v := by
  funext i
  have : ¬ j + i.val < j := by omega
  simp [dropPrefix, joinWord, this]

theorem joinWord_take_drop {k j : ℕ} (hj : j ≤ k) (w : Word k) :
    joinWord hj (takePrefix w j hj) (dropPrefix w j hj) = w := by
  funext i
  by_cases h : i.val < j
  · simp [joinWord, takePrefix, h]
  · simp [joinWord, dropPrefix, h]
    apply congrArg w
    apply Fin.ext
    simp
    omega

private theorem evalPrefixAux_join_left {k j : ℕ} (hj : j ≤ k)
    (u : Word j) (v : Word (k - j)) :
    ∀ (t : ℕ) (ht : t ≤ j) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ (joinWord hj u v) t (Nat.le_trans ht hj) x =
        evalPrefixAux ℚ u t ht x
  | 0, _, _ => rfl
  | t + 1, ht, x => by
      have ht' : t ≤ j := Nat.le_of_succ_le ht
      have hletter : joinWord hj u v ⟨t, Nat.lt_of_succ_le (Nat.le_trans ht hj)⟩ =
          u ⟨t, ht⟩ := by
        have : t < j := ht
        simp [joinWord, this]
      change
        evalGen ℚ (joinWord hj u v ⟨t, _⟩)
            (evalPrefixAux ℚ (joinWord hj u v) t _ x) =
          evalGen ℚ (u ⟨t, ht⟩) (evalPrefixAux ℚ u t ht' x)
      rw [hletter, evalPrefixAux_join_left hj u v t ht' x]

private theorem evalPrefixAux_join {k j : ℕ} (hj : j ≤ k)
    (u : Word j) (v : Word (k - j)) :
    ∀ (t : ℕ) (ht : t ≤ k - j) (x : ProjectivePoint ℚ),
      evalPrefixAux ℚ (joinWord hj u v) (j + t)
          (by
            have := Nat.add_sub_of_le hj
            omega) x =
        evalPrefixAux ℚ v t ht (evalPrefixAux ℚ u j (le_refl j) x)
  | 0, _, x => by
      simpa [evalPrefixAux] using evalPrefixAux_join_left hj u v j (le_refl j) x
  | t + 1, ht, x => by
      have ht' : t ≤ k - j := Nat.le_of_succ_le ht
      have hletter :
          joinWord hj u v ⟨j + t, by
            have := Nat.add_sub_of_le hj
            omega⟩ = v ⟨t, ht⟩ := by
        have : ¬ j + t < j := by omega
        simp [joinWord, this]
      change
        evalGen ℚ (joinWord hj u v ⟨j + t, _⟩)
            (evalPrefixAux ℚ (joinWord hj u v) (j + t) _ x) =
          evalGen ℚ (v ⟨t, ht⟩)
            (evalPrefixAux ℚ v t ht' (evalPrefixAux ℚ u j (le_refl j) x))
      rw [hletter, evalPrefixAux_join hj u v t ht' x]

/-- The walk is at infinity after `m` steps. -/
def HitsInfinity {k : ℕ} (w : Word k) (m : Fin (k + 1)) : Prop :=
  evalPrefixAux ℚ w m.val (Nat.le_of_lt_succ m.isLt) none = none

instance {k : ℕ} (w : Word k) : DecidablePred (HitsInfinity w) := by
  intro m
  unfold HitsInfinity
  infer_instance

theorem hitsInfinity_zero {k : ℕ} (w : Word k) : HitsInfinity w 0 := rfl

/-- Last visit to infinity, including time `0`. -/
def lastReturnIndex {k : ℕ} (w : Word k) : Fin (k + 1) :=
  (Finset.univ.filter (HitsInfinity w)).max'
    ⟨0, by simp [hitsInfinity_zero]⟩

theorem lastReturnIndex_hits {k : ℕ} (w : Word k) :
    HitsInfinity w (lastReturnIndex w) := by
  have := Finset.max'_mem (Finset.univ.filter (HitsInfinity w))
    ⟨0, by simp [hitsInfinity_zero]⟩
  simpa [lastReturnIndex] using this

theorem lastReturnIndex_greatest {k : ℕ} (w : Word k) {m : Fin (k + 1)}
    (hm : HitsInfinity w m) : m ≤ lastReturnIndex w :=
  Finset.le_max' _ _ (by simp [hm])

theorem returnsAtEnd_takePrefix_last {k : ℕ} (w : Word k) :
    ReturnsAtEnd (takePrefix w (lastReturnIndex w).val
      (Nat.le_of_lt_succ (lastReturnIndex w).isLt)) := by
  have hj : (lastReturnIndex w).val ≤ k :=
    Nat.le_of_lt_succ (lastReturnIndex w).isLt
  have hhit := lastReturnIndex_hits w
  simpa [ReturnsAtEnd, HitsInfinity,
    evalPrefixAux_takePrefix w (lastReturnIndex w).val hj] using hhit

theorem nonReturning_dropPrefix_last {k : ℕ} (w : Word k) :
    NonReturning (dropPrefix w (lastReturnIndex w).val
      (Nat.le_of_lt_succ (lastReturnIndex w).isLt)) := by
  intro m
  let j := (lastReturnIndex w).val
  have hj : j ≤ k := Nat.le_of_lt_succ (lastReturnIndex w).isLt
  have hmle : m.val + 1 ≤ k - j := Nat.succ_le_of_lt m.isLt
  have hsum : j + (m.val + 1) ≤ k := by omega
  let u := takePrefix w j hj
  let v := dropPrefix w j hj
  have hword : joinWord hj u v = w := joinWord_take_drop hj w
  have hret : evalPrefixAux ℚ u j (le_refl j) none = none :=
    returnsAtEnd_takePrefix_last w
  intro hnone
  have hhit : HitsInfinity w ⟨j + (m.val + 1), Nat.lt_succ_of_le hsum⟩ := by
    simp only [HitsInfinity]
    have heval :
        evalPrefixAux ℚ w (j + (m.val + 1)) hsum none =
          evalPrefixAux ℚ v (m.val + 1) hmle
            (evalPrefixAux ℚ u j (le_refl j) none) := by
      have := evalPrefixAux_join hj u v (m.val + 1) hmle none
      simpa [hword] using this
    rw [heval, hret]
    exact hnone
  have hle := lastReturnIndex_greatest w hhit
  have : j + (m.val + 1) ≤ j := hle
  omega

theorem lastReturnIndex_join {k j : ℕ} (hj : j ≤ k)
    {u : Word j} {v : Word (k - j)}
    (hu : ReturnsAtEnd u) (hv : NonReturning v) :
    lastReturnIndex (joinWord hj u v) = ⟨j, Nat.lt_succ_of_le hj⟩ := by
  let w := joinWord hj u v
  have hhitj : HitsInfinity w ⟨j, Nat.lt_succ_of_le hj⟩ := by
    simp only [HitsInfinity, w]
    have := evalPrefixAux_join_left hj u v j (le_refl j) none
    simpa [ReturnsAtEnd] using this.trans hu
  apply le_antisymm
  · -- no later hit
    refine Finset.max'_le _ _ _ ?_
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
    by_contra hgt
    have hlt : j < m.val := Nat.lt_of_not_ge (by
      intro hle
      exact hgt hle)
    let t : Fin (k - j) := ⟨m.val - j - 1, by
      have : m.val ≤ k := Nat.le_of_lt_succ m.isLt
      omega⟩
    have ht : t.val + 1 = m.val - j := by
      simp [t]
      omega
    have hnone :
        evalPrefixAux ℚ v (t.val + 1)
          (Nat.succ_le_of_lt t.isLt) none = none := by
      have hsum : j + (t.val + 1) = m.val := by omega
      have heval := evalPrefixAux_join hj u v (t.val + 1)
        (Nat.succ_le_of_lt t.isLt) none
      have hstart : evalPrefixAux ℚ u j (le_refl j) none = none := hu
      have hm' : evalPrefixAux ℚ w m.val (Nat.le_of_lt_succ m.isLt) none = none := hm
      -- transport the hit at `m` back to the suffix
      have : evalPrefixAux ℚ w (j + (t.val + 1))
          (by omega) none = none := by
        simpa [hsum] using hm'
      rw [heval, hstart] at this
      exact this
    exact hv t hnone
  · exact lastReturnIndex_greatest w hhitj

theorem returnsAtEnd_of_lastReturn {k : ℕ} (w : Word k) (j : Fin (k + 1))
    (hj : lastReturnIndex w = j) :
    ReturnsAtEnd (takePrefix w j.val (Nat.le_of_lt_succ j.isLt)) := by
  subst hj
  exact returnsAtEnd_takePrefix_last w

theorem nonReturning_of_lastReturn {k : ℕ} (w : Word k) (j : Fin (k + 1))
    (hj : lastReturnIndex w = j) :
    NonReturning (dropPrefix w j.val (Nat.le_of_lt_succ j.isLt)) := by
  subst hj
  exact nonReturning_dropPrefix_last w

/-- Last-return decomposition: `∑_j r_j a_{k-j} = 3^k`. -/
theorem last_return_decomposition (k : ℕ) :
    ∑ j : Fin (k + 1), returnCount j.val * avoidCount (k - j.val) = 3 ^ k := by
  have hpart :
      (Finset.univ : Finset (Word k)).card =
        ∑ j : Fin (k + 1),
          (Finset.univ.filter fun w : Word k => lastReturnIndex w = j).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext w
      simp
    · intro j _ j' _ hne
      refine Finset.disjoint_left.mpr ?_
      intro w hw hw'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw hw'
      exact hne (hw.symm.trans hw')
  have hfiber : ∀ j : Fin (k + 1),
      (Finset.univ.filter fun w : Word k => lastReturnIndex w = j).card =
        returnCount j.val * avoidCount (k - j.val) := by
    intro j
    let hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
    let R := Finset.univ.filter (@ReturnsAtEnd j.val)
    let A := Finset.univ.filter (@NonReturning (k - j.val))
    have hbij :
        (Finset.univ.filter fun w : Word k => lastReturnIndex w = j).card =
          (R ×ˢ A).card := by
      refine Finset.card_bij
        (fun w _ => (takePrefix w j.val hj, dropPrefix w j.val hj)) ?_ ?_ ?_
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        simp only [Finset.mem_product, R, A, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨returnsAtEnd_of_lastReturn w j hw, nonReturning_of_lastReturn w j hw⟩
      · intro w1 hw1 w2 hw2 heq
        have h1 := joinWord_take_drop hj w1
        have h2 := joinWord_take_drop hj w2
        simp only [Prod.mk.injEq] at heq
        rw [← h1, ← h2, heq.1, heq.2]
      · intro uv huv
        rcases uv with ⟨u, v⟩
        simp only [Finset.mem_product, R, A, Finset.mem_filter, Finset.mem_univ,
          true_and] at huv
        refine ⟨joinWord hj u v, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact lastReturnIndex_join hj huv.1 huv.2
        · simp [takePrefix_joinWord, dropPrefix_joinWord]
    rw [hbij, Finset.card_product, returnCount, avoidCount]
  calc
    ∑ j : Fin (k + 1), returnCount j.val * avoidCount (k - j.val)
        = ∑ j : Fin (k + 1),
            (Finset.univ.filter fun w : Word k => lastReturnIndex w = j).card := by
          refine Finset.sum_congr rfl fun j _ => (hfiber j).symm
    _ = (Finset.univ : Finset (Word k)).card := hpart.symm
    _ = 3 ^ k := by rw [Finset.card_univ, card_word]

end Paper21
