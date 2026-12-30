import Formalization.TAIII
import Mathlib.Data.List.TakeWhile
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Paper XXVI v2.0: Section 6 completion

* **Proposition 6.2.**  For every alphabet size k ≥ 2 and reset length r ≥ 1,
  the advance/reset automaton on states 0, …, r with sink z = r has a^r as a
  reset word of length r, and no shorter word merges the pair {0, z}.  A word
  merges {0, z} if and only if it contains a^r as a contiguous factor, and
  every such word resets every state.  Hence the pair {0, z} and the full
  state set synchronize exactly at the first occurrence of a^r, whose mean
  waiting time is Σ_{j=1}^r k^j = (k^(r+1) - k)/(k - 1) by the classical
  border formula for the constant word (all border lengths).  The waiting-time
  formula itself is the classical input and is not re-derived here.
* **Proposition 6.3.**  For r ≥ 2, a word of length r has a border of length
  r - 1 if and only if it is constant, if and only if every length
  1, …, r is a border.  The equality mechanism is recorded algebraically:
  a nonnegative difference with expectation zero vanishes, and equality in
  the envelope forces the border set to be complete.
-/

namespace Rime.Paper26

open scoped BigOperators

/-! ### Proposition 6.2: the k-letter advance/reset automaton -/

/-- Letters: `0` is the advance letter a, every other letter resets. -/
abbrev KLetter (k : ℕ) := Fin k

/-- Advance/reset step on states 0, …, r, with sink r. -/
def arStep (r : ℕ) {k : ℕ} (c : KLetter k) (x : ℕ) : ℕ :=
  if x < r then (if c.val = 0 then x + 1 else 0) else x

/-- Action of a word, left to right. -/
def arRun (r : ℕ) {k : ℕ} (w : List (KLetter k)) (x : ℕ) : ℕ :=
  w.foldl (fun y c => arStep r c y) x

theorem arRun_append (r : ℕ) {k : ℕ} (u v : List (KLetter k)) (x : ℕ) :
    arRun r (u ++ v) x = arRun r v (arRun r u x) := by
  unfold arRun
  rw [List.foldl_append]

theorem arStep_sink (r : ℕ) {k : ℕ} (c : KLetter k) : arStep r c r = r := by
  unfold arStep
  simp

theorem arRun_sink (r : ℕ) {k : ℕ} (w : List (KLetter k)) : arRun r w r = r := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w c ih =>
      unfold arRun at *
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      rw [ih, arStep_sink]

theorem arStep_le (r : ℕ) {k : ℕ} (c : KLetter k) {x : ℕ} (hx : x ≤ r) : arStep r c x ≤ r := by
  unfold arStep
  split_ifs <;> omega

theorem arRun_le (r : ℕ) {k : ℕ} (w : List (KLetter k)) {x : ℕ} (hx : x ≤ r) :
    arRun r w x ≤ r := by
  induction w using List.reverseRecOn generalizing x with
  | nil => exact hx
  | append_singleton w c ih =>
      unfold arRun at *
      rw [List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil]
      exact arStep_le r c (ih hx)

/-- The advance letter. -/
def advLetter {k : ℕ} (hk : 1 ≤ k) : KLetter k := ⟨0, by omega⟩

/-- The word a^t. -/
def advWord {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : List (KLetter k) :=
  List.replicate t (advLetter hk)

theorem advWord_length {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : (advWord hk t).length = t := by
  simp [advWord]

theorem arRun_adv {r k : ℕ} (hk : 1 ≤ k) :
    ∀ t x, x ≤ r → arRun r (advWord hk t) x = min (x + t) r := by
  intro t
  induction t with
  | zero =>
      intro x hx
      simp [advWord, arRun, min_eq_left hx]
  | succ t ih =>
      intro x hx
      have hsplit : advWord hk (t + 1) = advWord hk t ++ [advLetter hk] := by
        simp [advWord, List.replicate_succ']
      rw [hsplit, arRun_append, ih x hx]
      show arStep r (advLetter hk) (min (x + t) r) = min (x + (t + 1)) r
      unfold arStep advLetter
      by_cases h : min (x + t) r < r
      · simp only [h, ↓reduceIte]
        omega
      · simp only [h, ↓reduceIte]
        omega

/-- a^r resets every state. -/
theorem adv_resets {r k : ℕ} (hk : 1 ≤ k) {x : ℕ} (hx : x ≤ r) :
    arRun r (advWord hk r) x = r := by
  rw [arRun_adv hk r x hx]
  omega

/-- A word contains a^r as a contiguous factor. -/
def HasAdvRun {k : ℕ} (hk : 1 ≤ k) (r : ℕ) (w : List (KLetter k)) : Prop :=
  ∃ u v, w = u ++ advWord hk r ++ v

/-- Length of the trailing run of advance letters. -/
def trailAdv {k : ℕ} (w : List (KLetter k)) : ℕ :=
  (w.reverse.takeWhile (fun c => c.val = 0)).length

theorem trailAdv_append_singleton {k : ℕ} (w : List (KLetter k)) (c : KLetter k) :
    trailAdv (w ++ [c]) = if c.val = 0 then trailAdv w + 1 else 0 := by
  unfold trailAdv
  rw [List.reverse_append]
  by_cases hc : c.val = 0 <;> simp [hc]

theorem trailAdv_suffix {k : ℕ} (hk : 1 ≤ k) (w : List (KLetter k)) :
    ∃ u, w = u ++ advWord hk (trailAdv w) := by
  have hsplit := List.takeWhile_append_dropWhile (l := w.reverse)
    (p := fun c => c.val = 0)
  have hall : ∀ c ∈ w.reverse.takeWhile (fun c => c.val = 0), c = advLetter hk := by
    intro c hc
    have h := List.mem_takeWhile_imp hc
    exact Fin.ext (of_decide_eq_true h)
  have hrep : w.reverse.takeWhile (fun c => c.val = 0) = advWord hk (trailAdv w) := by
    unfold trailAdv advWord
    exact List.eq_replicate_length.mpr hall
  refine ⟨(w.reverse.dropWhile (fun c => c.val = 0)).reverse, ?_⟩
  calc w = w.reverse.reverse := (List.reverse_reverse w).symm
    _ = (w.reverse.takeWhile (fun c => c.val = 0) ++
          w.reverse.dropWhile (fun c => c.val = 0)).reverse := by rw [hsplit]
    _ = (w.reverse.dropWhile (fun c => c.val = 0)).reverse ++
          (w.reverse.takeWhile (fun c => c.val = 0)).reverse := by rw [List.reverse_append]
    _ = (w.reverse.dropWhile (fun c => c.val = 0)).reverse ++ advWord hk (trailAdv w) := by
        rw [hrep]
        congr 1
        unfold advWord
        rw [List.reverse_replicate]

theorem trailAdv_lt_of_not {k : ℕ} (hk : 1 ≤ k) {r : ℕ} {w : List (KLetter k)}
    (h : ¬ HasAdvRun hk r w) : trailAdv w < r := by
  by_contra hge
  push Not at hge
  obtain ⟨u, hu⟩ := trailAdv_suffix hk w
  have hsplit : advWord hk (trailAdv w) = advWord hk r ++ advWord hk (trailAdv w - r) := by
    unfold advWord
    rw [← List.replicate_add]
    congr 1
    omega
  apply h
  refine ⟨u, advWord hk (trailAdv w - r), ?_⟩
  calc w = u ++ advWord hk (trailAdv w) := hu
    _ = u ++ (advWord hk r ++ advWord hk (trailAdv w - r)) := by rw [hsplit]
    _ = u ++ advWord hk r ++ advWord hk (trailAdv w - r) := by rw [List.append_assoc]

theorem not_hasAdvRun_prefix {k : ℕ} {hk : 1 ≤ k} {r : ℕ} {w : List (KLetter k)}
    {c : KLetter k} (h : ¬ HasAdvRun hk r (w ++ [c])) : ¬ HasAdvRun hk r w := by
  rintro ⟨u, v, huv⟩
  exact h ⟨u, v ++ [c], by rw [huv]; simp [List.append_assoc]⟩

/-- Before the first occurrence of a^r, the state reached from 0 is the
trailing run length. -/
theorem ar_state_eq_trail {r k : ℕ} (hk : 1 ≤ k) (_hr : 1 ≤ r) :
    ∀ w : List (KLetter k), ¬ HasAdvRun hk r w → arRun r w 0 = trailAdv w := by
  intro w
  induction w using List.reverseRecOn with
  | nil => intro _; rfl
  | append_singleton w c ih =>
      intro hno
      have hno' := not_hasAdvRun_prefix (hk := hk) hno
      have hprev := ih hno'
      have hprevlt : trailAdv w < r := trailAdv_lt_of_not hk hno'
      rw [arRun_append]
      show arStep r c (arRun r w 0) = trailAdv (w ++ [c])
      rw [hprev, trailAdv_append_singleton]
      unfold arStep
      by_cases hc : c.val = 0
      · simp only [hc, ↓reduceIte]
        rw [if_pos hprevlt]
      · simp only [hc, ↓reduceIte]
        rw [if_pos hprevlt]

/-- A word sends 0 to the sink r if and only if it contains a^r. -/
theorem ar_zero_to_sink_iff {r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) (w : List (KLetter k)) :
    arRun r w 0 = r ↔ HasAdvRun hk r w := by
  constructor
  · intro h
    by_contra hno
    have ht := ar_state_eq_trail hk hr w hno
    have hlt := trailAdv_lt_of_not hk hno
    rw [h] at ht
    omega
  · rintro ⟨u, v, rfl⟩
    rw [arRun_append, arRun_append]
    have h0 : arRun r u 0 ≤ r := arRun_le r u (Nat.zero_le r)
    rw [adv_resets hk h0, arRun_sink]

/-- A word containing a^r resets every state. -/
theorem ar_run_resets_all {r k : ℕ} (hk : 1 ≤ k) {w : List (KLetter k)}
    (hw : HasAdvRun hk r w) {x : ℕ} (hx : x ≤ r) : arRun r w x = r := by
  obtain ⟨u, v, rfl⟩ := hw
  rw [arRun_append, arRun_append]
  have h0 : arRun r u x ≤ r := arRun_le r u hx
  rw [adv_resets hk h0, arRun_sink]

/-- **Proposition 6.2, combinatorial content.**
a^r is a reset word of length r; no shorter word merges {0, r}; and a word
merges {0, r} iff it contains a^r, in which case it resets every state. -/
theorem proposition_6_2 {r k : ℕ} (hk : 2 ≤ k) (hr : 1 ≤ r) :
    (∀ x, x ≤ r → arRun r (advWord (k := k) (by omega) r) x = r) ∧
      (advWord (k := k) (by omega) r).length = r ∧
      (∀ w : List (KLetter k), arRun r w 0 = arRun r w r → r ≤ w.length) ∧
      (∀ w : List (KLetter k),
        (arRun r w 0 = arRun r w r ↔ HasAdvRun (by omega) r w) ∧
          (HasAdvRun (by omega) r w → ∀ x, x ≤ r → arRun r w x = r)) := by
  have hk1 : 1 ≤ k := by omega
  refine ⟨fun x hx => adv_resets hk1 hx, advWord_length _ _, ?_, ?_⟩
  · intro w hw
    rw [arRun_sink] at hw
    have hrun := (ar_zero_to_sink_iff hk1 hr w).mp hw
    obtain ⟨u, v, rfl⟩ := hrun
    simp [advWord]
    omega
  · intro w
    constructor
    · rw [arRun_sink]
      exact ar_zero_to_sink_iff hk1 hr w
    · intro hw x hx
      exact ar_run_resets_all hk1 hw hx

/-- The constant word a^r has every border length, so its border sum is the
envelope (k^(r+1) - k)/(k - 1).  This is the arithmetic endpoint attained in
Proposition 6.2. -/
theorem proposition_6_2_envelope {k r : ℕ} (hk : 2 ≤ k) :
    envelope k r = ((k : ℚ) ^ (r + 1) - (k : ℚ)) / ((k : ℚ) - 1) :=
  envelope_eq_closed (by omega)

/-! ### Proposition 6.3: borders -/

/-- A word of length r, indexed by `Fin r`. -/
abbrev Word (α : Type*) (r : ℕ) := Fin r → α

/-- j is a border length of w (1 ≤ j ≤ r) if the prefix of length j equals the
suffix of length j.  The length r is always a border. -/
def IsBorder {α : Type*} {r : ℕ} (w : Word α r) (j : ℕ) : Prop :=
  1 ≤ j ∧ j ≤ r ∧ ∀ i : ℕ, ∀ _hi : i < j, ∀ h1 : i < r, ∀ h2 : r - j + i < r,
    w ⟨i, h1⟩ = w ⟨r - j + i, h2⟩

/-- The word is constant. -/
def IsConstantWord {α : Type*} {r : ℕ} (w : Word α r) : Prop :=
  ∃ a, ∀ i, w i = a

/-- **Proposition 6.3, border r - 1 implies constant.** -/
theorem border_pred_imp_constant {α : Type*} {r : ℕ} (hr : 2 ≤ r) {w : Word α r}
    (hb : IsBorder w (r - 1)) : IsConstantWord w := by
  obtain ⟨_, _, hbd⟩ := hb
  have hstep : ∀ i : ℕ, ∀ h : i + 1 < r, w ⟨i, by omega⟩ = w ⟨i + 1, h⟩ := by
    intro i h
    have := hbd i (by omega) (by omega) (by omega)
    have e : r - (r - 1) + i = i + 1 := by omega
    simpa [e] using this
  refine ⟨w ⟨0, by omega⟩, ?_⟩
  intro i
  have hall : ∀ t : ℕ, ∀ ht : t < r, w ⟨t, ht⟩ = w ⟨0, by omega⟩ := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
        intro ht
        have hprev := ih (by omega)
        have hs := hstep t ht
        exact hs.symm.trans hprev
  exact hall i.val i.isLt

/-- A constant word has every border length. -/
theorem constant_imp_all_borders {α : Type*} {r : ℕ} {w : Word α r}
    (hc : IsConstantWord w) {j : ℕ} (hj1 : 1 ≤ j) (hjr : j ≤ r) : IsBorder w j := by
  obtain ⟨a, ha⟩ := hc
  refine ⟨hj1, hjr, ?_⟩
  intro i hi h1 h2
  rw [ha, ha]

/-- **Proposition 6.3.** For r ≥ 2, the following are equivalent:
a border of length r - 1; the word is constant; every length 1, …, r is a
border. -/
theorem proposition_6_3_borders {α : Type*} {r : ℕ} (hr : 2 ≤ r) (w : Word α r) :
    (IsBorder w (r - 1) ↔ IsConstantWord w) ∧
      (IsConstantWord w ↔ ∀ j, 1 ≤ j → j ≤ r → IsBorder w j) := by
  constructor
  · constructor
    · exact border_pred_imp_constant hr
    · intro hc
      exact constant_imp_all_borders hc (by omega) (by omega)
  · constructor
    · intro hc j hj1 hjr
      exact constant_imp_all_borders hc hj1 hjr
    · intro hall
      exact border_pred_imp_constant hr (hall (r - 1) (by omega) (by omega))

/-- The border set of a constant word, in zero-based indexing, is the full
range, so its border sum attains the envelope. -/
theorem constant_border_sum {k r : ℕ} (hk : 2 ≤ k) :
    borderSum k (Finset.range r) = ((k : ℚ) ^ (r + 1) - (k : ℚ)) / ((k : ℚ) - 1) := by
  unfold borderSum
  exact envelope_eq_closed (by omega)

/-! ### Equality mechanism -/

/-- If a finite family of nonnegative weights sums to zero, every weight is
zero.  This is the algebraic form of "T_w - τ_p ≥ 0 and E[T_w - τ_p] = 0
implies T_w = τ_p almost surely" on a finite probability space. -/
theorem nonnegative_sum_zero {ι : Type*} (s : Finset ι) (d : ι → ℝ)
    (hd : ∀ i ∈ s, 0 ≤ d i) (hsum : ∑ i ∈ s, d i = 0) :
    ∀ i ∈ s, d i = 0 := by
  intro i hi
  exact (Finset.sum_eq_zero_iff_of_nonneg hd).mp hsum i hi

/-- **Proposition 6.3, envelope equality forces a complete border set.**
If a border sum equals the envelope, every border length is present. -/
theorem border_sum_eq_envelope_iff {k r : ℕ} (hk : 2 ≤ k) {borders : Finset ℕ}
    (hb : borders ⊆ Finset.range r) :
    borderSum k borders = envelope k r ↔ borders = Finset.range r := by
  constructor
  · intro heq
    by_contra hne
    have hss : borders ⊂ Finset.range r := ⟨hb, fun h => hne (Finset.Subset.antisymm hb h)⟩
    obtain ⟨j, hj, hjn⟩ := Finset.exists_of_ssubset hss
    have hk1 : (1 : ℚ) < k := by exact_mod_cast (by omega : 1 < k)
    have hpos : 0 < (k : ℚ) ^ (j + 1) := by positivity
    have hle : borderSum k borders + (k : ℚ) ^ (j + 1) ≤ envelope k r := by
      unfold borderSum envelope
      have hsub : insert j borders ⊆ Finset.range r := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact hj
        · exact hb hx
      have hle' := Finset.sum_le_sum_of_subset_of_nonneg (f := fun j => (k : ℚ) ^ (j + 1)) hsub
        (by intro j _ _; positivity)
      rw [Finset.sum_insert hjn] at hle'
      linarith
    linarith
  · intro h
    subst h
    rfl

/-- **Proposition 6.3, equality mechanism.**
If the pair mean equals the envelope, and the pair mean is at most the
waiting time of a shortest reset word whose border sum bounds that waiting
time, then the border set is complete, the reset word is constant, and the
nonnegative gap has expectation zero, hence vanishes on every atom of a
finite space. -/
theorem proposition_6_3_equality {k r : ℕ} (hk : 2 ≤ k) {borders : Finset ℕ}
    (hb : borders ⊆ Finset.range r)
    {pairMean wait : ℚ}
    (hpair_le_wait : pairMean ≤ wait)
    (hwait_eq : wait = borderSum k borders)
    (heq : pairMean = ((k : ℚ) ^ (r + 1) - (k : ℚ)) / ((k : ℚ) - 1)) :
    borders = Finset.range r ∧ wait = pairMean := by
  have henv := envelope_eq_closed (k := k) (r := r) (by omega)
  have hle : borderSum k borders ≤ envelope k r := border_sum_le_envelope hk hb
  have hwait_le : wait ≤ envelope k r := by rw [hwait_eq]; exact hle
  have henv' : envelope k r = ((k : ℚ) ^ (r + 1) - (k : ℚ)) / ((k : ℚ) - 1) := henv
  have hpair_le : pairMean ≤ borderSum k borders := by
    rw [← hwait_eq]; exact hpair_le_wait
  have hborder_eq : borderSum k borders = envelope k r := by
    apply le_antisymm hle
    rw [henv', ← heq]
    exact hpair_le
  refine ⟨(border_sum_eq_envelope_iff hk hb).mp hborder_eq, ?_⟩
  have : wait = envelope k r := by rw [hwait_eq, hborder_eq]
  rw [this, henv', ← heq]

end Rime.Paper26
