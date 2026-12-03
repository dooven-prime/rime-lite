import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Equiv.Finset

/-! Coefficients of a product of geometric factors, exact in degree
and cumulative in a second (nonnegative) weight. -/

namespace QMSG.Truncated

open scoped BigOperators

variable {α : Type*} [DecidableEq α]

def Assignments (A : Finset α) (w tag : α → ℕ) (d cap : ℕ) :=
  {f : α → ℕ // (∀ p, p ∉ A → f p = 0) ∧
    (∑ p ∈ A, w p * f p) = d ∧ (∑ p ∈ A, tag p * f p) ≤ cap}

def multiplicities (w tag d cap : ℕ) : Finset ℕ :=
  (Finset.range (d + 1)).filter (fun k => w * k ≤ d ∧ tag * k ≤ cap)

/-- One factor per key, even when several keys have identical weights.
Every recursive cell stays within the requested degree and tag budget. -/
def coefficient (w tag : α → ℕ) : List α → ℕ → ℕ → ℕ
  | [], d, _ => if d = 0 then 1 else 0
  | p :: ps, d, cap => ∑ k ∈ multiplicities (w p) (tag p) d cap,
      coefficient w tag ps (d - w p * k) (cap - tag p * k)

omit [DecidableEq α] in
theorem assignment_part_le {A : Finset α} {w tag : α → ℕ} {d cap : ℕ}
    (f : Assignments A w tag d cap) {p : α} (hp : p ∈ A) :
    w p * f.val p ≤ d := by
  exact (Finset.single_le_sum (f := fun p => w p * f.val p) (fun _ _ => Nat.zero_le _) hp).trans_eq
    f.property.2.1

theorem finiteAssignments {A : Finset α} {w tag : α → ℕ} {d cap : ℕ}
    (hw : ∀ p ∈ A, 0 < w p) : Finite (Assignments A w tag d cap) := by
  refine Finite.of_injective
    (fun f (p : A) => (⟨f.val p, ?_⟩ : Fin (d + 1))) ?_
  · have hb := assignment_part_le f p.property
    have hm : f.val p ≤ w p * f.val p := by
      simpa using Nat.mul_le_mul_right (f.val p) (show 1 ≤ w p from hw p p.property)
    omega
  · intro f g he
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ A
    · exact congrArg Fin.val (congrFun he ⟨p, hp⟩)
    · rw [f.property.1 p hp, g.property.1 p hp]

omit [DecidableEq α] in
private theorem assignments_heq {A : Finset α} {w tag : α → ℕ} {d c d' c' : ℕ}
    {f : Assignments A w tag d c} {g : Assignments A w tag d' c'}
    (hd : d = d') (hc : c = c') (hf : f.val = g.val) : HEq f g := by
  subst d' c'
  exact heq_of_eq (Subtype.ext hf)

/-- Extracting the fresh key partitions assignments by its multiplicity.
Resetting this coordinate and restoring it are literal inverses. -/
def insertAssignmentsEquiv (A : Finset α) (p : α) (hp : p ∉ A)
    (w tag : α → ℕ) (hw : 0 < w p) (d cap : ℕ) :
    Assignments (insert p A) w tag d cap ≃
      (Σ k : multiplicities (w p) (tag p) d cap,
        Assignments A w tag (d - w p * k.val) (cap - tag p * k.val)) where
  toFun f := by
    have hdeg : w p * f.val p + (∑ q ∈ A, w q * f.val q) = d := by
      simpa only [Finset.sum_insert hp] using f.property.2.1
    have hcap : tag p * f.val p + (∑ q ∈ A, tag q * f.val q) ≤ cap := by
      simpa only [Finset.sum_insert hp] using f.property.2.2
    have hle : f.val p ≤ w p * f.val p := by
      simpa using Nat.mul_le_mul_right (f.val p) (show 1 ≤ w p from hw)
    refine ⟨⟨f.val p, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
      by omega, by omega⟩⟩, ⟨Function.update f.val p 0, ?_, ?_, ?_⟩⟩
    · intro q hq
      by_cases he : q = p
      · simp [he]
      · rw [Function.update_of_ne he, f.property.1 q (by simpa [he] using hq)]
    · have he : (∑ q ∈ A, w q * Function.update f.val p 0 q) = ∑ q ∈ A, w q * f.val q :=
        Finset.sum_congr rfl (fun q hq => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)])
      change (∑ q ∈ A, w q * Function.update f.val p 0 q) = d - w p * f.val p
      rw [he]
      omega
    · have he : (∑ q ∈ A, tag q * Function.update f.val p 0 q) = ∑ q ∈ A, tag q * f.val q :=
        Finset.sum_congr rfl (fun q hq => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)])
      change (∑ q ∈ A, tag q * Function.update f.val p 0 q) ≤ cap - tag p * f.val p
      rw [he]
      omega
  invFun pair := by
    obtain ⟨k, f⟩ := pair
    have hk := (Finset.mem_filter.mp k.property).2
    refine ⟨Function.update f.val p k.val, ?_, ?_, ?_⟩
    · intro q hq
      have he : q ≠ p := fun h => hq (h ▸ Finset.mem_insert_self p A)
      rw [Function.update_of_ne he, f.property.1 q
        (fun hm => hq (Finset.mem_insert_of_mem hm))]
    · rw [Finset.sum_insert hp, Function.update_self,
        Finset.sum_congr rfl (fun q hq =>
          by rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)]), f.property.2.1]
      omega
    · rw [Finset.sum_insert hp, Function.update_self,
        Finset.sum_congr rfl (fun q hq =>
          by rw [Function.update_of_ne (ne_of_mem_of_not_mem hq hp)])]
      have := f.property.2.2
      omega
  left_inv f := by
    apply Subtype.ext
    funext q
    change Function.update (Function.update f.val p 0) p (f.val p) q = f.val q
    by_cases he : q = p
    · simp [he]
    · simp [Function.update_of_ne he]
  right_inv pair := by
    obtain ⟨k, f⟩ := pair
    have hfirst : (⟨Function.update f.val p k.val p, by
        simp [k.property]⟩ : multiplicities (w p) (tag p) d cap) = k :=
      Subtype.ext (Function.update_self p k.val f.val)
    apply Sigma.ext hfirst
    refine assignments_heq ?_ ?_ ?_
    · simp
    · simp
    funext q
    change Function.update (Function.update f.val p k.val) p 0 q = f.val q
    by_cases he : q = p
    · simp [he, f.property.1 p hp]
    · simp [Function.update_of_ne he]

theorem card_assignments_eq_coefficient (w tag : α → ℕ) (ps : List α)
    (hn : ps.Nodup) (hw : ∀ p ∈ ps, 0 < w p) (d cap : ℕ) :
    Nat.card (Assignments ps.toFinset w tag d cap) = coefficient w tag ps d cap := by
  classical
  induction ps generalizing d cap with
  | nil =>
    simp only [List.toFinset_nil, coefficient]
    split
    · rename_i he
      subst d
      let f : Assignments (∅ : Finset α) w tag 0 cap := ⟨fun _ => 0, by simp⟩
      let : Unique (Assignments (∅ : Finset α) w tag 0 cap) :=
        { default := f
          uniq := fun g => Subtype.ext (funext fun q => g.property.1 q (by simp)) }
      simp
    · rename_i he
      let : IsEmpty (Assignments (∅ : Finset α) w tag d cap) :=
        ⟨fun f => he (by simpa using f.property.2.1.symm)⟩
      simp
  | cons p ps ih =>
    obtain ⟨hp, hs⟩ := List.nodup_cons.mp hn
    have hw' : ∀ q ∈ ps, 0 < w q := fun q hq => hw q (List.mem_cons_of_mem p hq)
    rw [List.toFinset_cons]
    let E := insertAssignmentsEquiv ps.toFinset p (by simpa using hp) w tag
      (hw p List.mem_cons_self) d cap
    rw [Nat.card_congr E]
    let inst (k : multiplicities (w p) (tag p) d cap) :
        Fintype (Assignments ps.toFinset w tag (d - w p * k.val) (cap - tag p * k.val)) :=
      @Fintype.ofFinite _ (finiteAssignments (fun q hq => hw' q (List.mem_toFinset.mp hq)))
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma, coefficient,
      ← Finset.sum_coe_sort (multiplicities (w p) (tag p) d cap)]
    apply Finset.sum_congr rfl
    intro k hk
    exact Nat.card_eq_fintype_card.symm.trans (ih hs hw' _ _)

omit [DecidableEq α] in
/-- The ascending-cell update for one unbounded factor: the zero-copy
term comes from the old table, and the positive-copy terms from the
updated table at a strictly smaller degree. -/
theorem coefficient_cons_eq_add (w tag : α → ℕ) (p : α) (ps : List α)
    (hw : 0 < w p) (d cap : ℕ) :
    coefficient w tag (p :: ps) d cap =
      coefficient w tag ps d cap +
        (if w p ≤ d ∧ tag p ≤ cap then
          coefficient w tag (p :: ps) (d - w p) (cap - tag p)
        else 0) := by
  let A := multiplicities (w p) (tag p) d cap
  let f := fun k => coefficient w tag ps (d - w p * k) (cap - tag p * k)
  have h0 : 0 ∈ A := by simp [A, multiplicities]
  have hsplit := Finset.sum_erase_add A f h0
  change (∑ k ∈ A, f k) = _
  rw [← hsplit, add_comm]
  simp only [f, Nat.mul_zero, Nat.sub_zero, add_right_inj]
  split
  · rename_i h
    let B := multiplicities (w p) (tag p) (d - w p) (cap - tag p)
    change (∑ k ∈ A.erase 0,
      coefficient w tag ps (d - w p * k) (cap - tag p * k)) =
      ∑ k ∈ B, coefficient w tag ps (d - w p - w p * k) (cap - tag p - tag p * k)
    symm
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk
      have h' := Finset.mem_filter.mp hk
      have hlt := Finset.mem_range.mp h'.1
      refine Finset.mem_erase.mpr ⟨by omega, Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), ?_, ?_⟩⟩
      · rw [Nat.mul_succ]
        omega
      · rw [Nat.mul_succ]
        omega
    · intro k _ l _ he
      omega
    · intro k hk
      obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
      obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hne
      have h' := Finset.mem_filter.mp hk
      have hlt := Finset.mem_range.mp h'.1
      refine ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_, ?_⟩, rfl⟩
      · have hw' : l ≤ w p * l := by
          simpa using Nat.mul_le_mul_right l (show 1 ≤ w p from hw)
        rw [Nat.mul_succ] at h'
        omega
      · rw [Nat.mul_succ] at h'
        omega
      · have hp := h'.2.2
        rw [Nat.mul_succ] at hp
        omega
    · intro k _
      simp only [Nat.mul_succ]
      congr 1 <;> omega
  · rename_i h
    have hempty : A.erase 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨hne, hk⟩ := Finset.mem_erase.mp hk
      have h' := (Finset.mem_filter.mp hk).2
      have hwk : w p ≤ w p * k := by
        simpa using Nat.mul_le_mul_left (w p) (show 1 ≤ k from Nat.pos_of_ne_zero hne)
      have htk : tag p ≤ tag p * k := by
        simpa using Nat.mul_le_mul_left (tag p) (show 1 ≤ k from Nat.pos_of_ne_zero hne)
      exact h ⟨hwk.trans h'.1, htk.trans h'.2⟩
    simp [hempty]

omit [DecidableEq α] in
/-- A factor of degree greater than the truncation contributes only
its constant term to every retained cell. -/
theorem coefficient_filter_weights (w tag : α → ℕ) (ps : List α) (D d cap : ℕ)
    (hd : d ≤ D) :
    coefficient w tag (ps.filter fun p => decide (w p ≤ D)) d cap =
      coefficient w tag ps d cap := by
  induction ps generalizing d cap with
  | nil => rfl
  | cons p ps ih =>
    rw [List.filter_cons]
    by_cases hp : w p ≤ D
    · simp only [hp, decide_true, if_true, coefficient]
      apply Finset.sum_congr rfl
      intro k _
      exact ih _ _ ((Nat.sub_le _ _).trans hd)
    · simp only [hp, decide_false, Bool.false_eq_true, if_false]
      rw [coefficient_cons_eq_add w tag p ps (by omega)]
      have hn : ¬ (w p ≤ d ∧ tag p ≤ cap) := fun h => hp (h.1.trans hd)
      rw [if_neg hn, add_zero]
      exact ih d cap hd

end QMSG.Truncated
