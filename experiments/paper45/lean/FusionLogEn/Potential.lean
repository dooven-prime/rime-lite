import FusionLogEn.Support

/-! # A one-letter potential for the endpoint-only problem

For an occupied set `S` of rank `k = |S|`:

* if `k ≥ 2`, `pot S = (2k - 3) + (n - 1) + [¬(0 ∈ S ∧ 1 ∈ S)]`;
* if `k ≤ 1`, `pot S = ∑_{q ∈ S} (n - 1 - q.val)`.

Every letter lowers `pot` by at most one, `pot univ = 3n - 4`, and
`pot {n-1} = 0`.  Moreover, at most one letter can lower `pot` by exactly
one, which forces uniqueness of a word of length `pot S`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- The potential. -/
def pot (n : ℕ) (S : Finset (ZMod n)) : ℕ :=
  if 2 ≤ S.card then
    2 * S.card - 3 + (n - 1) + (if (0 : ZMod n) ∈ S ∧ (1 : ZMod n) ∈ S then 0 else 1)
  else ∑ q ∈ S, (n - 1 - q.val)

theorem pot_of_two_le {S : Finset (ZMod n)} (h : 2 ≤ S.card) :
    pot n S = 2 * S.card - 3 + (n - 1) +
      (if (0 : ZMod n) ∈ S ∧ (1 : ZMod n) ∈ S then 0 else 1) := by
  simp [pot, h]

theorem pot_ge_of_two_le {S : Finset (ZMod n)} (h : 2 ≤ S.card) :
    2 * S.card - 3 + (n - 1) ≤ pot n S := by
  rw [pot_of_two_le h]; omega

theorem pot_le_of_two_le {S : Finset (ZMod n)} (h : 2 ≤ S.card) :
    pot n S ≤ 2 * S.card - 3 + (n - 1) + 1 := by
  rw [pot_of_two_le h]; split_ifs <;> omega

theorem pot_singleton (x : ZMod n) : pot n {x} = n - 1 - x.val := by
  simp [pot]

theorem pot_empty : pot n (∅ : Finset (ZMod n)) = 0 := by
  simp [pot]

theorem zero_ne_one_of (hn : 2 ≤ n) : (0 : ZMod n) ≠ 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact zero_ne_one

theorem val_one_of (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  have : Fact (1 < n) := ⟨by omega⟩
  exact ZMod.val_one n

theorem card_le_one_cases {S : Finset (ZMod n)} (h : S.card < 2) :
    S = ∅ ∨ ∃ x, S = {x} := by
  rcases Nat.lt_succ_iff.mp h |>.lt_or_eq with h0 | h1
  · left; exact Finset.card_eq_zero.mp (by omega)
  · right; exact Finset.card_eq_one.mp h1

/-- The `d` step on a set containing `0` and `1` erases `1`. -/
theorem sStep_d_fuse (hn : 2 ≤ n) {S : Finset (ZMod n)} (h0 : (0 : ZMod n) ∈ S)
    (h1 : (1 : ZMod n) ∈ S) : sStep S .d = S.erase 1 := by
  simp only [sStep, h1, if_true]
  exact Finset.insert_eq_of_mem (Finset.mem_erase.mpr ⟨zero_ne_one_of hn, h0⟩)

theorem sStep_d_slide_card (_hn : 2 ≤ n) {S : Finset (ZMod n)} (h0 : (0 : ZMod n) ∉ S)
    (h1 : (1 : ZMod n) ∈ S) : (sStep S .d).card = S.card := by
  simp only [sStep, h1, if_true]
  rw [Finset.card_insert_of_notMem (by simp [h0]), Finset.card_erase_of_mem h1]
  have := Finset.card_pos.mpr ⟨_, h1⟩
  omega

theorem one_notMem_sStep_d (hn : 2 ≤ n) (S : Finset (ZMod n)) (h1 : (1 : ZMod n) ∈ S) :
    (1 : ZMod n) ∉ sStep S .d := by
  simp [sStep, h1, (zero_ne_one_of hn).symm]

/-- Analysis of the `d` letter when port `1` is occupied. -/
theorem pot_sStep_d_of_one_mem (hn : 2 ≤ n) {S : Finset (ZMod n)}
    (h1 : (1 : ZMod n) ∈ S) :
    ((0 : ZMod n) ∈ S ∧ pot n (sStep S .d) + 1 = pot n S) ∨
      ((0 : ZMod n) ∉ S ∧ pot n S ≤ pot n (sStep S .d)) := by
  have hn1 := one_notMem_sStep_d hn S h1
  by_cases h0 : (0 : ZMod n) ∈ S
  · left
    refine ⟨h0, ?_⟩
    have hcard2 : 2 ≤ S.card := by
      have : ({0, 1} : Finset (ZMod n)) ⊆ S := by
        intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
      have := Finset.card_le_card this
      rw [Finset.card_pair (zero_ne_one_of hn)] at this; exact this
    have hS' := sStep_d_fuse hn h0 h1
    have hc' : (sStep S .d).card = S.card - 1 := by rw [hS', Finset.card_erase_of_mem h1]
    rw [pot_of_two_le hcard2, if_pos ⟨h0, h1⟩]
    by_cases h3 : 3 ≤ S.card
    · rw [pot_of_two_le (S := sStep S .d) (by rw [hc']; omega), if_neg (fun h => hn1 h.2), hc']
      omega
    · have hc2 : S.card = 2 := by omega
      have hpair : S = {0, 1} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair (zero_ne_one_of hn)]; omega
      have : sStep S .d = {0} := by
        rw [hS', hpair]; ext x; simp
        constructor
        · rintro ⟨hx1, hx⟩; rcases hx with rfl | rfl
          · rfl
          · exact absurd rfl hx1
        · rintro rfl; exact ⟨zero_ne_one_of hn, Or.inl rfl⟩
      rw [this, pot_singleton]
      simp
      omega
  · right
    refine ⟨h0, ?_⟩
    have hc := sStep_d_slide_card hn h0 h1
    by_cases h2 : 2 ≤ S.card
    · rw [pot_of_two_le h2, pot_of_two_le (S := sStep S .d) (by rw [hc]; exact h2), hc, if_neg (fun h => h0 h.1),
        if_neg (fun h => hn1 h.2)]
    · rcases card_le_one_cases (S := S) (by omega) with hS | ⟨x, hS⟩
      · subst hS; simp at h1
      · subst hS
        simp at h1
        subst h1
        have : sStep ({1} : Finset (ZMod n)) .d = {0} := by
          simp [sStep]
        rw [this, pot_singleton, pot_singleton, val_one_of hn]
        simp

/-- Every letter lowers the potential by at most one. -/
theorem pot_le_sStep (hn : 2 ≤ n) (S : Finset (ZMod n)) (a : Letter) :
    pot n S ≤ pot n (sStep S a) + 1 := by
  cases a with
  | p =>
      by_cases h2 : 2 ≤ S.card
      · have := pot_le_of_two_le h2
        have := pot_ge_of_two_le (S := sStep S .p) (by rw [card_sStep_p]; exact h2)
        rw [card_sStep_p] at this
        omega
      · rcases card_le_one_cases (S := S) (by omega) with hS | ⟨x, hS⟩
        · subst hS; simp [sStep, pot_empty]
        · subst hS
          rw [sStep_p_singleton, pot_singleton, pot_singleton]
          have := ZMod.val_add_le x 1
          have := val_one_of hn
          omega
  | d =>
      by_cases h1 : (1 : ZMod n) ∈ S
      · rcases pot_sStep_d_of_one_mem hn h1 with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      · simp [sStep, h1]

/-- At most one letter lowers the potential by exactly one. -/
theorem tight_letter_unique (hn : 2 ≤ n) (S : Finset (ZMod n)) (a b : Letter)
    (ha : pot n (sStep S a) + 1 = pot n S) (hb : pot n (sStep S b) + 1 = pot n S) :
    a = b := by
  -- A tight `d` forces `0, 1 ∈ S`; then `p` is not tight.
  have hd : pot n (sStep S .d) + 1 = pot n S → (0 : ZMod n) ∈ S ∧ (1 : ZMod n) ∈ S ∧
      2 ≤ S.card := by
    intro h
    by_cases h1 : (1 : ZMod n) ∈ S
    · rcases pot_sStep_d_of_one_mem hn h1 with ⟨h0, _⟩ | ⟨_, h'⟩
      · refine ⟨h0, h1, ?_⟩
        have : ({0, 1} : Finset (ZMod n)) ⊆ S := by
          intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption
        have := Finset.card_le_card this
        rwa [Finset.card_pair (zero_ne_one_of hn)] at this
      · omega
    · simp [sStep, h1] at h
  have hp : (0 : ZMod n) ∈ S → (1 : ZMod n) ∈ S → 2 ≤ S.card →
      pot n (sStep S .p) + 1 ≠ pot n S := by
    intro h0 h1 h2
    have := pot_ge_of_two_le (S := sStep S .p) (by rw [card_sStep_p]; exact h2)
    rw [card_sStep_p] at this
    rw [pot_of_two_le h2, if_pos ⟨h0, h1⟩]
    omega
  cases a <;> cases b
  · rfl
  · obtain ⟨h0, h1, h2⟩ := hd hb; exact absurd ha (hp h0 h1 h2)
  · obtain ⟨h0, h1, h2⟩ := hd ha; exact absurd hb (hp h0 h1 h2)
  · rfl

theorem pot_le_sRun (hn : 2 ≤ n) (S : Finset (ZMod n)) (w : List Letter) :
    pot n S ≤ w.length + pot n (sRun S w) := by
  induction w generalizing S with
  | nil => simp [sRun_nil]
  | cons a w ih =>
      rw [sRun_cons, List.length_cons]
      have := pot_le_sStep hn S a
      have := ih (sStep S a)
      omega

/-- Two words of length `pot S` driving `S` to potential zero coincide. -/
theorem tight_word_unique (hn : 2 ≤ n) (S : Finset (ZMod n)) (w₁ w₂ : List Letter)
    (h₁ : w₁.length = pot n S) (e₁ : pot n (sRun S w₁) = 0)
    (h₂ : w₂.length = pot n S) (e₂ : pot n (sRun S w₂) = 0) : w₁ = w₂ := by
  induction w₁ generalizing S w₂ with
  | nil =>
      simp at h₁
      exact (List.length_eq_zero_iff.mp (by omega)).symm
  | cons a r ih =>
      cases w₂ with
      | nil => simp at h₁ h₂; omega
      | cons b r₂ =>
          simp only [List.length_cons] at h₁ h₂
          rw [sRun_cons] at e₁ e₂
          have ta : pot n (sStep S a) + 1 = pot n S := by
            have := pot_le_sRun hn (sStep S a) r
            have := pot_le_sStep hn S a
            omega
          have tb : pot n (sStep S b) + 1 = pot n S := by
            have := pot_le_sRun hn (sStep S b) r₂
            have := pot_le_sStep hn S b
            omega
          have hab := tight_letter_unique hn S a b ta tb
          subst hab
          rw [ih (sStep S a) r₂ (by omega) e₁ (by omega) e₂]

theorem pot_univ (hn : 2 ≤ n) : pot n (Finset.univ : Finset (ZMod n)) = 3 * n - 4 := by
  have hc : (Finset.univ : Finset (ZMod n)).card = n := by simp [ZMod.card]
  rw [pot_of_two_le (by omega), if_pos ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hc]
  omega

end FusionLogEn
