import QMSG.MarkedWalkCounts
import QMSG.QuotientCost

namespace QMSG.MarkedWalk

open scoped BigOperators Matrix

attribute [local instance] Classical.decEq

variable {A G H : Type*} [Fintype A] [Group G] [Group H] [Fintype G] [Fintype H]

noncomputable def fibre (q : G →* H) (h : H) : Finset G :=
  Finset.univ.filter fun g => q g = h

noncomputable def kernelSize (q : G →* H) : ℤ := (fibre q 1).card

omit [Fintype H] in
theorem kernelSize_pos (q : G →* H) : 0 < kernelSize q := by
  unfold kernelSize
  exact_mod_cast Finset.card_pos.mpr (show (fibre q 1).Nonempty from ⟨1, by simp [fibre]⟩)

omit [Fintype H] in
theorem fibre_card (q : G →* H) (hq : Function.Surjective q) (h : H) :
    (fibre q h).card = (fibre q 1).card := by
  obtain ⟨x, hx⟩ := hq h
  have he : (fibre q 1).map (Equiv.mulLeft x).toEmbedding = fibre q h := by
    ext y
    simp only [Finset.mem_map, fibre, Finset.mem_filter, Finset.mem_univ, true_and,
      Equiv.toEmbedding_apply]
    change (∃ z, q z = 1 ∧ x * z = y) ↔ q y = h
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp [hx, hz]
    · intro hy
      exact ⟨x⁻¹ * y, by simp [hx, hy], by simp⟩
  rw [← he, Finset.card_map]

omit [Fintype H] in
theorem incidence_transpose_mul (q : G →* H) (hq : Function.Surjective q) :
    (incidence q)ᵀ * incidence q = kernelSize q • (1 : Matrix H H ℤ) := by
  ext h j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, incidence, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul]
  by_cases he : h = j
  · subst j
    rw [if_pos rfl, mul_one, kernelSize, ← fibre_card q hq h]
    calc
      _ = ∑ x : G, if q x = h then (1 : ℤ) else 0 := by
        apply Finset.sum_congr rfl
        intro x _
        by_cases hx : q x = h <;> simp [hx]
      _ = _ := by simp [fibre]
  · rw [if_neg he, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    by_cases hx : q x = h
    · simp [hx, he]
    · simp [hx]

def inflate (q : G →* H) (C : Matrix H H ℤ) : Matrix G G ℤ :=
  fun x y => C (q x) (q y)

omit [Fintype G] in
theorem inflate_eq (q : G →* H) (C : Matrix H H ℤ) :
    inflate q C = incidence q * C * (incidence q)ᵀ := by
  ext x y
  simp [inflate, Matrix.mul_apply, incidence, ite_mul, mul_ite]

/-- A quotient walk count replicated at every pair of representatives. -/
noncomputable def liftPower (label : A → G) (q : G →* H) (s : ℕ) : Matrix G G ℤ :=
  inflate q (adjacency (q ∘ label) ^ s)

private theorem adjacency_pow_transpose {F : Type*} [Group F] [Fintype F]
    (label : A → F) (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) :
    (adjacency label ^ s)ᵀ = adjacency label ^ s := by
  rw [Matrix.transpose_pow, adjacency_transpose label inv hinv]

omit [Fintype G] in
private theorem quotient_pow_transpose (label : A → G) (q : G →* H)
    (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) :
    (adjacency (q ∘ label) ^ s)ᵀ = adjacency (q ∘ label) ^ s :=
  adjacency_pow_transpose (q ∘ label) inv (fun a => by simp [hinv]) s

omit [Fintype G] in
theorem liftPower_transpose (label : A → G) (q : G →* H)
    (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) :
    (liftPower label q s)ᵀ = liftPower label q s :=
  congrArg (inflate q) (quotient_pow_transpose label q inv hinv s)

theorem pow_mul_liftPower (label : A → G) (q : G →* H) (s t : ℕ) :
    adjacency label ^ s * liftPower label q t = liftPower label q (s + t) := by
  simp only [liftPower, inflate_eq, pow_add]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, pow_adjacency_incidence, Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

theorem liftPower_mul_pow (label : A → G) (q : G →* H)
    (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s t : ℕ) :
    liftPower label q s * adjacency label ^ t = liftPower label q (s + t) := by
  have h := congrArg Matrix.transpose (pow_mul_liftPower label q t s)
  rw [Matrix.transpose_mul, liftPower_transpose label q inv hinv,
    adjacency_pow_transpose label inv hinv, liftPower_transpose label q inv hinv,
    Nat.add_comm t s] at h
  exact h

theorem liftPower_mul (label : A → G) (q : G →* H) (hq : Function.Surjective q) (s t : ℕ) :
    liftPower label q s * liftPower label q t = kernelSize q • liftPower label q (s + t) := by
  simp only [liftPower, inflate_eq, pow_add]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_assoc (incidence q * _),
    incidence_transpose_mul q hq]
  simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc, Matrix.one_mul]

noncomputable def residual (label : A → G) (q : G →* H) (s : ℕ) : Matrix G G ℤ :=
  kernelSize q • adjacency label ^ s - liftPower label q s

theorem residual_apply (label : A → G) (q : G →* H) (s : ℕ) (x y : G) :
    residual label q s x y =
      kernelSize q * count label s x y - count (q ∘ label) s (q x) (q y) := by
  simp only [residual, liftPower, inflate, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    pow_adjacency_apply]

theorem residual_gram (label : A → G) (q : G →* H) (hq : Function.Surjective q)
    (inv : A ≃ A) (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) :
    residual label q s * (residual label q s)ᵀ = kernelSize q • residual label q (2 * s) := by
  rw [two_mul, residual, Matrix.transpose_sub, Matrix.transpose_smul,
    adjacency_pow_transpose label inv hinv, liftPower_transpose label q inv hinv]
  simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    pow_mul_liftPower, liftPower_mul_pow label q inv hinv, liftPower_mul label q hq,
    ← pow_add, residual, smul_sub]
  abel

private theorem abs_dot_le {I : Type*} [Fintype I] (u v : I → ℤ)
    (he : ∑ i, u i * u i = ∑ i, v i * v i) :
    |∑ i, u i * v i| ≤ ∑ i, u i * u i := by
  have h (e : ℤ) (he' : e = 1 ∨ e = -1) :
      ∑ i, (2 * e) * (u i * v i) ≤ ∑ i, (u i * u i + v i * v i) := by
    apply Finset.sum_le_sum
    intro i _
    rcases he' with rfl | rfl
    · nlinarith [sq_nonneg (u i - v i)]
    · nlinarith [sq_nonneg (u i + v i)]
  have hp := h 1 (Or.inl rfl)
  have hn := h (-1) (Or.inr rfl)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, ← he] at hp hn
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem residual_diagonal (label : A → G) (q : G →* H) (s : ℕ) (x : G) :
    residual label q s x x = residual label q s 1 1 := by
  have hg := count_left label s x 1 1
  have hh := count_left (q ∘ label) s (q x) 1 1
  simp only [mul_one] at hg hh
  simp [residual_apply, hg, hh]

theorem abs_residual_even_le_return (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) (x y : G) :
    |residual label q (2 * s) x y| ≤ residual label q (2 * s) 1 1 := by
  have gram (u v : G) :
      (∑ z, residual label q s u z * residual label q s v z) =
        kernelSize q * residual label q (2 * s) u v := by
    have h := congrArg (fun M : Matrix G G ℤ => M u v) (residual_gram label q hq inv hinv s)
    simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul] using h
  have hd (u : G) := residual_diagonal label q (2 * s) u
  have h := abs_dot_le (residual label q s x) (residual label q s y)
    (by rw [gram, gram, hd x, hd y])
  have hk := kernelSize_pos q
  rw [gram, gram, hd x, abs_mul, abs_of_pos hk] at h
  exact le_of_mul_le_mul_left h hk

noncomputable def returnDefect (label : A → G) (q : G →* H) (s : ℕ) : ℤ :=
  kernelSize q * count label (2 * s) 1 1 - count (q ∘ label) (2 * s) 1 1

/-- The absolute entry bound is attained at the identity, not merely estimated. -/
theorem even_error_isGreatest (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) :
    IsGreatest (Set.range fun g : G =>
      |kernelSize q * count label (2 * s) 1 g - count (q ∘ label) (2 * s) 1 (q g)|)
      (returnDefect label q s) := by
  have h (g : G) := abs_residual_even_le_return label q hq inv hinv s 1 g
  simp only [residual_apply, map_one] at h
  have hd : 0 ≤ returnDefect label q s := (abs_nonneg _).trans (h 1)
  refine ⟨⟨1, ?_⟩, ?_⟩
  · dsimp only
    rw [map_one]
    exact abs_of_nonneg hd
  · rintro _ ⟨g, rfl⟩
    exact h g

theorem exact_word_of_even_return (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) (g : G)
    (h : returnDefect label q s < count (q ∘ label) (2 * s) 1 (q g)) :
    ∃ w : List A, w.length = 2 * s ∧ value label w = g := by
  have hb := (even_error_isGreatest label q hq inv hinv s).2 ⟨g, rfl⟩
  have hp : 0 < kernelSize q * count label (2 * s) 1 g := by
    have hlo := (abs_le.mp hb).1
    omega
  have hc := (mul_pos_iff_of_pos_left (kernelSize_pos q)).mp hp
  simpa using (count_pos_iff label (2 * s) 1 g).mp hc

theorem fibre_exact_words_of_even_return (label : A → G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, label (inv a) = (label a)⁻¹) (s : ℕ) (h : H)
    (hcount : returnDefect label q s < count (q ∘ label) (2 * s) 1 h) :
    ∀ g : G, q g = h → ∃ w : List A, w.length = 2 * s ∧ value label w = g := by
  intro g hg
  exact exact_word_of_even_return label q hq inv hinv s g (hg.symm ▸ hcount)

theorem kernelRadius_le_of_even_return (M : QMSG.GeneratingAlphabet A G) (q : G →* H)
    (hq : Function.Surjective q) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (s : ℕ)
    (h : kernelSize q * count M.letter (2 * s) 1 1 <
      2 * count (q ∘ M.letter) (2 * s) 1 1) :
    M.kernelRadius q ≤ 2 * s := by
  obtain ⟨g, hg, hmax⟩ := M.kernelRadius_attained q
  have h' : returnDefect M.letter q s < count (q ∘ M.letter) (2 * s) 1 (q g) := by
    rw [hg, returnDefect]
    omega
  obtain ⟨w, hw, hv⟩ := exact_word_of_even_return M.letter q hq inv hinv s g h'
  simpa [hmax, hw] using M.wordLength_le (w := w) hv

end QMSG.MarkedWalk
