import QMSG.MarkedAreaPolynomial
import QMSG.KernelSpectralBound
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-! Character-labelled traces on a central subgroup and exact inversion
of the marked area counts on every Heisenberg fibre. -/

namespace QMSG

open scoped BigOperators Matrix
attribute [local instance] Classical.decEq

noncomputable section

variable {K : Type*} [AddCommGroup K] [Fintype K]

/-- The negative sign agrees with the weight in the left-translation projector. -/
def centralTransform (f : K → ℂ) (χ : AddChar K ℂ) : ℂ :=
  ∑ h, f h * χ (-h)

theorem centralTransform_sum (f : K → ℂ) (h : K) :
    ∑ χ : AddChar K ℂ, centralTransform f χ * χ h = (Fintype.card K : ℂ) * f h := by
  simp only [centralTransform, Finset.sum_mul, mul_assoc, ← AddChar.map_add_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, AddChar.sum_apply_eq_ite, neg_add_eq_zero,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  exact mul_comm _ _

theorem centralTransform_inversion (f : K → ℂ) (h : K) :
    (∑ χ : AddChar K ℂ, centralTransform f χ * χ h) / (Fintype.card K : ℂ) = f h := by
  rw [centralTransform_sum, mul_comm, mul_div_cancel_right₀]
  exact_mod_cast Fintype.card_ne_zero

namespace MarkedWalk

variable {A G : Type*} [Fintype A] [Group G] [Fintype G]

/-- Row x reads the value at h⁻¹ * x. -/
def leftTranslation (h : G) : Matrix G G ℂ :=
  fun x y => if x = h * y then 1 else 0

def complexWalkPower (label : A → G) (L : ℕ) : Matrix G G ℂ :=
  (walkOperator label ^ L).map Complex.ofReal

theorem complexWalkPower_apply (label : A → G) (L : ℕ) (x y : G) :
    complexWalkPower label L x y = (count label L x y : ℂ) / (Fintype.card A : ℂ) ^ L := by
  simp [complexWalkPower, walkOperator_pow_apply]

theorem trace_mul_leftTranslation (C : Matrix G G ℂ) (h : G) :
    (C * leftTranslation h).trace = ∑ x, C x (h * x) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, leftTranslation, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- No centrality is assumed: the twisted trace reads a conjugacy average. -/
theorem twistedTrace_eq_conjugacy_sum (label : A → G) (L : ℕ) (h : G) :
    (complexWalkPower label L * leftTranslation h).trace =
      ∑ x : G, (count label L 1 (x⁻¹ * h * x) : ℂ) / (Fintype.card A : ℂ) ^ L := by
  rw [trace_mul_leftTranslation]
  apply Finset.sum_congr rfl
  intro x _
  rw [complexWalkPower_apply, ← count_left label L x⁻¹ x (h * x)]
  simp only [inv_mul_cancel, mul_assoc]

theorem twistedTrace_conjugate (label : A → G) (L : ℕ) (g h : G) :
    (complexWalkPower label L * leftTranslation h).trace =
      (complexWalkPower label L * leftTranslation (g * h * g⁻¹)).trace := by
  simp only [twistedTrace_eq_conjugacy_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ ?_
  intro x
  simp [mul_assoc]

/-- The character-weighted translation average on the embedded group. -/
def centralCharacterProjector (e : Multiplicative K →* G) (χ : AddChar K ℂ) : Matrix G G ℂ :=
  (Fintype.card K : ℂ)⁻¹ • ∑ h : K, χ (-h) • leftTranslation (e (Multiplicative.ofAdd h))

/-- Normalize a character-projected trace by the central-character block dimension. -/
def centralCharacterMoment (label : A → G) (e : Multiplicative K →* G)
    (L : ℕ) (χ : AddChar K ℂ) : ℂ :=
  ((Fintype.card K : ℂ) / (Fintype.card G : ℂ)) *
    (complexWalkPower label L * centralCharacterProjector e χ).trace

theorem centralCharacterMoment_eq_transform (label : A → G) (e : Multiplicative K →* G)
    (he : ∀ h x, Commute (e h) x) (L : ℕ) (χ : AddChar K ℂ) :
    centralCharacterMoment label e L χ =
      centralTransform (fun h =>
        (count label L 1 (e (Multiplicative.ofAdd h)) : ℂ) / (Fintype.card A : ℂ) ^ L) χ := by
  have hk : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hg : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have htrace (h : K) :
      (complexWalkPower label L * leftTranslation (e (Multiplicative.ofAdd h))).trace =
        (Fintype.card G : ℂ) *
          ((count label L 1 (e (Multiplicative.ofAdd h)) : ℂ) / (Fintype.card A : ℂ) ^ L) := by
    rw [twistedTrace_eq_conjugacy_sum]
    have hc (x : G) : x⁻¹ * e (Multiplicative.ofAdd h) * x = e (Multiplicative.ofAdd h) := by
      rw [mul_assoc, (he (Multiplicative.ofAdd h) x).eq, ← mul_assoc, inv_mul_cancel, one_mul]
    simp only [hc, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  simp only [centralCharacterMoment, centralCharacterProjector, Matrix.mul_smul, Matrix.mul_sum,
    Matrix.trace_smul, Matrix.trace_sum, htrace, smul_eq_mul, centralTransform]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h _
  field_simp [hk, hg]

theorem centralCharacterMoment_inversion [Nonempty A]
    (label : A → G) (e : Multiplicative K →* G) (he : ∀ h x, Commute (e h) x) (L : ℕ) (h : K) :
    ((Fintype.card A : ℂ) ^ L / (Fintype.card K : ℂ)) *
      (∑ χ : AddChar K ℂ, centralCharacterMoment label e L χ * χ h) =
        (count label L 1 (e (Multiplicative.ofAdd h)) : ℂ) := by
  have hd : (Fintype.card A : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk : (Fintype.card K : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [centralCharacterMoment_eq_transform label e he, centralTransform_sum]
  field_simp [hd, hk]

end MarkedWalk

namespace Heisenberg

instance : Fintype Letter :=
  ⟨{.xp, .xm, .yp, .ym}, by intro i; cases i <;> simp⟩

/-- The generic matrix uses the same letters and counts as the area recurrence. -/
theorem count_eq_markedWordCount (m : ℕ) [NeZero m] (L : ℕ) (p : Point (ZMod m)) :
    MarkedWalk.count letterValue L 1 p = (markedWordCount m L p : ℤ) := by
  classical
  have hperm : (MarkedWalk.words Letter L).Perm (markedWords L) := by
    apply List.perm_of_nodup_nodup_toFinset_eq (MarkedWalk.words_nodup L) (markedWords_nodup L)
    ext w
    simp [MarkedWalk.mem_words_iff, mem_markedWords]
  rw [MarkedWalk.count, markedWordCount, hperm.countP_eq]
  congr 2
  funext w
  have he : (1 * MarkedWalk.value letterValue w = p) ↔ finiteValue m w = p := by
    rw [one_mul]
    rfl
  by_cases hv : finiteValue m w = p
  · simp [show MarkedWalk.value letterValue w = p by simpa using he.mpr hv, hv]
  · have hv' : ¬ (1 * MarkedWalk.value letterValue w = p) := fun h => hv (he.mp h)
    simp [show ¬ MarkedWalk.value letterValue w = p by simpa using hv', hv]

def centreEmbedding (m : ℕ) : Multiplicative (ZMod m) →* Point (ZMod m) where
  toFun z := ⟨0, 0, z.toAdd⟩
  map_one' := rfl
  map_mul' z w := by ext <;> simp

@[simp] theorem centreEmbedding_apply (m : ℕ) (z : Multiplicative (ZMod m)) :
    centreEmbedding m z = ⟨0, 0, z.toAdd⟩ := rfl

theorem centreEmbedding_commutes (m : ℕ) (z : Multiplicative (ZMod m)) (p : Point (ZMod m)) :
    Commute (centreEmbedding m z) p := by
  change centreEmbedding m z * p = p * centreEmbedding m z
  rw [centreEmbedding_apply]
  ext <;> simp [add_comm]

/-- Exact character evaluation of the coefficient vector on a specified horizontal fibre. -/
def areaCharacterValue (m : ℕ) [NeZero m] (P : AreaRing m) (χ : AddChar (ZMod m) ℂ) : ℂ :=
  centralTransform (fun z => (P.coeff z : ℂ)) χ

theorem markedAreaCharacter_inversion (m : ℕ) [NeZero m] (L : ℕ) (u v z : ZMod m) :
    (∑ χ : AddChar (ZMod m) ℂ, areaCharacterValue m (markedAreaPolynomial m L u v) χ * χ z) /
      (m : ℂ) = (markedWordCount m L ⟨u, v, z⟩ : ℂ) := by
  simpa only [areaCharacterValue, ZMod.card, markedAreaPolynomial_coeff, Int.cast_natCast] using
    centralTransform_inversion (fun z => ((markedAreaPolynomial m L u v).coeff z : ℂ)) z

theorem centreMoment_eq_areaCharacter (m : ℕ) [NeZero m] (L : ℕ) (χ : AddChar (ZMod m) ℂ) :
    MarkedWalk.centralCharacterMoment (letterValue (R := ZMod m)) (centreEmbedding m) L χ =
      areaCharacterValue m (markedAreaPolynomial m L 0 0) χ / (4 : ℂ) ^ L := by
  have hcard : Fintype.card Letter = 4 := by
    change ({Letter.xp, .xm, .yp, .ym} : Finset Letter).card = 4
    simp
  have he (z : ZMod m) : centreEmbedding m (Multiplicative.ofAdd z) = ⟨0, 0, z⟩ := rfl
  simp only [MarkedWalk.centralCharacterMoment_eq_transform _ _ (centreEmbedding_commutes m),
    centralTransform, areaCharacterValue, count_eq_markedWordCount, hcard, he,
    markedAreaPolynomial_coeff, Int.cast_natCast, Nat.cast_ofNat, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem wordLength_isLeast_positive_markedCount (m : ℕ) [NeZero m] (p : Point (ZMod m)) :
    IsLeast {L : ℕ | 0 < markedWordCount m L p} ((finiteAlphabet m).wordLength p) := by
  have h := (wordLength_le_iff_positive_count m p _).mp le_rfl
  obtain ⟨L, hL, hp⟩ := h
  have hmin : (finiteAlphabet m).wordLength p ≤ L :=
    (wordLength_le_iff_positive_count m p L).mpr ⟨L, le_rfl, hp⟩
  refine ⟨?_, ?_⟩
  · change 0 < markedWordCount m ((finiteAlphabet m).wordLength p) p
    rwa [← le_antisymm hL hmin]
  · intro j hj
    exact (wordLength_le_iff_positive_count m p j).mpr ⟨j, le_rfl, hj⟩

/-- A labelled spectral reconstruction really detects distance, at the
first order with positive reconstructed count. -/
theorem wordLength_isLeast_positive_characterInverse (m : ℕ) [NeZero m] (u v z : ZMod m) :
    IsLeast {L : ℕ | 0 < (((∑ χ : AddChar (ZMod m) ℂ,
      areaCharacterValue m (markedAreaPolynomial m L u v) χ * χ z) / (m : ℂ)).re)}
      ((finiteAlphabet m).wordLength ⟨u, v, z⟩) := by
  simpa [markedAreaCharacter_inversion] using
    wordLength_isLeast_positive_markedCount m ⟨u, v, z⟩

end Heisenberg
end
end QMSG
