import QMSG.AdjointOrbitDetection

namespace QMSG.GeneratingAlphabet

variable {A G : Type*} [Group G]

def GeodesicWords (M : GeneratingAlphabet A G) (g : G) :=
  {w : List A // M.value w = g ∧ w.length = M.wordLength g}

def Midpoint (M : GeneratingAlphabet A G) (g : G) (r s : ℕ) :=
  {a : G // M.wordLength a = r ∧ M.wordLength (a * g) = s}

private theorem midpointWords_ext {M : GeneratingAlphabet A G} {g : G} {r s : ℕ}
    {x y : Σ a : M.Midpoint g r s, M.GeodesicWords (a.val⁻¹) × M.GeodesicWords (a.val * g)}
    (ha : x.1 = y.1) (hu : x.2.1.val = y.2.1.val) (hv : x.2.2.val = y.2.2.val) :
    x = y := by
  obtain ⟨a, p⟩ := x
  obtain ⟨b, q⟩ := y
  change a = b at ha
  subst b
  exact congrArg (Sigma.mk a) (Prod.ext (Subtype.ext hu) (Subtype.ext hv))

/-- At a fixed cut the prefix is a literal word for a⁻¹, not an
arbitrarily chosen word for a. This equivalence needs no inverse
permutation on the marks. -/
def geodesicWordsEquivMidpoint (M : GeneratingAlphabet A G) (g : G) (r s : ℕ)
    (h : M.wordLength g = r + s) :
    M.GeodesicWords g ≃
      (Σ a : M.Midpoint g r s, M.GeodesicWords (a.val⁻¹) × M.GeodesicWords (a.val * g)) where
  toFun w := by
    let u := w.val.take r
    let v := w.val.drop r
    let a := (M.value u)⁻¹
    have huv : u ++ v = w.val := List.take_append_drop ..
    have hp : M.value u * M.value v = g := by rw [← M.value_append, huv, w.property.1]
    have hv : M.value v = a * g := by rw [← hp]; simp [a]
    have hsize := w.property.2.trans h
    have huLen : u.length = r := by simp [u, List.length_take, hsize]
    have hvLen : v.length = s := by simp [v, List.length_drop, hsize]
    have huLe := M.wordLength_le (w := u) rfl
    have hvLe := M.wordLength_le hv
    have hle := M.wordLength_mul_le (M.value u) (M.value v)
    rw [hp, hv, h] at hle
    have huCost : M.wordLength (M.value u) = r := by omega
    have hvCost : M.wordLength (a * g) = s := by omega
    exact ⟨⟨a, by simpa [a] using huCost, hvCost⟩,
      ⟨⟨u, by simp [a], by simpa [a, huCost] using huLen⟩,
        ⟨v, hv, hvLen.trans hvCost.symm⟩⟩⟩
  invFun w := by
    obtain ⟨⟨a, ha, hb⟩, u, v⟩ := w
    exact ⟨u.val ++ v.val, by simp [M.value_append, u.property.1, v.property.1],
      by simp [u.property.2, v.property.2, ha, hb, h]⟩
  left_inv w := by
    apply Subtype.ext
    exact List.take_append_drop ..
  right_inv := by
    rintro ⟨⟨a, ha, hb⟩, u, v⟩
    change M.GeodesicWords a⁻¹ at u
    change M.GeodesicWords (a * g) at v
    have hu : u.val.length = r := by simp [u.property.2, ha]
    have htake : (u.val ++ v.val).take r = u.val := by
      rw [← hu]
      simp
    have hdrop : (u.val ++ v.val).drop r = v.val := by
      rw [← hu]
      simp
    apply midpointWords_ext
    · apply Subtype.ext
      change (M.value ((u.val ++ v.val).take r))⁻¹ = a
      rw [htake, u.property.1, inv_inv]
    · exact htake
    · exact hdrop

end QMSG.GeneratingAlphabet

namespace QMSG.MarkedWalk

variable {A G H : Type*} [Fintype A] [Group G] [Fintype G] [Group H]

noncomputable def geodesicCount (M : GeneratingAlphabet A G) (g : G) : ℤ :=
  count M.letter (M.wordLength g) 1 g

attribute [local instance] Classical.decEq

/-- Only the prescribed split contributes, including when r = s or
one half has length zero. Repeated projected marks remain distinct. -/
theorem geodesicCount_midpoint (M : GeneratingAlphabet A G) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹)
    (g : G) (r s : ℕ) (h : M.wordLength g = r + s) :
    geodesicCount M g =
      ∑ a : G, if M.wordLength a = r ∧ M.wordLength (a * g) = s then
        geodesicCount M a * geodesicCount M (a * g) else 0 := by
  have hpow := congrArg (fun X : Matrix G G ℤ => X 1 g) (pow_add (adjacency M.letter) r s)
  simp only [Matrix.mul_apply, pow_adjacency_apply] at hpow
  rw [geodesicCount, h, hpow, ← Equiv.sum_comp (Equiv.inv G)]
  apply Finset.sum_congr rfl
  intro a _
  change count M.letter r 1 a⁻¹ * count M.letter s a⁻¹ g = _
  rw [← count_left M.letter s a a⁻¹ g, mul_inv_cancel]
  rw [count_inverse_of_symmetric_marks M.letter inv hinv]
  by_cases hm : M.wordLength a = r ∧ M.wordLength (a * g) = s
  · simp [hm, geodesicCount]
  · rw [if_neg hm]
    by_contra hz
    have hs {n : ℕ} {x : G} (hn : count M.letter n 1 x ≠ 0) : M.wordLength x ≤ n := by
      have hnn : 0 ≤ count M.letter n 1 x := by unfold count; positivity
      obtain ⟨w, hlen, hv⟩ := (count_pos_iff _ _ _ _).1 (lt_of_le_of_ne hnn (Ne.symm hn))
      rw [one_mul] at hv
      exact (M.wordLength_le hv).trans_eq hlen
    have ha := hs (left_ne_zero_of_mul hz)
    have hb := hs (right_ne_zero_of_mul hz)
    have ht := M.wordLength_mul_le a⁻¹ (a * g)
    rw [M.wordLength_inv, inv_mul_cancel_left, h] at ht
    exact hm ⟨by omega, by omega⟩

theorem kernel_geodesicCount_midpoint (M : GeneratingAlphabet A G) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) (q : G →* H)
    (g : G) (hg : q g = 1) (r s : ℕ) (h : M.wordLength g = r + s) :
    geodesicCount M g =
      ∑ a : G, if M.wordLength a = r ∧ M.wordLength (a * g) = s ∧ q a = q (a * g) then
        geodesicCount M a * geodesicCount M (a * g) else 0 := by
  simpa only [map_mul, hg, mul_one, and_true] using geodesicCount_midpoint M inv hinv g r s h

end QMSG.MarkedWalk
