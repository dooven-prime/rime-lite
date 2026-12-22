import Paper2.Interface

/-!
# Paper IV v3.0 bridge, part 3: R3, the interpolation `A(α) = α QT + (1 - α) HT`,
and the unconditional Corollary 7.1.
-/

namespace Paper4
open Matrix Module RubikSpectralCert Paper2
open scoped InnerProductSpace

/-- `A(α) = α QT_all + (1 - α) HT_all`. -/
noncomputable def Aalpha (α : ℂ) : Matrix ι ι ℂ := α • QT + (1 - α) • HT

/-- `A(α)` as an operator on `ℂ^228`. -/
noncomputable def Aop (α : ℂ) : V →ₗ[ℂ] V := Matrix.toEuclideanLin (Aalpha α)

theorem Aop_apply (α : ℂ) (v : V) : Aop α v = α • Qop v + (1 - α) • Hop v := by
  show WithLp.toLp 2 ((α • QT + (1 - α) • HT) *ᵥ v.ofLp) =
    α • WithLp.toLp 2 (QT *ᵥ v.ofLp) + (1 - α) • WithLp.toLp 2 (HT *ᵥ v.ofLp)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  rfl

/-- The eigenspace of `A(α)` for the value `λ`. -/
noncomputable def eigA (α lam : ℂ) : Submodule ℂ V := Module.End.eigenspace (Aop α) lam

/-- The value of the interpolation label `L_α` on sector `i`. -/
noncomputable def Lval (α : ℂ) (i : Fin 9) : ℂ := α * (p9 i).1 + (1 - α) * (p9 i).2

/-- The sectors colliding at `λ` under `L_α`. -/
noncomputable def collisionSet (α lam : ℂ) : Finset (Fin 9) :=
  Finset.univ.filter (fun i => Lval α i = lam)

/-- The sum of the sectors colliding at `λ`. -/
noncomputable def collisionSpace (α lam : ℂ) : Submodule ℂ V := ⨆ i ∈ collisionSet α lam, E i

/-- **R3.** `A(2/3) = A_18`. -/
theorem Aalpha_two_thirds : Aalpha (2 / 3) = Aall := by
  rw [Aall_eq, Aalpha]; norm_num

theorem Aop_sector (α : ℂ) (i : Fin 9) {v : V} (hv : v ∈ E i) : Aop α v = Lval α i • v := by
  have h := mem_jointSpace.mp hv
  rw [Aop_apply, h.1, h.2, smul_smul, smul_smul, ← add_smul, Lval]

/-! ### Decomposition of vectors along the sectors -/

theorem exists_decomp (v : V) : ∃ f : Fin 9 → V, (∀ i, f i ∈ E i) ∧ ∑ i, f i = v := by
  have hv : v ∈ ⨆ i, E i := by rw [E_iSup_eq_top]; trivial
  obtain ⟨f, hf, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).mp hv
  refine ⟨fun i => f i, hf, ?_⟩
  rw [← hsum]
  exact (Finsupp.sum_fintype f (fun _ x => x) (fun _ => rfl)).symm

/-- Components of a decomposition of zero vanish (independence). -/
theorem decomp_unique_zero (f : Fin 9 → V) (hf : ∀ i, f i ∈ E i) (hsum : ∑ i, f i = 0) :
    ∀ i, f i = 0 := by
  classical
  have hind := E_iSupIndep
  rw [iSupIndep_def] at hind
  intro i
  have hmem : f i ∈ E i ⊓ ⨆ j ∈ ({i} : Finset (Fin 9))ᶜ, E j := by
    refine ⟨hf i, ?_⟩
    have : f i = - ∑ j ∈ Finset.univ.erase i, f j := by
      have := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
      rw [hsum] at this
      exact eq_neg_of_add_eq_zero_left this
    rw [this]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun j hj => ?_)
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem (by simp [hji]) (hf j))
  have hbot : Disjoint (E i) (⨆ j, ⨆ (_ : j ≠ i), E j) := hind i
  have hle : (⨆ j ∈ ({i} : Finset (Fin 9))ᶜ, E j) ≤ ⨆ j, ⨆ (_ : j ≠ i), E j :=
    iSup_le fun j => iSup_le fun hj => le_iSup_of_le j (le_iSup_of_le (by simpa using hj) le_rfl)
  have hmem' : f i ∈ E i ⊓ ⨆ j, ⨆ (_ : j ≠ i), E j := ⟨hmem.1, hle hmem.2⟩
  rw [disjoint_iff.mp hbot] at hmem'
  simpa using hmem'

theorem Aop_sum (α : ℂ) (f : Fin 9 → V) : Aop α (∑ i, f i) = ∑ i, Aop α (f i) := map_sum _ _ _

/-- **R3 / Theorem 3.2 (Rubik instance), subspace form.** For every `α` and `λ`, the
`λ`-eigenspace of `A(α)` is the sum of the P₉ sectors with `α q + (1 - α) h = λ`. -/
theorem eigA_eq_collisionSpace (α lam : ℂ) : eigA α lam = collisionSpace α lam := by
  classical
  apply le_antisymm
  · intro v hv
    have hAv : Aop α v = lam • v := Module.End.mem_eigenspace_iff.mp hv
    obtain ⟨f, hf, hsum⟩ := exists_decomp v
    -- the components with L ≠ λ vanish
    have hzero : ∀ i, Lval α i ≠ lam → f i = 0 := by
      have hrel : ∑ i, (Lval α i - lam) • f i = 0 := by
        have h1 : ∑ i, Aop α (f i) = lam • ∑ i, f i := by rw [← map_sum, hsum, hAv]
        calc ∑ i, (Lval α i - lam) • f i
            = ∑ i, (Aop α (f i) - lam • f i) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [Aop_sector α i (hf i), sub_smul]
          _ = ∑ i, Aop α (f i) - lam • ∑ i, f i := by rw [Finset.sum_sub_distrib, Finset.smul_sum]
          _ = 0 := by rw [h1, sub_self]
      have hz := decomp_unique_zero (fun i => (Lval α i - lam) • f i)
        (fun i => Submodule.smul_mem _ _ (hf i)) hrel
      intro i hi
      have := hz i
      rcases smul_eq_zero.mp this with h | h
      · exact absurd (sub_eq_zero.mp h) hi
      · exact h
    rw [← hsum]
    refine Submodule.sum_mem _ fun i _ => ?_
    by_cases hi : Lval α i = lam
    · exact Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem (by simp [collisionSet, hi]) (hf i))
    · rw [hzero i hi]; exact Submodule.zero_mem _
  · refine iSup_le fun i => iSup_le fun hi v hv => ?_
    have hi' : Lval α i = lam := (Finset.mem_filter.mp hi).2
    rw [eigA, Module.End.mem_eigenspace_iff, Aop_sector α i hv, hi']

/-- **R3 / Theorem 3.2 (Rubik instance), multiplicity form.** -/
theorem finrank_eigA (α lam : ℂ) :
    finrank ℂ (eigA α lam) = ∑ i ∈ collisionSet α lam, p9dim i := by
  rw [eigA_eq_collisionSpace]
  have h := finrank_biSup_of_iSupIndep E E_iSupIndep (collisionSet α lam)
  rw [collisionSpace, h]
  exact Finset.sum_congr rfl fun i _ => finrank_E i

/-- Kernel form of the eigenspace statement, matching the Paper I v3 `census` formulation. -/
theorem ker_Aalpha (α lam : ℂ) :
    LinearMap.ker (Aop α - lam • 1) = ⨆ i ∈ collisionSet α lam, E i := by
  rw [← collisionSpace]
  rw [← eigA_eq_collisionSpace]
  ext v
  simp [eigA, LinearMap.mem_ker, sub_eq_zero]

end Paper4
