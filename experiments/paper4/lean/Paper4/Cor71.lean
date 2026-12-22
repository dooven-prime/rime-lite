import Paper4.Census

/-!
# Paper IV v3.0 bridge, part 5: unconditional Corollary 7.1 and exact α-interpolation spectrum
-/

namespace Paper4
open Matrix Module RubikSpectralCert Paper2
open scoped InnerProductSpace

theorem Lval_cast (α : ℚ) (i : Fin 9) : Lval (α : ℂ) i = ((LQ α i : ℚ) : ℂ) := by
  fin_cases i <;> simp [Lval, LQ, p9, p9Q]

/-- Collision sets computed over `ℚ` and over `ℂ` agree for rational parameters. -/
theorem collisionSet_cast (α lam : ℚ) :
    collisionSet (α : ℂ) (lam : ℂ) = Finset.univ.filter (fun i => LQ α i = lam) := by
  unfold collisionSet
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Lval_cast]
  exact ⟨fun h => by exact_mod_cast h, fun h => by exact_mod_cast h⟩

/-- Membership in `eigA`, in coordinates. -/
theorem mem_eigA_iff (α lam : ℂ) (v : V) : v ∈ eigA α lam ↔ Aalpha α *ᵥ v.ofLp = lam • v.ofLp := by
  rw [eigA, Module.End.mem_eigenspace_iff]
  constructor
  · intro h
    have := congrArg (WithLp.ofLp (p := 2)) h
    simpa [Aop] using this
  · intro h
    apply WithLp.ofLp_injective
    simpa [Aop] using h

theorem eigA_eq_comap (α lam : ℂ) :
    eigA α lam = (LinearMap.ker (Matrix.toLin' (Aalpha α - lam • 1))).comap toPi.toLinearMap := by
  ext v
  rw [mem_eigA_iff, Submodule.mem_comap, LinearMap.mem_ker, LinearEquiv.coe_coe]
  simp only [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    sub_eq_zero]
  rfl

theorem finrank_eigA_eq_ker (α lam : ℂ) :
    finrank ℂ (eigA α lam) =
      finrank ℂ ↥(LinearMap.ker (Matrix.toLin' (Aalpha α - lam • 1))) := by
  rw [eigA_eq_comap]
  exact (toPi.finrank_map_eq _).symm.trans
    (by rw [Submodule.map_comap_eq_of_surjective toPi.surjective])


/-! ### Rational collision sets, evaluated -/

theorem qset (α lam : ℚ) (s : Finset (Fin 9))
    (h : (Finset.univ.filter (fun i => LQ α i = lam)) = s) : collisionSet (α : ℂ) (lam : ℂ) = s := by
  rw [collisionSet_cast, h]

theorem eigA_eq_biSup (α lam : ℂ) : eigA α lam = ⨆ i ∈ collisionSet α lam, E i :=
  eigA_eq_collisionSpace α lam

/-- `A_18` as an operator. -/
noncomputable def AallOp : V →ₗ[ℂ] V := Matrix.toEuclideanLin Aall

/-- Eigenspace of `A_18`. -/
noncomputable def eigAall (lam : ℂ) : Submodule ℂ V := Module.End.eigenspace AallOp lam

theorem eigAall_eq (lam : ℂ) : eigAall lam = eigA (2/3) lam := by
  have : Aall = Aalpha (2/3) := Aalpha_two_thirds.symm
  simp only [eigAall, eigA, AallOp, Aop, this]

theorem Aall_eig_finrank (lam : ℂ) :
    finrank ℂ (eigAall lam) = finrank ℂ ↥(LinearMap.ker (Matrix.toLin' (Aall - lam • 1))) := by
  rw [eigAall_eq, finrank_eigA_eq_ker, Aalpha_two_thirds]

/-! ### Unconditional Corollary 7.1 -/

/-- **Corollary 7.1 (unconditional).** The eigenspace partition of `A_18` is the `L_{2/3}`
collision quotient of `P₉`: six layers `1, 8/9, 7/9, 2/3, 5/9, 1/3` with the sector
decompositions `{S1}`, `{S2}`, `{S3}`, `{S4}`, `{S5,S6,S7}`, `{S8,S9}` and multiplicities
`20, 2, 39, 26, 106, 35`; the value `4/9` is absent. -/
theorem cor_7_1_exact_rubik_collision_quotient :
    eigAall 1 = E 0 ∧
    eigAall (8/9) = E 1 ∧
    eigAall (7/9) = E 2 ∧
    eigAall (2/3) = E 3 ∧
    eigAall (5/9) = E 4 ⊔ E 5 ⊔ E 6 ∧
    eigAall (1/3) = E 7 ⊔ E 8 ∧
    finrank ℂ (eigAall 1) = 20 ∧
    finrank ℂ (eigAall (8/9)) = 2 ∧
    finrank ℂ (eigAall (7/9)) = 39 ∧
    finrank ℂ (eigAall (2/3)) = 26 ∧
    finrank ℂ (eigAall (5/9)) = 106 ∧
    finrank ℂ (eigAall (1/3)) = 35 ∧
    eigAall (4/9) = ⊥ ∧
    (∀ lam : ℂ, eigAall lam ≠ ⊥ →
      lam = 1 ∨ lam = 8/9 ∨ lam = 7/9 ∨ lam = 2/3 ∨ lam = 5/9 ∨ lam = 1/3) := by
  have c1 : collisionSet (2/3) 1 = {0} := by
    have := qset (2/3) 1 {0} (by decide +kernel); norm_num at this; exact this
  have c2 : collisionSet (2/3) (8/9) = {1} := by
    have := qset (2/3) (8/9) {1} (by decide +kernel); norm_num at this; exact this
  have c3 : collisionSet (2/3) (7/9) = {2} := by
    have := qset (2/3) (7/9) {2} (by decide +kernel); norm_num at this; exact this
  have c4 : collisionSet (2/3) (2/3) = {3} := by
    have := qset (2/3) (2/3) {3} (by decide +kernel); norm_num at this; exact this
  have c5 : collisionSet (2/3) (5/9) = {4, 5, 6} := by
    have := qset (2/3) (5/9) {4, 5, 6} (by decide +kernel); norm_num at this; exact this
  have c6 : collisionSet (2/3) (1/3) = {7, 8} := by
    have := qset (2/3) (1/3) {7, 8} (by decide +kernel); norm_num at this; exact this
  have c7 : collisionSet (2/3) (4/9) = ∅ := by
    have := qset (2/3) (4/9) ∅ (by decide +kernel); norm_num at this; exact this
  have e1 : eigAall 1 = E 0 := by
    rw [eigAall_eq, eigA_eq_biSup, c1]; simp
  have e2 : eigAall (8/9) = E 1 := by
    rw [eigAall_eq, eigA_eq_biSup, c2]; simp
  have e3 : eigAall (7/9) = E 2 := by
    rw [eigAall_eq, eigA_eq_biSup, c3]; simp
  have e4 : eigAall (2/3) = E 3 := by
    rw [eigAall_eq, eigA_eq_biSup, c4]; simp
  have e5 : eigAall (5/9) = E 4 ⊔ E 5 ⊔ E 6 := by
    rw [eigAall_eq, eigA_eq_biSup, c5]
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl
      · exact le_sup_of_le_left le_sup_left
      · exact le_sup_of_le_left le_sup_right
      · exact le_sup_right
    · refine sup_le (sup_le ?_ ?_) ?_
      · exact le_iSup_of_le 4 (le_iSup_of_le (by simp) le_rfl)
      · exact le_iSup_of_le 5 (le_iSup_of_le (by simp) le_rfl)
      · exact le_iSup_of_le 6 (le_iSup_of_le (by simp) le_rfl)
  have e6 : eigAall (1/3) = E 7 ⊔ E 8 := by
    rw [eigAall_eq, eigA_eq_biSup, c6]
    apply le_antisymm
    · refine iSup_le fun i => iSup_le fun hi => ?_
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · refine sup_le ?_ ?_
      · exact le_iSup_of_le 7 (le_iSup_of_le (by simp) le_rfl)
      · exact le_iSup_of_le 8 (le_iSup_of_le (by simp) le_rfl)
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := census
  refine ⟨e1, e2, e3, e4, e5, e6, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Aall_eig_finrank]; exact d1
  · rw [Aall_eig_finrank]; exact d2
  · rw [Aall_eig_finrank]; exact d3
  · rw [Aall_eig_finrank]; exact d4
  · rw [Aall_eig_finrank]; exact d5
  · rw [Aall_eig_finrank]; exact d6
  · rw [eigAall_eq, eigA_eq_biSup, c7]; simp
  · intro lam hne
    by_contra hcon
    push Not at hcon
    apply hne
    -- lam is not a value of L_{2/3} on any sector
    rw [eigAall_eq, eigA_eq_biSup]
    have hempty : collisionSet (2/3) lam = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      have hi' : Lval (2/3) i = lam := (Finset.mem_filter.mp hi).2
      have hvals : ∀ i : Fin 9, Lval (2/3) i = 1 ∨ Lval (2/3) i = 8/9 ∨ Lval (2/3) i = 7/9 ∨
          Lval (2/3) i = 2/3 ∨ Lval (2/3) i = 5/9 ∨ Lval (2/3) i = 1/3 := by
        intro i
        have := Lval_cast (2/3) i
        norm_num at this
        rw [this]
        fin_cases i <;> simp [LQ, p9Q] <;> norm_num
      rcases hvals i with h | h | h | h | h | h <;> rw [h] at hi'
      · exact hcon.1 hi'.symm
      · exact hcon.2.1 hi'.symm
      · exact hcon.2.2.1 hi'.symm
      · exact hcon.2.2.2.1 hi'.symm
      · exact hcon.2.2.2.2.1 hi'.symm
      · exact hcon.2.2.2.2.2 hi'.symm
    rw [hempty]
    simp

end Paper4
