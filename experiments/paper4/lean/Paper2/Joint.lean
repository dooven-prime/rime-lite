import Paper2.Hermitian

/-!
# Paper II v3.0 companion, base module 2: the exact orthogonal joint decomposition `P₉`

Joint eigenspaces `jointSpace q h` of the commuting Hermitian pair `(QT, HT)`, the nine
`P₉` labels `p9` with dimensions `p9dim`, the nine sectors `E i`, and the orthogonal
joint decomposition (pairwise orthogonality, completeness `⨆ i, E i = ⊤`, and vanishing of
every joint eigenspace whose label is not in `P₉`).

Provenance: this module was developed for the Paper IV v3.0 bridge (namespace `Paper4`).
For the Paper II v3.0 release it is hosted in namespace `Paper2`; see `Paper2/Hermitian.lean`.
-/

namespace Paper2
open Matrix Module RubikSpectralCert
open scoped ComplexConjugate InnerProductSpace

/-- The ambient space `ℂ^228`, with the standard inner product. -/
abbrev V := EuclideanSpace ℂ ι

/-- `QT_all` as a linear operator on `ℂ^228`. -/
noncomputable def Qop : V →ₗ[ℂ] V := Matrix.toEuclideanLin QT
/-- `HT_all` as a linear operator on `ℂ^228`. -/
noncomputable def Hop : V →ₗ[ℂ] V := Matrix.toEuclideanLin HT

theorem Qop_isSymmetric : Qop.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr QT_isHermitian
theorem Hop_isSymmetric : Hop.IsSymmetric :=
  Matrix.isSymmetric_toEuclideanLin_iff.mpr HT_isHermitian

theorem finrank_V : finrank ℂ V = 228 := by
  rw [finrank_euclideanSpace]
  simp only [ι, Fintype.card_sum, Fintype.card_prod]
  decide

/-- Joint eigenspace `E(q,h) = ker(QT_all - q) ∩ ker(HT_all - h)`. -/
noncomputable def jointSpace (q h : ℂ) : Submodule ℂ V :=
  Module.End.eigenspace Qop q ⊓ Module.End.eigenspace Hop h

/-- The P₉ table (labels `S1 … S9`), `(q, h)`. -/
noncomputable def p9 : Fin 9 → ℂ × ℂ :=
  ![(1, 1), (5/6, 1), (5/6, 2/3), (1/2, 1), (1/3, 1), (1/2, 2/3), (2/3, 1/3), (0, 1),
    (1/3, 1/3)]

/-- Dimensions of the P₉ sectors. -/
def p9dim : Fin 9 → ℕ := ![20, 2, 39, 26, 1, 39, 66, 8, 27]

/-- The nine P₉ sectors. -/
noncomputable def E (i : Fin 9) : Submodule ℂ V := jointSpace (p9 i).1 (p9 i).2

theorem mem_jointSpace {q h : ℂ} {v : V} :
    v ∈ jointSpace q h ↔ Qop v = q • v ∧ Hop v = h • v := by
  simp [jointSpace]

/-! ### Transport of `joint_spectrum` from `ι → ℂ` to `EuclideanSpace ℂ ι` -/

/-- The linear isometry `EuclideanSpace ℂ ι ≃ₗ ι → ℂ`. -/
noncomputable def toPi : V ≃ₗ[ℂ] (ι → ℂ) := WithLp.linearEquiv 2 ℂ (ι → ℂ)

theorem toPi_Qop (v : V) : toPi (Qop v) = Matrix.toLin' QT (toPi v) := by
  show (Matrix.toEuclideanLin QT v).ofLp = _
  rfl

theorem toPi_Hop (v : V) : toPi (Hop v) = Matrix.toLin' HT (toPi v) := by
  show (Matrix.toEuclideanLin HT v).ofLp = _
  rfl

/-- `jointSpace q h` is the preimage of the `ι → ℂ` joint space under `toPi`. -/
theorem mem_ker_sub_toLin' (M : Matrix ι ι ℂ) (c : ℂ) (x : ι → ℂ) :
    x ∈ LinearMap.ker (Matrix.toLin' (M - c • 1)) ↔ Matrix.toLin' M x = c • x := by
  simp [LinearMap.mem_ker, Matrix.toLin'_apply, sub_eq_zero]

theorem jointSpace_eq_comap (q h : ℂ) :
    jointSpace q h =
      (LinearMap.ker (Matrix.toLin' (QT - q • 1)) ⊓
        LinearMap.ker (Matrix.toLin' (HT - h • 1))).comap toPi.toLinearMap := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_inf, LinearEquiv.coe_coe, mem_jointSpace,
    mem_ker_sub_toLin']
  constructor
  · rintro ⟨hq, hh⟩
    constructor
    · have : toPi (Qop v) = toPi (q • v) := by rw [hq]
      rwa [toPi_Qop, map_smul] at this
    · have : toPi (Hop v) = toPi (h • v) := by rw [hh]
      rwa [toPi_Hop, map_smul] at this
  · rintro ⟨hq, hh⟩
    constructor
    · apply toPi.injective
      rw [toPi_Qop, map_smul]; exact hq
    · apply toPi.injective
      rw [toPi_Hop, map_smul]; exact hh

theorem finrank_jointSpace (q h : ℂ) :
    finrank ℂ (jointSpace q h) =
      finrank ℂ ↥(LinearMap.ker (Matrix.toLin' (QT - q • 1)) ⊓
        LinearMap.ker (Matrix.toLin' (HT - h • 1))) := by
  rw [jointSpace_eq_comap]
  exact (toPi.finrank_map_eq _).symm.trans (by rw [Submodule.map_comap_eq_of_surjective toPi.surjective])

/-- **P₉ sector dimensions** (Paper I v3, `joint_spectrum`), transported. -/
theorem finrank_E : ∀ i : Fin 9, finrank ℂ (E i) = p9dim i := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := joint_spectrum
  intro i
  fin_cases i
  · exact (finrank_jointSpace _ _).trans h1
  · exact (finrank_jointSpace _ _).trans h2
  · exact (finrank_jointSpace _ _).trans h3
  · exact (finrank_jointSpace _ _).trans h4
  · exact (finrank_jointSpace _ _).trans h5
  · exact (finrank_jointSpace _ _).trans h6
  · exact (finrank_jointSpace _ _).trans h7
  · exact (finrank_jointSpace _ _).trans h8
  · exact (finrank_jointSpace _ _).trans h9


/-! ### Orthogonality -/

/-- Eigenspaces of a symmetric operator for distinct eigenvalues are orthogonal. -/
theorem eigenspace_orthogonal {T : V →ₗ[ℂ] V} (hT : T.IsSymmetric) {μ ν : ℂ} (h : μ ≠ ν)
    {v w : V} (hv : v ∈ Module.End.eigenspace T μ) (hw : w ∈ Module.End.eigenspace T ν) :
    ⟪v, w⟫_ℂ = 0 :=
  hT.orthogonalFamily_eigenspaces h (v := ⟨v, hv⟩) (w := ⟨w, hw⟩)

/-- Joint eigenspaces with distinct labels are orthogonal (uses R1 Hermiticity). -/
theorem jointSpace_orthogonal {q h q' h' : ℂ} (hne : (q, h) ≠ (q', h')) :
    jointSpace q h ⟂ jointSpace q' h' := by
  rw [Submodule.isOrtho_iff_inner_eq]
  intro v hv w hw
  by_cases hqq : q = q'
  · have hhh : h ≠ h' := fun e => hne (by rw [hqq, e])
    exact eigenspace_orthogonal Hop_isSymmetric hhh (Submodule.mem_inf.mp hv).2 (Submodule.mem_inf.mp hw).2
  · exact eigenspace_orthogonal Qop_isSymmetric hqq (Submodule.mem_inf.mp hv).1 (Submodule.mem_inf.mp hw).1

theorem p9_injective : Function.Injective p9 := by
  intro i j hij
  by_contra hne
  fin_cases i <;> fin_cases j <;>
    simp only [p9] at hij <;>
    first | exact hne rfl | norm_num at hij

/-- **R2 (pairwise orthogonality).** -/
theorem E_orthogonal : ∀ i j : Fin 9, i ≠ j → E i ⟂ E j := fun _ _ hij =>
  jointSpace_orthogonal (fun h => hij (p9_injective h))

theorem E_orthogonalFamily : OrthogonalFamily ℂ (fun i => E i) (fun i => (E i).subtypeₗᵢ) :=
  OrthogonalFamily.of_pairwise (fun _ _ hij => E_orthogonal _ _ hij)

/-- **R2 (independence).** -/
theorem E_iSupIndep : iSupIndep E := E_orthogonalFamily.independent

/-- Supremum over a finset, split off one element. -/
theorem biSup_insert' {W : Type*} [AddCommGroup W] [Module ℂ W] {κ : Type*} [DecidableEq κ]
    (F : κ → Submodule ℂ W) (a : κ) (s : Finset κ) :
    (⨆ i ∈ insert a s, F i) = F a ⊔ ⨆ i ∈ s, F i := by
  apply le_antisymm
  · refine iSup_le fun i => iSup_le fun hi => ?_
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup_of_le i (le_iSup_of_le hi le_rfl))
  · refine sup_le (le_iSup_of_le a (le_iSup_of_le (Finset.mem_insert_self a s) le_rfl)) ?_
    exact iSup_le fun i => iSup_le fun hi =>
      le_iSup_of_le i (le_iSup_of_le (Finset.mem_insert_of_mem hi) le_rfl)

/-- The finrank of a finite supremum of independent submodules is the sum of the finranks. -/
theorem finrank_biSup_of_iSupIndep {W : Type*} [AddCommGroup W] [Module ℂ W]
    [FiniteDimensional ℂ W] {κ : Type*} [DecidableEq κ] (F : κ → Submodule ℂ W)
    (hF : iSupIndep F) (s : Finset κ) :
    finrank ℂ ↥(⨆ i ∈ s, F i) = ∑ i ∈ s, finrank ℂ (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ← ih, biSup_insert']
    have hdisj : Disjoint (F a) (⨆ i ∈ s, F i) :=
      (hF a).mono_right (iSup_le fun i => iSup_le fun hi =>
        le_iSup_of_le i (le_iSup_of_le (fun h : i = a => ha (h ▸ hi)) le_rfl))
    have h := Submodule.finrank_sup_add_finrank_inf_eq (F a) (⨆ i ∈ s, F i)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at h
    exact h

theorem finrank_iSup_E : finrank ℂ ↥(⨆ i, E i) = 228 := by
  have h := finrank_biSup_of_iSupIndep E E_iSupIndep Finset.univ
  have hu : (⨆ i ∈ (Finset.univ : Finset (Fin 9)), E i) = ⨆ i, E i := by simp
  rw [hu] at h
  rw [h]
  simp only [finrank_E]
  decide

/-- **R2 (completeness).** The nine P₉ sectors span the full 228-dimensional space. -/
theorem E_iSup_eq_top : (⨆ i : Fin 9, E i) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (by rw [finrank_iSup_E, finrank_V])

/-- **R2 (orthogonal direct sum).** -/
theorem E_isInternal : DirectSum.IsInternal E :=
  (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top E_iSupIndep E_iSup_eq_top)

/-- **R2 (no other joint pair).** Any joint eigenspace whose label is not in P₉ is zero. -/
theorem jointSpace_eq_bot_of_not_p9 (q h : ℂ) (hqh : ∀ i, (q, h) ≠ p9 i) :
    jointSpace q h = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro v hv
  have hvtop : v ∈ (⨆ i : Fin 9, E i) := by rw [E_iSup_eq_top]; trivial
  have horth : ∀ i, ∀ w ∈ E i, ⟪w, v⟫_ℂ = 0 := fun i w hw =>
    (Submodule.isOrtho_iff_inner_eq.mp (jointSpace_orthogonal (Ne.symm (hqh i))) w hw v hv)
  have hall : ∀ w ∈ (⨆ i : Fin 9, E i), ⟪w, v⟫_ℂ = 0 := by
    intro w hw
    refine Submodule.iSup_induction E (motive := fun w => ⟪w, v⟫_ℂ = 0) hw ?_ ?_ ?_
    · exact horth
    · simp
    · intro x y hx hy; simp [hx, hy]
  have := hall v hvtop
  exact inner_self_eq_zero.mp this

/-- **R2 combined.** -/
theorem R2_orthogonal_joint_decomposition :
    (∀ i j : Fin 9, i ≠ j → E i ⟂ E j) ∧ iSupIndep E ∧ (⨆ i : Fin 9, E i) = ⊤ ∧
      DirectSum.IsInternal E ∧ (∀ i : Fin 9, finrank ℂ (E i) = p9dim i) ∧
      (∀ q h : ℂ, (∀ i, (q, h) ≠ p9 i) → jointSpace q h = ⊥) :=
  ⟨E_orthogonal, E_iSupIndep, E_iSup_eq_top, E_isInternal, finrank_E, jointSpace_eq_bot_of_not_p9⟩

end Paper2
