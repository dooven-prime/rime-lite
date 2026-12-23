import Mathlib

/-!
# Generic consequences of an exact diagonalisation certificate

Given `B * C = 1` and `N k * B = B * diagonal (d k)` for a family of matrices `N k`
over a field, we compute
* the dimension of every joint eigenspace `⋂ₖ ker (N k - r k • 1)`
  as the number of indices `i` with `d k i = r k` for all `k`;
* the characteristic polynomial `charpoly (N k) = ∏ᵢ (X - C (d k i))`.
-/

namespace RubikSpectralCert
open Matrix Module

variable {K : Type*} [Field K] {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
/-- Functions vanishing outside a decidable predicate `p` form a subspace of dimension `#{i | p i}`. -/
theorem finrank_ker_funLeft_compl (p : n → Prop) [DecidablePred p] :
    finrank K (LinearMap.ker (LinearMap.funLeft K K (Subtype.val : {i // ¬ p i} → n)))
      = Fintype.card {i // p i} := by
  have hs : Function.Surjective (LinearMap.funLeft K K (Subtype.val : {i // ¬ p i} → n)) :=
    LinearMap.funLeft_surjective_of_injective _ _ _ Subtype.val_injective
  have h := LinearMap.finrank_range_add_finrank_ker
    (LinearMap.funLeft K K (Subtype.val : {i // ¬ p i} → n))
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, finrank_fintype_fun_eq_card,
    finrank_fintype_fun_eq_card] at h
  have hc := Fintype.card_subtype_compl p
  have hle : Fintype.card {i // p i} ≤ Fintype.card n := Fintype.card_subtype_le _
  omega

theorem mem_iInf_ker_diagonal {κ : Type*} (d : κ → n → K) (r : κ → K) (v : n → K) :
    v ∈ (⨅ k, LinearMap.ker (toLin' (diagonal (d k) - r k • (1 : Matrix n n K)))) ↔
      ∀ i, (¬ ∀ k, d k i = r k) → v i = 0 := by
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, toLin'_apply, funext_iff, sub_mulVec,
    mulVec_diagonal, smul_mulVec, one_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Pi.zero_apply]
  constructor
  · intro h i hi
    simp only [not_forall] at hi
    obtain ⟨k, hk⟩ := hi
    have := h k i
    rw [← sub_mul, mul_eq_zero] at this
    exact this.resolve_left (sub_ne_zero.mpr hk)
  · intro h k i
    by_cases hi : ∀ k, d k i = r k
    · rw [hi k, sub_self]
    · rw [h i hi, mul_zero, mul_zero, sub_self]

/-- The joint eigenspace of a family of diagonal matrices. -/
theorem iInf_ker_diagonal {κ : Type*} (d : κ → n → K) (r : κ → K)
    (p : n → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ ∀ k, d k i = r k) :
    (⨅ k, LinearMap.ker (toLin' (diagonal (d k) - r k • (1 : Matrix n n K))))
      = LinearMap.ker (LinearMap.funLeft K K (Subtype.val : {i // ¬ p i} → n)) := by
  ext v
  rw [mem_iInf_ker_diagonal, LinearMap.mem_ker, funext_iff]
  simp only [LinearMap.funLeft_apply, Pi.zero_apply, Subtype.forall, hp]

/-- **Joint eigenspace dimension from a diagonalisation certificate.** -/
theorem finrank_joint_eigenspace {κ : Type*} (N : κ → Matrix n n K) (B C : Matrix n n K)
    (hBC : B * C = 1) (d : κ → n → K) (hN : ∀ k, N k * B = B * diagonal (d k)) (r : κ → K)
    (p : n → Prop) [DecidablePred p] (hp : ∀ i, p i ↔ ∀ k, d k i = r k) :
    finrank K ↥(⨅ k, LinearMap.ker (toLin' (N k - r k • (1 : Matrix n n K))))
      = Fintype.card {i // p i} := by
  have hCB : C * B = 1 := mul_eq_one_comm.mp hBC
  let e : (n → K) ≃ₗ[K] (n → K) :=
    LinearEquiv.ofLinearMap (toLin' C) (toLin' B)
      (by rw [← toLin'_mul, hCB, toLin'_one]) (by rw [← toLin'_mul, hBC, toLin'_one])
  have hconj : ∀ k, N k - r k • (1 : Matrix n n K)
      = B * ((diagonal (d k) - r k • 1) * C) := by
    intro k
    have : N k = B * diagonal (d k) * C := by
      rw [← hN k, Matrix.mul_assoc, hBC, Matrix.mul_one]
    rw [this, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, hBC, Matrix.mul_assoc]
  have hker : ∀ k, LinearMap.ker (toLin' (N k - r k • (1 : Matrix n n K)))
      = (LinearMap.ker (toLin' (diagonal (d k) - r k • (1 : Matrix n n K)))).comap
          e.toLinearMap := by
    intro k
    ext v
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, hconj, toLin'_apply,
      toLin'_apply, LinearEquiv.coe_coe]
    change (B * ((diagonal (d k) - r k • 1) * C)) *ᵥ v = 0 ↔
      (diagonal (d k) - r k • 1) *ᵥ (C *ᵥ v) = 0
    constructor
    · intro h
      have h2 : (C * (B * ((diagonal (d k) - r k • 1) * C))) *ᵥ v = 0 := by
        rw [← mulVec_mulVec, h, mulVec_zero]
      rwa [← Matrix.mul_assoc, hCB, Matrix.one_mul, ← mulVec_mulVec] at h2
    · intro h
      rw [← mulVec_mulVec, ← mulVec_mulVec, h, mulVec_zero]
  rw [iInf_congr hker, ← Submodule.comap_iInf, Submodule.comap_equiv_eq_map_symm, LinearEquiv.finrank_map_eq,
    iInf_ker_diagonal d r p hp, finrank_ker_funLeft_compl]

/-- **Characteristic polynomial from a diagonalisation certificate.** -/
theorem charpoly_of_cert (N B C : Matrix n n K) (hBC : B * C = 1) (d : n → K)
    (hN : N * B = B * diagonal d) :
    N.charpoly = ∏ i, (Polynomial.X - Polynomial.C (d i)) := by
  have hCB : C * B = 1 := mul_eq_one_comm.mp hBC
  have : N = B * (diagonal d * C) := by
    rw [← Matrix.mul_assoc, ← hN, Matrix.mul_assoc, hBC, Matrix.mul_one]
  rw [this, charpoly_mul_comm, Matrix.mul_assoc, hCB, Matrix.mul_one, charpoly_diagonal]

/-- Matrices diagonalised by the same certificate commute. -/
theorem commute_of_cert (N M B C : Matrix n n K) (hBC : B * C = 1) (d e : n → K)
    (hN : N * B = B * diagonal d) (hM : M * B = B * diagonal e) : N * M = M * N := by
  have hN' : N = B * diagonal d * C := by rw [← hN, Matrix.mul_assoc, hBC, Matrix.mul_one]
  have hM' : M = B * diagonal e * C := by rw [← hM, Matrix.mul_assoc, hBC, Matrix.mul_one]
  have hCB : C * B = 1 := mul_eq_one_comm.mp hBC
  rw [hN', hM']
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc C B, hCB, Matrix.one_mul, ← Matrix.mul_assoc C B, hCB, Matrix.one_mul,
    ← Matrix.mul_assoc (diagonal d), ← Matrix.mul_assoc (diagonal e), diagonal_mul_diagonal,
    diagonal_mul_diagonal]
  congr 3
  funext i; exact mul_comm _ _

/-! ### Transport of integral certificates to a field of characteristic zero -/

section Transport
variable {R : Type*} [CommRing R] (φ : R →+* K)

theorem cert_inv_transport [CharZero K] (B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) :
    B.map φ * ((kk : K)⁻¹ • C.map φ) = 1 := by
  have hk' : (kk : K) ≠ 0 := Int.cast_ne_zero.mpr hk
  rw [Matrix.mul_smul, ← Matrix.map_mul, hBC]
  ext i j
  simp only [Matrix.smul_apply, map_apply, one_apply, smul_eq_mul]
  split_ifs <;> simp [hk']

theorem cert_eig_transport (N B : Matrix n n R) (d : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R))) (c : K) :
    (c • N.map φ) * B.map φ = B.map φ * diagonal (fun i => c * (d i : K)) := by
  rw [Matrix.smul_mul, ← Matrix.map_mul, hN, Matrix.map_mul, diagonal_map (map_zero φ),
    ← Matrix.mul_smul]
  congr 1
  ext i j
  simp only [Matrix.smul_apply, diagonal_apply, smul_eq_mul, map_intCast]
  split_ifs <;> simp

/-- Joint eigenspace dimension, transported from an integral certificate. -/
theorem finrank_joint_transport [CharZero K] {κ : Type*} (N : κ → Matrix n n R)
    (B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0) (hBC : B * C = (kk : R) • (1 : Matrix n n R))
    (d : κ → n → ℤ) (hN : ∀ k, N k * B = B * diagonal (fun i => (d k i : R)))
    (c : κ → K) (hc : ∀ k, c k ≠ 0) (z : κ → ℤ) (p : n → Prop) [DecidablePred p]
    (hp : ∀ i, p i ↔ ∀ k, d k i = z k) :
    finrank K ↥(⨅ k, LinearMap.ker
        (toLin' (c k • (N k).map φ - (c k * (z k : K)) • (1 : Matrix n n K))))
      = Fintype.card {i // p i} := by
  refine finrank_joint_eigenspace (fun k => c k • (N k).map φ) (B.map φ)
    ((kk : K)⁻¹ • C.map φ) (cert_inv_transport φ B C kk hk hBC)
    (fun k i => c k * (d k i : K)) (fun k => cert_eig_transport φ (N k) B (d k) (hN k) (c k))
    (fun k => c k * (z k : K)) p ?_
  intro i
  rw [hp]
  refine forall_congr' fun k => ?_
  rw [mul_right_inj' (hc k), Int.cast_inj]

/-- Single-matrix eigenspace dimension, transported from an integral certificate. -/
theorem finrank_eig_transport [CharZero K] (N B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R))) (c : K) (hc : c ≠ 0) (z : ℤ) :
    finrank K ↥(LinearMap.ker (toLin' (c • N.map φ - (c * (z : K)) • (1 : Matrix n n K))))
      = Fintype.card {i // d i = z} := by
  have := finrank_joint_transport φ (fun _ : Unit => N) B C kk hk hBC (fun _ => d)
    (fun _ => hN) (fun _ => c) (fun _ => hc) (fun _ => z) (fun i => d i = z)
    (fun i => by simp)
  rwa [iInf_const] at this

/-- Two-matrix joint eigenspace dimension, transported from an integral certificate. -/
theorem finrank_joint2_transport [CharZero K] (N M B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d e : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R)))
    (hM : M * B = B * diagonal (fun i => (e i : R))) (c c' : K) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (z z' : ℤ) :
    finrank K ↥(LinearMap.ker (toLin' (c • N.map φ - (c * (z : K)) • (1 : Matrix n n K))) ⊓
        LinearMap.ker (toLin' (c' • M.map φ - (c' * (z' : K)) • (1 : Matrix n n K))))
      = Fintype.card {i // d i = z ∧ e i = z'} := by
  have := finrank_joint_transport φ (fun b : Bool => if b then N else M) B C kk hk hBC
    (fun b => if b then d else e) (fun b => by cases b <;> simp [hN, hM])
    (fun b => if b then c else c') (fun b => by cases b <;> simp [hc, hc'])
    (fun b => if b then z else z') (fun i => d i = z ∧ e i = z')
    (fun i => by simp [Bool.forall_bool, and_comm])
  rw [iInf_bool_eq] at this
  exact this

/-- `finrank_eig_transport` with the eigenvalue given as any `r = c * z`. -/
theorem finrank_eig_transport' [CharZero K] (N B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R))) (c : K) (hc : c ≠ 0) (z : ℤ) (r : K)
    (hr : c * (z : K) = r) :
    finrank K ↥(LinearMap.ker (toLin' (c • N.map φ - r • (1 : Matrix n n K))))
      = Fintype.card {i // d i = z} := by
  subst hr; exact finrank_eig_transport φ N B C kk hk hBC d hN c hc z

/-- `finrank_joint2_transport` with eigenvalues given as any `r = c * z`, `r' = c' * z'`. -/
theorem finrank_joint2_transport' [CharZero K] (N M B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d e : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R)))
    (hM : M * B = B * diagonal (fun i => (e i : R))) (c c' : K) (hc : c ≠ 0) (hc' : c' ≠ 0)
    (z z' : ℤ) (r r' : K) (hr : c * (z : K) = r) (hr' : c' * (z' : K) = r') :
    finrank K ↥(LinearMap.ker (toLin' (c • N.map φ - r • (1 : Matrix n n K))) ⊓
        LinearMap.ker (toLin' (c' • M.map φ - r' • (1 : Matrix n n K))))
      = Fintype.card {i // d i = z ∧ e i = z'} := by
  subst hr hr'; exact finrank_joint2_transport φ N M B C kk hk hBC d e hN hM c c' hc hc' z z'

/-- Characteristic polynomial, transported from an integral certificate. -/
theorem charpoly_transport [CharZero K] (N B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R))) (c : K) :
    (c • N.map φ).charpoly = ∏ i, (Polynomial.X - Polynomial.C (c * (d i : K))) :=
  charpoly_of_cert _ _ _ (cert_inv_transport φ B C kk hk hBC) _
    (cert_eig_transport φ N B d hN c)

/-- Commutation, transported from an integral certificate. -/
theorem commute_transport [CharZero K] (N M B C : Matrix n n R) (kk : ℤ) (hk : kk ≠ 0)
    (hBC : B * C = (kk : R) • (1 : Matrix n n R)) (d e : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R)))
    (hM : M * B = B * diagonal (fun i => (e i : R))) (c c' : K) :
    (c • N.map φ) * (c' • M.map φ) = (c' • M.map φ) * (c • N.map φ) :=
  commute_of_cert _ _ _ _ (cert_inv_transport φ B C kk hk hBC) _ _
    (cert_eig_transport φ N B d hN c) (cert_eig_transport φ M B e hM c')

/-- Annihilating polynomial, transported from an integral identity
`∏_{z ∈ zs} (N - z) = 0`. -/
theorem annihilate_transport (N : Matrix n n R) (c : K) (zs : List ℤ)
    (h : (zs.map fun (z : ℤ) => N - (z : R) • (1 : Matrix n n R)).prod = 0)
    (rs : List K) (hrs : rs = zs.map fun (z : ℤ) => c * (z : K)) :
    (rs.map fun r => c • N.map φ - r • (1 : Matrix n n K)).prod = 0 := by
  subst hrs
  have hfac : ∀ z : ℤ, c • N.map φ - (c * (z : K)) • (1 : Matrix n n K)
      = c • φ.mapMatrix (N - (z : R) • 1) := by
    intro z; ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, map_apply, one_apply, smul_eq_mul,
      RingHom.mapMatrix_apply, map_sub, map_mul, map_intCast]
    split_ifs <;> simp [mul_sub]
  have key : ∀ l : List ℤ, ((l.map fun (z : ℤ) => c * (z : K)).map
      fun r => c • N.map φ - r • (1 : Matrix n n K)).prod
      = c ^ l.length • φ.mapMatrix ((l.map fun (z : ℤ) => N - (z : R) • (1 : Matrix n n R)).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons z l ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul] at ih ⊢
      rw [ih, hfac, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ, mul_comm (c ^ _)]
  rw [key, h, map_zero, smul_zero]

end Transport

omit [DecidableEq n] in
/-- Group a product over `n` by the integer labels `d i`, with explicitly given multiplicities. -/
theorem prod_counts {M : Type*} [CommMonoid M] (d : n → ℤ) (f : ℤ → M) (l : List (ℤ × ℕ))
    (hnd : (l.map Prod.fst).Nodup) (hcover : ∀ i, d i ∈ l.map Prod.fst)
    (hcount : ∀ p ∈ l, (Finset.univ.filter fun i => d i = p.1).card = p.2) :
    ∏ i, f (d i) = (l.map fun p => f p.1 ^ p.2).prod := by
  classical
  rw [Finset.prod_comp f d]
  rw [Finset.prod_subset (s₂ := (l.map Prod.fst).toFinset)]
  · rw [List.prod_toFinset _ hnd, List.map_map]
    congr 1
    refine List.map_congr_left fun p hp => ?_
    simp only [Function.comp_apply]
    rw [hcount p hp]
  · intro z hz
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact List.mem_toFinset.mpr (hcover i)
  · intro z _ hz
    have : (Finset.univ.filter fun i => d i = z) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      intro h; exact hz (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, h⟩)
    rw [this, Finset.card_empty, pow_zero]

/-- Adding two integral certificates with the same eigenbasis. -/
theorem add_cert {R : Type*} [CommRing R] (N M B : Matrix n n R) (d e : n → ℤ)
    (hN : N * B = B * diagonal (fun i => (d i : R)))
    (hM : M * B = B * diagonal (fun i => (e i : R))) :
    (N + M) * B = B * diagonal (fun i => ((d i + e i : ℤ) : R)) := by
  rw [Matrix.add_mul, hN, hM, ← Matrix.mul_add, diagonal_add]
  congr 2; funext i; push_cast; ring

end RubikSpectralCert
