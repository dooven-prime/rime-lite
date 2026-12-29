import Mathlib

/-!
# Paper V v3.0 — Routed depth spaces, carrier dimension bounds, Lie filtration inclusion,
# and exact finite-dimensional separation witnesses

Setting (Paper XX, Sections 2–3). `E` is a finite-dimensional vector space over a field `K`,
`R g` are declared transport endomorphisms, `Q i` are sector idempotents summing to `1`.
The routed depth spaces are defined recursively, exactly as in the routed-product recursion:

* `C_0(i,j) = span {Q_i Q_j}`;
* `C_{d+1}(i,j) = span { Q_i R_g M : g, k, M ∈ C_d(k,j) }`.

This agrees with `C_d(i,j) = span { T_{i←j}(g;k) }` of Paper XX Section 3.
-/

namespace Paper5
namespace DepthBounds

open Module

variable {K : Type*} [Field K] {E : Type*} [AddCommGroup E] [Module K E]
variable {G I : Type*}

/-- The generating set of routed products of depth `d` with target `i` and source `j`. -/
def routedSet (Q : I → Module.End K E) (R : G → Module.End K E) :
    ℕ → I → I → Set (Module.End K E)
  | 0, i, j => {Q i * Q j}
  | d + 1, i, j => {T | ∃ (g : G) (k : I), ∃ M ∈ routedSet Q R d k j, T = Q i * R g * M}

/-- The routed depth space `C_d(i,j)`. -/
def routedSpace (Q : I → Module.End K E) (R : G → Module.End K E) (d : ℕ) (i j : I) :
    Submodule K (Module.End K E) :=
  Submodule.span K (routedSet Q R d i j)

/-- `r_d(i,j) = dim C_d(i,j)`. -/
noncomputable def r (Q : I → Module.End K E) (R : G → Module.End K E) (d : ℕ) (i j : I) : ℕ :=
  finrank K (routedSpace Q R d i j)

theorem routedSet_succ_mem (Q : I → Module.End K E) (R : G → Module.End K E) (d : ℕ)
    (i j k : I) (g : G) {M : Module.End K E} (hM : M ∈ routedSet Q R d k j) :
    Q i * R g * M ∈ routedSet Q R (d + 1) i j :=
  ⟨g, k, M, hM, rfl⟩

theorem routedSet_subset_routedSpace (Q : I → Module.End K E) (R : G → Module.End K E)
    (d : ℕ) (i j : I) : routedSet Q R d i j ⊆ routedSpace Q R d i j :=
  Submodule.subset_span

/-- Left multiplication by a fixed endomorphism, as a linear map on `End E`. -/
def mulLeft (A : Module.End K E) : Module.End K E →ₗ[K] Module.End K E where
  toFun M := A * M
  map_add' M N := mul_add A M N
  map_smul' c M := mul_smul_comm c A M

@[simp] theorem mulLeft_apply (A M : Module.End K E) : mulLeft A M = A * M := rfl

/-- If every depth-`d` routed product with target `i` extends into depth `d+1`, the spaces are
nested at that step. -/
theorem routedSpace_le_succ_of_forall (Q : I → Module.End K E) (R : G → Module.End K E)
    (d : ℕ) (i j : I)
    (h : ∀ M ∈ routedSet Q R d i j, M ∈ routedSpace Q R (d + 1) i j) :
    routedSpace Q R d i j ≤ routedSpace Q R (d + 1) i j :=
  Submodule.span_le.mpr h

/-- **Sector-return span criterion** (Paper XX, Theorem 3.2), target form. If a linear
combination of the return blocks `Q_i R_g Q_i` equals `c • Q_i` with `c ≠ 0`, then
`C_d(i,j) ≤ C_{d+1}(i,j)` for every source `j` and depth `d`. -/
theorem sector_return_nesting [Fintype G] [DecidableEq I] (Q : I → Module.End K E)
    (R : G → Module.End K E) (hQ : ∀ i, Q i * Q i = Q i)
    (i : I) (a : G → K) (c : K) (hc : c ≠ 0)
    (hret : ∑ g, a g • (Q i * R g * Q i) = c • Q i) (d : ℕ) (j : I) :
    routedSpace Q R d i j ≤ routedSpace Q R (d + 1) i j := by
  apply routedSpace_le_succ_of_forall
  -- every generator of C_d(i,j) is fixed by left multiplication with Q_i
  have hfix : ∀ M ∈ routedSet Q R d i j, Q i * M = M := by
    intro M hM
    cases d with
    | zero =>
      simp only [routedSet, Set.mem_singleton_iff] at hM
      rw [hM, ← mul_assoc, hQ]
    | succ d =>
      obtain ⟨g, k, M', _, rfl⟩ := hM
      rw [← mul_assoc, ← mul_assoc, hQ]
  intro M hM
  have hQM := hfix M hM
  have key : M = c⁻¹ • ∑ g, a g • (Q i * R g * M) := by
    have h1 : (∑ g, a g • (Q i * R g * Q i)) * M = (c • Q i) * M := by rw [hret]
    rw [Finset.sum_mul] at h1
    simp only [smul_mul_assoc] at h1
    have h2 : ∀ g, Q i * R g * Q i * M = Q i * R g * M := by
      intro g; rw [mul_assoc (Q i * R g), hQM]
    simp only [h2] at h1
    rw [h1, smul_smul, inv_mul_cancel₀ hc, one_smul, hQM]
  rw [key]
  apply Submodule.smul_mem
  apply Submodule.sum_mem
  intro g _
  apply Submodule.smul_mem
  exact Submodule.subset_span (routedSet_succ_mem Q R d i j i g hM)

/-- **Nesting monotonicity**: `C_d(i,j) ≤ C_{d+1}(i,j)` implies `r_d(i,j) ≤ r_{d+1}(i,j)`. -/
theorem r_mono_of_le [FiniteDimensional K E] (Q : I → Module.End K E)
    (R : G → Module.End K E) (d : ℕ) (i j : I)
    (h : routedSpace Q R d i j ≤ routedSpace Q R (d + 1) i j) :
    r Q R d i j ≤ r Q R (d + 1) i j :=
  Submodule.finrank_mono h

/-- Monotonicity along a nested chain. -/
theorem r_mono_chain [FiniteDimensional K E] (Q : I → Module.End K E)
    (R : G → Module.End K E) (i j : I)
    (h : ∀ d, routedSpace Q R d i j ≤ routedSpace Q R (d + 1) i j) (d e : ℕ) (hde : d ≤ e) :
    r Q R d i j ≤ r Q R e i j := by
  induction e, hde using Nat.le_induction with
  | base => exact le_rfl
  | succ e _ ih => exact ih.trans (r_mono_of_le Q R e i j (h e))

/-! ## Universal carrier upper bound -/

section Carrier

variable {B : Type*} [Fintype B]

/-- A carrier decomposition of `E`: a finite complete family of pairwise orthogonal idempotents
`Pc b`, each commuting with every transport `R g` and every sector idempotent `Q i`. -/
structure CarrierDecomposition (Q : I → Module.End K E) (R : G → Module.End K E)
    (Pc : B → Module.End K E) : Prop where
  idem : ∀ b, Pc b * Pc b = Pc b
  ortho : ∀ b c, b ≠ c → Pc b * Pc c = 0
  complete : ∑ b, Pc b = 1
  comm_transport : ∀ g b, R g * Pc b = Pc b * R g
  comm_sector : ∀ i b, Q i * Pc b = Pc b * Q i

/-- The carrier sector space `E_{i,b} = range (Q_i Pc_b)`. -/
def carrierSector (Q : I → Module.End K E) (Pc : B → Module.End K E) (i : I) (b : B) :
    Submodule K E :=
  LinearMap.range (Q i * Pc b)

/-- `p_{i,b} = dim E_{i,b}`. -/
noncomputable def p (Q : I → Module.End K E) (Pc : B → Module.End K E) (i : I) (b : B) : ℕ :=
  finrank K (carrierSector Q Pc i b)

/-- The carrier corner space: operators `T` with `T = Q_i T Q_j` that commute with every `Pc b`. -/
def carrierCorner (Q : I → Module.End K E) (Pc : B → Module.End K E) (i j : I) :
    Submodule K (Module.End K E) where
  carrier := {T | Q i * T * Q j = T ∧ ∀ b, T * Pc b = Pc b * T}
  add_mem' := by
    rintro T S ⟨hT, hT'⟩ ⟨hS, hS'⟩
    refine ⟨?_, fun b => ?_⟩
    · rw [mul_add, add_mul, hT, hS]
    · rw [add_mul, mul_add, hT' b, hS' b]
  zero_mem' := ⟨by simp, fun b => by simp⟩
  smul_mem' := by
    rintro c T ⟨hT, hT'⟩
    refine ⟨?_, fun b => ?_⟩
    · rw [mul_smul_comm, smul_mul_assoc, hT]
    · rw [mul_smul_comm, smul_mul_assoc, hT' b]

omit [Fintype B] in
theorem mem_carrierCorner {Q : I → Module.End K E} {Pc : B → Module.End K E} {i j : I}
    {T : Module.End K E} :
    T ∈ carrierCorner Q Pc i j ↔ Q i * T * Q j = T ∧ ∀ b, T * Pc b = Pc b * T := Iff.rfl

variable {Q : I → Module.End K E} {R : G → Module.End K E} {Pc : B → Module.End K E}

omit [Fintype B] in
/-- An operator fixed on the left by `Q_i` stays fixed. -/
theorem corner_left (hQi : ∀ i, Q i * Q i = Q i) {i j : I} {T : Module.End K E}
    (hT : T ∈ carrierCorner Q Pc i j) : Q i * T = T := by
  have h := hT.1
  calc Q i * T = Q i * (Q i * T * Q j) := by rw [h]
    _ = Q i * T * Q j := by rw [← mul_assoc, ← mul_assoc, hQi]
    _ = T := h

omit [Fintype B] in
theorem corner_right (hQj : ∀ j, Q j * Q j = Q j) {i j : I} {T : Module.End K E}
    (hT : T ∈ carrierCorner Q Pc i j) : T * Q j = T := by
  have h := hT.1
  calc T * Q j = Q i * T * Q j * Q j := by rw [h]
    _ = Q i * T * Q j := by rw [mul_assoc, hQj]
    _ = T := h


/-- Routed products of every depth lie in the carrier corner space. -/
theorem routedSet_mem_carrierCorner [DecidableEq I] (hD : CarrierDecomposition Q R Pc)
    (hQ : ∀ i, Q i * Q i = Q i) (d : ℕ) (i j : I) {T : Module.End K E}
    (hT : T ∈ routedSet Q R d i j) : T ∈ carrierCorner (B := B) Q Pc i j := by
  induction d generalizing i T with
  | zero =>
    simp only [routedSet, Set.mem_singleton_iff] at hT
    subst hT
    refine ⟨?_, fun b => ?_⟩
    · rw [← mul_assoc, hQ, mul_assoc, hQ]
    · simp only [mul_assoc]
      rw [hD.comm_sector j b, ← mul_assoc (Q i), hD.comm_sector i b]
      simp only [mul_assoc]
  | succ d ih =>
    obtain ⟨g, k, M, hM, rfl⟩ := hT
    have hMc := ih k hM
    have hMr : M * Q j = M := corner_right hQ hMc
    refine ⟨?_, fun b => ?_⟩
    · simp only [mul_assoc, hMr]
      rw [← mul_assoc, hQ]
    · have h1 : M * Pc b = Pc b * M := hMc.2 b
      calc Q i * R g * M * Pc b = Q i * R g * (M * Pc b) := by simp only [mul_assoc]
        _ = Q i * R g * (Pc b * M) := by rw [h1]
        _ = Q i * (R g * Pc b) * M := by simp only [mul_assoc]
        _ = Q i * (Pc b * R g) * M := by rw [hD.comm_transport]
        _ = (Q i * Pc b) * R g * M := by simp only [mul_assoc]
        _ = (Pc b * Q i) * R g * M := by rw [hD.comm_sector]
        _ = Pc b * (Q i * R g * M) := by simp only [mul_assoc]

theorem routedSpace_le_carrierCorner [DecidableEq I] (hD : CarrierDecomposition Q R Pc)
    (hQ : ∀ i, Q i * Q i = Q i) (d : ℕ) (i j : I) :
    routedSpace Q R d i j ≤ carrierCorner (B := B) Q Pc i j :=
  Submodule.span_le.mpr fun _ hT => routedSet_mem_carrierCorner hD hQ d i j hT

/-- Restriction of a corner operator to the carrier sector `E_{j,b}`, landing in `E_{i,b}`. -/
def blockMap (_hD : CarrierDecomposition Q R Pc) (hQ : ∀ i, Q i * Q i = Q i) (i j : I) (b : B)
    (T : carrierCorner (B := B) Q Pc i j) :
    carrierSector Q Pc j b →ₗ[K] carrierSector Q Pc i b where
  toFun v := ⟨T.1 v.1, by
    obtain ⟨x, hx⟩ := v.2
    refine ⟨T.1 x, ?_⟩
    have hTl := corner_left hQ T.2
    have hTr := corner_right hQ T.2
    have hc := T.2.2 b
    -- Q_i Pc_b (T x) = T (Q_j Pc_b x) = T v
    have key : (Q i * Pc b) * T.1 = T.1 * (Q j * Pc b) := by
      calc (Q i * Pc b) * T.1 = Q i * (Pc b * T.1) := by rw [mul_assoc]
        _ = Q i * (T.1 * Pc b) := by rw [hc]
        _ = (Q i * T.1) * Pc b := by rw [mul_assoc]
        _ = T.1 * Pc b := by rw [hTl]
        _ = (T.1 * Q j) * Pc b := by rw [hTr]
        _ = T.1 * (Q j * Pc b) := by rw [mul_assoc]
    rw [← hx]
    exact congrArg (fun f : Module.End K E => f x) key⟩
  map_add' v w := by ext; simp
  map_smul' c v := by ext; simp

/-- The joint block restriction map from the carrier corner to the product of carrier blocks. -/
def jointBlockMap (hD : CarrierDecomposition Q R Pc) (hQ : ∀ i, Q i * Q i = Q i) (i j : I) :
    carrierCorner (B := B) Q Pc i j →ₗ[K]
      ((b : B) → (carrierSector Q Pc j b →ₗ[K] carrierSector Q Pc i b)) where
  toFun T b := blockMap hD hQ i j b T
  map_add' T S := by
    funext b; ext v; rfl
  map_smul' c T := by
    funext b; ext v; rfl

/-- The joint block restriction is injective: a corner operator is determined by its carrier
blocks `E_{j,b} → E_{i,b}`. -/
theorem jointBlockMap_injective [DecidableEq B] (hD : CarrierDecomposition Q R Pc)
    (hQ : ∀ i, Q i * Q i = Q i) (i j : I) :
    Function.Injective (jointBlockMap hD hQ i j) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro T hT
  rw [LinearMap.mem_ker] at hT
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  have hTr := corner_right hQ T.2
  -- T x = T (Q_j x) = sum_b T (Pc_b Q_j x)
  have hx : T.1 x = ∑ b, T.1 ((Pc b * Q j) x) := by
    have hsum : ∑ b, Pc b * Q j = Q j := by
      rw [← Finset.sum_mul, hD.complete, one_mul]
    calc T.1 x = T.1 (Q j x) := by
          rw [← Module.End.mul_apply, hTr]
      _ = T.1 ((∑ b, Pc b * Q j) x) := by rw [hsum]
      _ = T.1 (∑ b, (Pc b * Q j) x) := by rw [LinearMap.sum_apply]
      _ = ∑ b, T.1 ((Pc b * Q j) x) := by rw [map_sum]
  rw [hx]
  apply Finset.sum_eq_zero
  intro b _
  have hv : (Pc b * Q j) x ∈ carrierSector Q Pc j b := by
    refine ⟨x, ?_⟩
    show (Q j * Pc b) x = (Pc b * Q j) x
    rw [hD.comm_sector j b]
  have hb := congrArg (fun f => ((f b) ⟨(Pc b * Q j) x, hv⟩ : E)) hT
  simpa [jointBlockMap, blockMap] using hb


/-- Dimension of the product of carrier block spaces. -/
theorem finrank_block_pi [FiniteDimensional K E] (i j : I) :
    finrank K ((b : B) → (carrierSector Q Pc j b →ₗ[K] carrierSector Q Pc i b)) =
      ∑ b, p Q Pc i b * p Q Pc j b := by
  rw [Module.finrank_pi_fintype]
  apply Finset.sum_congr rfl
  intro b _
  rw [Module.finrank_linearMap]
  simp [p, mul_comm]

/-- The carrier corner has dimension at most `∑ b, p_{i,b} p_{j,b}`. -/
theorem finrank_carrierCorner_le [FiniteDimensional K E] [DecidableEq B]
    (hD : CarrierDecomposition Q R Pc) (hQ : ∀ i, Q i * Q i = Q i) (i j : I) :
    finrank K (carrierCorner (B := B) Q Pc i j) ≤ ∑ b, p Q Pc i b * p Q Pc j b := by
  rw [← finrank_block_pi]
  exact LinearMap.finrank_le_finrank_of_injective (jointBlockMap_injective hD hQ i j)

/-- **Universal carrier upper bound**: `r_d(i,j) ≤ ∑ b, p_{i,b} p_{j,b}` for every depth `d`. -/
theorem carrier_upper_bound [FiniteDimensional K E] [DecidableEq B] [DecidableEq I]
    (hD : CarrierDecomposition Q R Pc) (hQ : ∀ i, Q i * Q i = Q i) (d : ℕ) (i j : I) :
    r Q R d i j ≤ ∑ b, p Q Pc i b * p Q Pc j b :=
  (Submodule.finrank_mono (routedSpace_le_carrierCorner hD hQ d i j)).trans
    (finrank_carrierCorner_le hD hQ i j)

/-- The same bound for the span of all routed depth spaces up to any depth, and for any
subspace of the carrier corner (for instance the corner of the generated algebra). -/
theorem carrier_upper_bound_of_le_corner [FiniteDimensional K E] [DecidableEq B]
    (hD : CarrierDecomposition Q R Pc) (hQ : ∀ i, Q i * Q i = Q i) (i j : I)
    (S : Submodule K (Module.End K E)) (hS : S ≤ carrierCorner (B := B) Q Pc i j) :
    finrank K S ≤ ∑ b, p Q Pc i b * p Q Pc j b :=
  (Submodule.finrank_mono hS).trans (finrank_carrierCorner_le hD hQ i j)

end Carrier


/-! ## Lie filtration inclusion -/

section Lie

variable [Fintype I]

/-- The corner map `M ↦ Q_i M Q_j`. -/
def cornerMap (Q : I → Module.End K E) (i j : I) : Module.End K E →ₗ[K] Module.End K E where
  toFun M := Q i * M * Q j
  map_add' M N := by simp [mul_add, add_mul]
  map_smul' c M := by simp

omit [Fintype I] in
@[simp] theorem cornerMap_apply (Q : I → Module.End K E) (i j : I) (M : Module.End K E) :
    cornerMap Q i j M = Q i * M * Q j := rfl

/-- The product of a list of transports, in list order (head acts last). -/
def wordProd (R : G → Module.End K E) (w : List G) : Module.End K E :=
  (w.map R).prod

@[simp] theorem wordProd_nil (R : G → Module.End K E) : wordProd R [] = 1 := rfl

@[simp] theorem wordProd_cons (R : G → Module.End K E) (g : G) (w : List G) :
    wordProd R (g :: w) = R g * wordProd R w := by
  simp [wordProd]

/-- The span of products of exactly `n` transports. -/
def wordSpace (R : G → Module.End K E) (n : ℕ) : Submodule K (Module.End K E) :=
  Submodule.span K {M | ∃ w : List G, w.length = n ∧ M = wordProd R w}

/-- Projected transport words of length `n` lie in the routed depth space `C_n(i,j)`. -/
theorem corner_wordProd_mem (Q : I → Module.End K E) (R : G → Module.End K E)
    (_hQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ k, Q k = 1)
    (w : List G) (i j : I) :
    Q i * wordProd R w * Q j ∈ routedSpace Q R w.length i j := by
  induction w generalizing i with
  | nil =>
    simp only [wordProd_nil, mul_one, List.length_nil]
    exact Submodule.subset_span (by simp [routedSet])
  | cons g w ih =>
    simp only [wordProd_cons, List.length_cons]
    -- Q_i R_g (word) Q_j = ∑ k Q_i R_g (Q_k word Q_j)
    have hexp : Q i * (R g * wordProd R w) * Q j =
        ∑ k, Q i * R g * (Q k * wordProd R w * Q j) := by
      have h1 : Q i * (R g * wordProd R w) * Q j =
          Q i * R g * ((∑ k, Q k) * (wordProd R w * Q j)) := by
        rw [hsum, one_mul]; simp only [mul_assoc]
      rw [h1, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      simp only [mul_assoc]
    rw [hexp]
    apply Submodule.sum_mem
    intro k _
    have hk := ih k
    -- left multiplication by Q_i R_g maps C_{|w|}(k,j) into C_{|w|+1}(i,j)
    have hmap : ∀ M ∈ routedSpace Q R w.length k j,
        Q i * R g * M ∈ routedSpace Q R (w.length + 1) i j := by
      intro M hM
      have hle : routedSpace Q R w.length k j ≤
          (routedSpace Q R (w.length + 1) i j).comap (mulLeft (Q i * R g)) := by
        apply Submodule.span_le.mpr
        intro N hN
        exact Submodule.subset_span (routedSet_succ_mem Q R w.length i j k g hN)
      exact hle hM
    exact hmap _ hk

theorem corner_wordSpace_le (Q : I → Module.End K E) (R : G → Module.End K E)
    (hQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ k, Q k = 1) (n : ℕ) (i j : I) :
    (wordSpace R n).map (cornerMap Q i j) ≤ routedSpace Q R n i j := by
  rw [wordSpace, Submodule.map_span_le]
  rintro M ⟨w, hw, rfl⟩
  subst hw
  exact corner_wordProd_mem Q R hQ hsum w i j

/-- Nested commutators of a family `X`, generators at bracket depth 0. -/
inductive NestedComm (Xs : Set (Module.End K E)) : ℕ → Module.End K E → Prop
  | gen {A} (hA : A ∈ Xs) : NestedComm Xs 0 A
  | bracket {d A M} (hA : A ∈ Xs) (hM : NestedComm Xs d M) :
      NestedComm Xs (d + 1) (A * M - M * A)

/-- Lie filtration `L_{≤ d}` (bracket depth; generators at depth 0). -/
def lieFiltration (Xs : Set (Module.End K E)) (d : ℕ) : Submodule K (Module.End K E) :=
  Submodule.span K {M | ∃ e ≤ d, NestedComm Xs e M}

/-- The cumulative routed space `∑_{m ≤ n} C_m(i,j)`. -/
def cumulativeRouted (Q : I → Module.End K E) (R : G → Module.End K E) (n : ℕ) (i j : I) :
    Submodule K (Module.End K E) :=
  ⨆ m ≤ n, routedSpace Q R m i j

/-- If every Lie generator is a linear combination of transports, every nested commutator of
bracket depth `e` lies in the span of products of exactly `e + 1` transports. -/
theorem nestedComm_mem_wordSpace (R : G → Module.End K E) (Xs : Set (Module.End K E))
    (hX : ∀ X ∈ Xs, X ∈ Submodule.span K (Set.range R))
    (e : ℕ) (M : Module.End K E) (hM : NestedComm Xs e M) : M ∈ wordSpace R (e + 1) := by
  induction hM with
  | gen hA =>
    rename_i A
    have hle : Submodule.span K (Set.range R) ≤ wordSpace R 1 := by
      apply Submodule.span_le.mpr
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨[g], rfl, by simp⟩
    exact hle (hX _ hA)
  | bracket hA hM ih =>
    rename_i d A M
    have hAle : A ∈ wordSpace R 1 := by
      have hle : Submodule.span K (Set.range R) ≤ wordSpace R 1 := by
        apply Submodule.span_le.mpr
        rintro _ ⟨g, rfl⟩
        exact Submodule.subset_span ⟨[g], rfl, by simp⟩
      exact hle (hX _ hA)
    -- products of word spaces
    have hmul : ∀ (m n : ℕ), ∀ U ∈ wordSpace R m, ∀ W ∈ wordSpace R n,
        U * W ∈ wordSpace R (m + n) := by
      intro m n U hU W hW
      -- bilinear
      have hU' : ∀ W ∈ wordSpace R n, U * W ∈ wordSpace R (m + n) := by
        refine fun W hW => ?_
        induction hU using Submodule.span_induction with
        | mem U hU =>
          obtain ⟨u, hu, rfl⟩ := hU
          induction hW using Submodule.span_induction with
          | mem W hW =>
            obtain ⟨v, hv, rfl⟩ := hW
            apply Submodule.subset_span
            refine ⟨u ++ v, by simp [hu, hv], ?_⟩
            simp [wordProd, List.map_append, List.prod_append]
          | zero => simp
          | add W1 W2 _ _ h1 h2 => rw [mul_add]; exact Submodule.add_mem _ h1 h2
          | smul c W _ h => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ h
        | zero => simp
        | add U1 U2 _ _ h1 h2 => rw [add_mul]; exact Submodule.add_mem _ h1 h2
        | smul c U _ h => rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ h
      exact hU' W hW
    have h1 : A * M ∈ wordSpace R (d + 1 + 1) := by
      have := hmul 1 (d + 1) A hAle M ih
      rwa [Nat.add_comm 1 (d + 1)] at this
    have h2 : M * A ∈ wordSpace R (d + 1 + 1) := hmul (d + 1) 1 M ih A hAle
    exact Submodule.sub_mem _ h1 h2

/-- **Lie filtration inclusion (cumulative form).** If the Lie generators lie in the span of the
transports, then `Q_i L_{≤ d} Q_j ⊆ ∑_{m ≤ d+1} C_m(i,j)`. -/
theorem lie_corner_le_cumulative (Q : I → Module.End K E) (R : G → Module.End K E)
    (hQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ k, Q k = 1)
    (Xs : Set (Module.End K E)) (hX : ∀ X ∈ Xs, X ∈ Submodule.span K (Set.range R))
    (d : ℕ) (i j : I) :
    (lieFiltration Xs d).map (cornerMap Q i j) ≤ cumulativeRouted Q R (d + 1) i j := by
  rw [lieFiltration, Submodule.map_span_le]
  rintro M ⟨e, he, hM⟩
  have h1 : cornerMap Q i j M ∈ routedSpace Q R (e + 1) i j :=
    corner_wordSpace_le Q R hQ hsum (e + 1) i j
      ⟨M, nestedComm_mem_wordSpace R Xs hX e M hM, rfl⟩
  exact (le_iSup₂ (f := fun m (_ : m ≤ d + 1) => routedSpace Q R m i j) (e + 1)
    (Nat.succ_le_succ he)) h1

/-- **Lie filtration inclusion (nested form).** Under nesting `C_m ≤ C_n` for `m ≤ n`, the corner
of `L_{≤ d}` lies in `C_{d+1}(i,j)`. With the Lie filtration indexed from 1 at the generators
(`L_d^{1-based} = L_{≤ d-1}`), this is `L_d(i,j) ⊆ C_d(i,j)`. -/
theorem lie_corner_le_routed (Q : I → Module.End K E) (R : G → Module.End K E)
    (hQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ k, Q k = 1)
    (Xs : Set (Module.End K E)) (hX : ∀ X ∈ Xs, X ∈ Submodule.span K (Set.range R))
    (hnest : ∀ m n, m ≤ n → ∀ i j, routedSpace Q R m i j ≤ routedSpace Q R n i j)
    (d : ℕ) (i j : I) :
    (lieFiltration Xs d).map (cornerMap Q i j) ≤ routedSpace Q R (d + 1) i j := by
  refine (lie_corner_le_cumulative Q R hQ hsum Xs hX d i j).trans ?_
  apply iSup₂_le
  intro m hm
  exact hnest m (d + 1) hm i j

/-- Dimension form: `dim Q_i L_{≤ d} Q_j ≤ r_{d+1}(i,j)` under nesting. -/
theorem lie_corner_finrank_le [FiniteDimensional K E] (Q : I → Module.End K E)
    (R : G → Module.End K E)
    (hQ : ∀ i, Q i * Q i = Q i) (hsum : ∑ k, Q k = 1)
    (Xs : Set (Module.End K E)) (hX : ∀ X ∈ Xs, X ∈ Submodule.span K (Set.range R))
    (hnest : ∀ m n, m ≤ n → ∀ i j, routedSpace Q R m i j ≤ routedSpace Q R n i j)
    (d : ℕ) (i j : I) :
    finrank K ((lieFiltration Xs d).map (cornerMap Q i j)) ≤ r Q R (d + 1) i j :=
  Submodule.finrank_mono (lie_corner_le_routed Q R hQ hsum Xs hX hnest d i j)

/-- Skew-Hermitian generators `X_g = (U_g - U_g⁻¹)/2` of an inverse-closed transport family lie in
the span of the transports. Here `inv g` is the label of the inverse transport. -/
theorem skew_mem_span_range [Invertible (2 : K)] (R : G → Module.End K E) (inv : G → G)
    (g : G) : (⅟(2 : K)) • (R g - R (inv g)) ∈ Submodule.span K (Set.range R) := by
  apply Submodule.smul_mem
  apply Submodule.sub_mem
  · exact Submodule.subset_span ⟨g, rfl⟩
  · exact Submodule.subset_span ⟨inv g, rfl⟩

end Lie


/-! ## Exact finite-dimensional separation witnesses -/

namespace Witness

open Matrix Module

/-- Matrix units. -/
def mu {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℚ :=
  Matrix.single a b 1

/-- Linear independence of a finite family from a left inverse coefficient functional. -/
theorem linearIndependent_of_coeff {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (v : Fin n → V) (f : Fin n → V →ₗ[ℚ] ℚ) (h : ∀ a b, f a (v b) = if a = b then 1 else 0) :
    LinearIndependent ℚ v := by
  rw [Fintype.linearIndependent_iff]
  intro g hg a
  have := congrArg (f a) hg
  simp only [map_sum, map_smul, map_zero, h, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
  simpa using this

/-- Dimension of the span of a linearly independent finite family. -/
theorem finrank_span_range_eq {V : Type*} [AddCommGroup V] [Module ℚ V] {n : ℕ}
    (v : Fin n → V) (hv : LinearIndependent ℚ v) :
    finrank ℚ (Submodule.span ℚ (Set.range v)) = n := by
  rw [finrank_span_eq_card hv, Fintype.card_fin]

/-! ### Witnesses B and C: two one-dimensional carriers, one sector -/

/-- `diag(x, y)`. -/
def dg (x y : ℚ) : Matrix (Fin 2) (Fin 2) ℚ := !![x, 0; 0, y]

theorem dg_mul (x y x' y' : ℚ) : dg x y * dg x' y' = dg (x * x') (y * y') := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [dg, Matrix.mul_apply, Fin.sum_univ_two]

theorem dg_one : dg 1 1 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [dg]

/-- Coordinate functional extracting entry `(a, b)`. -/
def entryF {n : ℕ} (a b : Fin n) : Matrix (Fin n) (Fin n) ℚ →ₗ[ℚ] ℚ :=
  Matrix.entryLinearMap ℚ ℚ a b

@[simp] theorem entryF_apply {n : ℕ} (a b : Fin n) (M : Matrix (Fin n) (Fin n) ℚ) :
    entryF a b M = M a b := rfl

/-- Carrier projections of the two-carrier witnesses. -/
def Pc2 : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![dg 1 0, dg 0 1]

/-- The single sector projection (identity). -/
def Q2 : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := fun _ => 1

/-- Witness B transports: the identity only. -/
def RB : Fin 1 → Matrix (Fin 2) (Fin 2) ℚ := fun _ => 1

/-- Witness C transports: identity and `diag(1, 2)`. -/
def RC : Fin 2 → Matrix (Fin 2) (Fin 2) ℚ := ![1, dg 1 2]

/-- Endomorphism versions. -/
noncomputable def toE {n : ℕ} (M : Matrix (Fin n) (Fin n) ℚ) :
    Module.End ℚ (Fin n → ℚ) := Matrix.toLin' M

theorem toE_mul {n : ℕ} (M N : Matrix (Fin n) (Fin n) ℚ) : toE (M * N) = toE M * toE N :=
  Matrix.toLin'_mul M N

theorem toE_one {n : ℕ} : toE (1 : Matrix (Fin n) (Fin n) ℚ) = 1 := Matrix.toLin'_one

theorem toE_injective {n : ℕ} : Function.Injective (toE (n := n)) := Matrix.toLin'.injective

/-- Pull a routed space of endomorphisms back to matrices. -/
noncomputable def matSpace {n : ℕ} (S : Submodule ℚ (Module.End ℚ (Fin n → ℚ))) :
    Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  S.comap (Matrix.toLin'.toLinearMap)


/-! ### Matrix versions of the routed spaces and transport to endomorphisms -/

section MatrixRouted

variable {n : ℕ} {G I : Type*}

/-- Matrix generating set of routed products. -/
def mRoutedSet (Q : I → Matrix (Fin n) (Fin n) ℚ) (R : G → Matrix (Fin n) (Fin n) ℚ) :
    ℕ → I → I → Set (Matrix (Fin n) (Fin n) ℚ)
  | 0, i, j => {Q i * Q j}
  | d + 1, i, j => {T | ∃ (g : G) (k : I), ∃ M ∈ mRoutedSet Q R d k j, T = Q i * R g * M}

/-- Matrix routed depth space. -/
def mRoutedSpace (Q : I → Matrix (Fin n) (Fin n) ℚ) (R : G → Matrix (Fin n) (Fin n) ℚ)
    (d : ℕ) (i j : I) : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ) :=
  Submodule.span ℚ (mRoutedSet Q R d i j)

/-- The endomorphism routed space is the image of the matrix routed space. -/
theorem routedSpace_toE (Q : I → Matrix (Fin n) (Fin n) ℚ) (R : G → Matrix (Fin n) (Fin n) ℚ)
    (d : ℕ) (i j : I) :
    routedSpace (fun i => toE (Q i)) (fun g => toE (R g)) d i j =
      (mRoutedSpace Q R d i j).map Matrix.toLin'.toLinearMap := by
  induction d generalizing i with
  | zero =>
    simp only [routedSpace, routedSet, mRoutedSpace, mRoutedSet, Submodule.map_span]
    congr 1
    simp [toE, ← Matrix.toLin'_mul, Module.End.mul_eq_comp]
  | succ d ih =>
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro T ⟨g, k, M, hM, rfl⟩
      have hM' : M ∈ (mRoutedSpace Q R d k j).map Matrix.toLin'.toLinearMap := by
        rw [← ih k]; exact Submodule.subset_span hM
      obtain ⟨N, hN, rfl⟩ := hM'
      have hgoal : (fun i => toE (Q i)) i * (fun g => toE (R g)) g * Matrix.toLin' N =
          Matrix.toLin' (Q i * R g * N) := by
        simp only [toE, Matrix.toLin'_mul, mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      have hmem : Q i * R g * N ∈ mRoutedSpace Q R (d + 1) i j := by
        -- N is in the span; multiply on the left
        have hle : mRoutedSpace Q R d k j ≤
            (mRoutedSpace Q R (d + 1) i j).comap
              (LinearMap.mulLeft ℚ (Q i * R g)) := by
          apply Submodule.span_le.mpr
          intro N' hN'
          exact Submodule.subset_span ⟨g, k, N', hN', rfl⟩
        exact hle hN
      have hthis : (fun i => toE (Q i)) i * (fun g => toE (R g)) g * Matrix.toLin' N =
          Matrix.toLin'.toLinearMap (Q i * R g * N) := hgoal
      have hm := Submodule.mem_map_of_mem (f := Matrix.toLin'.toLinearMap) hmem
      have heq : (fun i => toE (Q i)) i * (fun g => toE (R g)) g * Matrix.toLin' N =
          Matrix.toLin'.toLinearMap (Q i * R g * N) := hthis
      rw [← heq] at hm
      exact hm
    · rw [mRoutedSpace, Submodule.map_span_le]
      rintro T ⟨g, k, M, hM, rfl⟩
      have hM' : toE M ∈ routedSpace (fun i => toE (Q i)) (fun g => toE (R g)) d k j := by
        rw [ih k, Submodule.mem_map]
        exact ⟨M, Submodule.subset_span hM, rfl⟩
      have hle : routedSpace (fun i => toE (Q i)) (fun g => toE (R g)) d k j ≤
          (routedSpace (fun i => toE (Q i)) (fun g => toE (R g)) (d + 1) i j).comap
            (mulLeft (toE (Q i) * toE (R g))) := by
        apply Submodule.span_le.mpr
        intro N' hN'
        exact Submodule.subset_span ⟨g, k, N', hN', rfl⟩
      have := hle hM'
      have hgoal : Matrix.toLin'.toLinearMap (Q i * R g * M) =
          (fun i => toE (Q i)) i * (fun g => toE (R g)) g * toE M := by
        simp only [LinearEquiv.coe_coe, toE, Matrix.toLin'_mul, mul_assoc, Module.End.mul_eq_comp, LinearMap.comp_assoc]
      rw [hgoal]
      exact this

theorem finrank_routedSpace_eq (Q : I → Matrix (Fin n) (Fin n) ℚ)
    (R : G → Matrix (Fin n) (Fin n) ℚ) (d : ℕ) (i j : I) :
    r (fun i => toE (Q i)) (fun g => toE (R g)) d i j = finrank ℚ (mRoutedSpace Q R d i j) := by
  rw [r, routedSpace_toE]
  exact (LinearEquiv.finrank_map_eq Matrix.toLin' _)

end MatrixRouted


/-! ### Witness B: cross-carrier trivial-representation lock -/

/-- Every routed product of Witness B is a scalar matrix `dg x x`. -/
theorem mRoutedSet_B_scalar (d : ℕ) (i j : Fin 1) {T : Matrix (Fin 2) (Fin 2) ℚ}
    (hT : T ∈ mRoutedSet Q2 RB d i j) : ∃ x, T = dg x x := by
  induction d generalizing i T with
  | zero =>
    simp only [mRoutedSet, Set.mem_singleton_iff] at hT
    exact ⟨1, by rw [hT]; simp [Q2, dg_one]⟩
  | succ d ih =>
    obtain ⟨g, k, M, hM, rfl⟩ := hT
    obtain ⟨x, rfl⟩ := ih k hM
    exact ⟨x, by simp [Q2, RB]⟩

theorem mRoutedSpace_B_le (d : ℕ) :
    mRoutedSpace Q2 RB d 0 0 ≤ Submodule.span ℚ {dg 1 1} := by
  apply Submodule.span_le.mpr
  intro T hT
  obtain ⟨x, rfl⟩ := mRoutedSet_B_scalar d 0 0 hT
  have : dg x x = x • dg 1 1 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem dg_one_mem_mRoutedSet_B (d : ℕ) : dg 1 1 ∈ mRoutedSet Q2 RB d 0 0 := by
  induction d with
  | zero => simp [mRoutedSet, Q2, dg_one]
  | succ d ih => exact ⟨0, 0, dg 1 1, ih, by simp [Q2, RB]⟩

theorem mRoutedSpace_B_eq (d : ℕ) : mRoutedSpace Q2 RB d 0 0 = Submodule.span ℚ {dg 1 1} := by
  apply le_antisymm (mRoutedSpace_B_le d)
  rw [Submodule.span_le, Set.singleton_subset_iff]
  exact Submodule.subset_span (dg_one_mem_mRoutedSet_B d)

theorem dg11_ne_zero : dg 1 1 ≠ 0 := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [dg] at this

/-- Witness B: `r_d = 1` at every depth. -/
theorem witnessB_r (d : ℕ) : r (fun i => toE (Q2 i)) (fun g => toE (RB g)) d 0 0 = 1 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_B_eq, finrank_span_singleton dg11_ne_zero]


/-- Endomorphism carrier projections. -/
noncomputable def Pc2E : Fin 2 → Module.End ℚ (Fin 2 → ℚ) := fun b => toE (Pc2 b)

theorem toE_dg_mul (x y x' y' : ℚ) : toE (dg x y) * toE (dg x' y') = toE (dg (x * x') (y * y')) := by
  rw [← toE_mul, dg_mul]

theorem witnessB_carrier : CarrierDecomposition (fun i => toE (Q2 i)) (fun g => toE (RB g)) Pc2E := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro b
    fin_cases b
    · show toE (dg 1 0) * toE (dg 1 0) = toE (dg 1 0); rw [toE_dg_mul]; norm_num
    · show toE (dg 0 1) * toE (dg 0 1) = toE (dg 0 1); rw [toE_dg_mul]; norm_num
  · intro b c hbc
    fin_cases b <;> fin_cases c
    · exact absurd rfl hbc
    · show toE (dg 1 0) * toE (dg 0 1) = 0
      rw [toE_dg_mul]
      have h0 : dg (1 * 0) (0 * 1) = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
      rw [h0]; simp [toE]
    · show toE (dg 0 1) * toE (dg 1 0) = 0
      rw [toE_dg_mul]
      have h0 : dg (0 * 1) (1 * 0) = 0 := by ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
      rw [h0]; simp [toE]
    · exact absurd rfl hbc
  · rw [Fin.sum_univ_two]
    show toE (dg 1 0) + toE (dg 0 1) = 1
    have h0 : dg 1 0 + dg 0 1 = 1 := by ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
    have h1 : toE (dg 1 0 + dg 0 1) = toE (dg 1 0) + toE (dg 0 1) := by simp [toE]
    rw [← h1, h0, toE_one]
  · intro g b; simp [RB, toE]
    rfl
  · intro i b; simp [Q2, toE]
    rfl

/-- The carrier sector `E_{0,b}` of Witness B is the range of `Pc_b`. -/
theorem carrierSector_B (b : Fin 2) :
    carrierSector (fun i => toE (Q2 i)) Pc2E 0 b = LinearMap.range (Pc2E b) := by
  simp [carrierSector, Q2, toE]
  rfl

theorem range_dg10 : LinearMap.range (toE (dg 1 0)) = Submodule.span ℚ {Pi.single 0 1} := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x 0, ?_⟩
    ext a
    fin_cases a <;> simp [toE, dg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨Pi.single 0 1, ?_⟩
    ext a
    fin_cases a <;> simp [toE, dg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem range_dg01 : LinearMap.range (toE (dg 0 1)) = Submodule.span ℚ {Pi.single 1 1} := by
  apply le_antisymm
  · rintro v ⟨x, rfl⟩
    rw [Submodule.mem_span_singleton]
    refine ⟨x 1, ?_⟩
    ext a
    fin_cases a <;> simp [toE, dg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨Pi.single 1 1, ?_⟩
    ext a
    fin_cases a <;> simp [toE, dg, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem p_B (b : Fin 2) : p (fun i => toE (Q2 i)) Pc2E 0 b = 1 := by
  rw [p, carrierSector_B]
  fin_cases b
  · show finrank ℚ (LinearMap.range (toE (dg 1 0))) = 1
    rw [range_dg10]
    apply finrank_span_singleton
    intro h
    have := congrFun h 0
    simp at this
  · show finrank ℚ (LinearMap.range (toE (dg 0 1))) = 1
    rw [range_dg01]
    apply finrank_span_singleton
    intro h
    have := congrFun h 1
    simp at this

/-- Witness B: the core carrier bound is `U_core = 1·1 + 1·1 = 2`, while `r_d = 1` for every
depth, so the bound is strict: the two one-dimensional trivial carriers are locked together. -/
theorem witnessB_lock (d : ℕ) :
    r (fun i => toE (Q2 i)) (fun g => toE (RB g)) d 0 0 = 1 ∧
    (∑ b, p (fun i => toE (Q2 i)) Pc2E 0 b * p (fun i => toE (Q2 i)) Pc2E 0 b) = 2 ∧
    r (fun i => toE (Q2 i)) (fun g => toE (RB g)) d 0 0 <
      ∑ b, p (fun i => toE (Q2 i)) Pc2E 0 b * p (fun i => toE (Q2 i)) Pc2E 0 b := by
  have hU : (∑ b, p (fun i => toE (Q2 i)) Pc2E 0 b * p (fun i => toE (Q2 i)) Pc2E 0 b) = 2 := by
    rw [Fin.sum_univ_two, p_B, p_B]
  refine ⟨witnessB_r d, hU, ?_⟩
  rw [witnessB_r, hU]
  norm_num


/-! ### Witness C: cross-carrier decoupling lag -/

theorem RC_zero : RC 0 = dg 1 1 := by rw [dg_one]; rfl
theorem RC_one : RC 1 = dg 1 2 := rfl

/-- Every routed product of Witness C is diagonal. -/
theorem mRoutedSet_C_diag (d : ℕ) (i j : Fin 1) {T : Matrix (Fin 2) (Fin 2) ℚ}
    (hT : T ∈ mRoutedSet Q2 RC d i j) : ∃ x y, T = dg x y := by
  induction d generalizing i T with
  | zero =>
    simp only [mRoutedSet, Set.mem_singleton_iff] at hT
    exact ⟨1, 1, by rw [hT]; simp [Q2, dg_one]⟩
  | succ d ih =>
    obtain ⟨g, k, M, hM, rfl⟩ := hT
    obtain ⟨x, y, rfl⟩ := ih k hM
    fin_cases g
    · exact ⟨x, y, by simp [Q2, RC]⟩
    · exact ⟨x, 2 * y, by
        show Q2 i * RC 1 * dg x y = dg x (2 * y)
        simp only [Q2, RC_one, Matrix.one_mul, dg_mul]
        norm_num⟩

theorem dg_eq_combo (x y : ℚ) : dg x y = (2 * x - y) • dg 1 1 + (y - x) • dg 1 2 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [dg] <;> ring

theorem mRoutedSpace_C_le (d : ℕ) :
    mRoutedSpace Q2 RC d 0 0 ≤ Submodule.span ℚ {dg 1 1, dg 1 2} := by
  apply Submodule.span_le.mpr
  intro T hT
  obtain ⟨x, y, rfl⟩ := mRoutedSet_C_diag d 0 0 hT
  rw [dg_eq_combo x y]
  apply Submodule.add_mem
  · exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _))
  · apply Submodule.smul_mem
    apply Submodule.subset_span
    exact Set.mem_insert_of_mem _ (Set.mem_singleton _)

theorem mRoutedSpace_C0 : mRoutedSpace Q2 RC 0 0 0 = Submodule.span ℚ {dg 1 1} := by
  simp [mRoutedSpace, mRoutedSet, Q2, dg_one]

theorem dg11_mem_C (d : ℕ) : dg 1 1 ∈ mRoutedSpace Q2 RC d 0 0 := by
  apply Submodule.subset_span
  induction d with
  | zero => simp [mRoutedSet, Q2, dg_one]
  | succ d ih => exact ⟨0, 0, dg 1 1, ih, by simp [Q2, RC]⟩

theorem dg12_mem_C1 : dg 1 2 ∈ mRoutedSet Q2 RC 1 0 0 := by
  refine ⟨1, 0, dg 1 1, ?_, ?_⟩
  · simp [mRoutedSet, Q2, dg_one]
  · simp only [Q2, RC_one, Matrix.one_mul, dg_mul]
    norm_num

/-- From depth 1 on, `dg 1 2` is present, because the identity transport preserves it. -/
theorem dg12_mem_C (d : ℕ) : dg 1 2 ∈ mRoutedSpace Q2 RC (d + 1) 0 0 := by
  induction d with
  | zero => exact Submodule.subset_span dg12_mem_C1
  | succ d ih =>
    have hle : mRoutedSpace Q2 RC (d + 1) 0 0 ≤
        (mRoutedSpace Q2 RC (d + 1 + 1) 0 0).comap (LinearMap.mulLeft ℚ (Q2 0 * RC 0)) := by
      apply Submodule.span_le.mpr
      intro N' hN'
      exact Submodule.subset_span ⟨0, 0, N', hN', rfl⟩
    have := hle ih
    simpa [Q2, RC] using this

theorem mRoutedSpace_C_succ (d : ℕ) :
    mRoutedSpace Q2 RC (d + 1) 0 0 = Submodule.span ℚ {dg 1 1, dg 1 2} := by
  apply le_antisymm (mRoutedSpace_C_le _)
  rw [Submodule.span_le]
  rintro T (rfl | rfl)
  · exact dg11_mem_C _
  · exact dg12_mem_C _

theorem indep_dg : LinearIndependent ℚ ![dg 1 1, dg 1 2] := by
  apply linearIndependent_of_coeff _ ![(2 : ℚ) • entryF 0 0 - entryF 1 1, entryF 1 1 - entryF 0 0]
  intro a b
  fin_cases a <;> fin_cases b <;> simp [dg, entryF] <;> norm_num

theorem span_pair_eq : Submodule.span ℚ {dg 1 1, dg 1 2} =
    Submodule.span ℚ (Set.range ![dg 1 1, dg 1 2]) := by
  congr 1
  ext T
  simp [Matrix.range_cons]
  exact Or.comm

theorem finrank_C_succ (d : ℕ) : finrank ℚ (mRoutedSpace Q2 RC (d + 1) 0 0) = 2 := by
  rw [mRoutedSpace_C_succ, span_pair_eq]
  exact finrank_span_range_eq _ indep_dg

theorem finrank_C_zero : finrank ℚ (mRoutedSpace Q2 RC 0 0 0) = 1 := by
  rw [mRoutedSpace_C0, finrank_span_singleton dg11_ne_zero]

/-- Witness C, joint profile: `r_0 = 1` and `r_d = 2` for `d ≥ 1`. -/
theorem witnessC_joint_zero : r (fun i => toE (Q2 i)) (fun g => toE (RC g)) 0 0 0 = 1 := by
  rw [finrank_routedSpace_eq, finrank_C_zero]

theorem witnessC_joint_succ (d : ℕ) : r (fun i => toE (Q2 i)) (fun g => toE (RC g)) (d + 1) 0 0 = 2 := by
  rw [finrank_routedSpace_eq, finrank_C_succ]

/-- Compression of a diagonal matrix to carrier `b`: the corresponding diagonal entry times the
carrier projection. -/
noncomputable def compress (b : Fin 2) : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  (entryF b b).smulRight (Pc2 b)

theorem compress_dg (b : Fin 2) (x y : ℚ) : compress b (dg x y) = dg x y b b • Pc2 b := rfl

/-- The individual carrier block space of Witness C: compression of the routed space to carrier `b`. -/
noncomputable def carrierBlockSpace (b : Fin 2) (d : ℕ) : Submodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
  (mRoutedSpace Q2 RC d 0 0).map (compress b)

theorem Pc2_zero : Pc2 0 = dg 1 0 := rfl
theorem Pc2_one : Pc2 1 = dg 0 1 := rfl

theorem Pc2_ne_zero (b : Fin 2) : Pc2 b ≠ 0 := by
  fin_cases b
  · intro h; have := congrFun (congrFun h 0) 0; simp [Pc2, dg] at this
  · intro h; have := congrFun (congrFun h 1) 1; simp [Pc2, dg] at this

/-- Every element of a Witness C routed space is diagonal. -/
theorem mRoutedSpace_C_diag (d : ℕ) {M : Matrix (Fin 2) (Fin 2) ℚ}
    (hM : M ∈ mRoutedSpace Q2 RC d 0 0) : ∃ x y, M = dg x y := by
  induction hM using Submodule.span_induction with
  | mem M hM => exact mRoutedSet_C_diag d 0 0 hM
  | zero => exact ⟨0, 0, by ext a b; fin_cases a <;> fin_cases b <;> simp [dg]⟩
  | add M N _ _ hM hN =>
    obtain ⟨x, y, rfl⟩ := hM
    obtain ⟨x', y', rfl⟩ := hN
    refine ⟨x + x', y + y', ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg]
  | smul c M _ hM =>
    obtain ⟨x, y, rfl⟩ := hM
    refine ⟨c * x, c * y, ?_⟩
    ext a b; fin_cases a <;> fin_cases b <;> simp [dg]

theorem carrierBlockSpace_eq (b : Fin 2) (d : ℕ) :
    carrierBlockSpace b d = Submodule.span ℚ {Pc2 b} := by
  apply le_antisymm
  · rintro T ⟨M, hM, rfl⟩
    obtain ⟨x, y, rfl⟩ := mRoutedSpace_C_diag d hM
    rw [compress_dg]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    refine ⟨dg 1 1, dg11_mem_C d, ?_⟩
    rw [compress_dg]
    fin_cases b <;> simp [dg, Pc2]

/-- Each individual carrier block space of Witness C is one-dimensional at every depth. -/
theorem witnessC_carrier_block (b : Fin 2) (d : ℕ) : finrank ℚ (carrierBlockSpace b d) = 1 := by
  rw [carrierBlockSpace_eq, finrank_span_singleton (Pc2_ne_zero b)]

/-- Witness C: each carrier block space is already one-dimensional (saturated) at depth 0, while
the joint routed space has dimension 1 at depth 0 and dimension 2 from depth 1 on. The joint
saturation depth is therefore strictly larger than the carrierwise saturation depth. -/
theorem witnessC_decoupling_lag :
    (∀ b : Fin 2, ∀ d : ℕ, finrank ℚ (carrierBlockSpace b d) = 1) ∧
    r (fun i => toE (Q2 i)) (fun g => toE (RC g)) 0 0 0 = 1 ∧
    (∀ d : ℕ, r (fun i => toE (Q2 i)) (fun g => toE (RC g)) (d + 1) 0 0 = 2) :=
  ⟨witnessC_carrier_block, witnessC_joint_zero, witnessC_joint_succ⟩


/-! ### Witness A: strict three-layer separation -/

/-- Matrix units on `Fin 4`. -/
def E4 (a b : Fin 4) : Matrix (Fin 4) (Fin 4) ℚ := Matrix.single a b 1

/-- Sector projections: `S₀ = span{e₀, e₁}`, `S₁ = span{e₂, e₃}`. -/
def QA : Fin 2 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![E4 0 0 + E4 1 1, E4 2 2 + E4 3 3]

/-- Transports: identity, the 4-cycle `c`, its inverse `cᵀ`, and the transposition `(0 2)`. -/
def RA : Fin 4 → Matrix (Fin 4) (Fin 4) ℚ :=
  ![1, E4 1 0 + E4 2 1 + E4 3 2 + E4 0 3,
    E4 0 1 + E4 1 2 + E4 2 3 + E4 3 0,
    E4 2 0 + E4 1 1 + E4 0 2 + E4 3 3]

/-- The skew-Hermitian Lie generator `X = (c - cᵀ)/2`. -/
def XA : Matrix (Fin 4) (Fin 4) ℚ := (1 / 2 : ℚ) • (RA 1 - RA 2)

theorem QA_zero : QA 0 = E4 0 0 + E4 1 1 := rfl
theorem QA_one : QA 1 = E4 2 2 + E4 3 3 := rfl

/-- Candidate description of the routed spaces of Witness A. -/
def WA (d : ℕ) (i j : Fin 2) : Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ) :=
  if i = j then
    if d = 0 then Submodule.span ℚ {QA i}
    else if i = 0 then Submodule.span ℚ {E4 0 0, E4 0 1, E4 1 0, E4 1 1}
    else Submodule.span ℚ {E4 2 2, E4 2 3, E4 3 2, E4 3 3}
  else if d = 0 then ⊥
  else if d = 1 then
    if i = 0 then Submodule.span ℚ {E4 0 2, E4 0 3, E4 1 2}
    else Submodule.span ℚ {E4 2 0, E4 3 0, E4 2 1}
  else
    if i = 0 then Submodule.span ℚ {E4 0 2, E4 0 3, E4 1 2, E4 1 3}
    else Submodule.span ℚ {E4 2 0, E4 3 0, E4 2 1, E4 3 1}


/-- The span of all matrix units of the `4 × 4` matrices. -/
def Uall : Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ) :=
  Submodule.span ℚ (Set.range fun ab : Fin 4 × Fin 4 => E4 ab.1 ab.2)

theorem E4_mem_Uall (a b : Fin 4) : E4 a b ∈ Uall :=
  Submodule.subset_span ⟨(a, b), rfl⟩

theorem eq_sum_E4 (M : Matrix (Fin 4) (Fin 4) ℚ) : M = ∑ a, ∑ b, M a b • E4 a b := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  ext x y
  simp [E4, Matrix.single_apply]

theorem mem_Uall (M : Matrix (Fin 4) (Fin 4) ℚ) : M ∈ Uall := by
  rw [eq_sum_E4 M]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (E4_mem_Uall a b)

theorem span_units_le_Uall (S : Set (Matrix (Fin 4) (Fin 4) ℚ))
    (h : ∀ M ∈ S, ∃ a b, M = E4 a b) : Submodule.span ℚ S ≤ Uall := by
  apply Submodule.span_le.mpr
  intro M hM
  obtain ⟨a, b, rfl⟩ := h M hM
  exact E4_mem_Uall a b

/-- Left multiplication maps the unit span into itself. -/
theorem mul_mem_Uall (A : Matrix (Fin 4) (Fin 4) ℚ) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (_hM : M ∈ Uall) : A * M ∈ Uall := mem_Uall _

/-- One step of the routed recursion, as a span inclusion, for matrices. -/
theorem mRoutedSpace_succ_le_of {G I : Type*} (Q : I → Matrix (Fin n) (Fin n) ℚ)
    (R : G → Matrix (Fin n) (Fin n) ℚ) (d : ℕ) (i j : I) (S : Submodule ℚ (Matrix (Fin n) (Fin n) ℚ))
    (h : ∀ g k, ∀ M ∈ mRoutedSpace Q R d k j, Q i * R g * M ∈ S) :
    mRoutedSpace Q R (d + 1) i j ≤ S := by
  apply Submodule.span_le.mpr
  rintro T ⟨g, k, M, hM, rfl⟩
  exact h g k M (Submodule.subset_span hM)


/-- Membership in the next matrix routed space from a generator of the previous one. -/
theorem mem_mRoutedSpace_succ {G I : Type*} (Q : I → Matrix (Fin n) (Fin n) ℚ)
    (R : G → Matrix (Fin n) (Fin n) ℚ) (d : ℕ) (i j k : I) (g : G)
    {M : Matrix (Fin n) (Fin n) ℚ} (hM : M ∈ mRoutedSpace Q R d k j) :
    Q i * R g * M ∈ mRoutedSpace Q R (d + 1) i j := by
  have hle : mRoutedSpace Q R d k j ≤
      (mRoutedSpace Q R (d + 1) i j).comap (LinearMap.mulLeft ℚ (Q i * R g)) := by
    apply Submodule.span_le.mpr
    intro N' hN'
    exact Submodule.subset_span ⟨g, k, N', hN', rfl⟩
  exact hle hM

theorem mRoutedSpace_zero_mem {G I : Type*} (Q : I → Matrix (Fin n) (Fin n) ℚ)
    (R : G → Matrix (Fin n) (Fin n) ℚ) (i j : I) :
    Q i * Q j ∈ mRoutedSpace Q R 0 i j :=
  Submodule.subset_span (by simp [mRoutedSet])

/-- Matrix product computation by entries. -/
theorem mat_eq_of_entries {n : ℕ} {M N : Matrix (Fin n) (Fin n) ℚ}
    (h : ∀ a b, M a b = N a b) : M = N := by
  ext a b; exact h a b


/-- Evaluation of products of matrix units. -/
theorem E4_mul_E4 (a b c d : Fin 4) : E4 a b * E4 c d = if b = c then E4 a d else 0 := by
  by_cases h : b = c
  · subst h
    simp [E4, Matrix.single_mul_single_same]
  · rw [if_neg h]
    exact Matrix.single_mul_single_of_ne (c := (1 : ℚ)) a b c h 1


theorem E4_mul_E4_same (a b d : Fin 4) : E4 a b * E4 b d = E4 a d := by
  rw [E4_mul_E4, if_pos rfl]

theorem E4_mul_E4_ne (a b c d : Fin 4) (h : b ≠ c) : E4 a b * E4 c d = 0 := by
  rw [E4_mul_E4, if_neg h]

/-- Left multiplication by a fixed matrix, on matrix units, computed by unfolding. -/
theorem QA_idem : ∀ i, QA i * QA i = QA i := by
  intro i
  fin_cases i
  · show QA 0 * QA 0 = QA 0
    rw [QA_zero]
    simp only [Matrix.add_mul, Matrix.mul_add, E4_mul_E4]
    simp
  · show QA 1 * QA 1 = QA 1
    rw [QA_one]
    simp only [Matrix.add_mul, Matrix.mul_add, E4_mul_E4]
    simp


/-- The one-step transition relation on candidate spaces: multiplying a candidate element on the
left by `Q_i R_g` lands in the next candidate space. -/
def stepOK (d : ℕ) : Prop :=
  ∀ (i j k : Fin 2) (g : Fin 4), ∀ M ∈ WA d k j, QA i * RA g * M ∈ WA (d + 1) i j

theorem upper_of_steps (hstep : ∀ d, stepOK d) (d : ℕ) (i j : Fin 2) :
    mRoutedSpace QA RA d i j ≤ WA d i j := by
  induction d generalizing i with
  | zero =>
    apply Submodule.span_le.mpr
    intro T hT
    simp only [mRoutedSet, Set.mem_singleton_iff] at hT
    subst hT
    by_cases h : i = j
    · subst h
      simp only [WA, ↓reduceIte]
      rw [QA_idem]
      exact Submodule.subset_span rfl
    · have hz : QA i * QA j = 0 := by
        fin_cases i <;> fin_cases j
        · exact absurd rfl h
        · show QA 0 * QA 1 = 0
          rw [QA_zero, QA_one]
          simp only [Matrix.add_mul, Matrix.mul_add, E4_mul_E4]
          simp
        · show QA 1 * QA 0 = 0
          rw [QA_zero, QA_one]
          simp only [Matrix.add_mul, Matrix.mul_add, E4_mul_E4]
          simp
        · exact absurd rfl h
      simp only [WA, if_neg h, ↓reduceIte]
      rw [hz]
      exact Submodule.zero_mem _
  | succ d ih =>
    apply mRoutedSpace_succ_le_of
    intro g k M hM
    exact hstep d i j k g M (ih k hM)


/-- A matrix supported in the block with rows in `rows` and columns in `cols`. -/
def supportedIn (rows cols : Finset (Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  ∀ a b, M a b ≠ 0 → a ∈ rows ∧ b ∈ cols

theorem supportedIn_zero (rows cols : Finset (Fin 4)) : supportedIn rows cols 0 := by
  intro a b h; simp at h

theorem supportedIn_add {rows cols : Finset (Fin 4)} {M N : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : supportedIn rows cols M) (hN : supportedIn rows cols N) :
    supportedIn rows cols (M + N) := by
  intro a b h
  by_cases h1 : M a b = 0
  · apply hN; simpa [h1] using h
  · exact hM a b h1

theorem supportedIn_smul {rows cols : Finset (Fin 4)} (c : ℚ) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : supportedIn rows cols M) : supportedIn rows cols (c • M) := by
  intro a b h
  apply hM
  intro h0
  apply h
  simp [h0]

theorem E4_supported (rows cols : Finset (Fin 4)) (a b : Fin 4) (ha : a ∈ rows) (hb : b ∈ cols) :
    supportedIn rows cols (E4 a b) := by
  intro x y h
  simp only [E4, Matrix.single_apply] at h
  split_ifs at h with hxy
  · obtain ⟨rfl, rfl⟩ := hxy
    exact ⟨ha, hb⟩
  · exact absurd rfl h

/-- Membership criterion: a matrix supported on a set of positions spanned by the corresponding
matrix units lies in their span. -/
theorem mem_span_units_of_supported (S : Finset (Fin 4 × Fin 4)) (M : Matrix (Fin 4) (Fin 4) ℚ)
    (h : ∀ a b, M a b ≠ 0 → (a, b) ∈ S) :
    M ∈ Submodule.span ℚ ((fun ab : Fin 4 × Fin 4 => E4 ab.1 ab.2) '' (S : Set (Fin 4 × Fin 4))) := by
  rw [eq_sum_E4 M]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  by_cases hab : M a b = 0
  · rw [hab, zero_smul]; exact Submodule.zero_mem _
  · apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(a, b), h a b hab, rfl⟩



/-- Row index lies in sector `i`. -/
def inSector (i : Fin 2) (a : Fin 4) : Prop := if i = 0 then a.val < 2 else 2 ≤ a.val

instance (i : Fin 2) (a : Fin 4) : Decidable (inSector i a) := by unfold inSector; infer_instance

/-- `M` has all its nonzero entries in rows of sector `i` and columns of sector `j`. -/
def inBlock (i j : Fin 2) (M : Matrix (Fin 4) (Fin 4) ℚ) : Prop :=
  ∀ a b, M a b ≠ 0 → inSector i a ∧ inSector j b

theorem inBlock_zero (i j : Fin 2) : inBlock i j 0 := by intro a b h; simp at h

theorem inBlock_add {i j : Fin 2} {M N : Matrix (Fin 4) (Fin 4) ℚ} (hM : inBlock i j M)
    (hN : inBlock i j N) : inBlock i j (M + N) := by
  intro a b h
  by_cases h1 : M a b = 0
  · exact hN a b (by simpa [h1] using h)
  · exact hM a b h1

theorem inBlock_smul {i j : Fin 2} (c : ℚ) {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : inBlock i j M) :
    inBlock i j (c • M) := by
  intro a b h
  apply hM
  intro h0
  exact h (by simp [h0])

theorem inBlock_of_span {i j : Fin 2} {S : Set (Matrix (Fin 4) (Fin 4) ℚ)}
    (hS : ∀ M ∈ S, inBlock i j M) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : M ∈ Submodule.span ℚ S) : inBlock i j M := by
  induction hM using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact inBlock_zero i j
  | add x y _ _ hx hy => exact inBlock_add hx hy
  | smul c x _ hx => exact inBlock_smul c hx

theorem E4_apply (a b x y : Fin 4) : E4 a b x y = if a = x ∧ b = y then 1 else 0 := by
  simp [E4, Matrix.single_apply]

theorem E4_inBlock {i j : Fin 2} {a b : Fin 4} (ha : inSector i a) (hb : inSector j b) :
    inBlock i j (E4 a b) := by
  intro x y h
  rw [E4_apply] at h
  split_ifs at h with hxy
  · obtain ⟨rfl, rfl⟩ := hxy
    exact ⟨ha, hb⟩
  · exact absurd rfl h

theorem QA_inBlock (i : Fin 2) : inBlock i i (QA i) := by
  fin_cases i
  · show inBlock 0 0 (QA 0)
    rw [QA_zero]
    exact inBlock_add (E4_inBlock (by decide) (by decide)) (E4_inBlock (by decide) (by decide))
  · show inBlock 1 1 (QA 1)
    rw [QA_one]
    exact inBlock_add (E4_inBlock (by decide) (by decide)) (E4_inBlock (by decide) (by decide))

theorem mem_units3 {N A B C : Matrix (Fin 4) (Fin 4) ℚ} (h : N ∈ ({A, B, C} : Set _)) :
    N = A ∨ N = B ∨ N = C := by
  simpa using h

theorem mem_units4 {N A B C D : Matrix (Fin 4) (Fin 4) ℚ} (h : N ∈ ({A, B, C, D} : Set _)) :
    N = A ∨ N = B ∨ N = C ∨ N = D := by
  simpa using h

/-- Every candidate space is supported in its block. -/
theorem WA_inBlock (d : ℕ) (i j : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : M ∈ WA d i j) :
    inBlock i j M := by
  have key : ∀ (S : Set (Matrix (Fin 4) (Fin 4) ℚ)), (∀ N ∈ S, inBlock i j N) →
      M ∈ Submodule.span ℚ S → inBlock i j M := fun S hS h => inBlock_of_span hS h
  fin_cases i <;> fin_cases j <;> simp only [WA] at hM
  all_goals split_ifs at hM
  all_goals try simp_all
  all_goals first
    | (have h0 : M = 0 := hM; subst h0; exact inBlock_zero _ _)
    | (apply key _ _ hM
       intro N hN
       first
       | (rw [Set.mem_singleton_iff] at hN; subst hN; exact QA_inBlock _)
       | (rcases mem_units4 hN with rfl | rfl | rfl | rfl <;> exact E4_inBlock (by decide) (by decide))
       | (rcases mem_units3 hN with rfl | rfl | rfl <;> exact E4_inBlock (by decide) (by decide)))

set_option maxHeartbeats 1000000 in
/-- Rows of `Q_i R_g` outside sector `i` vanish. -/
theorem QRA_row_zero : ∀ (i : Fin 2) (g : Fin 4) (a c : Fin 4), ¬ inSector i a → (QA i * RA g) a c = 0 := by
  intro i g a c ha
  fin_cases i <;> fin_cases g <;> fin_cases a <;> fin_cases c <;>
    simp_all [inSector, QA, RA, E4, Matrix.mul_apply, Matrix.single_apply,
      Matrix.one_apply]

/-- Left multiplication by `Q_i R_g` lands in rows of sector `i` and preserves column support. -/
theorem step_inBlock (i j : Fin 2) (g : Fin 4) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (hcol : ∀ a b, M a b ≠ 0 → inSector j b) : inBlock i j (QA i * RA g * M) := by
  intro a b h
  constructor
  · by_contra ha
    apply h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    rw [QRA_row_zero i g a c ha, zero_mul]
  · by_contra hb
    apply h
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro c _
    have hcb : M c b = 0 := by
      by_contra hc
      exact hb (hcol c b hc)
    rw [hcb, mul_zero]

/-- A block-supported matrix is a combination of the block's matrix units. -/
theorem mem_full_block_of_inBlock (i j : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : inBlock i j M) :
    M ∈ Submodule.span ℚ {N : Matrix (Fin 4) (Fin 4) ℚ |
      ∃ a b : Fin 4, inSector i a ∧ inSector j b ∧ N = E4 a b} := by
  rw [eq_sum_E4 M]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  by_cases hab : M a b = 0
  · rw [hab, zero_smul]; exact Submodule.zero_mem _
  · obtain ⟨ha, hb⟩ := hM a b hab
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, b, ha, hb, rfl⟩)

theorem full_block_units (i j : Fin 2) :
    {N : Matrix (Fin 4) (Fin 4) ℚ | ∃ a b : Fin 4, inSector i a ∧ inSector j b ∧ N = E4 a b} =
    (if i = 0 then
      (if j = 0 then {E4 0 0, E4 0 1, E4 1 0, E4 1 1} else {E4 0 2, E4 0 3, E4 1 2, E4 1 3})
    else
      (if j = 0 then {E4 2 0, E4 2 1, E4 3 0, E4 3 1} else {E4 2 2, E4 2 3, E4 3 2, E4 3 3})) := by
  ext N
  fin_cases i <;> fin_cases j <;> simp only [inSector, Fin.isValue, Set.mem_ofPred_eq]
  all_goals
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      fin_cases a <;> fin_cases b <;> simp_all
    · intro h
      rcases h with rfl | rfl | rfl | rfl
      all_goals first
        | exact ⟨0, 0, by decide, by decide, rfl⟩
        | exact ⟨0, 1, by decide, by decide, rfl⟩
        | exact ⟨0, 2, by decide, by decide, rfl⟩
        | exact ⟨0, 3, by decide, by decide, rfl⟩
        | exact ⟨1, 0, by decide, by decide, rfl⟩
        | exact ⟨1, 1, by decide, by decide, rfl⟩
        | exact ⟨1, 2, by decide, by decide, rfl⟩
        | exact ⟨1, 3, by decide, by decide, rfl⟩
        | exact ⟨2, 0, by decide, by decide, rfl⟩
        | exact ⟨2, 1, by decide, by decide, rfl⟩
        | exact ⟨2, 2, by decide, by decide, rfl⟩
        | exact ⟨2, 3, by decide, by decide, rfl⟩
        | exact ⟨3, 0, by decide, by decide, rfl⟩
        | exact ⟨3, 1, by decide, by decide, rfl⟩
        | exact ⟨3, 2, by decide, by decide, rfl⟩
        | exact ⟨3, 3, by decide, by decide, rfl⟩

/-- From depth two on, and on diagonal pairs from depth one on, the candidate space is the whole
block. -/
theorem mem_WA_of_inBlock (d : ℕ) (i j : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : inBlock i j M)
    (hfull : (i = j ∧ 1 ≤ d) ∨ 2 ≤ d) : M ∈ WA d i j := by
  have hmem := mem_full_block_of_inBlock i j hM
  rw [full_block_units] at hmem
  have hd1 : d ≠ 0 := by rcases hfull with ⟨_, h⟩ | h <;> omega
  have hoff : i ≠ j → d ≠ 1 := by
    intro hij hd
    rcases hfull with ⟨h, _⟩ | h
    · exact hij h
    · omega
  unfold WA
  fin_cases i <;> fin_cases j
  · simp only [Fin.isValue, ↓reduceIte, hd1] at hmem ⊢
    exact hmem
  · have hd2 : d ≠ 1 := hoff (by decide)
    simp only [Fin.isValue, hd1, hd2] at hmem ⊢
    norm_num at hmem ⊢
    convert hmem using 3
  · have hd2 : d ≠ 1 := hoff (by decide)
    simp only [Fin.isValue, hd1, hd2] at hmem ⊢
    norm_num at hmem ⊢
    convert hmem using 3
    ext N
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · simp only [Fin.isValue, ↓reduceIte, hd1] at hmem ⊢
    exact hmem

/-- Depth-zero sources are scalar multiples of the sector projection, or zero. -/
theorem WA_zero_cases (k j : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ} (hM : M ∈ WA 0 k j) :
    (k = j ∧ ∃ c : ℚ, M = c • QA k) ∨ (k ≠ j ∧ M = 0) := by
  unfold WA at hM
  by_cases hkj : k = j
  · left
    refine ⟨hkj, ?_⟩
    simp only [hkj, ↓reduceIte] at hM
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hM
    exact ⟨c, by rw [← hc, hkj]⟩
  · right
    refine ⟨hkj, ?_⟩
    simp only [hkj, ↓reduceIte] at hM
    exact (Submodule.mem_bot ℚ).mp hM


theorem RA_zero : RA 0 = 1 := rfl
theorem RA_one : RA 1 = E4 1 0 + E4 2 1 + E4 3 2 + E4 0 3 := rfl
theorem RA_two : RA 2 = E4 0 1 + E4 1 2 + E4 2 3 + E4 3 0 := rfl
theorem RA_three : RA 3 = E4 2 0 + E4 1 1 + E4 0 2 + E4 3 3 := rfl

/-- Evaluate a product of sums of matrix units entrywise. -/
macro "unit_prod" : tactic =>
  `(tactic| (ext a b; fin_cases a <;> fin_cases b <;>
    simp [QA, RA, E4, Matrix.mul_apply, Fin.sum_univ_four, Matrix.single_apply, Matrix.one_apply,
      Matrix.add_apply]))

set_option maxHeartbeats 1000000 in
theorem QRAQ_examples : QA 0 * RA 1 * QA 1 = E4 0 3 := by
  unit_prod


/-! ### Witness A, completed: routed spaces equal the candidate spaces -/

theorem QRQ_000 : QA 0 * RA 0 * QA 0 = E4 0 0 + E4 1 1 := by unit_prod
theorem QRQ_010 : QA 0 * RA 1 * QA 0 = E4 1 0 := by unit_prod
theorem QRQ_020 : QA 0 * RA 2 * QA 0 = E4 0 1 := by unit_prod
theorem QRQ_030 : QA 0 * RA 3 * QA 0 = E4 1 1 := by unit_prod
theorem QRQ_001 : QA 0 * RA 0 * QA 1 = 0 := by unit_prod
theorem QRQ_011 : QA 0 * RA 1 * QA 1 = E4 0 3 := by unit_prod
theorem QRQ_021 : QA 0 * RA 2 * QA 1 = E4 1 2 := by unit_prod
theorem QRQ_031 : QA 0 * RA 3 * QA 1 = E4 0 2 := by unit_prod
theorem QRQ_100 : QA 1 * RA 0 * QA 0 = 0 := by unit_prod
theorem QRQ_110 : QA 1 * RA 1 * QA 0 = E4 2 1 := by unit_prod
theorem QRQ_120 : QA 1 * RA 2 * QA 0 = E4 3 0 := by unit_prod
theorem QRQ_130 : QA 1 * RA 3 * QA 0 = E4 2 0 := by unit_prod
theorem QRQ_101 : QA 1 * RA 0 * QA 1 = E4 2 2 + E4 3 3 := by unit_prod
theorem QRQ_111 : QA 1 * RA 1 * QA 1 = E4 3 2 := by unit_prod
theorem QRQ_121 : QA 1 * RA 2 * QA 1 = E4 2 3 := by unit_prod
theorem QRQ_131 : QA 1 * RA 3 * QA 1 = E4 3 3 := by unit_prod

/-- If a linear image of every generator of a span lies in `T`, so does the image of the span. -/
theorem mul_mem_of_gens (A : Matrix (Fin 4) (Fin 4) ℚ) (S : Set (Matrix (Fin 4) (Fin 4) ℚ))
    (T : Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ)) (h : ∀ N ∈ S, A * N ∈ T) :
    ∀ M ∈ Submodule.span ℚ S, A * M ∈ T := by
  intro M hM
  have hle : Submodule.span ℚ S ≤ T.comap (LinearMap.mulLeft ℚ A) := Submodule.span_le.mpr h
  exact hle hM

/-- The depth-zero step of the candidate recursion. -/
theorem stepOK_zero : stepOK 0 := by
  intro i j k g M hM
  rcases WA_zero_cases k j hM with ⟨hkj, c, rfl⟩ | ⟨hkj, rfl⟩
  · subst hkj
    rw [mul_smul_comm]
    apply Submodule.smul_mem
    fin_cases i <;> fin_cases k <;> fin_cases g <;>
      dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      (first
        | rw [QRQ_000] | rw [QRQ_010] | rw [QRQ_020] | rw [QRQ_030]
        | rw [QRQ_001] | rw [QRQ_011] | rw [QRQ_021] | rw [QRQ_031]
        | rw [QRQ_100] | rw [QRQ_110] | rw [QRQ_120] | rw [QRQ_130]
        | rw [QRQ_101] | rw [QRQ_111] | rw [QRQ_121] | rw [QRQ_131]) <;>
      simp only [WA, Fin.isValue, reduceIte] <;>
      first
      | exact Submodule.zero_mem _
      | exact Submodule.add_mem _ (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))
      | exact Submodule.subset_span (by simp)
  · rw [mul_zero]
    exact Submodule.zero_mem _

/-- Every later step lands in a full block, hence in the candidate space. -/
theorem stepOK_succ (d : ℕ) : stepOK (d + 1) := by
  intro i j k g M hM
  have hb : inBlock k j M := WA_inBlock (d + 1) k j hM
  have hcol : ∀ a b, M a b ≠ 0 → inSector j b := fun a b h => (hb a b h).2
  exact mem_WA_of_inBlock (d + 1 + 1) i j (step_inBlock i j g hcol) (Or.inr (by omega))

theorem stepOK_all (d : ℕ) : stepOK d := by
  cases d with
  | zero => exact stepOK_zero
  | succ d => exact stepOK_succ d

/-- Upper bound: every routed space of Witness A is contained in its candidate space. -/
theorem mRoutedSpace_A_le_WA (d : ℕ) (i j : Fin 2) : mRoutedSpace QA RA d i j ≤ WA d i j :=
  upper_of_steps stepOK_all d i j

/-! ### Witness A: lower bounds -/

theorem mRoutedSet_zero_mem (i j : Fin 2) : QA i * QA j ∈ mRoutedSpace QA RA 0 i j :=
  Submodule.subset_span rfl

theorem QA_sq (i : Fin 2) : QA i * QA i = QA i := QA_idem i

theorem diag_zero_mem (j : Fin 2) : QA j ∈ mRoutedSpace QA RA 0 j j := by
  have := mRoutedSet_zero_mem j j
  rwa [QA_sq] at this

/-- An element of a routed space whose rows lie in sector `i` persists to the next depth through
the identity transport. -/
theorem persist_A (d : ℕ) (i j : Fin 2) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : M ∈ mRoutedSpace QA RA d i j) (hrow : ∀ a b, M a b ≠ 0 → inSector i a) :
    M ∈ mRoutedSpace QA RA (d + 1) i j := by
  have h := mem_mRoutedSpace_succ QA RA d i j i (0 : Fin 4) hM
  have heq : QA i * RA 0 * M = M := by
    rw [RA_zero, mul_one]
    ext a b
    rw [Matrix.mul_apply]
    by_cases ha : inSector i a
    · have hQ : QA i a a = 1 := by
        fin_cases i <;> fin_cases a <;> simp_all [inSector, QA, E4]
      rw [Finset.sum_eq_single a]
      · rw [hQ, one_mul]
      · intro c _ hc
        have : QA i a c = 0 := by
          fin_cases i <;> fin_cases a <;> fin_cases c <;> simp_all [QA, E4]
        rw [this, zero_mul]
      · intro h; exact absurd (Finset.mem_univ a) h
    · have hMa : M a b = 0 := by
        by_contra hne
        exact ha (hrow a b hne)
      rw [hMa]
      apply Finset.sum_eq_zero
      intro c _
      have : QA i a c = 0 := by
        fin_cases i <;> fin_cases a <;> fin_cases c <;> simp_all [inSector, QA, E4]
      rw [this, zero_mul]
  rwa [heq] at h

/-- Products `Q_i R_g E_{a b}` used to generate units. -/
theorem QRE_0103 : QA 0 * RA 1 * E4 3 3 = E4 0 3 := by unit_prod
theorem QRE_0212 : QA 0 * RA 2 * E4 2 2 = E4 1 2 := by unit_prod
theorem QRE_0302 : QA 0 * RA 3 * E4 2 2 = E4 0 2 := by unit_prod
theorem QRE_0213 : QA 0 * RA 2 * E4 2 3 = E4 1 3 := by unit_prod
theorem QRE_1121 : QA 1 * RA 1 * E4 1 1 = E4 2 1 := by unit_prod
theorem QRE_1230 : QA 1 * RA 2 * E4 0 0 = E4 3 0 := by unit_prod
theorem QRE_1320 : QA 1 * RA 3 * E4 0 0 = E4 2 0 := by unit_prod
theorem QRE_1231 : QA 1 * RA 2 * E4 0 1 = E4 3 1 := by unit_prod
theorem QRE_0110 : QA 0 * RA 1 * E4 0 0 = E4 1 0 := by unit_prod
theorem QRE_0201 : QA 0 * RA 2 * E4 1 1 = E4 0 1 := by unit_prod
theorem QRE_0311 : QA 0 * RA 3 * E4 1 1 = E4 1 1 := by unit_prod
theorem QRE_1132 : QA 1 * RA 1 * E4 2 2 = E4 3 2 := by unit_prod
theorem QRE_1223 : QA 1 * RA 2 * E4 3 3 = E4 2 3 := by unit_prod
theorem QRE_1333 : QA 1 * RA 3 * E4 3 3 = E4 3 3 := by unit_prod

theorem E_mem_diag0 (a b : Fin 4) (ha : inSector 0 a) (hb : inSector 0 b) :
    E4 a b ∈ mRoutedSpace QA RA 1 0 0 := by
  have hQ := diag_zero_mem 0
  have h10 : E4 1 0 ∈ mRoutedSpace QA RA 1 0 0 := by
    have := mem_mRoutedSpace_succ QA RA 0 0 0 0 1 hQ
    rwa [QRQ_010] at this
  have h01 : E4 0 1 ∈ mRoutedSpace QA RA 1 0 0 := by
    have := mem_mRoutedSpace_succ QA RA 0 0 0 0 2 hQ
    rwa [QRQ_020] at this
  have h11 : E4 1 1 ∈ mRoutedSpace QA RA 1 0 0 := by
    have := mem_mRoutedSpace_succ QA RA 0 0 0 0 3 hQ
    rwa [QRQ_030] at this
  have h00 : E4 0 0 ∈ mRoutedSpace QA RA 1 0 0 := by
    have h1 := mem_mRoutedSpace_succ QA RA 0 0 0 0 0 hQ
    rw [QRQ_000] at h1
    have := Submodule.sub_mem _ h1 h11
    rwa [add_sub_cancel_right] at this
  fin_cases a <;> fin_cases b <;> simp_all [inSector]

theorem E_mem_diag1 (a b : Fin 4) (ha : inSector 1 a) (hb : inSector 1 b) :
    E4 a b ∈ mRoutedSpace QA RA 1 1 1 := by
  have hQ := diag_zero_mem 1
  have h32 : E4 3 2 ∈ mRoutedSpace QA RA 1 1 1 := by
    have := mem_mRoutedSpace_succ QA RA 0 1 1 1 1 hQ
    rwa [QRQ_111] at this
  have h23 : E4 2 3 ∈ mRoutedSpace QA RA 1 1 1 := by
    have := mem_mRoutedSpace_succ QA RA 0 1 1 1 2 hQ
    rwa [QRQ_121] at this
  have h33 : E4 3 3 ∈ mRoutedSpace QA RA 1 1 1 := by
    have := mem_mRoutedSpace_succ QA RA 0 1 1 1 3 hQ
    rwa [QRQ_131] at this
  have h22 : E4 2 2 ∈ mRoutedSpace QA RA 1 1 1 := by
    have h1 := mem_mRoutedSpace_succ QA RA 0 1 1 1 0 hQ
    rw [QRQ_101] at h1
    have := Submodule.sub_mem _ h1 h33
    rwa [add_sub_cancel_right] at this
  fin_cases a <;> fin_cases b <;> simp_all [inSector]

/-- Diagonal blocks are full from depth one on. -/
theorem E_mem_diag (j : Fin 2) (d : ℕ) (a b : Fin 4) (ha : inSector j a) (hb : inSector j b) :
    E4 a b ∈ mRoutedSpace QA RA (d + 1) j j := by
  induction d with
  | zero =>
    fin_cases j
    · exact E_mem_diag0 a b ha hb
    · exact E_mem_diag1 a b ha hb
  | succ d ih =>
    apply persist_A
    · exact ih
    · intro x y h
      rw [E4_apply] at h
      split_ifs at h with hxy
      · obtain ⟨rfl, -⟩ := hxy
        exact ha
      · exact absurd rfl h

/-- Off-diagonal units at depth one, source 1, target 0. -/
theorem off01_depth1 :
    E4 0 3 ∈ mRoutedSpace QA RA 1 0 1 ∧ E4 1 2 ∈ mRoutedSpace QA RA 1 0 1 ∧
      E4 0 2 ∈ mRoutedSpace QA RA 1 0 1 := by
  have hQ := diag_zero_mem 1
  refine ⟨?_, ?_, ?_⟩
  · have := mem_mRoutedSpace_succ QA RA 0 0 1 1 1 hQ; rwa [QRQ_011] at this
  · have := mem_mRoutedSpace_succ QA RA 0 0 1 1 2 hQ; rwa [QRQ_021] at this
  · have := mem_mRoutedSpace_succ QA RA 0 0 1 1 3 hQ; rwa [QRQ_031] at this

theorem off10_depth1 :
    E4 2 1 ∈ mRoutedSpace QA RA 1 1 0 ∧ E4 3 0 ∈ mRoutedSpace QA RA 1 1 0 ∧
      E4 2 0 ∈ mRoutedSpace QA RA 1 1 0 := by
  have hQ := diag_zero_mem 0
  refine ⟨?_, ?_, ?_⟩
  · have := mem_mRoutedSpace_succ QA RA 0 1 0 0 1 hQ; rwa [QRQ_110] at this
  · have := mem_mRoutedSpace_succ QA RA 0 1 0 0 2 hQ; rwa [QRQ_120] at this
  · have := mem_mRoutedSpace_succ QA RA 0 1 0 0 3 hQ; rwa [QRQ_130] at this

/-- The missing off-diagonal unit appears at depth two. -/
theorem off01_depth2_missing : E4 1 3 ∈ mRoutedSpace QA RA 2 0 1 := by
  have h23 : E4 2 3 ∈ mRoutedSpace QA RA 1 1 1 := E_mem_diag 1 0 2 3 (by decide) (by decide)
  have := mem_mRoutedSpace_succ QA RA 1 0 1 1 2 h23
  rwa [QRE_0213] at this

theorem off10_depth2_missing : E4 3 1 ∈ mRoutedSpace QA RA 2 1 0 := by
  have h01 : E4 0 1 ∈ mRoutedSpace QA RA 1 0 0 := E_mem_diag 0 0 0 1 (by decide) (by decide)
  have := mem_mRoutedSpace_succ QA RA 1 1 0 0 2 h01
  rwa [QRE_1231] at this

/-- Off-diagonal units persist from depth one to depth two through the identity. -/
theorem persist_unit (d : ℕ) (i j : Fin 2) (a b : Fin 4) (ha : inSector i a)
    (h : E4 a b ∈ mRoutedSpace QA RA d i j) : E4 a b ∈ mRoutedSpace QA RA (d + 1) i j := by
  apply persist_A _ _ _ h
  intro x y hx
  rw [E4_apply] at hx
  split_ifs at hx with hxy
  · obtain ⟨rfl, -⟩ := hxy
    exact ha
  · exact absurd rfl hx

theorem full_block_le_routed (i j : Fin 2) (d : ℕ)
    (h : ∀ a b : Fin 4, inSector i a → inSector j b → E4 a b ∈ mRoutedSpace QA RA d i j) :
    Submodule.span ℚ {N : Matrix (Fin 4) (Fin 4) ℚ |
      ∃ a b : Fin 4, inSector i a ∧ inSector j b ∧ N = E4 a b} ≤ mRoutedSpace QA RA d i j := by
  apply Submodule.span_le.mpr
  rintro N ⟨a, b, ha, hb, rfl⟩
  exact h a b ha hb

/-- Lower bound: every candidate space is contained in the routed space. -/
theorem WA_le_mRoutedSpace_A (d : ℕ) (i j : Fin 2) : WA d i j ≤ mRoutedSpace QA RA d i j := by
  have hpers : ∀ (m e : ℕ), m ≤ e → ∀ (i' j' : Fin 2) (a b : Fin 4), inSector i' a →
      E4 a b ∈ mRoutedSpace QA RA (m + 1) i' j' →
      E4 a b ∈ mRoutedSpace QA RA (e + 1) i' j' := by
    intro m e hme i' j' a b ha hm
    have key : ∀ t, E4 a b ∈ mRoutedSpace QA RA (m + 1 + t) i' j' := by
      intro t
      induction t with
      | zero => exact hm
      | succ t ih => exact persist_unit _ _ _ _ _ ha ih
    have := key (e - m)
    have heq : m + 1 + (e - m) = e + 1 := by omega
    rwa [heq] at this
  unfold WA
  fin_cases i <;> fin_cases j <;> rcases d with _ | (_ | e) <;>
    simp only [Fin.isValue, ↓reduceIte]
  -- diagonal (0,0)
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact diag_zero_mem 0
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact E_mem_diag 0 0 0 0 (by decide) (by decide)
    · exact E_mem_diag 0 0 0 1 (by decide) (by decide)
    · exact E_mem_diag 0 0 1 0 (by decide) (by decide)
    · exact E_mem_diag 0 0 1 1 (by decide) (by decide)
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact E_mem_diag 0 (e + 1) 0 0 (by decide) (by decide)
    · exact E_mem_diag 0 (e + 1) 0 1 (by decide) (by decide)
    · exact E_mem_diag 0 (e + 1) 1 0 (by decide) (by decide)
    · exact E_mem_diag 0 (e + 1) 1 1 (by decide) (by decide)
  -- off-diagonal (0,1)
  · exact bot_le
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units3 hN with rfl | rfl | rfl
    · exact off01_depth1.2.2
    · exact off01_depth1.1
    · exact off01_depth1.2.1
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact hpers 0 (e + 1) (by omega) 0 1 0 2 (by decide) off01_depth1.2.2
    · exact hpers 0 (e + 1) (by omega) 0 1 0 3 (by decide) off01_depth1.1
    · exact hpers 0 (e + 1) (by omega) 0 1 1 2 (by decide) off01_depth1.2.1
    · exact hpers 1 (e + 1) (by omega) 0 1 1 3 (by decide) off01_depth2_missing
  -- off-diagonal (1,0)
  · exact bot_le
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units3 hN with rfl | rfl | rfl
    · exact off10_depth1.2.2
    · exact off10_depth1.2.1
    · exact off10_depth1.1
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact hpers 0 (e + 1) (by omega) 1 0 2 0 (by decide) off10_depth1.2.2
    · exact hpers 0 (e + 1) (by omega) 1 0 3 0 (by decide) off10_depth1.2.1
    · exact hpers 0 (e + 1) (by omega) 1 0 2 1 (by decide) off10_depth1.1
    · exact hpers 1 (e + 1) (by omega) 1 0 3 1 (by decide) off10_depth2_missing
  -- diagonal (1,1)
  · rw [Submodule.span_le, Set.singleton_subset_iff]; exact diag_zero_mem 1
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact E_mem_diag 1 0 2 2 (by decide) (by decide)
    · exact E_mem_diag 1 0 2 3 (by decide) (by decide)
    · exact E_mem_diag 1 0 3 2 (by decide) (by decide)
    · exact E_mem_diag 1 0 3 3 (by decide) (by decide)
  · apply Submodule.span_le.mpr; intro N hN
    rcases mem_units4 hN with rfl | rfl | rfl | rfl
    · exact E_mem_diag 1 (e + 1) 2 2 (by decide) (by decide)
    · exact E_mem_diag 1 (e + 1) 2 3 (by decide) (by decide)
    · exact E_mem_diag 1 (e + 1) 3 2 (by decide) (by decide)
    · exact E_mem_diag 1 (e + 1) 3 3 (by decide) (by decide)

theorem mRoutedSpace_A_eq_WA (d : ℕ) (i j : Fin 2) : mRoutedSpace QA RA d i j = WA d i j :=
  le_antisymm (mRoutedSpace_A_le_WA d i j) (WA_le_mRoutedSpace_A d i j)

/-! ### Witness A: dimensions -/

theorem indep_units4 (a1 b1 a2 b2 a3 b3 a4 b4 : Fin 4)
    (h12 : (a1, b1) ≠ (a2, b2)) (h13 : (a1, b1) ≠ (a3, b3)) (h14 : (a1, b1) ≠ (a4, b4))
    (h23 : (a2, b2) ≠ (a3, b3)) (h24 : (a2, b2) ≠ (a4, b4)) (h34 : (a3, b3) ≠ (a4, b4)) :
    LinearIndependent ℚ ![E4 a1 b1, E4 a2 b2, E4 a3 b3, E4 a4 b4] := by
  apply linearIndependent_of_coeff _ ![entryF a1 b1, entryF a2 b2, entryF a3 b3, entryF a4 b4]
  intro a b
  fin_cases a <;> fin_cases b <;> simp_all [E4_apply, Prod.ext_iff] <;> grind

theorem indep_units3 (a1 b1 a2 b2 a3 b3 : Fin 4)
    (h12 : (a1, b1) ≠ (a2, b2)) (h13 : (a1, b1) ≠ (a3, b3)) (h23 : (a2, b2) ≠ (a3, b3)) :
    LinearIndependent ℚ ![E4 a1 b1, E4 a2 b2, E4 a3 b3] := by
  apply linearIndependent_of_coeff _ ![entryF a1 b1, entryF a2 b2, entryF a3 b3]
  intro a b
  fin_cases a <;> fin_cases b <;> simp_all [E4_apply, Prod.ext_iff] <;> grind

theorem span_four_eq (A B C D : Matrix (Fin 4) (Fin 4) ℚ) :
    Submodule.span ℚ {A, B, C, D} = Submodule.span ℚ (Set.range ![A, B, C, D]) := by
  congr 1
  ext N
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp

theorem span_three_eq (A B C : Matrix (Fin 4) (Fin 4) ℚ) :
    Submodule.span ℚ {A, B, C} = Submodule.span ℚ (Set.range ![A, B, C]) := by
  congr 1
  ext N
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · rintro ⟨a, rfl⟩
    fin_cases a <;> simp

theorem finrank_four_units (a1 b1 a2 b2 a3 b3 a4 b4 : Fin 4)
    (h12 : (a1, b1) ≠ (a2, b2)) (h13 : (a1, b1) ≠ (a3, b3)) (h14 : (a1, b1) ≠ (a4, b4))
    (h23 : (a2, b2) ≠ (a3, b3)) (h24 : (a2, b2) ≠ (a4, b4)) (h34 : (a3, b3) ≠ (a4, b4)) :
    finrank ℚ (Submodule.span ℚ {E4 a1 b1, E4 a2 b2, E4 a3 b3, E4 a4 b4}) = 4 := by
  rw [span_four_eq]
  exact finrank_span_range_eq _ (indep_units4 a1 b1 a2 b2 a3 b3 a4 b4 h12 h13 h14 h23 h24 h34)

theorem finrank_three_units (a1 b1 a2 b2 a3 b3 : Fin 4)
    (h12 : (a1, b1) ≠ (a2, b2)) (h13 : (a1, b1) ≠ (a3, b3)) (h23 : (a2, b2) ≠ (a3, b3)) :
    finrank ℚ (Submodule.span ℚ {E4 a1 b1, E4 a2 b2, E4 a3 b3}) = 3 := by
  rw [span_three_eq]
  exact finrank_span_range_eq _ (indep_units3 a1 b1 a2 b2 a3 b3 h12 h13 h23)

theorem QA_ne_zero (i : Fin 2) : QA i ≠ 0 := by
  intro h
  fin_cases i
  · have := congrFun (congrFun h 0) 0
    simp [QA, E4] at this
  · have := congrFun (congrFun h 2) 2
    simp [QA, E4] at this

/-- Routed profile of the off-diagonal pair `0 ← 1`: `r = 0, 3, 4, 4, …`. -/
theorem witnessA_off_zero : r (fun i => toE (QA i)) (fun g => toE (RA g)) 0 0 1 = 0 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_A_eq_WA]
  simp [WA]
  exact finrank_bot ℚ _

theorem witnessA_off_one : r (fun i => toE (QA i)) (fun g => toE (RA g)) 1 0 1 = 3 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_A_eq_WA]
  simp only [WA, Fin.isValue]
  exact finrank_three_units 0 2 0 3 1 2 (by decide) (by decide) (by decide)

theorem witnessA_off_succ_succ (e : ℕ) :
    r (fun i => toE (QA i)) (fun g => toE (RA g)) (e + 2) 0 1 = 4 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_A_eq_WA]
  simp only [WA, Fin.isValue]
  exact finrank_four_units 0 2 0 3 1 2 1 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-- Routed profile of the diagonal pair `0 ← 0`: `r = 1, 4, 4, …`. -/
theorem witnessA_diag_zero : r (fun i => toE (QA i)) (fun g => toE (RA g)) 0 0 0 = 1 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_A_eq_WA]
  simp only [WA]
  exact finrank_span_singleton (QA_ne_zero 0)

theorem witnessA_diag_succ (d : ℕ) :
    r (fun i => toE (QA i)) (fun g => toE (RA g)) (d + 1) 0 0 = 4 := by
  rw [finrank_routedSpace_eq, mRoutedSpace_A_eq_WA]
  simp only [WA, Fin.isValue]
  exact finrank_four_units 0 0 0 1 1 0 1 1 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)

/-! ### Witness A: the skew-Hermitian Lie algebra and its corners -/

/-- Matrix nested commutators, generators at bracket depth 0. -/
inductive mNestedComm (S : Set (Matrix (Fin 4) (Fin 4) ℚ)) : ℕ → Matrix (Fin 4) (Fin 4) ℚ → Prop
  | gen {A} (hA : A ∈ S) : mNestedComm S 0 A
  | bracket {d A M} (hA : A ∈ S) (hM : mNestedComm S d M) :
      mNestedComm S (d + 1) (A * M - M * A)

/-- Matrix Lie filtration (bracket depth, generators at depth 0). -/
def mLieFiltration (S : Set (Matrix (Fin 4) (Fin 4) ℚ)) (d : ℕ) :
    Submodule ℚ (Matrix (Fin 4) (Fin 4) ℚ) :=
  Submodule.span ℚ {M | ∃ e ≤ d, mNestedComm S e M}

/-- The skew-Hermitian generators of Witness A: `±X` and `0`. -/
def XASet : Set (Matrix (Fin 4) (Fin 4) ℚ) := {XA, -XA, 0}

theorem XA_eq : XA = (1 / 2 : ℚ) • (E4 1 0 + E4 2 1 + E4 3 2 + E4 0 3 -
    (E4 0 1 + E4 1 2 + E4 2 3 + E4 3 0)) := by
  rw [XA, RA_one, RA_two]

theorem XA_mul_self : XA * XA = XA * XA := rfl

/-- Every element of the generator set is a multiple of `X`. -/
theorem XASet_multiple {A : Matrix (Fin 4) (Fin 4) ℚ} (hA : A ∈ XASet) : ∃ c : ℚ, A = c • XA := by
  simp only [XASet, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  rcases hA with rfl | rfl | rfl
  · exact ⟨1, (one_smul ℚ XA).symm⟩
  · exact ⟨-1, by rw [neg_one_smul]⟩
  · exact ⟨0, (zero_smul ℚ XA).symm⟩

/-- Every nested commutator of the generator set is a multiple of `X`. -/
theorem mNestedComm_XA_multiple (d : ℕ) {M : Matrix (Fin 4) (Fin 4) ℚ}
    (hM : mNestedComm XASet d M) : ∃ c : ℚ, M = c • XA := by
  induction hM with
  | gen hA => exact XASet_multiple hA
  | bracket hA hM ih =>
    obtain ⟨c, rfl⟩ := XASet_multiple hA
    obtain ⟨e, rfl⟩ := ih
    refine ⟨0, ?_⟩
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm e c, sub_self, zero_smul]

theorem XA_mem_mLieFiltration (d : ℕ) : XA ∈ mLieFiltration XASet d := by
  apply Submodule.subset_span
  exact ⟨0, Nat.zero_le d, mNestedComm.gen (by simp [XASet])⟩

theorem mLieFiltration_XA_eq (d : ℕ) : mLieFiltration XASet d = Submodule.span ℚ {XA} := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro M ⟨e, -, hM⟩
    obtain ⟨c, rfl⟩ := mNestedComm_XA_multiple e hM
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact XA_mem_mLieFiltration d

/-- Corner of a matrix: `Q_i M Q_j`. -/
def cornerA (i j : Fin 2) (M : Matrix (Fin 4) (Fin 4) ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  QA i * M * QA j

theorem cornerXA_00 : cornerA 0 0 XA = (1 / 2 : ℚ) • (E4 1 0 - E4 0 1) := by
  unfold cornerA; rw [XA]; unit_prod
theorem cornerXA_01 : cornerA 0 1 XA = (1 / 2 : ℚ) • (E4 0 3 - E4 1 2) := by
  unfold cornerA; rw [XA]; unit_prod
theorem cornerXA_10 : cornerA 1 0 XA = (1 / 2 : ℚ) • (E4 2 1 - E4 3 0) := by
  unfold cornerA; rw [XA]; unit_prod
theorem cornerXA_11 : cornerA 1 1 XA = (1 / 2 : ℚ) • (E4 3 2 - E4 2 3) := by
  unfold cornerA; rw [XA]; unit_prod

theorem cornerA_XA_ne_zero (i j : Fin 2) : cornerA i j XA ≠ 0 := by
  intro h
  rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 by fin_cases j <;> simp) with rfl | rfl
  · rw [cornerXA_00] at h
    have := congrFun (congrFun h 1) 0
    simp [E4_apply] at this
  · rw [cornerXA_01] at h
    have := congrFun (congrFun h 0) 3
    simp [E4_apply] at this
  · rw [cornerXA_10] at h
    have := congrFun (congrFun h 2) 1
    simp [E4_apply] at this
  · rw [cornerXA_11] at h
    have := congrFun (congrFun h 3) 2
    simp [E4_apply] at this

/-- The corner of the Lie filtration of Witness A is one-dimensional at every bracket depth. -/
theorem witnessA_lie_corner_finrank (d : ℕ) (i j : Fin 2) :
    finrank ℚ ((mLieFiltration XASet d).map (LinearMap.mulLeft ℚ (QA i) ∘ₗ LinearMap.mulRight ℚ (QA j))) = 1 := by
  rw [mLieFiltration_XA_eq]
  have himg : (Submodule.span ℚ {XA}).map
      (LinearMap.mulLeft ℚ (QA i) ∘ₗ LinearMap.mulRight ℚ (QA j)) =
      Submodule.span ℚ {cornerA i j XA} := by
    rw [Submodule.map_span]
    congr 1
    ext N
    simp [cornerA, mul_assoc]
  rw [himg]
  exact finrank_span_singleton (cornerA_XA_ne_zero i j)

/-- **Witness A: strict three-layer separation on the off-diagonal pair `0 ← 1`.**
Activation at depth 1 (`r_0 = 0`, `r_1 = 3`), span saturation only at depth 2 (`r_1 = 3 < 4 = r_2`),
and the skew-Hermitian Lie corner has dimension 1 at every bracket depth, strictly below the
saturated routed dimension 4. -/
theorem witnessA_three_layer_separation :
    r (fun i => toE (QA i)) (fun g => toE (RA g)) 0 0 1 = 0 ∧
    r (fun i => toE (QA i)) (fun g => toE (RA g)) 1 0 1 = 3 ∧
    (∀ e : ℕ, r (fun i => toE (QA i)) (fun g => toE (RA g)) (e + 2) 0 1 = 4) ∧
    (∀ d : ℕ, finrank ℚ ((mLieFiltration XASet d).map
      (LinearMap.mulLeft ℚ (QA 0) ∘ₗ LinearMap.mulRight ℚ (QA 1))) = 1) :=
  ⟨witnessA_off_zero, witnessA_off_one, witnessA_off_succ_succ,
    fun d => witnessA_lie_corner_finrank d 0 1⟩

end Witness

end DepthBounds
end Paper5
