import RubikSpectralCert.Full

/-!
# Invariant functions under a monomial action, via an orbit certificate

Let `T g : X → X` (`g : Fin 18`) act on a finite set `X` with phases `ζ^{e g p}`,
`ζ = e^{iπ/3}`. The space of invariant functions
`{f | ∀ g p, f (T g p) = ζ^{e g p} f p}` has dimension equal to the number of
"good" orbits (orbits whose phase cocycle is trivial). We prove this from a finite
certificate: a spanning forest (`root`, `hop`, `depth`) with potentials (`pot`),
and for each bad orbit an inconsistent edge (`bad`).
Commutants of monomial matrices are spaces of exactly this form.
-/

namespace RubikSpectralCert
open Matrix Module

/-! ### Sixth roots of unity -/

/-- `ζ = e^{iπ/3} = (1 + √3 i)/2`, a primitive 6th root of unity (`ζ² = ω`). -/
noncomputable def ζ : ℂ := (1 + (Real.sqrt 3 : ℂ) * Complex.I) / 2

theorem ζ_quad : ζ ^ 2 - ζ + 1 = 0 := by
  have h1 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h2 : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [ζ]
  linear_combination (Complex.I ^ 2 / 4) * h1 + (3 / 4) * h2

theorem ζ_sq : ζ ^ 2 = ζ - 1 := by linear_combination ζ_quad
theorem ζ_pow_three : ζ ^ 3 = -1 := by linear_combination (ζ + 1) * ζ_quad
theorem ζ_pow_six : ζ ^ 6 = 1 := by
  have : ζ ^ 6 = (ζ ^ 3) ^ 2 := by ring
  rw [this, ζ_pow_three]; norm_num
theorem ζ_sq_eq_ω : ζ ^ 2 = ω := by
  rw [ζ_sq, ζ, ω]; ring

theorem ζ_pow_mod (n : ℕ) : ζ ^ n = ζ ^ (n % 6) := by
  conv_lhs => rw [← Nat.div_add_mod n 6, pow_add, pow_mul, ζ_pow_six, one_pow, one_mul]

/-- `zp a = ζ^a` for `a ∈ ℤ/6`. -/
noncomputable def zp (a : ZMod 6) : ℂ := ζ ^ a.val

theorem zp_add (a b : ZMod 6) : zp (a + b) = zp a * zp b := by
  rw [zp, zp, zp, ZMod.val_add, ← ζ_pow_mod, pow_add]

theorem zp_zero : zp 0 = 1 := by simp [zp]

theorem zp_ne_zero (a : ZMod 6) : zp a ≠ 0 := by
  have : ζ ≠ 0 := by
    intro h; have := ζ_quad; rw [h] at this; norm_num at this
  exact pow_ne_zero _ this

theorem zp_eq_one (a : ZMod 6) (h : zp a = 1) : a = 0 := by
  have q := ζ_quad
  have s := ζ_sq
  have t := ζ_pow_three
  fin_cases a
  · rfl
  · exfalso; simp only [zp] at h
    have : ζ = 1 := by have h' : ζ ^ 1 = 1 := h; simpa using h'
    rw [this] at q; norm_num at q
  · exfalso; simp only [zp] at h
    have h' : ζ ^ 2 = 1 := h
    rw [s] at h'
    have : ζ = 2 := by linear_combination h'
    rw [this] at q; norm_num at q
  · exfalso; simp only [zp] at h
    have h' : ζ ^ 3 = 1 := h
    rw [t] at h'; norm_num at h'
  · exfalso; simp only [zp] at h
    have h' : ζ ^ 4 = 1 := h
    have : ζ ^ 4 = -ζ := by linear_combination ζ * t
    rw [this] at h'
    have : ζ = -1 := by linear_combination -h'
    rw [this] at q; norm_num at q
  · exfalso; simp only [zp] at h
    have h' : ζ ^ 5 = 1 := h
    have : ζ ^ 5 = -(ζ - 1) := by linear_combination ζ ^ 2 * t - s
    rw [this] at h'
    have : ζ = 0 := by linear_combination -h'
    rw [this] at q; norm_num at q

theorem zp_inj {a b : ZMod 6} (h : zp a = zp b) : a = b := by
  have : zp (a - b) * zp b = zp b := by rw [← zp_add, sub_add_cancel, h]
  have h1 : zp (a - b) = 1 := by
    have := zp_ne_zero b
    field_simp at *
    linear_combination this
  exact sub_eq_zero.mp (zp_eq_one _ h1)

/-! ### Invariant functions and orbit certificates -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Functions with `f (T g p) = ζ^{e g p} f p` for all generators. -/
def invSpace (T : Fin 18 → X → X) (e : Fin 18 → X → ZMod 6) : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ g p, f (T g p) = zp (e g p) * f p}
  add_mem' := by
    intro f f' hf hf' g p; simp only [Set.mem_ofPred_eq] at *; simp [hf, hf', mul_add]
  zero_mem' := by intro g p; simp
  smul_mem' := by
    intro c f hf g p; simp only [Set.mem_ofPred_eq] at *; simp [hf]; ring

/-- A spanning-forest / potential certificate for the orbits of `T`. -/
structure OrbitCert (T : Fin 18 → X → X) (e : Fin 18 → X → ZMod 6) where
  root : X → X
  pot : X → ZMod 6
  hop : X → Fin 18
  depth : X → ℕ
  good : X → Bool
  bad : X → Fin 18 × X
  h_root : ∀ p, root (root p) = root p ∧ pot (root p) = 0
  h_hop : ∀ p, root p ≠ p → depth (T (hop p) p) < depth p ∧ root (T (hop p) p) = root p ∧
    pot (T (hop p) p) = pot p + e (hop p) p
  h_good : ∀ g p, (good (root p) = true ∨ good (root (T g p)) = true) →
    root (T g p) = root p ∧ pot (T g p) = pot p + e g p
  h_bad : ∀ p, root p = p → good p = false →
    root (bad p).2 = p ∧ root (T (bad p).1 (bad p).2) = p ∧
    pot (T (bad p).1 (bad p).2) ≠ pot (bad p).2 + e (bad p).1 (bad p).2

namespace OrbitCert
variable {T : Fin 18 → X → X} {e : Fin 18 → X → ZMod 6} (c : OrbitCert T e)

omit [Fintype X] in
/-- Every invariant function is determined by its values on orbit roots. -/
theorem eq_root (f : X → ℂ) (hf : f ∈ invSpace T e) (p : X) :
    f p = zp (c.pot p) * f (c.root p) := by
  induction hd : c.depth p using Nat.strong_induction_on generalizing p with
  | _ d ih =>
    by_cases hr : c.root p = p
    · have h0 := (c.h_root p).2; rw [hr] at h0; rw [hr, h0, zp_zero, one_mul]
    · obtain ⟨hlt, hroot, hpot⟩ := c.h_hop p hr
      have h1 := ih _ (hd ▸ hlt) (T (c.hop p) p) rfl
      rw [hf, hroot, hpot, zp_add] at h1
      have hz := zp_ne_zero (e (c.hop p) p)
      have : zp (e (c.hop p) p) * (f p - zp (c.pot p) * f (c.root p)) = 0 := by
        linear_combination h1
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hz
      · exact sub_eq_zero.mp h

omit [Fintype X] in
/-- Invariant functions vanish on bad orbits. -/
theorem eq_zero_of_bad (f : X → ℂ) (hf : f ∈ invSpace T e) (r : X) (hr : c.root r = r)
    (hb : c.good r = false) : f r = 0 := by
  obtain ⟨hq, hTq, hne⟩ := c.h_bad r hr hb
  set g := (c.bad r).1
  set q := (c.bad r).2
  have e1 := c.eq_root f hf (T g q)
  have e2 := c.eq_root f hf q
  rw [hTq] at e1; rw [hq] at e2
  have e3 : f (T g q) = zp (c.pot q + e g q) * f r := by
    rw [hf, e2, zp_add]; ring
  have : (zp (c.pot (T g q)) - zp (c.pot q + e g q)) * f r = 0 := by
    linear_combination e1.symm.trans e3
  rcases mul_eq_zero.mp this with h | h
  · exact absurd (zp_inj (sub_eq_zero.mp h)) hne
  · exact h

/-- Good roots. -/
abbrev GoodRoot := {p : X // c.root p = p ∧ c.good p = true}

/-- Restriction to good roots. -/
def restrict : invSpace T e →ₗ[ℂ] (c.GoodRoot → ℂ) where
  toFun f := fun r => (f : X → ℂ) r.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype X] in
theorem restrict_injective : Function.Injective c.restrict := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro f hf
  ext p
  simp only [Submodule.coe_zero, Pi.zero_apply]
  rw [c.eq_root f f.2 p]
  have hr := (c.h_root p).1
  cases hg : c.good (c.root p)
  · rw [c.eq_zero_of_bad f f.2 _ hr hg, mul_zero]
  · have := congrFun hf ⟨c.root p, hr, hg⟩
    simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
    rw [this, mul_zero]

/-- The invariant function attached to values on good roots. -/
noncomputable def extend (v : c.GoodRoot → ℂ) : X → ℂ := fun p =>
  zp (c.pot p) * (if h : c.root (c.root p) = c.root p ∧ c.good (c.root p) = true
    then v ⟨c.root p, h⟩ else 0)

omit [Fintype X] in
theorem extend_mem (v : c.GoodRoot → ℂ) : c.extend v ∈ invSpace T e := by
  intro g p
  by_cases h : c.good (c.root p) = true ∨ c.good (c.root (T g p)) = true
  · obtain ⟨hroot, hpot⟩ := c.h_good g p h
    simp only [extend, hroot, hpot, zp_add]
    ring
  · push Not at h
    simp only [extend, Bool.not_eq_true] at h ⊢
    simp [h.1, h.2]

omit [Fintype X] in
theorem restrict_surjective : Function.Surjective c.restrict := by
  intro v
  refine ⟨⟨c.extend v, c.extend_mem v⟩, ?_⟩
  funext r
  obtain ⟨r, hr, hg⟩ := r
  simp only [restrict, LinearMap.coe_mk, AddHom.coe_mk, extend]
  have h0 := (c.h_root r).2
  rw [hr] at h0
  simp only [hr, hg, and_self, dite_true, h0, zp_zero, one_mul]

/-- **Dimension of the invariant space = number of good orbits.** -/
theorem finrank_eq : finrank ℂ (invSpace T e) = Fintype.card c.GoodRoot := by
  rw [LinearEquiv.finrank_eq (LinearEquiv.ofBijective c.restrict
    ⟨c.restrict_injective, c.restrict_surjective⟩), Module.finrank_fintype_fun_eq_card]

end OrbitCert

/-! ### Monomial matrices -/

/-- The monomial matrix `M[π j, j] = ζ^{ε j}`. -/
noncomputable def monoMat {n : Type*} [DecidableEq n] (π : n → n) (ε : n → ZMod 6) :
    Matrix n n ℂ :=
  Matrix.of fun a j => if π j = a then zp (ε j) else 0

theorem monoMat_comm_iff {n : Type*} [Fintype n] [DecidableEq n] (π : n → n)
    (hπ : Function.Injective π) (ε : n → ZMod 6) (M : Matrix n n ℂ) :
    monoMat π ε * M = M * monoMat π ε ↔ ∀ k b, M (π k) (π b) = zp (ε k - ε b) * M k b := by
  have hL : ∀ k c, (monoMat π ε * M) (π k) c = zp (ε k) * M k c := by
    intro k c
    simp only [monoMat, mul_apply, of_apply, ite_mul, zero_mul, hπ.eq_iff]
    simp
  have hR : ∀ a c, (M * monoMat π ε) a c = M a (π c) * zp (ε c) := by
    intro a c
    simp only [monoMat, mul_apply, of_apply, mul_ite, mul_zero]
    simp [eq_comm]
  have hsplit : ∀ k b, zp (ε k) = zp (ε k - ε b) * zp (ε b) := by
    intro k b; rw [← zp_add, sub_add_cancel]
  constructor
  · intro h k b
    have := congrFun (congrFun h (π k)) b
    rw [hL, hR] at this
    have hz := zp_ne_zero (ε b)
    apply mul_right_cancel₀ hz
    rw [← this, hsplit k b]; ring
  · intro h
    have hsurj : Function.Surjective π := Finite.injective_iff_surjective.mp hπ
    ext a c
    obtain ⟨k, rfl⟩ := hsurj a
    rw [hL, hR, h, hsplit k c]; ring

/-! ### Certificates on a pair of finite index sets -/

/-- Orbit-certificate tables on `Fin m × Fin n`. -/
structure BaseCert (m n : ℕ) where
  root : Fin m → Fin n → Fin m × Fin n
  pot : Fin m → Fin n → ZMod 6
  hop : Fin m → Fin n → Fin 18
  depth : Fin m → Fin n → ℕ
  good : Fin m → Fin n → Bool
  bad : Fin m → Fin n → Fin 18 × (Fin m × Fin n)

namespace BaseCert
variable {m n : ℕ} (c : BaseCert m n) (πx : Fin 18 → Fin m → Fin m) (εx : Fin 18 → Fin m → ZMod 6)
  (πy : Fin 18 → Fin n → Fin n) (εy : Fin 18 → Fin n → ZMod 6)

def V1 : Prop := ∀ i j, c.root (c.root i j).1 (c.root i j).2 = c.root i j ∧
  c.pot (c.root i j).1 (c.root i j).2 = 0

def V2 : Prop := ∀ i j, c.root i j ≠ (i, j) →
  c.depth (πx (c.hop i j) i) (πy (c.hop i j) j) < c.depth i j ∧
  c.root (πx (c.hop i j) i) (πy (c.hop i j) j) = c.root i j ∧
  c.pot (πx (c.hop i j) i) (πy (c.hop i j) j) = c.pot i j + (εx (c.hop i j) i - εy (c.hop i j) j)

def V3 : Prop := ∀ g i j, (c.good (c.root i j).1 (c.root i j).2 = true ∨
    c.good (c.root (πx g i) (πy g j)).1 (c.root (πx g i) (πy g j)).2 = true) →
  c.root (πx g i) (πy g j) = c.root i j ∧
  c.pot (πx g i) (πy g j) = c.pot i j + (εx g i - εy g j)

def V4 : Prop := ∀ i j, c.root i j = (i, j) → c.good i j = false →
  c.root (c.bad i j).2.1 (c.bad i j).2.2 = (i, j) ∧
  c.root (πx (c.bad i j).1 (c.bad i j).2.1) (πy (c.bad i j).1 (c.bad i j).2.2) = (i, j) ∧
  c.pot (πx (c.bad i j).1 (c.bad i j).2.1) (πy (c.bad i j).1 (c.bad i j).2.2) ≠
    c.pot (c.bad i j).2.1 (c.bad i j).2.2 +
      (εx (c.bad i j).1 (c.bad i j).2.1 - εy (c.bad i j).1 (c.bad i j).2.2)

end BaseCert

end RubikSpectralCert
