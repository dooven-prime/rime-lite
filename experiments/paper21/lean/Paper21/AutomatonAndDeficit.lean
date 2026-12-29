import Mathlib
import Paper21.Stability

/-!
# Paper XXI v2.0 — Fixed-field survivor automaton (Proposition 6.1, Corollary 6.2)
# and bounded-deficit equivalence (Section 7)

* **Proposition 6.1**: survivor-subset states `SurvivorState F`, exact state-space size
  `2 + 2^|F|`, inductive characterization of `stateSet (runAutomaton F w s)` as the
  current image of `Surv_F(w, s)`, and nonzero-iff-nonempty criterion.
* **Corollary 6.2 (matrix-power counting)**: transition matrix `transMat F` and exact
  matrix-power identities for `B_d`, `N_d(F)`, and `Z_d(F) = B_d - N_d(F)`.
* **Section 7**: complement defect-update equivalence
  `F  (a(A) ∩ F) = a((F  A) ∪ {∞})  {∞}` over every field `F` (finite fields and `ℚ`).
-/

namespace Paper21

open Formalization.UniformModularZeroRoute
open Matrix
open scoped Classical

/-! ## Section 6: Survivor-subset automaton (Proposition 6.1) -/

/-- A survivor state `(s, A)` with `A ⊆ C_s`: either `(0, A)` with `A ⊆ {∞}`
represented by `inf (∞ ∈ A)`, or `(1, A)` with `A ⊆ F` represented by `fin A`. -/
inductive SurvivorState (F : Type*) where
  | inf (hasInf : Bool)
  | fin (pts : Finset F)
  deriving DecidableEq

/-- Explicit equivalence `SurvivorState F ≃ Bool ⊕ Finset F`. -/
def survivorStateEquiv (F : Type*) : SurvivorState F ≃ Bool ⊕ Finset F where
  toFun
    | .inf b => Sum.inl b
    | .fin A => Sum.inr A
  invFun
    | Sum.inl b => .inf b
    | Sum.inr A => .fin A
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance (F : Type*) [Fintype F] : Fintype (SurvivorState F) :=
  Fintype.ofEquiv (Bool ⊕ Finset F) (survivorStateEquiv F).symm

/-- Total number of survivor states is `2 + 2^|F|` (Proposition 6.1). -/
theorem card_survivorState (F : Type*) [Fintype F] :
    Fintype.card (SurvivorState F) = 2 + 2 ^ Fintype.card F := by
  rw [Fintype.card_congr (survivorStateEquiv F), Fintype.card_sum,
    Fintype.card_bool, Fintype.card_finset]

/-- Sector label `s` of a survivor state `(s, A)`. -/
def stateSector (F : Type*) : SurvivorState F → Sector
  | .inf _ => 0
  | .fin _ => 1

/-- Underlying projective subset `A ⊆ C_s` of a survivor state `(s, A)`. -/
def stateSet (F : Type*) [DecidableEq F] : SurvivorState F → Finset (ProjectivePoint F)
  | .inf true => {none}
  | .inf false => ∅
  | .fin A => A.image some

/-- Initial state `(s₀, C_{s₀})`. -/
def initState (F : Type*) [Fintype F] (s0 : Sector) : SurvivorState F :=
  if s0 = 0 then .inf true else .fin Finset.univ

@[simp] theorem stateSector_initState (F : Type*) [Fintype F] (s0 : Sector) :
    stateSector F (initState F s0) = s0 := by
  rcases sector_cases s0 with rfl | rfl <;> rfl

theorem stateSet_initState (F : Type*) [Fintype F] [DecidableEq F] (s0 : Sector) :
    stateSet F (initState F s0) =
      Finset.univ.filter (fun x : ProjectivePoint F => pointSector F x = s0) := by
  rcases sector_cases s0 with rfl | rfl
  · ext x
    cases x <;> simp [initState, stateSet]
  · ext x
    cases x <;> simp [initState, stateSet]

/-- One-step survivor transition `τ_{a,t}(s, A) = (t, a(A) ∩ C_t)`. -/
noncomputable def stepState (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a : Label) (t : Sector) (st : SurvivorState F) : SurvivorState F :=
  let img := (stateSet F st).image (evalGen F a)
  if t = 0 then (if none ∈ img then .inf true else .inf false)
  else .fin (Finset.univ.filter fun y : F => some y ∈ img)

@[simp] theorem stateSector_stepState (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a : Label) (t : Sector) (st : SurvivorState F) :
    stateSector F (stepState F a t st) = t := by
  rcases sector_cases t with rfl | rfl
  · dsimp [stepState]; split_ifs <;> rfl
  · simp [stepState, stateSector]

theorem stateSet_stepState (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (a : Label) (t : Sector) (st : SurvivorState F) :
    stateSet F (stepState F a t st) =
      ((stateSet F st).image (evalGen F a)).filter (fun y => pointSector F y = t) := by
  rcases sector_cases t with rfl | rfl
  · dsimp only [stepState]
    rw [if_pos rfl]
    split_ifs with h
    · ext y; cases y
      · simp only [Finset.mem_filter, pSector_none, and_true]
        exact ⟨fun _ => h, fun _ => Finset.mem_singleton_self none⟩
      · simp [stateSet]
    · ext y; cases y
      · simp only [Finset.mem_filter, pSector_none, and_true]
        exact ⟨fun hc => False.elim (Finset.notMem_empty none hc), fun hc => False.elim (h hc)⟩
      · simp [stateSet]
  · ext y
    cases y with
    | none => simp [stepState, stateSet]
    | some z => simp [stepState, stateSet]

/-- Auxiliary automaton run along a prefix of length `k ≤ d`. -/
noncomputable def runAutomatonAux (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) : ∀ k : ℕ, k ≤ d → SurvivorState F
  | 0, _ => initState F (s 0)
  | k + 1, hk =>
      stepState F (w ⟨k, hk⟩) (s ⟨k + 1, Nat.succ_lt_succ hk⟩)
        (runAutomatonAux F w s k (Nat.le_of_succ_le hk))

/-- Automaton state reached after a complete route `(w, s)`. -/
noncomputable def runAutomaton (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) : SurvivorState F :=
  runAutomatonAux F w s d le_rfl

theorem stateSector_runAutomatonAux (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    ∀ (k : ℕ) (hk : k ≤ d),
      stateSector F (runAutomatonAux F w s k hk) = s ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, _ => stateSector_initState F (s 0)
  | _ + 1, _ => stateSector_stepState F _ _ _

theorem stateSector_runAutomaton (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (w : Word d) (s : SectorPath d) :
    stateSector F (runAutomaton F w s) = s (Fin.last d) :=
  stateSector_runAutomatonAux F w s d le_rfl

private theorem stateSet_runAutomatonAux (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d) (s : SectorPath d) :
    ∀ (k : ℕ) (hk : k ≤ d),
      stateSet F (runAutomatonAux F w s k hk) =
        (Finset.univ.filter fun x : ProjectivePoint F =>
          ∀ j : Fin (d + 1), j.val ≤ k → pointSector F (evalPrefix F w j x) = s j).image
          (evalPrefixAux F w k hk)
  | 0, _ => by
      simp only [runAutomatonAux, evalPrefixAux]
      rw [stateSet_initState]
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, exists_eq_right]
      constructor
      · intro hx j hj
        have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0
        exact hx
      · intro h
        exact h 0 (Nat.zero_le 0)
  | k + 1, hk => by
      have hk' : k ≤ d := Nat.le_of_succ_le hk
      simp only [runAutomatonAux]
      rw [stateSet_stepState, stateSet_runAutomatonAux F w s k hk']
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨z, ⟨x, hx, rfl⟩, rfl⟩, hy⟩
        refine ⟨x, ?_, rfl⟩
        intro j hj
        rcases Nat.lt_or_eq_of_le hj with hlt | heq
        · exact hx j (Nat.lt_succ_iff.mp hlt)
        · have hjeq : j = ⟨k + 1, Nat.succ_lt_succ hk⟩ := Fin.ext heq
          subst hjeq
          exact hy
      · rintro ⟨x, hx, rfl⟩
        refine ⟨⟨evalPrefixAux F w k hk' x, ⟨x, ?_, rfl⟩, rfl⟩, ?_⟩
        · intro j hj
          exact hx j (Nat.le_succ_of_le hj)
        · exact hx ⟨k + 1, Nat.succ_lt_succ hk⟩ le_rfl

/-- **Proposition 6.1 (State-space bound)**: every subset of survivor states
(in particular every reachable state set) has cardinality at most `2 + 2^|F|`. -/
theorem proposition6_1_reachable_bound (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (R : Finset (SurvivorState F)) :
    R.card ≤ 2 + 2 ^ Fintype.card F := by
  calc R.card ≤ Fintype.card (SurvivorState F) := Finset.card_le_univ R
       _ = 2 + 2 ^ Fintype.card F := card_survivorState F

/-- **Proposition 6.1 (Survivor-image invariant)**: after a labelled route `(w, s)`,
the second component of the automaton state is the exact set of current images of
initial survivors. -/
theorem proposition6_1_stateSet_eq_image (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d) (s : SectorPath d) :
    stateSet F (runAutomaton F w s) =
      (Finset.univ.filter fun x : ProjectivePoint F => x ∈ Surv F w s).image
        (evalPrefix F w (Fin.last d)) := by
  rw [runAutomaton, stateSet_runAutomatonAux]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change (∀ j : Fin (d + 1), j.val ≤ d → pointSector F (evalPrefix F w j x) = s j) ↔
    ∀ k : Fin (d + 1), pointSector F (evalPrefix F w k x) = s k
  constructor
  · intro h j; exact h j (Nat.le_of_lt_succ j.isLt)
  · intro h j _; exact h j

/-- **Proposition 6.1 (Nonzero iff nonempty)**: a route `(w, s)` is nonzero if and
only if its automaton state has nonempty survivor set. -/
theorem proposition6_1_nonzero_iff (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d) (s : SectorPath d) :
    (Surv F w s).Nonempty ↔ (stateSet F (runAutomaton F w s)).Nonempty := by
  rw [proposition6_1_stateSet_eq_image, Finset.image_nonempty]
  simp [Finset.Nonempty, Set.Nonempty]

/-! ## Corollary 6.2: Matrix-power counting -/

/-- Transition matrix `M_F` on survivor states: entry `(st₁, st₂)` counts supported
transitions `(a, t)` sending `st₁` to `st₂`. -/
noncomputable def transMat (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (SurvivorState F) (SurvivorState F) ℕ :=
  fun st1 st2 =>
    (Finset.univ.filter fun p : Label × Sector =>
      ¬ (stateSector F st1 = 0 ∧ p.2 = 0) ∧ stepState F p.1 p.2 st1 = st2).card

/-- Initial-state row vector `u_F` selecting `(0, C₀)` and `(1, C₁)`. -/
noncomputable def uVec (F : Type*) [Fintype F] : SurvivorState F → ℕ :=
  fun st => if st = initState F 0 ∨ st = initState F 1 then 1 else 0

/-- All-ones column vector `𝟏`. -/
def oneVec (F : Type*) : SurvivorState F → ℕ := fun _ => 1

/-- Nonempty-survivor indicator column vector `n_F`. -/
noncomputable def nonemptyVec (F : Type*) [DecidableEq F] : SurvivorState F → ℕ :=
  fun st => if (stateSet F st).Nonempty then 1 else 0

private theorem runAutomatonAux_init (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word (d + 1)) (s : SectorPath (d + 1)) :
    ∀ (k : ℕ) (hk : k ≤ d),
      runAutomatonAux F w s k (Nat.le_succ_of_le hk) =
        runAutomatonAux F (Fin.init w) (Fin.init s) k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [runAutomatonAux]
      rw [runAutomatonAux_init F w s k (Nat.le_of_succ_le hk)]
      rfl

private theorem runAutomaton_succ (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word (d + 1)) (s : SectorPath (d + 1)) :
    runAutomaton F w s =
      stepState F (w (Fin.last d)) (s (Fin.last (d + 1)))
        (runAutomaton F (Fin.init w) (Fin.init s)) := by
  dsimp [runAutomaton, runAutomatonAux]
  rw [runAutomatonAux_init F w s d le_rfl]
  rfl

/-- Walk-counting invariant: `(u_F M_F^d)_{st}` equals the number of supported
depth-`d` routes ending in survivor state `st`. -/
theorem walk_count_eq_vecMul_pow (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (st : SurvivorState F) :
    (uVec F ᵥ* (transMat F) ^ d) st =
      ((supportedRoutes d).filter fun r => runAutomaton F r.1 r.2 = st).card := by
  induction d generalizing st with
  | zero =>
      simp only [pow_zero, Matrix.vecMul_one, uVec]
      by_cases h0 : st = initState F 0
      · subst h0
        rw [if_pos (Or.inl rfl)]
        symm
        rw [Finset.card_eq_one]
        refine ⟨(Fin.elim0, fun _ => 0), ?_⟩
        ext ⟨w, s⟩
        simp only [Finset.mem_filter, supportedRoutes, Finset.mem_univ, true_and,
          Finset.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro ⟨_, hrun⟩
          refine ⟨funext (fun i => Fin.elim0 i), funext (fun i => ?_)⟩
          rw [Fin.eq_zero i]
          have hsec := congrArg (stateSector F) hrun
          simpa [runAutomaton, runAutomatonAux] using hsec
        · rintro ⟨rfl, rfl⟩
          exact ⟨fun i => Fin.elim0 i, rfl⟩
      · by_cases h1 : st = initState F 1
        · subst h1
          rw [if_pos (Or.inr rfl)]
          symm
          rw [Finset.card_eq_one]
          refine ⟨(Fin.elim0, fun _ => 1), ?_⟩
          ext ⟨w, s⟩
          simp only [Finset.mem_filter, supportedRoutes, Finset.mem_univ, true_and,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨_, hrun⟩
            refine ⟨funext (fun i => Fin.elim0 i), funext (fun i => ?_)⟩
            rw [Fin.eq_zero i]
            have hsec := congrArg (stateSector F) hrun
            simpa [runAutomaton, runAutomatonAux] using hsec
          · rintro ⟨rfl, rfl⟩
            exact ⟨fun i => Fin.elim0 i, rfl⟩
        · rw [if_neg (by tauto)]
          symm
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro ⟨w, s⟩ _ hrun
          rcases sector_cases (s 0) with hs | hs
          · exact h0 (by simpa [runAutomaton, runAutomatonAux, hs] using hrun.symm)
          · exact h1 (by simpa [runAutomaton, runAutomatonAux, hs] using hrun.symm)
  | succ d ih =>
      rw [pow_succ, ← Matrix.vecMul_vecMul]
      change (∑ st1 : SurvivorState F, (uVec F ᵥ* (transMat F) ^ d) st1 * transMat F st1 st) = _
      have hlhs :
          ∑ st1 : SurvivorState F, (uVec F ᵥ* (transMat F) ^ d) st1 * transMat F st1 st =
          ∑ st1 : SurvivorState F,
            (((supportedRoutes d).filter fun r => runAutomaton F r.1 r.2 = st1) ×ˢ
              (Finset.univ.filter fun p : Label × Sector =>
                ¬ (stateSector F st1 = 0 ∧ p.2 = 0) ∧ stepState F p.1 p.2 st1 = st)).card := by
        refine Finset.sum_congr rfl fun st1 _ => ?_
        rw [Finset.card_product, ih st1, transMat]
      rw [hlhs, ← Finset.card_sigma]
      refine Finset.card_bij
        (fun x _ => (Fin.snoc (α := fun _ => Label) x.2.1.1 x.2.2.1,
                     Fin.snoc (α := fun _ => Sector) x.2.1.2 x.2.2.2)) ?_ ?_ ?_
      · rintro ⟨st1, ⟨⟨w, s⟩, ⟨a, t⟩⟩⟩ hx
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter, supportedRoutes] at hx ⊢
        rcases hx with ⟨⟨hs, hrun⟩, ⟨hsupp_step, hstep⟩⟩
        refine ⟨?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rintro ⟨h0, h1⟩
            have h0' : s (Fin.last d) = 0 := by simpa [Fin.snoc_castSucc] using h0
            have h1' : t = 0 := by simpa [Fin.snoc_last] using h1
            have hsec : stateSector F st1 = 0 := by
              rw [← hrun, stateSector_runAutomaton, h0']
            exact hsupp_step ⟨hsec, h1'⟩
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hs j
        · rw [runAutomaton_succ]
          have hw_init : Fin.init (Fin.snoc (α := fun _ => Label) w a) = w := by simp
          have hs_init : Fin.init (Fin.snoc (α := fun _ => Sector) s t) = s := by simp
          rw [hw_init, hs_init, Fin.snoc_last, Fin.snoc_last, hrun, hstep]
      · rintro ⟨st1, ⟨⟨w1, s1⟩, ⟨a1, t1⟩⟩⟩ hx1 ⟨st2, ⟨⟨w2, s2⟩, ⟨a2, t2⟩⟩⟩ hx2 heq
        simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_filter, supportedRoutes] at hx1 hx2
        have hw : Fin.snoc (α := fun _ => Label) w1 a1 = Fin.snoc (α := fun _ => Label) w2 a2 :=
          (Prod.mk.inj heq).1
        have hs : Fin.snoc (α := fun _ => Sector) s1 t1 = Fin.snoc (α := fun _ => Sector) s2 t2 :=
          (Prod.mk.inj heq).2
        have hw12 : w1 = w2 := by
          have := congrArg Fin.init hw; simpa using this
        have ha12 : a1 = a2 := by
          have := congrFun hw (Fin.last d); simpa using this
        have hs12 : s1 = s2 := by
          have := congrArg Fin.init hs; simpa using this
        have ht12 : t1 = t2 := by
          have := congrFun hs (Fin.last (d + 1)); simpa using this
        subst hw12; subst ha12; subst hs12; subst ht12
        have hst12 : st1 = st2 := hx1.1.2.symm.trans hx2.1.2
        subst hst12
        rfl
      · rintro ⟨w, s⟩ hr
        simp only [Finset.mem_filter, supportedRoutes, Finset.mem_univ, true_and] at hr
        let st1 := runAutomaton F (Fin.init w) (Fin.init s)
        refine ⟨⟨st1, ⟨(Fin.init w, Fin.init s), (w (Fin.last d), s (Fin.last (d + 1)))⟩⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_filter, supportedRoutes]
          refine ⟨⟨fun i => ?_, rfl⟩, ⟨?_, ?_⟩⟩
          · have hi := hr.1 i.castSucc
            rw [Fin.succ_castSucc] at hi
            exact hi
          · rintro ⟨h0, h1⟩
            have hsec : s (Fin.last d).castSucc = 0 := by
              have hst1 : stateSector F st1 = Fin.init s (Fin.last d) :=
                stateSector_runAutomaton F (Fin.init w) (Fin.init s)
              rw [h0] at hst1
              exact hst1.symm
            exact hr.1 (Fin.last d) ⟨hsec, h1⟩
          · rw [← runAutomaton_succ]
            exact hr.2
        · ext1
          · exact Fin.snoc_init_self w
          · exact Fin.snoc_init_self s

/-- **Corollary 6.2 (Candidate count)**: `u_F M_F^d 𝟏 = B_d = 3^d F_{d+3}`. -/
theorem corollary6_2_candidate_count (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) :
    uVec F ⬝ᵥ ((transMat F) ^ d *ᵥ oneVec F) = 3 ^ d * Nat.fib (d + 3) := by
  rw [Matrix.dotProduct_mulVec, ← card_supportedRoutes d]
  simp only [dotProduct, oneVec, mul_one]
  trans ∑ st : SurvivorState F,
      ((supportedRoutes d).filter fun r => runAutomaton F r.1 r.2 = st).card
  · exact Finset.sum_congr rfl fun st _ => walk_count_eq_vecMul_pow F d st
  · rw [← Finset.card_biUnion]
    · congr 1
      ext r
      simp
    · intro st1 _ st2 _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter] at hr1 hr2
      exact hne (hr1.2.symm.trans hr2.2)

/-- **Corollary 6.2 (Nonzero-route count)**: `u_F M_F^d n_F = N_d(F)`. -/
theorem corollary6_2_nonzero_count (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) :
    uVec F ⬝ᵥ ((transMat F) ^ d *ᵥ nonemptyVec F) =
      ((supportedRoutes d).filter fun r => (Surv F r.1 r.2).Nonempty).card := by
  rw [Matrix.dotProduct_mulVec]
  simp only [dotProduct, nonemptyVec]
  have hsum :
      ∑ st : SurvivorState F,
        (uVec F ᵥ* (transMat F) ^ d) st * (if (stateSet F st).Nonempty then 1 else 0) =
      ∑ st ∈ Finset.univ.filter (fun st : SurvivorState F => (stateSet F st).Nonempty),
        ((supportedRoutes d).filter fun r => runAutomaton F r.1 r.2 = st).card := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun st _ => ?_
    by_cases h : (stateSet F st).Nonempty <;>
      simp [h, walk_count_eq_vecMul_pow F d st]
  rw [hsum, ← Finset.card_biUnion]
  · congr 1
    ext r
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨st, hne, hr, rfl⟩
      exact ⟨hr, (proposition6_1_nonzero_iff F r.1 r.2).mpr hne⟩
    · rintro ⟨hr, hsurv⟩
      exact ⟨runAutomaton F r.1 r.2,
        (proposition6_1_nonzero_iff F r.1 r.2).mp hsurv, hr, rfl⟩
  · intro st1 _ st2 _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro r hr1 hr2
    simp only [Finset.mem_filter] at hr1 hr2
    exact hne (hr1.2.symm.trans hr2.2)

/-- **Corollary 6.2 (Zero-route count)**: `Z_d(F) = B_d - N_d(F)`. -/
theorem corollary6_2_zero_count (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) :
    (zeroRoutesFin F d).card =
      uVec F ⬝ᵥ ((transMat F) ^ d *ᵥ oneVec F) -
      uVec F ⬝ᵥ ((transMat F) ^ d *ᵥ nonemptyVec F) := by
  rw [corollary6_2_candidate_count, corollary6_2_nonzero_count, ← card_supportedRoutes d]
  let nz := (supportedRoutes d).filter fun r => (Surv F r.1 r.2).Nonempty
  have hdisj : Disjoint (zeroRoutesFin F d) nz := by
    rw [Finset.disjoint_left]
    intro r h0 h1
    simp only [zeroRoutesFin, nz, supportedRoutes, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0.2] at h1
    exact Set.not_nonempty_empty h1.2
  have hunion : zeroRoutesFin F d ∪ nz = supportedRoutes d := by
    ext r
    simp only [Finset.mem_union, zeroRoutesFin, nz, supportedRoutes,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hne : (Surv F r.1 r.2).Nonempty
      · exact Or.inr ⟨h, hne⟩
      · exact Or.inl ⟨h, Set.not_nonempty_iff_eq_empty.mp hne⟩
  have hsum : (zeroRoutesFin F d).card + nz.card = (supportedRoutes d).card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  exact Nat.eq_sub_of_add_eq hsum

/-! ## Section 7: Bounded-deficit complement equivalence (Paper XXII link) -/

/-- One-step all-finite survivor update `A' = a(A) ∩ F` over any field `F`. -/
def allFiniteNext (F : Type*) [Field F] [DecidableEq F] (a : Label) (A : Set F) : Set F :=
  {y | ∃ x ∈ A, evalGen F a (some x) = some y}

/-- Paper XXII defect update `Φ_{a,F}(D) = a(D ∪ {∞})  {∞}` over any field `F`. -/
def defectUpdate (F : Type*) [Field F] [DecidableEq F] (a : Label) (D : Set F) : Set F :=
  {y | ∃ p : ProjectivePoint F, (p = none ∨ ∃ x ∈ D, p = some x) ∧ evalGen F a p = some y}

/-- **Section 7 (Complement defect-update identity)**: over every field `F`
(finite fields and `ℚ`), `F  (a(A) ∩ F) = a((F  A) ∪ {∞})  {∞}`. -/
theorem section7_defect_update_eq_compl (F : Type*) [Field F] [DecidableEq F]
    (a : Label) (A : Set F) :
    (allFiniteNext F a A)ᶜ = defectUpdate F a Aᶜ := by
  ext y
  change (¬ ∃ x ∈ A, evalGen F a (some x) = some y) ↔
    ∃ p : ProjectivePoint F, (p = none ∨ ∃ x ∈ Aᶜ, p = some x) ∧ evalGen F a p = some y
  push Not
  constructor
  · intro hy
    let p := evalGen F (invLabel a) (some y)
    have hp : evalGen F a p = some y := evalGen_inv_right F a (some y)
    refine ⟨p, ?_, hp⟩
    cases hp_eq : p with
    | none => exact Or.inl rfl
    | some x =>
        right
        refine ⟨x, ?_, rfl⟩
        intro hxA
        rw [hp_eq] at hp
        exact hy x hxA hp
  · rintro ⟨p, hp_mem, hp_eval⟩ x hxA hx_eval
    have hpeq : some x = p := by
      have h1 := congrArg (evalGen F (invLabel a)) (hx_eval.trans hp_eval.symm)
      simpa [evalGen_inv_left] using h1
    rcases hp_mem with rfl | ⟨x', hx', rfl⟩
    · exact Option.some_ne_none x hpeq
    · exact hx' (Option.some.inj hpeq ▸ hxA)

end Paper21
