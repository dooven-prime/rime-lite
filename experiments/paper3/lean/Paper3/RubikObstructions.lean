import Paper3.Abstract
import Paper2.Interface

/-!
# Paper III v3.0 companion, part 2: the exact 228-dimensional Rubik realization

Upgrades Paper III Section 5 from the `complex128` computational certificate to exact
kernel-checked theorems on the exact QH projector family `Paper2.Q` and the 18 face-turn
matrices `RubikSpectralCert.rho`.

Sectors are 0-indexed (`0 = S1, …, 8 = S9`). Physical blocks are `cp, ep, co, eo`.
-/

namespace Paper3
open Matrix Module RubikSpectralCert Paper2
open scoped Kronecker

/-! ### The four physical-block projectors -/ 

/-- Physical block labels. -/
inductive Block | cp | ep | co | eo
  deriving DecidableEq, Repr

instance : Fintype Block :=
  ⟨{.cp, .ep, .co, .eo}, fun b => by cases b <;> decide⟩

/-- Orthogonal projector onto the physical block `b` of the 228-dimensional space. -/
noncomputable def PiB : Block → Matrix ι ι ℂ
  | .cp => blockDiag4 1 0 0 0
  | .ep => blockDiag4 0 1 0 0
  | .co => blockDiag4 0 0 1 0
  | .eo => blockDiag4 0 0 0 1

theorem PiB_blockDecomposition : BlockDecomposition PiB := by
  refine ⟨?_, ?_, ?_⟩
  · have hu : (Finset.univ : Finset Block) = {.cp, .ep, .co, .eo} := by decide
    rw [hu]
    simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
      reduceCtorEq, or_self, not_false_eq_true]
    simp only [PiB]
    rw [← blockDiag4_one (α := ℂ)]
    simp only [blockDiag4_add, add_zero, zero_add]
  · intro b; cases b <;> simp [PiB, blockDiag4_mul]
  · intro b c hbc
    cases b <;> cases c <;> simp_all [PiB, blockDiag4_mul, blockDiag4_zero]

theorem blockDiag4_blockPreserving (W : Matrix (Fin 8 × Fin 8) (Fin 8 × Fin 8) ℂ)
    (X : Matrix (Fin 12 × Fin 12) (Fin 12 × Fin 12) ℂ) (Y : Matrix (Fin 8) (Fin 8) ℂ)
    (Z : Matrix (Fin 12) (Fin 12) ℂ) : BlockPreserving PiB (blockDiag4 W X Y Z) := by
  intro b; cases b <;> simp [PiB, blockDiag4_mul]

/-- Every exact QH projector is block diagonal for the four physical blocks. -/
theorem Q_blockPreserving (s : Fin 9) : BlockPreserving PiB (Paper2.Q s) :=
  blockDiag4_blockPreserving _ _ _ _

/-- Every standard face-turn matrix is block diagonal for the four physical blocks. -/
theorem rho_blockPreserving (g : Fin 18) : BlockPreserving PiB (rho g) :=
  blockDiag4_blockPreserving _ _ _ _

/-- The nine exact QH projectors form a complete orthogonal projector family. -/
theorem rubikProjectors : OrthogonalProjectorFamily Paper2.Q where
  sum_eq_one := Paper2.Q_sum
  mul_self := Paper2.Q_mul_self
  mul_ne := fun h => Paper2.Q_mul_ne h
  isHermitian := Paper2.Q_isHermitian

/-! ### Physical-block support table -/ 

theorem PiB_mul_Q_cp (s : Fin 9) : PiB .cp * Paper2.Q s =
    blockDiag4 (Paper2.Qcp s ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ)) 0 0 0 := by
  simp [PiB, Paper2.Q, blockDiag4_mul]

theorem PiB_mul_Q_ep (s : Fin 9) : PiB .ep * Paper2.Q s =
    blockDiag4 0 (Paper2.Qep s ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ)) 0 0 := by
  simp [PiB, Paper2.Q, blockDiag4_mul]

theorem PiB_mul_Q_co (s : Fin 9) : PiB .co * Paper2.Q s =
    blockDiag4 0 0 (Paper2.Qco s) 0 := by
  simp [PiB, Paper2.Q, blockDiag4_mul]

theorem PiB_mul_Q_eo (s : Fin 9) : PiB .eo * Paper2.Q s =
    blockDiag4 0 0 0 (Paper2.Qeo s) := by
  simp [PiB, Paper2.Q, blockDiag4_mul]

private theorem kron_one_ne_zero {m k : ℕ} [NeZero k] {A : Matrix (Fin m) (Fin m) ℂ} (h : A ≠ 0) :
    A ⊗ₖ (1 : Matrix (Fin k) (Fin k) ℂ) ≠ 0 := fun h0 => h ((Paper2.kron_one_eq_zero_iff A).mp h0)

theorem PiB_cp_mul_Q_eq_zero_iff (s : Fin 9) : PiB .cp * Paper2.Q s = 0 ↔ Paper2.Qcp s = 0 := by
  rw [PiB_mul_Q_cp, Paper2.blockDiag4_eq_zero_iff]
  simp [Paper2.kron_one_eq_zero_iff]

theorem PiB_ep_mul_Q_eq_zero_iff (s : Fin 9) : PiB .ep * Paper2.Q s = 0 ↔ Paper2.Qep s = 0 := by
  rw [PiB_mul_Q_ep, Paper2.blockDiag4_eq_zero_iff]
  simp [Paper2.kron_one_eq_zero_iff]

theorem PiB_co_mul_Q_eq_zero_iff (s : Fin 9) : PiB .co * Paper2.Q s = 0 ↔ Paper2.Qco s = 0 := by
  rw [PiB_mul_Q_co, Paper2.blockDiag4_eq_zero_iff]
  simp

theorem PiB_eo_mul_Q_eq_zero_iff (s : Fin 9) : PiB .eo * Paper2.Q s = 0 ↔ Paper2.Qeo s = 0 := by
  rw [PiB_mul_Q_eo, Paper2.blockDiag4_eq_zero_iff]
  simp

/-! Component vanishing from the exact spectral masks. -/

theorem Qcp_eq_zero_iff (s : Fin 9) : Paper2.Qcp s = 0 ↔ ∀ j, Paper2.maskCp s j = 0 := by
  constructor
  · intro h j
    have h' := congrArg (fun M => Ccp * M * Bcp) h
    simp only [Paper2.Qcp, Paper2.blockProj, Matrix.mul_zero, Matrix.zero_mul] at h'
    have e : Ccp * (Bcp * diagonal (fun j => (Paper2.maskCp s j : ℂ)) * Ccp) * Bcp =
        diagonal (fun j => (Paper2.maskCp s j : ℂ)) := by
      calc Ccp * (Bcp * diagonal (fun j => (Paper2.maskCp s j : ℂ)) * Ccp) * Bcp
          = (Ccp * Bcp) * diagonal (fun j => (Paper2.maskCp s j : ℂ)) * (Ccp * Bcp) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Paper2.cp_invC', Matrix.one_mul, Matrix.mul_one]
    rw [e] at h'
    have := congrFun (congrFun h' j) j
    simpa using this
  · intro h
    simp only [Paper2.Qcp, Paper2.blockProj]
    have : (fun j => (Paper2.maskCp s j : ℂ)) = 0 := funext fun j => by simp [h j]
    rw [this]; simp

theorem Qep_eq_zero_iff (s : Fin 9) : Paper2.Qep s = 0 ↔ ∀ j, Paper2.maskEp s j = 0 := by
  constructor
  · intro h j
    have h' := congrArg (fun M => Cep * M * Bep) h
    simp only [Paper2.Qep, Paper2.blockProj, Matrix.mul_zero, Matrix.zero_mul] at h'
    have e : Cep * (Bep * diagonal (fun j => (Paper2.maskEp s j : ℂ)) * Cep) * Bep =
        diagonal (fun j => (Paper2.maskEp s j : ℂ)) := by
      calc Cep * (Bep * diagonal (fun j => (Paper2.maskEp s j : ℂ)) * Cep) * Bep
          = (Cep * Bep) * diagonal (fun j => (Paper2.maskEp s j : ℂ)) * (Cep * Bep) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Paper2.ep_invC', Matrix.one_mul, Matrix.mul_one]
    rw [e] at h'
    have := congrFun (congrFun h' j) j
    simpa using this
  · intro h
    simp only [Paper2.Qep, Paper2.blockProj]
    have : (fun j => (Paper2.maskEp s j : ℂ)) = 0 := funext fun j => by simp [h j]
    rw [this]; simp

theorem Qeo_eq_zero_iff (s : Fin 9) : Paper2.Qeo s = 0 ↔ ∀ j, Paper2.maskEo s j = 0 := by
  constructor
  · intro h j
    have h' := congrArg (fun M => Ceo * M * Beo) h
    simp only [Paper2.Qeo, Paper2.blockProj, Matrix.mul_zero, Matrix.zero_mul] at h'
    have e : Ceo * (Beo * diagonal (fun j => (Paper2.maskEo s j : ℂ)) * Ceo) * Beo =
        diagonal (fun j => (Paper2.maskEo s j : ℂ)) := by
      calc Ceo * (Beo * diagonal (fun j => (Paper2.maskEo s j : ℂ)) * Ceo) * Beo
          = (Ceo * Beo) * diagonal (fun j => (Paper2.maskEo s j : ℂ)) * (Ceo * Beo) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Paper2.eo_invC', Matrix.one_mul, Matrix.mul_one]
    rw [e] at h'
    have := congrFun (congrFun h' j) j
    simpa using this
  · intro h
    simp only [Paper2.Qeo, Paper2.blockProj]
    have : (fun j => (Paper2.maskEo s j : ℂ)) = 0 := funext fun j => by simp [h j]
    rw [this]; simp

theorem Qco_eq_zero_iff (s : Fin 9) : Paper2.Qco s = 0 ↔ ∀ j, Paper2.maskCo s j = 0 := by
  constructor
  · intro h j
    have h' := congrArg (fun M => Cco * M * Bco) h
    simp only [Paper2.Qco, Paper2.blockProj, Matrix.mul_zero, Matrix.zero_mul] at h'
    have e : Cco * (Bco * diagonal (fun j => toC (Paper2.maskCo s j)) * Cco) * Bco =
        diagonal (fun j => toC (Paper2.maskCo s j)) := by
      calc Cco * (Bco * diagonal (fun j => toC (Paper2.maskCo s j)) * Cco) * Bco
          = (Cco * Bco) * diagonal (fun j => toC (Paper2.maskCo s j)) * (Cco * Bco) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [Paper2.co_invC', Matrix.one_mul, Matrix.mul_one]
    rw [e] at h'
    have := congrFun (congrFun h' j) j
    simp only [diagonal_apply_eq, Matrix.zero_apply] at this
    exact Paper2.toC_injective (by simpa using this)
  · intro h
    simp only [Paper2.Qco, Paper2.blockProj]
    have : (fun j => toC (Paper2.maskCo s j)) = 0 := funext fun j => by simp [h j]
    rw [this]; simp

/-- Decidable block-occupancy predicates from the exact masks. -/
def occB : Block → Fin 9 → Bool
  | .cp, s => (List.finRange 8).any fun j => decide (Paper2.maskCp s j ≠ 0)
  | .ep, s => (List.finRange 12).any fun j => decide (Paper2.maskEp s j ≠ 0)
  | .co, s => (List.finRange 8).any fun j => decide (Paper2.maskCo s j ≠ 0)
  | .eo, s => (List.finRange 12).any fun j => decide (Paper2.maskEo s j ≠ 0)

theorem blockSupported_iff (b : Block) (s : Fin 9) :
    BlockSupported PiB (Paper2.Q s) b ↔ occB b s = true := by
  unfold BlockSupported
  cases b
  · rw [ne_eq, PiB_cp_mul_Q_eq_zero_iff, Qcp_eq_zero_iff]
    simp only [occB, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · rw [ne_eq, PiB_ep_mul_Q_eq_zero_iff, Qep_eq_zero_iff]
    simp only [occB, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · rw [ne_eq, PiB_co_mul_Q_eq_zero_iff, Qco_eq_zero_iff]
    simp only [occB, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl
  · rw [ne_eq, PiB_eo_mul_Q_eq_zero_iff, Qeo_eq_zero_iff]
    simp only [occB, List.any_eq_true, List.mem_finRange, true_and, decide_eq_true_eq]
    push Not; rfl

/-- The exact physical-block support `BlockSupp(Q_s)` as a finite set. -/
noncomputable def blockSupp (s : Fin 9) : Finset Block :=
  Finset.univ.filter fun b => occB b s = true

theorem mem_blockSupp_iff (b : Block) (s : Fin 9) :
    b ∈ blockSupp s ↔ PiB b * Paper2.Q s ≠ 0 := by
  simp [blockSupp, ← blockSupported_iff, BlockSupported]

/-- **Exact physical-block support table** of `S1, …, S9` (Paper II v3.0 sector table;
Paper III Section 5): `S1: cp+ep`, `S2: eo`, `S3: ep+eo`, `S4: ep+co`, `S5: eo`,
`S6: ep+eo`, `S7: cp+ep+co+eo`, `S8: cp`, `S9: cp+co`. -/
theorem exact_blockSupp_table :
    blockSupp 0 = {.cp, .ep} ∧
    blockSupp 1 = {.eo} ∧
    blockSupp 2 = {.ep, .eo} ∧
    blockSupp 3 = {.ep, .co} ∧
    blockSupp 4 = {.eo} ∧
    blockSupp 5 = {.ep, .eo} ∧
    blockSupp 6 = {.cp, .ep, .co, .eo} ∧
    blockSupp 7 = {.cp} ∧
    blockSupp 8 = {.cp, .co} := by
  decide +kernel


/-! ### The exact ten-edge direct support graph (no threshold) -/

/-- Off-diagonal direct support edge `s → t` (Definition 2.1 restricted to `s ≠ t`). -/
def SupportEdge (s t : Fin 9) : Prop :=
  s ≠ t ∧ ∃ g : Fin 18, Paper2.Q t * rho g * Paper2.Q s ≠ 0

theorem supportEdge_iff_directEdge (s t : Fin 9) : SupportEdge s t ↔ Paper2.DirectEdge s t :=
  Iff.rfl

/-- **Exact ten-edge direct support graph** of Paper III Section 5, with no numerical threshold:
among the 36 unordered pairs, the off-diagonal direct edges are exactly
`S2--S5, S2--S6, S3--S6, S3--S7, S4--S6, S4--S9, S5--S6, S6--S7, S7--S9, S8--S9`. -/
theorem exact_10_edge_support_graph :
    Paper2.unorderedPairs.card = 36 ∧ Paper2.canonicalEdges.card = 10 ∧
    (∀ p ∈ Paper2.unorderedPairs, SupportEdge p.1 p.2 ↔ p ∈ Paper2.canonicalEdges) :=
  Paper2.exact_10_edge_direct_graph

theorem supportEdge_symm (s t : Fin 9) : SupportEdge s t ↔ SupportEdge t s :=
  Paper2.directEdge_symm s t

/-- Boolean form of the undirected support adjacency. -/
def adjB (s t : Fin 9) : Bool := Paper2.anyBlockEdge s t

theorem adjB_iff (s t : Fin 9) : adjB s t = true ↔ SupportEdge s t :=
  (Paper2.directEdge_iff_anyBlockEdge s t).symm

/-- Canonical-edge form of `adjB`. Paper II already reduced the four block-edge
tables to this boolean. Census proofs decide this form, so the kernel does not
re-expand `anyBlockEdge` through the conjugacy sums. -/
def adjCanon (s t : Fin 9) : Bool :=
  Paper2.isCanonicalEdge s t || Paper2.isCanonicalEdge t s

theorem adjB_eq_adjCanon (s t : Fin 9) : adjB s t = adjCanon s t :=
  Paper2.anyBlockEdge_symm_canonical s t

/-! ### Disjoint block support, decidably -/ 

def disjointB (s t : Fin 9) : Bool :=
  (List.finRange 4).all fun k =>
    let b := ([Block.cp, .ep, .co, .eo] : List Block).getD k .cp
    !(occB b s && occB b t)

theorem disjointB_iff (s t : Fin 9) :
    disjointB s t = true ↔ DisjointBlockSupport PiB (Paper2.Q s) (Paper2.Q t) := by
  unfold DisjointBlockSupport disjointB
  simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.not_eq_true', Bool.and_eq_false_iff]
  constructor
  · intro h b
    have hb := h (match b with | .cp => 0 | .ep => 1 | .co => 2 | .eo => 3)
    have key : ∀ b : Block, occB b s = false ∨ occB b t = false →
        PiB b * Paper2.Q s = 0 ∨ PiB b * Paper2.Q t = 0 := by
      intro b hb
      rcases hb with h1 | h1
      · left
        by_contra hne
        have := (blockSupported_iff b s).mp hne
        rw [h1] at this; cases this
      · right
        by_contra hne
        have := (blockSupported_iff b t).mp hne
        rw [h1] at this; cases this
    apply key
    cases b <;> simpa using hb
  · intro h k
    have key : ∀ b : Block, PiB b * Paper2.Q s = 0 ∨ PiB b * Paper2.Q t = 0 →
        occB b s = false ∨ occB b t = false := by
      intro b hb
      rcases hb with h1 | h1
      · left
        by_contra hne
        exact (blockSupported_iff b s).mpr (by simpa using hne) h1
      · right
        by_contra hne
        exact (blockSupported_iff b t).mpr (by simpa using hne) h1
    fin_cases k
    · simpa using key .cp (h .cp)
    · simpa using key .ep (h .ep)
    · simpa using key .co (h .co)
    · simpa using key .eo (h .eo)

/-- Boolean census predicate: unordered pair `(s, t)`, `s < t`, with disjoint block support and a
two-step support path `s → k → t` through some intermediate `k`. -/
def graphOnlyPairB (s t : Fin 9) : Bool :=
  decide (s < t) && disjointB s t && (List.finRange 9).any fun k => adjB s k && adjB k t

/-- The canonical five pairs `(S2,S4), (S3,S9), (S4,S5), (S4,S8), (S6,S9)` (0-indexed). -/
def isCanonicalFive (s t : Fin 9) : Bool :=
  (s == 1 && t == 3) || (s == 2 && t == 8) || (s == 3 && t == 4) || (s == 3 && t == 7) ||
  (s == 5 && t == 8)

/-- **Exhaustive classification.** Among all unordered sector pairs, the pairs with disjoint
physical-block support that are joined by a two-step support path are exactly the canonical five. -/
theorem graphOnlyPairB_eq_canonicalFive : ∀ s t : Fin 9, graphOnlyPairB s t = isCanonicalFive s t := by
  intro s t
  unfold graphOnlyPairB
  simp only [adjB_eq_adjCanon]
  revert s t
  decide +kernel

/-- All sector pairs with disjoint physical-block support (unordered), for the record. -/
theorem disjoint_pairs_census : ∀ s t : Fin 9, s < t →
    (disjointB s t = true ↔
      ((s == 0 && t == 1) || (s == 0 && t == 4) || (s == 1 && t == 3) || (s == 1 && t == 7) ||
       (s == 1 && t == 8) || (s == 2 && t == 7) || (s == 2 && t == 8) || (s == 3 && t == 4) ||
       (s == 3 && t == 7) || (s == 4 && t == 7) || (s == 4 && t == 8) || (s == 5 && t == 7) ||
       (s == 5 && t == 8))) := by
  decide +kernel

/-- The six unoriented two-step routes, with the smaller endpoint listed first. The pair `S6--S9`
occurs twice, through `S4` and through `S7`; every other distance-two pair occurs once. -/
def canonicalSixRoutes : List (Fin 9 × Fin 9 × Fin 9) :=
  [(1, 5, 3), (2, 6, 8), (3, 5, 4), (3, 8, 7), (5, 3, 8), (5, 6, 8)]

/-- A disjoint-endpoint two-step support route, oriented from `s` through `k` to `t`. -/
def disjointTwoStepRouteB (s k t : Fin 9) : Bool :=
  disjointB s t && adjB s k && adjB k t

/-- The six-route list is exhaustive among endpoint-ordered block-disjoint two-step routes. -/
theorem canonicalSixRoutes_spec :
    ∀ s k t : Fin 9, s < t →
      (disjointTwoStepRouteB s k t = true ↔ (s, k, t) ∈ canonicalSixRoutes) := by
  intro s k t hst
  unfold disjointTwoStepRouteB
  simp only [adjB_eq_adjCanon]
  revert hst
  revert t
  revert k
  revert s
  decide +kernel

theorem canonicalSixRoutes_length : canonicalSixRoutes.length = 6 := by
  decide

/-- All ordered triples `(source, intermediate, target)` with disjoint endpoints and both support
edges present. The graph is undirected, so this counts both orientations of each of the six
unoriented routes. -/
def directedDisjointTwoStepRoutes : Finset (Fin 9 × Fin 9 × Fin 9) :=
  Finset.univ.filter fun route =>
    disjointB route.1 route.2.2 = true ∧
    adjB route.1 route.2.1 = true ∧
    adjB route.2.1 route.2.2 = true

theorem directedDisjointTwoStepRoutes_card : directedDisjointTwoStepRoutes.card = 12 := by
  have hset :
      directedDisjointTwoStepRoutes =
        Finset.univ.filter (fun route : Fin 9 × Fin 9 × Fin 9 =>
          disjointB route.1 route.2.2 = true ∧
          adjCanon route.1 route.2.1 = true ∧
          adjCanon route.2.1 route.2.2 = true) := by
    ext route
    simp only [directedDisjointTwoStepRoutes, Finset.mem_filter, Finset.mem_univ, true_and,
      adjB_eq_adjCanon]
  rw [hset]
  decide +kernel


/-! ### The five canonical graph-only pairs -/ 

/-- A canonical five-pair datum `(j, k, i)`: source `j`, intermediate `k`, target `i`. -/
def canonicalFive : List (Fin 9 × Fin 9 × Fin 9) :=
  [(1, 5, 3), (2, 6, 8), (3, 5, 4), (3, 8, 7), (5, 6, 8)]

theorem supportEdge_of_adjB {s t : Fin 9} (h : adjB s t = true) : SupportEdge s t :=
  (adjB_iff s t).mp h

/-- Direct endpoint edges are absent for disjoint-block endpoints (length-one obstruction). -/
theorem direct_vanishing_of_disjoint {s t : Fin 9}
    (h : DisjointBlockSupport PiB (Paper2.Q t) (Paper2.Q s)) (g : Fin 18) :
    Paper2.Q t * rho g * Paper2.Q s = 0 :=
  direct_block_obstruction PiB_blockDecomposition (Q_blockPreserving t) (Q_blockPreserving s)
    (rho_blockPreserving g) h

/-- **Exact all-length vanishing** between disjoint-block endpoints, for arbitrary finite sequences
of face turns and intermediate sectors. -/
theorem all_length_vanishing_of_disjoint {s t : Fin 9}
    (h : DisjointBlockSupport PiB (Paper2.Q t) (Paper2.Q s))
    (g0 : Fin 18) (steps : List (Step ι))
    (hsteps : ∀ st ∈ steps, (∃ g : Fin 18, st.1 = rho g) ∧ ∃ k : Fin 9, st.2 = Paper2.Q k) :
    routedComposition (Paper2.Q t) (Paper2.Q s) (rho g0) steps = 0 := by
  apply all_length_block_obstruction PiB_blockDecomposition (Q_blockPreserving t)
    (Q_blockPreserving s) (rho_blockPreserving g0) _ h
  intro st hst
  obtain ⟨⟨g, hg⟩, k, hk⟩ := hsteps st hst
  rw [hg, hk]
  exact ⟨rho_blockPreserving g, Q_blockPreserving k⟩

/-- All-length vanishing, list-of-indices form: for any list of `(generator, sector)` pairs. -/
noncomputable def stepsOf (l : List (Fin 18 × Fin 9)) : List (Step ι) :=
  l.map fun p => (rho p.1, Paper2.Q p.2)

theorem all_length_vanishing_indexed {s t : Fin 9}
    (h : DisjointBlockSupport PiB (Paper2.Q t) (Paper2.Q s))
    (g0 : Fin 18) (l : List (Fin 18 × Fin 9)) :
    routedComposition (Paper2.Q t) (Paper2.Q s) (rho g0) (stepsOf l) = 0 := by
  apply all_length_vanishing_of_disjoint h
  intro st hst
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp hst
  exact ⟨⟨p.1, rfl⟩, ⟨p.2, rfl⟩⟩

/-- Disjointness for the five canonical endpoint pairs, in both orders. -/
theorem canonicalFive_disjoint :
    DisjointBlockSupport PiB (Paper2.Q 3) (Paper2.Q 1) ∧
    DisjointBlockSupport PiB (Paper2.Q 8) (Paper2.Q 2) ∧
    DisjointBlockSupport PiB (Paper2.Q 4) (Paper2.Q 3) ∧
    DisjointBlockSupport PiB (Paper2.Q 7) (Paper2.Q 3) ∧
    DisjointBlockSupport PiB (Paper2.Q 8) (Paper2.Q 5) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [← disjointB_iff] <;> decide +kernel

/-- Both orientations: the reverse endpoint order is disjoint as well. -/
theorem disjointBlockSupport_symm {Qi Qj : Matrix ι ι ℂ} (h : DisjointBlockSupport PiB Qi Qj) :
    DisjointBlockSupport PiB Qj Qi := fun b => (h b).symm

/-- **Canonical five, graph side.** For each canonical triple `(j, k, i)`:
endpoints have disjoint block support; the direct endpoint edge is absent;
and both adjacent edges `j → k`, `k → i` are present. -/
theorem canonicalFive_graph_data :
    ∀ t ∈ canonicalFive,
      DisjointBlockSupport PiB (Paper2.Q t.2.2) (Paper2.Q t.1) ∧
      (∀ g : Fin 18, Paper2.Q t.2.2 * rho g * Paper2.Q t.1 = 0) ∧
      SupportEdge t.1 t.2.1 ∧ SupportEdge t.2.1 t.2.2 := by
  intro t ht
  have hd : DisjointBlockSupport PiB (Paper2.Q t.2.2) (Paper2.Q t.1) := by
    rw [← disjointB_iff]
    revert ht; revert t; decide +kernel
  refine ⟨hd, fun g => direct_vanishing_of_disjoint hd g, ?_, ?_⟩
  · apply supportEdge_of_adjB
    have hb : ∀ t ∈ canonicalFive, adjCanon t.1 t.2.1 = true := by decide +kernel
    have hcanon := hb t ht
    rwa [← adjB_eq_adjCanon] at hcanon
  · apply supportEdge_of_adjB
    have hb : ∀ t ∈ canonicalFive, adjCanon t.2.1 t.2.2 = true := by decide +kernel
    have hcanon := hb t ht
    rwa [← adjB_eq_adjCanon] at hcanon

/-- Both adjacent edges are strictly nonzero, with explicit generator witnesses. -/
theorem canonicalFive_adjacent_edges_nonzero :
    ∀ t ∈ canonicalFive,
      (∃ g1 : Fin 18, Paper2.Q t.2.1 * rho g1 * Paper2.Q t.1 ≠ 0) ∧
      (∃ g2 : Fin 18, Paper2.Q t.2.2 * rho g2 * Paper2.Q t.2.1 ≠ 0) := by
  intro t ht
  obtain ⟨_, _, h1, h2⟩ := canonicalFive_graph_data t ht
  exact ⟨h1.2, h2.2⟩

/-- **Proposition 5.1, exact form (two-step).** For each canonical triple `(j, k, i)` and all
`18²` ordered generator pairs, `Q_i ρ(g₂) Q_k ρ(g₁) Q_j = 0` exactly. -/
theorem canonicalFive_two_step_vanishing :
    ∀ t ∈ canonicalFive, ∀ g1 g2 : Fin 18,
      Paper2.Q t.2.2 * rho g2 * Paper2.Q t.2.1 * rho g1 * Paper2.Q t.1 = 0 := by
  intro t ht g1 g2
  obtain ⟨hd, _, _, _⟩ := canonicalFive_graph_data t ht
  exact two_step_block_obstruction PiB_blockDecomposition (Q_blockPreserving _)
    (Q_blockPreserving _) (Q_blockPreserving _) (rho_blockPreserving _) (rho_blockPreserving _) hd

/-- **Exact all-length vanishing for the canonical five.** For each canonical endpoint pair and
every finite routed sequence of face turns and sector projectors, the projected composition is
exactly zero. -/
theorem canonicalFive_all_length_vanishing :
    ∀ t ∈ canonicalFive, ∀ (g0 : Fin 18) (l : List (Fin 18 × Fin 9)),
      routedComposition (Paper2.Q t.2.2) (Paper2.Q t.1) (rho g0) (stepsOf l) = 0 := by
  intro t ht g0 l
  obtain ⟨hd, _, _, _⟩ := canonicalFive_graph_data t ht
  exact all_length_vanishing_indexed hd g0 l

/-- Each canonical triple is a path-level obstruction (Definition 3.5), and the same holds with
source and target exchanged. -/
theorem canonicalFive_pathObstruction :
    ∀ t ∈ canonicalFive,
      PathObstruction rho Paper2.Q t.1 t.2.1 t.2.2 ∧
      PathObstruction rho Paper2.Q t.2.2 t.2.1 t.1 := by
  intro t ht
  obtain ⟨hd, _, h1, h2⟩ := canonicalFive_graph_data t ht
  have hz := canonicalFive_two_step_vanishing t ht
  refine ⟨⟨⟨h1.2, h2.2⟩, hz⟩, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · obtain ⟨g, hg⟩ := h2.2
    refine ⟨inverseMoveIndex g, ?_⟩
    intro h0
    apply hg
    have h1' := congrArg Matrix.conjTranspose h0
    simp only [conjTranspose_zero, conjTranspose_mul, (Paper2.Q_isHermitian _).eq,
      rho_conjTranspose, inverseMoveIndex_involutive, Matrix.mul_assoc] at h1'
    simpa only [Matrix.mul_assoc] using h1'
  · obtain ⟨g, hg⟩ := h1.2
    refine ⟨inverseMoveIndex g, ?_⟩
    intro h0
    apply hg
    have h1' := congrArg Matrix.conjTranspose h0
    simp only [conjTranspose_zero, conjTranspose_mul, (Paper2.Q_isHermitian _).eq,
      rho_conjTranspose, inverseMoveIndex_involutive, Matrix.mul_assoc] at h1'
    simpa only [Matrix.mul_assoc] using h1'
  · intro g1 g2
    have hd' := disjointBlockSupport_symm hd
    exact two_step_block_obstruction PiB_blockDecomposition (Q_blockPreserving _)
      (Q_blockPreserving _) (Q_blockPreserving _) (rho_blockPreserving _) (rho_blockPreserving _) hd'

/-- **Classification theorem (path level).** For `s < t`, the unordered pair `{S_{s+1}, S_{t+1}}`
has disjoint physical-block support and lies in the square of the support graph
(`∃ k, s → k → t`) if and only if it is one of the canonical five. -/
theorem graph_only_pairs_classification (s t : Fin 9) (hst : s < t) :
    (DisjointBlockSupport PiB (Paper2.Q s) (Paper2.Q t) ∧
      ∃ k : Fin 9, SupportEdge s k ∧ SupportEdge k t) ↔ isCanonicalFive s t = true := by
  rw [← graphOnlyPairB_eq_canonicalFive]
  unfold graphOnlyPairB
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_finRange, true_and,
    adjB_iff, disjointB_iff]
  simp [hst]


/-- **Proposition 5.1, intermediate-independent form.** For each canonical endpoint pair `(j, i)`,
*every* intermediate sector `k` (not only the listed one) and all generator pairs give an exactly
vanishing projected two-step composition. In particular this covers the second intermediate `S4`
of the pair `S6--S9` (`S6 → S4 → S9`). -/
theorem canonicalFive_two_step_vanishing_any_intermediate :
    ∀ t ∈ canonicalFive, ∀ (k : Fin 9) (g1 g2 : Fin 18),
      Paper2.Q t.2.2 * rho g2 * Paper2.Q k * rho g1 * Paper2.Q t.1 = 0 := by
  intro t ht k g1 g2
  obtain ⟨hd, _, _, _⟩ := canonicalFive_graph_data t ht
  exact two_step_block_obstruction PiB_blockDecomposition (Q_blockPreserving _)
    (Q_blockPreserving _) (Q_blockPreserving _) (rho_blockPreserving _) (rho_blockPreserving _) hd

/-- The pair `S6--S9` has exactly two intermediates in the support graph, `S4` and `S7`. -/
theorem S6_S9_intermediates : ∀ k : Fin 9, (adjB 5 k && adjB k 8) = true ↔ (k = 3 ∨ k = 6) := by
  intro k
  simp only [adjB_eq_adjCanon]
  revert k
  decide +kernel

/-- Every canonical pair is a path-level obstruction through every intermediate that realizes a
two-step support path. -/
theorem canonicalFive_pathObstruction_any_intermediate :
    ∀ t ∈ canonicalFive, ∀ k : Fin 9, SupportEdge t.1 k → SupportEdge k t.2.2 →
      PathObstruction rho Paper2.Q t.1 k t.2.2 := by
  intro t ht k h1 h2
  exact ⟨⟨h1.2, h2.2⟩, fun g1 g2 =>
    canonicalFive_two_step_vanishing_any_intermediate t ht k g1 g2⟩

end Paper3
