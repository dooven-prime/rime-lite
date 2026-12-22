import Paper4.Interp

/-!
# Paper IV v3.0 bridge, part 4: the finite P₉ census (Theorem 5.1, Corollary 5.2)

All statements here are exact finite statements about the rational arrangement P₉.
They are checked by the Lean kernel (`decide`), never by `native_decide`.
-/

namespace Paper4
open RubikSpectralCert
open Paper2 (p9dim)

/-- The P₉ table over `ℚ`: `(q, h)` for `S1 … S9`. -/
def p9Q : Fin 9 → ℚ × ℚ :=
  ![(1, 1), (5/6, 1), (5/6, 2/3), (1/2, 1), (1/3, 1), (1/2, 2/3), (2/3, 1/3), (0, 1),
    (1/3, 1/3)]

/-- The interpolation label `L_α(q, h) = α q + (1 - α) h`, over `ℚ`. -/
def LQ (α : ℚ) (i : Fin 9) : ℚ := α * (p9Q i).1 + (1 - α) * (p9Q i).2

/-- Unordered pairs of distinct sectors. -/
def pairs : Finset (Fin 9 × Fin 9) := Finset.univ.filter (fun p => p.1 < p.2)

/-- A pair is *parallel* when the two branches have equal slopes. -/
def IsParallel (p : Fin 9 × Fin 9) : Prop :=
  (p9Q p.1).1 - (p9Q p.1).2 = (p9Q p.2).1 - (p9Q p.2).2

instance (p : Fin 9 × Fin 9) : Decidable (IsParallel p) := by unfold IsParallel; infer_instance

/-- Collision parameter of a non-parallel pair: `α = (h_j - h_i) / ((q_i - h_i) - (q_j - h_j))`. -/
def alphaPair (p : Fin 9 × Fin 9) : ℚ :=
  ((p9Q p.2).2 - (p9Q p.1).2) /
    (((p9Q p.1).1 - (p9Q p.1).2) - ((p9Q p.2).1 - (p9Q p.2).2))

inductive PairClass | parallel | interior | endpoint | exterior
  deriving DecidableEq, Repr

def classify (p : Fin 9 × Fin 9) : PairClass :=
  if IsParallel p then .parallel
  else if 0 < alphaPair p ∧ alphaPair p < 1 then .interior
  else if alphaPair p = 0 ∨ alphaPair p = 1 then .endpoint
  else .exterior

def countClass (c : PairClass) : ℕ := (pairs.filter (fun p => classify p = c)).card

/-- **Theorem 5.1 (1).** The 36 unordered pairs split into 2 parallel, 10 interior,
15 endpoint and 9 exterior pairs. -/
theorem thm_5_1_pair_counts :
    pairs.card = 36 ∧ countClass .parallel = 2 ∧ countClass .interior = 10 ∧
      countClass .endpoint = 15 ∧ countClass .exterior = 9 := by
  decide +kernel

/-- The pairs listed in Appendix A, as indices (0-based). -/
def parallelPairs : List (Fin 9 × Fin 9) := [(0, 8), (1, 5)]
def interiorPairs : List ((Fin 9 × Fin 9) × ℚ) :=
  [((2, 3), 1/2), ((2, 4), 2/5), ((2, 7), 2/7), ((3, 6), 4/5), ((4, 5), 2/3),
   ((4, 6), 2/3), ((5, 6), 2/3), ((5, 7), 2/5), ((6, 7), 1/2), ((7, 8), 2/3)]

/-- The critical parameters of Theorem 5.1, together with the endpoints. -/
def criticalSet : Finset ℚ := {2/7, 2/5, 1/2, 2/3, 4/5}

/-- **Theorem 5.1 (2).** The set of interior collision parameters is exactly
`{2/7, 2/5, 1/2, 2/3, 4/5}`. -/
theorem thm_5_1_interior_critical_set :
    ((pairs.filter (fun p => classify p = .interior)).image alphaPair) = criticalSet := by
  decide +kernel

/-- Every non-parallel pair collides exactly at its `alphaPair`. -/
theorem collision_iff : ∀ p ∈ pairs, ¬ IsParallel p → ∀ α : ℚ,
    LQ α p.1 = LQ α p.2 ↔ α = alphaPair p := by
  intro p _ hnp α
  have hd : ((p9Q p.1).1 - (p9Q p.1).2) - ((p9Q p.2).1 - (p9Q p.2).2) ≠ 0 := sub_ne_zero.mpr hnp
  simp only [LQ, alphaPair]
  rw [eq_div_iff hd]
  constructor <;> intro h <;> linear_combination h

/-! ### Quotient classes -/

/-- The quotient partition of `{S1,…,S9}` at `α`, as the set of classes (each class is the
set of sectors sharing a value). -/
def quotientClasses (α : ℚ) : Finset (Finset (Fin 9)) :=
  Finset.univ.image (fun i => Finset.univ.filter (fun j => LQ α j = LQ α i))

/-- Number of distinct layers `N_P(α)`. -/
def NP (α : ℚ) : ℕ := (quotientClasses α).card

/-- Layer-count drop `Δ_P(α) = 9 - N_P(α)`. -/
def DeltaP (α : ℚ) : ℤ := 9 - NP α

/-- Pair multiplicity `m_pair(α)`: number of unordered colliding pairs. -/
def mpair (α : ℚ) : ℕ := (pairs.filter (fun p => LQ α p.1 = LQ α p.2)).card

/-- A class written with 1-based labels, converted to 0-based indices. -/
def cls (l : List ℕ) : Finset (Fin 9) :=
  (l.map (fun n => (⟨(n - 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9))).toFinset

/-- Full partition: the listed non-singleton classes plus the remaining singletons. -/
def partitionOf (l : List (List ℕ)) : Finset (Finset (Fin 9)) :=
  let big := l.map cls
  let covered := l.flatten.map (fun n => (⟨(n - 1) % 9, Nat.mod_lt _ (by decide)⟩ : Fin 9))
  big.toFinset ∪ ((Finset.univ.filter (fun i => i ∉ covered)).image (fun i => {i}))

/-- **Theorem 5.1 (3).** Quotient classes, `N_P`, `Δ_P` and `m_pair` at the seven critical
parameters (five interior, two endpoints). -/
theorem thm_5_1_critical_quotient_data :
    (quotientClasses 0 = partitionOf [[1, 2, 4, 5, 8], [3, 6], [7, 9]] ∧
      NP 0 = 3 ∧ DeltaP 0 = 6 ∧ mpair 0 = 12) ∧
    (quotientClasses (2/7) = partitionOf [[3, 8]] ∧
      NP (2/7) = 8 ∧ DeltaP (2/7) = 1 ∧ mpair (2/7) = 1) ∧
    (quotientClasses (2/5) = partitionOf [[3, 5], [6, 8]] ∧
      NP (2/5) = 7 ∧ DeltaP (2/5) = 2 ∧ mpair (2/5) = 2) ∧
    (quotientClasses (1/2) = partitionOf [[3, 4], [7, 8]] ∧
      NP (1/2) = 7 ∧ DeltaP (1/2) = 2 ∧ mpair (1/2) = 2) ∧
    (quotientClasses (2/3) = partitionOf [[5, 6, 7], [8, 9]] ∧
      NP (2/3) = 6 ∧ DeltaP (2/3) = 3 ∧ mpair (2/3) = 4) ∧
    (quotientClasses (4/5) = partitionOf [[4, 7]] ∧
      NP (4/5) = 8 ∧ DeltaP (4/5) = 1 ∧ mpair (4/5) = 1) ∧
    (quotientClasses 1 = partitionOf [[2, 3], [4, 6], [5, 9]] ∧
      NP 1 = 6 ∧ DeltaP 1 = 3 ∧ mpair 1 = 3) := by
  decide +kernel

/-- Weighted class weight. -/
def classWeight (c : Finset (Fin 9)) : ℕ := ∑ i ∈ c, p9dim i

/-- **Corollary 5.2.** Weighted quotient at `α = 2/3`: the six values and total weights. -/
theorem cor_5_2_weighted_quotient_two_thirds :
    (Finset.univ.image (LQ (2/3)) = {1, 8/9, 7/9, 2/3, 5/9, 1/3}) ∧
    (∀ v : ℚ, v ∈ ({1, 8/9, 7/9, 2/3, 5/9, 1/3} : Finset ℚ) →
      (Finset.univ.filter (fun i => LQ (2/3) i = v)).image (fun i => i.val + 1) =
        if v = 1 then {1} else if v = 8/9 then {2} else if v = 7/9 then {3}
        else if v = 2/3 then {4} else if v = 5/9 then {5, 6, 7} else {8, 9}) ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 1), p9dim i) = 20 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 8/9), p9dim i) = 2 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 7/9), p9dim i) = 39 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 2/3), p9dim i) = 26 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 5/9), p9dim i) = 106 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 1/3), p9dim i) = 35 ∧
    (∑ i ∈ Finset.univ.filter (fun i => LQ (2/3) i = 4/9), p9dim i) = 0 := by
  decide +kernel


/-- Interior collision parameters attained at a given `α` (used for the maximality statement). -/
def interiorParams : Finset ℚ :=
  (pairs.filter (fun p => classify p = .interior)).image alphaPair

/-- **Theorem 5.1 (4).** Among the interior critical parameters, `α = 2/3` uniquely maximizes
the layer-count drop `Δ_P`. -/
theorem thm_5_1_unique_interior_maximum :
    ∀ α ∈ interiorParams, α ≠ 2/3 → DeltaP α < DeltaP (2/3) := by
  decide +kernel

/-- Generic parameters have nine distinct layers: a parameter outside the critical set and
the endpoints has `N_P = 9`. Stated for the critical table values only through collisions:
if `α` is a collision parameter of some non-parallel pair and `α ∈ [0,1]`, then `α` is one of
the seven tabulated parameters. -/
theorem collision_param_mem_table : ∀ p ∈ pairs, ¬ IsParallel p →
    0 ≤ alphaPair p → alphaPair p ≤ 1 →
    alphaPair p ∈ ({0, 2/7, 2/5, 1/2, 2/3, 4/5, 1} : Finset ℚ) := by
  decide +kernel

end Paper4
