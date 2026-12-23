import TransportCoarseGraining.RubikWeights

/-!
# Rubik Collision-Hiding Theorem, Exact Noncommutative Energy `T(α)`, `α_min = 72/115`,
and 6-Layer Coarse-Graining at `α = 2/3`

Combining the general theorems of `TransportCoarseGraining.Abstract` with the certified
9×9 rational Rubik transport matrix `W` from `TransportCoarseGraining.RubikWeights`, we prove:

1. **Exact Quadratic Energy:** For `A(α) = α QT + (1 - α) HT`,
     `T(α) = ∑_{g ∈ S} ‖[A(α), ρ(g)]‖_F² = (1150 / 3) α² - 480 α + 200`.
2. **Unique Global Minimizer & Strict Separation from `α = 2/3`:**
     `α_min = 72 / 115 ∈ (0, 1)`, `T(72 / 115) = 1144 / 23`, while
     `T(2 / 3) = 1360 / 27` (`T(2 / 3) - T(72 / 115) = 392 / 621 > 0`).
3. **Unique Internal Edge-Hiding Collision:**
     For `α ∈ (0, 1)`, there exists a direct transport edge `i < j` (`W_{ij} > 0`) with
     `λ_i(α) = λ_j(α)` **if and only if** `α = 2 / 3`. At `α = 2 / 3`, the hidden edges are
     precisely `S5--S6` (`8`), `S6--S7` (`156`), and `S8--S9` (`96`), with undirected sum `260`.
4. **Exact 6-Layer Coarse-Graining at `α = 2/3`:**
     Exact 6×6 coarse transport matrix `W^(6)_{C, D} = ∑_{g ∈ S} ‖P_D ρ(g) P_C‖_F²`,
     showing how the 10 fine edges collapse onto 5 coarse inter-layer edges plus 3 internalized
     diagonal edges in layers `λ = 5/9` and `λ = 1/3`.
-/

namespace TransportCoarseGraining
open Matrix RubikSpectralCert Paper2
open scoped BigOperators

/-! ### Affine spectral branches and the interpolated operator `A(α)` -/

noncomputable def rubikQ (i : Fin 9) : ℝ := (p9QInt i : ℝ) / 6
noncomputable def rubikH (i : Fin 9) : ℝ := (p9HInt i : ℝ) / 3
noncomputable def rubikLam (α : ℝ) (i : Fin 9) : ℝ := affineBranch rubikQ rubikH α i

/-- Interpolated averaging operator `A(α) = α QT + (1 - α) HT`. -/
noncomputable def rubikA (α : ℝ) : Matrix ι ι ℂ :=
  (α : ℂ) • QT + ((1 - α : ℝ) : ℂ) • HT

/-- Total noncommutative energy `T(α) = ∑_{g ∈ S} ‖[A(α), ρ(g)]‖_F²`. -/
noncomputable def rubikT (α : ℝ) : ℝ :=
  ∑ g : Fin 18, frobSq (rubikA α * rho g - rho g * rubikA α)

private theorem QT_eq_spectralOp :
    QT = OrthogonalProjectorFamily.spectralOp Paper2.Q rubikQ := by
  calc QT = QT * (1 : Matrix ι ι ℂ) := (Matrix.mul_one QT).symm
    _ = QT * ∑ i : Fin 9, Paper2.Q i := by rw [Paper2.Q_sum]
    _ = ∑ i : Fin 9, QT * Paper2.Q i := Matrix.mul_sum _ _ _
    _ = ∑ i : Fin 9, (p9 i).1 • Paper2.Q i := by
          refine Finset.sum_congr rfl fun i _ => Paper2.QT_mul_Q i
    _ = OrthogonalProjectorFamily.spectralOp Paper2.Q rubikQ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Paper2.p9_fst_eq]
          congr 1
          simp only [rubikQ]
          push_cast
          ring

private theorem HT_eq_spectralOp :
    HT = OrthogonalProjectorFamily.spectralOp Paper2.Q rubikH := by
  calc HT = HT * (1 : Matrix ι ι ℂ) := (Matrix.mul_one HT).symm
    _ = HT * ∑ i : Fin 9, Paper2.Q i := by rw [Paper2.Q_sum]
    _ = ∑ i : Fin 9, HT * Paper2.Q i := Matrix.mul_sum _ _ _
    _ = ∑ i : Fin 9, (p9 i).2 • Paper2.Q i := by
          refine Finset.sum_congr rfl fun i _ => Paper2.HT_mul_Q i
    _ = OrthogonalProjectorFamily.spectralOp Paper2.Q rubikH := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Paper2.p9_snd_eq]
          congr 1
          simp only [rubikH]
          push_cast
          ring

theorem rubikA_eq_spectralOp (α : ℝ) :
    rubikA α = OrthogonalProjectorFamily.spectralOp Paper2.Q (rubikLam α) := by
  rw [rubikA, QT_eq_spectralOp, HT_eq_spectralOp,
    OrthogonalProjectorFamily.spectralOp, OrthogonalProjectorFamily.spectralOp,
    OrthogonalProjectorFamily.spectralOp, Finset.smul_sum, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul, smul_smul, ← add_smul]
  congr 1
  simp only [rubikLam, affineBranch]
  push_cast
  ring

theorem rubikT_eq_energyT (α : ℝ) :
    rubikT α = energyT W rubikQ rubikH α := by
  simp only [rubikT, rubikA_eq_spectralOp]
  simp_rw [rubikProjectors.frobSq_commutator_spectralOp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.mul_sum]
  simp only [W, rubikLam, mul_comm]

/-! ### Exact quadratic coefficients and unique minimizer `α_min = 72/115` -/

private theorem rubik_quadA_int :
    ∑ i : Fin 9, ∑ j : Fin 9,
      exactW3 i j * ((p9QInt i - 2 * p9HInt i) - (p9QInt j - 2 * p9HInt j)) ^ 2 = 41400 := by
  decide

private theorem rubik_quadB_int :
    ∑ i : Fin 9, ∑ j : Fin 9,
      exactW3 i j * ((p9QInt i - 2 * p9HInt i) - (p9QInt j - 2 * p9HInt j)) *
        (p9HInt i - p9HInt j) = -12960 := by
  decide

private theorem rubik_quadC_int :
    ∑ i : Fin 9, ∑ j : Fin 9,
      exactW3 i j * (p9HInt i - p9HInt j) ^ 2 = 5400 := by
  decide

theorem rubik_quadA : quadA W rubikQ rubikH = 1150 / 3 := by
  have hcast : (∑ i : Fin 9, ∑ j : Fin 9,
      (exactW3 i j : ℝ) * (((p9QInt i : ℝ) - 2 * (p9HInt i : ℝ)) -
        ((p9QInt j : ℝ) - 2 * (p9HInt j : ℝ))) ^ 2) = 41400 := by
    exact_mod_cast rubik_quadA_int
  have hrel : quadA W rubikQ rubikH =
      (∑ i : Fin 9, ∑ j : Fin 9,
        (exactW3 i j : ℝ) * (((p9QInt i : ℝ) - 2 * (p9HInt i : ℝ)) -
          ((p9QInt j : ℝ) - 2 * (p9HInt j : ℝ))) ^ 2) / 108 := by
    simp only [quadA, W_eq_exact, exactW, rubikQ, rubikH, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrel, hcast]
  norm_num

theorem rubik_quadB : quadB W rubikQ rubikH = -240 := by
  have hcast : (∑ i : Fin 9, ∑ j : Fin 9,
      (exactW3 i j : ℝ) * (((p9QInt i : ℝ) - 2 * (p9HInt i : ℝ)) -
        ((p9QInt j : ℝ) - 2 * (p9HInt j : ℝ))) *
        ((p9HInt i : ℝ) - (p9HInt j : ℝ))) = -12960 := by
    exact_mod_cast rubik_quadB_int
  have hrel : quadB W rubikQ rubikH =
      (∑ i : Fin 9, ∑ j : Fin 9,
        (exactW3 i j : ℝ) * (((p9QInt i : ℝ) - 2 * (p9HInt i : ℝ)) -
          ((p9QInt j : ℝ) - 2 * (p9HInt j : ℝ))) *
          ((p9HInt i : ℝ) - (p9HInt j : ℝ))) / 54 := by
    simp only [quadB, W_eq_exact, exactW, rubikQ, rubikH, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrel, hcast]
  norm_num

theorem rubik_quadC : quadC W rubikH = 200 := by
  have hcast : (∑ i : Fin 9, ∑ j : Fin 9,
      (exactW3 i j : ℝ) * ((p9HInt i : ℝ) - (p9HInt j : ℝ)) ^ 2) = 5400 := by
    exact_mod_cast rubik_quadC_int
  have hrel : quadC W rubikH =
      (∑ i : Fin 9, ∑ j : Fin 9,
        (exactW3 i j : ℝ) * ((p9HInt i : ℝ) - (p9HInt j : ℝ)) ^ 2) / 27 := by
    simp only [quadC, W_eq_exact, exactW, rubikH, Rat.cast_div, Rat.cast_intCast,
      Rat.cast_ofNat, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hrel, hcast]
  norm_num

/-- **Exact Quadratic Formula for Total Noncommutative Energy:**
`T(α) = (1150 / 3) α² - 480 α + 200`. -/
theorem rubikT_eq (α : ℝ) :
    rubikT α = (1150 / 3 : ℝ) * α ^ 2 - 480 * α + 200 := by
  rw [rubikT_eq_energyT, energyT_eq_quad, rubik_quadA, rubik_quadB, rubik_quadC]
  ring

/-- **Exact Unique Global Minimizer (`α_min = 72/115`):** -/
theorem rubikT_unique_min :
    (0 : ℝ) < 72 / 115 ∧ (72 / 115 : ℝ) < 1 ∧
    rubikT (72 / 115) = 1144 / 23 ∧
    ∀ α : ℝ, rubikT (72 / 115) ≤ rubikT α ∧ (rubikT α = rubikT (72 / 115) ↔ α = 72 / 115) := by
  refine ⟨by norm_num, by norm_num, ?_, ?_⟩
  · rw [rubikT_eq]; norm_num
  · intro α
    have h := energyT_unique_minimizer (W := W) (q := rubikQ) (h := rubikH)
      (by rw [rubik_quadA]; norm_num) α
    have hratio : -quadB W rubikQ rubikH / quadA W rubikQ rubikH = 72 / 115 := by
      rw [rubik_quadA, rubik_quadB]; norm_num
    rw [hratio, ← rubikT_eq_energyT, ← rubikT_eq_energyT] at h
    exact h

/-- Key evaluations and strict separation between `α_min = 72/115` and `α = 2/3`. -/
theorem rubikT_key_values :
    rubikT 0 = 200 ∧
    rubikT (72 / 115) = 1144 / 23 ∧
    rubikT (2 / 3) = 1360 / 27 ∧
    rubikT 1 = 310 / 3 ∧
    rubikT (2 / 3) - rubikT (72 / 115) = 392 / 621 := by
  simp only [rubikT_eq]
  norm_num

/-! ### Unique Internal Edge-Hiding Collision Theorem -/

/-- A direct transport edge `i < j` (`W_{ij} > 0`) is *hidden* at parameter `α`
if its two sectors collide in `A(α)`: `λ_i(α) = λ_j(α)`. -/
def HiddenDirectEdge (α : ℝ) (i j : Fin 9) : Prop :=
  i < j ∧ rubikLam α i = rubikLam α j ∧ 0 < W i j

private theorem pos_edge_cases (i j : Fin 9) (hlt : i < j) (hpos : (0 : ℤ) < exactW3 i j) :
    (i = 1 ∧ j = 4) ∨ (i = 1 ∧ j = 5) ∨ (i = 2 ∧ j = 5) ∨ (i = 2 ∧ j = 6) ∨
    (i = 3 ∧ j = 5) ∨ (i = 3 ∧ j = 8) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨
    (i = 6 ∧ j = 8) ∨ (i = 7 ∧ j = 8) := by
  fin_cases i <;> fin_cases j <;> simp [exactW3] at hlt hpos ⊢

/-- **Exact Collision Classification of the 10 Direct Edges:**
Across all `α : ℝ`, 9 of the 10 direct edges collide at a unique real parameter `α`, while
`S2--S6` (`(1, 5)`) has parallel spectral branches (`λ_2(α) - λ_6(α) = 1/3`) and is never hidden. -/
theorem hiddenDirectEdge_iff (α : ℝ) (i j : Fin 9) :
    HiddenDirectEdge α i j ↔
      (i = 1 ∧ j = 4 ∧ α = 0) ∨
      (i = 2 ∧ j = 5 ∧ α = 0) ∨
      (i = 2 ∧ j = 6 ∧ α = 2) ∨
      (i = 3 ∧ j = 5 ∧ α = 1) ∨
      (i = 3 ∧ j = 8 ∧ α = 4 / 3) ∨
      (i = 4 ∧ j = 5 ∧ α = 2 / 3) ∨
      (i = 5 ∧ j = 6 ∧ α = 2 / 3) ∨
      (i = 6 ∧ j = 8 ∧ α = 0) ∨
      (i = 7 ∧ j = 8 ∧ α = 2 / 3) := by
  constructor
  · rintro ⟨hlt, hlam, hpos⟩
    rw [W_eq_exact, exactW] at hpos
    have hposZ : (0 : ℤ) < exactW3 i j := by
      have : (0 : ℝ) < (exactW3 i j : ℝ) := by
        simp only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] at hpos
        linarith
      exact_mod_cast this
    rcases pos_edge_cases i j hlt hposZ with
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [rubikLam, affineBranch, rubikQ, rubikH, p9QInt, p9HInt,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hlam
      norm_num at hlam
      first
      | linarith
      | exact Or.inl ⟨rfl, rfl, by linarith⟩
      | exact Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, by linarith⟩)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, by linarith⟩)))))))
  · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩) <;>
    · refine ⟨by decide, ?_, ?_⟩
      · simp only [rubikLam, affineBranch, rubikQ, rubikH, p9QInt, p9HInt,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num
      · rw [W_eq_exact, exactW]
        simp only [exactW3, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        norm_num

/-- **Unique Internal Edge-Hiding Collision Theorem:**
For `α ∈ (0, 1)`, `A(α)` hides at least one direct transport edge iff `α = 2 / 3`. -/
theorem unique_internal_edge_hiding_collision (α : ℝ) (h0 : 0 < α) (h1 : α < 1) :
    (∃ i j : Fin 9, HiddenDirectEdge α i j) ↔ α = 2 / 3 := by
  constructor
  · rintro ⟨i, j, hij⟩
    rw [hiddenDirectEdge_iff] at hij
    rcases hij with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      linarith
  · rintro rfl
    refine ⟨4, 5, ?_⟩
    rw [hiddenDirectEdge_iff]
    right; right; right; right; right; left
    exact ⟨rfl, rfl, rfl⟩

/-- Exact list of the 3 hidden direct edges at `α = 2 / 3`: `S5--S6`, `S6--S7`, `S8--S9`. -/
theorem hidden_edges_at_two_thirds (i j : Fin 9) :
    HiddenDirectEdge (2 / 3) i j ↔
      (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 6) ∨ (i = 7 ∧ j = 8) := by
  rw [hiddenDirectEdge_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩) <;> try (norm_num at h3)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; exact ⟨rfl, rfl, rfl⟩

/-- Undirected hidden transport weight at `α = 2 / 3` is `8 + 156 + 96 = 260`
(directed hidden mass `520`). -/
theorem hidden_edges_mass_at_two_thirds :
    W 4 5 + W 5 6 + W 7 8 = 260 := by
  have h := exact_10_edge_weights
  linarith

/-- Exact list of the 3 boundary hidden edges at `α = 0` (pure HT):
`S2--S5`, `S3--S6`, `S7--S9`. -/
theorem hidden_edges_at_zero (i j : Fin 9) :
    HiddenDirectEdge 0 i j ↔
      (i = 1 ∧ j = 4) ∨ (i = 2 ∧ j = 5) ∨ (i = 6 ∧ j = 8) := by
  rw [hiddenDirectEdge_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩) <;> try (norm_num at h3)
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h1, h2⟩)
    · exact Or.inr (Or.inr ⟨h1, h2⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · left; exact ⟨rfl, rfl, rfl⟩
    · right; left; exact ⟨rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; left; exact ⟨rfl, rfl, rfl⟩

/-- Exact unique boundary hidden edge at `α = 1` (pure QT): `S4--S6`. -/
theorem hidden_edges_at_one (i j : Fin 9) :
    HiddenDirectEdge 1 i j ↔ (i = 3 ∧ j = 5) := by
  rw [hiddenDirectEdge_iff]
  constructor
  · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩) <;> try (norm_num at h3)
    exact ⟨h1, h2⟩
  · rintro ⟨rfl, rfl⟩
    right; right; right; left; exact ⟨rfl, rfl, rfl⟩

/-- Zero hidden direct edges at all four other internal collision points `2/7, 2/5, 1/2, 4/5`. -/
theorem no_hidden_edges_at_other_internal_collisions
    (α : ℝ) (hα : α = 2 / 7 ∨ α = 2 / 5 ∨ α = 1 / 2 ∨ α = 4 / 5) (i j : Fin 9) :
    ¬ HiddenDirectEdge α i j := by
  intro hij
  have hmem : 0 < α ∧ α < 1 := by
    rcases hα with rfl | rfl | rfl | rfl <;> norm_num
  have h23 := (unique_internal_edge_hiding_collision α hmem.1 hmem.2).mp ⟨i, j, hij⟩
  rcases hα with rfl | rfl | rfl | rfl <;> norm_num at h23

/-! ### Exact 6-Layer Coarse-Graining at `α = 2 / 3` -/

/-- The 6 canonical eigenspace layers of `A = A(2/3)`:
`L0 = {S1}` (`1`), `L1 = {S2}` (`8/9`), `L2 = {S3}` (`7/9`),
`L3 = {S4}` (`2/3`), `L4 = {S5, S6, S7}` (`5/9`), `L5 = {S8, S9}` (`1/3`). -/
def layerSectors : Fin 6 → Finset (Fin 9) :=
  ![{0}, {1}, {2}, {3}, {4, 5, 6}, {7, 8}]

noncomputable def layerEig : Fin 6 → ℝ :=
  ![1, 8 / 9, 7 / 9, 2 / 3, 5 / 9, 1 / 3]

def layerDim : Fin 6 → ℕ := ![20, 2, 39, 26, 106, 35]

theorem layerSectors_eig (L : Fin 6) (i : Fin 9) (hi : i ∈ layerSectors L) :
    rubikLam (2 / 3) i = layerEig L := by
  fin_cases L <;> fin_cases i <;>
    simp [layerSectors, layerEig, rubikLam, affineBranch, rubikQ, rubikH, p9QInt, p9HInt] at hi ⊢ <;>
    norm_num

/-- Coarse projector `P_L = ∑_{i ∈ L} Q_i` onto layer `L`. -/
noncomputable def layerProj (L : Fin 6) : Matrix ι ι ℂ :=
  ∑ i ∈ layerSectors L, Paper2.Q i

/-- Coarse-grained 6×6 transport mass matrix `W^(6)_{C, D} = ∑_{g ∈ S} ‖P_D ρ(g) P_C‖_F²`. -/
noncomputable def W6 (C D : Fin 6) : ℝ :=
  ∑ g : Fin 18, frobSq (layerProj D * rho g * layerProj C)

/-- Exact coarse-graining reduction via Theorem 1:
`W^(6)_{C, D} = ∑_{i ∈ C} ∑_{j ∈ D} W_{ij}`. -/
theorem W6_eq_sum_W (C D : Fin 6) :
    W6 C D = ∑ i ∈ layerSectors C, ∑ j ∈ layerSectors D, W i j := by
  simp only [W6, layerProj]
  simp_rw [rubikProjectors.frobSq_coarse_block]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  rfl

/-- Exact table of `3 * W^(6)_{C, D}` (all nonnegative integers). -/
def exactW6_3 : Matrix (Fin 6) (Fin 6) ℤ :=
  !![1080, 0,   0,    0,   0,    0;
     0,    88,  0,    0,   20,   0;
     0,    0,   1404, 0,   702,  0;
     0,    0,   0,    936, 432,  36;
     0,    20,  702,  432, 3976, 594;
     0,    0,   0,    36,  594,  1260]

def exactW6 (C D : Fin 6) : ℚ := (exactW6_3 C D : ℚ) / 3

private theorem W6_int_eq_exact :
    Matrix.of (fun C D : Fin 6 =>
      ∑ i ∈ layerSectors C, ∑ j ∈ layerSectors D, exactW3 i j) = exactW6_3 := by
  decide

theorem W6_eq_exact (C D : Fin 6) : W6 C D = (exactW6 C D : ℝ) := by
  rw [W6_eq_sum_W]
  simp only [W_eq_exact, exactW, exactW6, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    ← Finset.sum_div, ← Int.cast_sum]
  have hCD := congrFun (congrFun W6_int_eq_exact C) D
  simp only [Matrix.of_apply] at hCD
  rw [hCD]

theorem W6_row_sum (C : Fin 6) : ∑ D : Fin 6, W6 C D = 18 * (layerDim C : ℝ) := by
  simp_rw [W6_eq_exact, exactW6, Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat,
    ← Finset.sum_div, ← Int.cast_sum]
  have h : ∀ C : Fin 6, ∑ D : Fin 6, exactW6_3 C D = 54 * (layerDim C : ℤ) := by decide
  rw [h C]
  push_cast
  ring

/-- The 5 exact inter-layer coarse transport weights at `α = 2 / 3`:
`L1--L4 (20/3)`, `L2--L4 (234)`, `L3--L4 (144)`, `L3--L5 (12)`, `L4--L5 (198)`. -/
theorem exact_5_coarse_edges :
    W6 1 4 = 20 / 3 ∧ W6 2 4 = 234 ∧ W6 3 4 = 144 ∧ W6 3 5 = 12 ∧ W6 4 5 = 198 := by
  simp only [W6_eq_exact, exactW6, exactW6_3, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The 6 exact coarse diagonal masses at `α = 2 / 3`. -/
theorem exact_6_coarse_diagonals :
    W6 0 0 = 360 ∧ W6 1 1 = 88 / 3 ∧ W6 2 2 = 468 ∧
    W6 3 3 = 312 ∧ W6 4 4 = 3976 / 3 ∧ W6 5 5 = 420 := by
  simp only [W6_eq_exact, exactW6, exactW6_3, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  norm_num

end TransportCoarseGraining
