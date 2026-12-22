import Paper2.CommutatorSupport

/-!
# Paper II v3.0 companion: stable downstream interface

`Paper2.Interface` is the single, stable API surface that downstream packages should import:

* **Paper IV v3.0** (affine interpolation `A(α)`, collision census, affine direct graph) and
  **Transport Coarse-Graining** use the joint-spectral base: the exact commuting Hermitian pair
  `(QT, HT)`, the nine `P₉` labels and sectors, and the nine exact orthogonal projectors `Q s`
  with their spectral decompositions.
* **Paper III v3.0** (support-graph reachability and transport obstructions) and
  **Transport Coarse-Graining** additionally use the exact direct transport graph `DirectEdge`,
  the four physical blocks `cp, ep, co, eo`, the block projectors `Qcp … Qeo`, and the two
  noncommutative-support notions `suppNc` (sector-restricted action support) and `suppNcReg`
  (occupancy-based registered support).

Dependency direction (Paper II v3.0 is released first):

`RubikSpectralCert` (Paper I v3.0) → `Paper2.Hermitian` → `Paper2.Joint` → `Paper2.Projectors`
→ `Paper2.DirectGraph` → `Paper2.CommutatorSupport` → `Paper2.Interface`.

No module of this package imports, or lives in, a `Paper4` namespace. Everything declared here
lives in namespace `Paper2`. This file only re-exports existing certified declarations and adds a
few definitional aliases and short corollaries; it introduces no new mathematical content.

Index convention: the Lean index `s : Fin 9` corresponds to the paper label `S (s + 1)`,
so `Q 0` is the projector onto `S1`.
-/

namespace Paper2
open Matrix RubikSpectralCert
open scoped Kronecker

/-! ## 1. Joint-spectral base (Paper IV v3.0, Transport Coarse-Graining) -/

/-! `QT` and `HT` below are the Paper I v3.0 definitions `RubikSpectralCert.QT` and
`RubikSpectralCert.HT`, available by opening `RubikSpectralCert` (as all current downstream
files do). They are deliberately not re-declared as aliases in `Paper2`, because a second
constant with the same name would make `QT`/`HT` ambiguous in files that open both namespaces.-/

/-- `QT` and `HT` commute exactly (Paper I v3.0 certificate, re-exported under the
interface name `QT_comm_HT`). -/
theorem QT_comm_HT : QT * HT = HT * QT := QT_HT_commute

/-- The nine `QT`-eigenvalues of the `P₉` labels, `p9Q s = (p9 s).1`. -/
noncomputable def p9Q (s : Fin 9) : ℂ := (p9 s).1

/-- The nine `HT`-eigenvalues of the `P₉` labels, `p9H s = (p9 s).2`. -/
noncomputable def p9H (s : Fin 9) : ℂ := (p9 s).2

theorem p9Q_eq (s : Fin 9) : p9Q s = (1 / 6 : ℂ) * (p9QInt s : ℂ) := p9_fst_eq s

theorem p9H_eq (s : Fin 9) : p9H s = (1 / 3 : ℂ) * (p9HInt s : ℂ) := p9_snd_eq s

/-- The nine exact QH spectral projectors are pairwise orthogonal Hermitian idempotents
summing to the identity (complete orthogonal projector family). -/
theorem Q_complete_orthogonal_family :
    (∑ s : Fin 9, Q s) = 1 ∧ (∀ s : Fin 9, Q s * Q s = Q s) ∧
      (∀ s t : Fin 9, s ≠ t → Q s * Q t = 0) ∧ (∀ s : Fin 9, (Q s).IsHermitian) ∧
      (∀ s : Fin 9, Q s ≠ 0) :=
  ⟨Q_sum, Q_mul_self, fun _ _ h => Q_mul_ne h, Q_isHermitian, Q_ne_zero⟩

/-- `Q s` is block diagonal with respect to the four physical blocks `cp, ep, co, eo`. -/
theorem Q_blockDiag4 (s : Fin 9) :
    Q s = blockDiag4 (Qcp s ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
      (Qep s ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ)) (Qco s) (Qeo s) := rfl

/-- Each face-turn matrix `ρ(g)` is block diagonal with respect to the four physical blocks. -/
theorem rho_blockDiag4 (g : Fin 18) :
    rho g = blockDiag4 (permMat (move g).cp ⊗ₖ (1 : Matrix (Fin 8) (Fin 8) ℂ))
      (permMat (move g).ep ⊗ₖ (1 : Matrix (Fin 12) (Fin 12) ℂ)) (coMat (move g))
      (eoMat (move g)) := rfl

/-- **Spectral decomposition of `QT`** over the nine QH projectors:
`QT = ∑ s, p9Q s • Q s`. -/
theorem QT_eq_sum_Q : QT = ∑ s : Fin 9, p9Q s • Q s := by
  calc QT = QT * ∑ s : Fin 9, Q s := by rw [Q_sum, Matrix.mul_one]
    _ = ∑ s : Fin 9, QT * Q s := Matrix.mul_sum _ _ _
    _ = ∑ s : Fin 9, p9Q s • Q s :=
        Finset.sum_congr rfl fun s _ => QT_mul_Q s

/-- **Spectral decomposition of `HT`** over the nine QH projectors:
`HT = ∑ s, p9H s • Q s`. -/
theorem HT_eq_sum_Q : HT = ∑ s : Fin 9, p9H s • Q s := by
  calc HT = HT * ∑ s : Fin 9, Q s := by rw [Q_sum, Matrix.mul_one]
    _ = ∑ s : Fin 9, HT * Q s := Matrix.mul_sum _ _ _
    _ = ∑ s : Fin 9, p9H s • Q s :=
        Finset.sum_congr rfl fun s _ => HT_mul_Q s

/-! ## 2. Direct transport graph and block helpers (Paper III v3.0, Transport Coarse-Graining) -/

/-- The exact 10-edge census, restated for all ordered pairs:
`DirectEdge s t ↔ isCanonicalEdge s t ∨ isCanonicalEdge t s`. -/
theorem directEdge_iff (s t : Fin 9) :
    DirectEdge s t ↔ (isCanonicalEdge s t || isCanonicalEdge t s) = true := by
  rw [directEdge_iff_anyBlockEdge, anyBlockEdge_symm_canonical]

/-- The exact number of unordered direct edges is 10. -/
theorem exact_10_edges : canonicalEdges.card = 10 := exact_10_edge_direct_graph.2.1

end Paper2
