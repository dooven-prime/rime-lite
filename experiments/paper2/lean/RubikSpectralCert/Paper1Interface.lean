import RubikSpectralCert.Full
import RubikSpectralCert.EOEigenvector

/-!
# Paper I interface for the canonical Rubik representation

This module packages the already-proved finite-dimensional representation
results behind a small downstream interface. It concerns the declared
228-dimensional representation and its uniform 18-move average. It does not
state a full-group Cayley-graph upper bound.
-/

namespace RubikSpectralCert

open Matrix Polynomial

/-- Exact multiplicities of the six eigenvalues of the canonical average. -/
def Paper1LayerCensus : Prop :=
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (1 : ℂ) • 1))) = 20 ∧
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (8/9 : ℂ) • 1))) = 2 ∧
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (7/9 : ℂ) • 1))) = 39 ∧
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (2/3 : ℂ) • 1))) = 26 ∧
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (5/9 : ℂ) • 1))) = 106 ∧
  Module.finrank ℂ ↥(LinearMap.ker (toLin' (Aall - (1/3 : ℂ) • 1))) = 35

/-- The exact Paper I interface. Every field is proved from the frozen
generator table and the four-block certificate package. -/
structure Paper1RubikInterface : Prop where
  ambientDimension : Fintype.card ι = 228
  generatorAgreement : ∀ g : Fin 18,
    (move g).cp = Repo.cp g ∧ (move g).co = Repo.co g ∧
    (move g).ep = Repo.ep g ∧ (move g).eo = Repo.eo g
  averageDefinition : Aall = (1/18 : ℂ) • ∑ g ∈ allG, rho g
  sixLayerCensus : Paper1LayerCensus
  missingFourNinths : LinearMap.ker (toLin' (Aall - (4/9 : ℂ) • 1)) = ⊥
  spectrumSupport : ∀ r : ℂ,
    LinearMap.ker (toLin' (Aall - r • 1)) ≠ ⊥ →
      r = 1 ∨ r = 8/9 ∨ r = 7/9 ∨ r = 2/3 ∨ r = 5/9 ∨ r = 1/3
  /-- Characteristic polynomial of the 8-dimensional corner-position average.
  The full 64-dimensional CP block tensors this operator with `I₈`. -/
  cpCharacteristicPolynomial : (cpA ℂ).charpoly =
    (X - C 1) ^ 1 * (X - C (5/9 : ℂ)) ^ 3 * (X - C (1/3 : ℂ)) ^ 4
  /-- Characteristic polynomial of the 12-dimensional edge-position average.
  The full 144-dimensional EP block tensors this operator with `I₁₂`. -/
  epCharacteristicPolynomial : (epA ℂ).charpoly =
    (X - C 1) ^ 1 * (X - C (7/9 : ℂ)) ^ 3 *
      (X - C (2/3 : ℂ)) ^ 2 * (X - C (5/9 : ℂ)) ^ 6
  /-- Characteristic polynomial of the full corner-orientation block. -/
  coCharacteristicPolynomial : coA.charpoly =
    (X - C (2/3 : ℂ)) ^ 2 * (X - C (5/9 : ℂ)) ^ 3 * (X - C (1/3 : ℂ)) ^ 3
  /-- Characteristic polynomial of the full edge-orientation block. -/
  eoCharacteristicPolynomial : (eoA ℂ).charpoly =
    (X - C (8/9 : ℂ)) ^ 2 * (X - C (7/9 : ℂ)) ^ 3 * (X - C (5/9 : ℂ)) ^ 7
  eoEigenvector : ∃ v : Fin 12 → ℂ, v ≠ 0 ∧
    eoA ℂ *ᵥ v = (8 / 9 : ℂ) • v
  characteristicPolynomial : Aall.charpoly =
    (X - C 1) ^ 20 * ((X - C (8/9)) ^ 2 * ((X - C (7/9)) ^ 39 *
    ((X - C (2/3)) ^ 26 * ((X - C (5/9)) ^ 106 * (X - C (1/3)) ^ 35))))

/-- The canonical represented Rubik census and its exact operator interface. -/
theorem paper1_rubik_interface : Paper1RubikInterface := by
  refine ⟨?_, move_eq_repo, rfl, census, missing_k5, Aall_eigenvalues,
    cpA_charpoly ℂ, epA_charpoly ℂ, coA_charpoly, eoA_charpoly ℂ,
    exists_eoA_eigenvector_8_9, Aall_charpoly⟩
  norm_num [ι]

end RubikSpectralCert
