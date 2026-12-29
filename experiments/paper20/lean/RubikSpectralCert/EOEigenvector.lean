import RubikSpectralCert.CoreSpectra

/-!
# The exact EO eigenvector witness

This module exposes the part of the edge-orientation certificate that is
needed by the generic matrix-coefficient walk lemma.  It deliberately stops
at the declared 12-dimensional representation.  No claim about the full
Rubik group or its Cayley walk is made here.
-/

namespace RubikSpectralCert

open Matrix

/-- The exact EO average has a nonzero eigenvector at `8/9`. -/
theorem exists_eoA_eigenvector_8_9 :
    ∃ v : Fin 12 → ℂ, v ≠ 0 ∧ eoA ℂ *ᵥ v = (8 / 9 : ℂ) • v := by
  have hs := (eoA_spectrum ℂ).1
  let E := LinearMap.ker (toLin' (eoA ℂ - (8 / 9 : ℂ) • 1))
  have hpos : 0 < Module.finrank ℂ ↥E := by
    rw [hs]
    norm_num
  have hex : ∃ v : ↥E, v ≠ 0 :=
    (Module.finrank_pos_iff_exists_ne_zero (R := ℂ) (M := ↥E)).mp hpos
  obtain ⟨v, hv⟩ := hex
  refine ⟨v.1, ?_, ?_⟩
  · intro hz
    apply hv
    exact Subtype.ext hz
  · have hmem : v.1 ∈ E := v.2
    change v.1 ∈ LinearMap.ker (toLin' (eoA ℂ - (8 / 9 : ℂ) • 1)) at hmem
    rw [LinearMap.mem_ker] at hmem
    rw [Matrix.toLin'_apply] at hmem
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] at hmem
    exact sub_eq_zero.mp hmem

end RubikSpectralCert
