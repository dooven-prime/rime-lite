import Paper3.RubikObstructions

/-!
# Exact depth-two activity for the fourteen ordered pairs in `D_2^act`

This module gives one exact two-generator witness for each ordered endpoint pair in the
nontrivial component whose ordinary graph distance is two and whose carrier supports overlap.
The ordinary distance-two relation has 24 ordered pairs; the remaining 10 are both orientations
of the five Paper III obstruction pairs. Depth profiles for every later depth are proved in
`Paper20.SectorReturn`.
-/

namespace Paper20
open Matrix Module RubikSpectralCert Paper2 Paper3
open scoped Kronecker

/-! ## Scaling bridges from the integral block certificates to the complex projectors -/

private theorem map_perm_cp (g : Fin 18) :
    ((permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℤ).map (Int.castRingHom ℂ)) =
      (permMat (move g).cp : Matrix (Fin 8) (Fin 8) ℂ) := by
  ext i j
  simp [permMat]

private theorem map_perm_ep (g : Fin 18) :
    ((permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom ℂ)) =
      (permMat (move g).ep : Matrix (Fin 12) (Fin 12) ℂ) := by
  ext i j
  simp [permMat]

private theorem map_eoMat (g : Fin 18) :
    ((eoMat (move g) : Matrix (Fin 12) (Fin 12) ℤ).map (Int.castRingHom ℂ)) =
      (eoMat (move g) : Matrix (Fin 12) (Fin 12) ℂ) := by
  ext i j
  simp [eoMat]

private theorem qepRoute_ne_zero_of_scaled {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Pep t * (permMat (move g2).ep : Matrix (Fin 12) (Fin 12) ℤ) * Pep k *
      (permMat (move g1).ep : Matrix (Fin 12) (Fin 12) ℤ) * Pep s ≠ 0) :
    Qep t * (permMat (move g2).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep k *
      (permMat (move g1).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep s ≠ 0 := by
  rw [Qep_eq_Pep, Qep_eq_Pep, Qep_eq_Pep, ← map_perm_ep, ← map_perm_ep]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  intro hz
  have h1 := (smul_eq_zero.mp hz).resolve_left (by norm_num [epK])
  have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num [epK])
  have hmap := (smul_eq_zero.mp h2).resolve_left (by norm_num [epK])
  apply h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℂ => M i j) hmap
  simpa using hij

private theorem qeoRoute_ne_zero_of_scaled {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Peo t * (eoMat (move g2) : Matrix (Fin 12) (Fin 12) ℤ) * Peo k *
      (eoMat (move g1) : Matrix (Fin 12) (Fin 12) ℤ) * Peo s ≠ 0) :
    Qeo t * (eoMat (move g2) : Matrix (Fin 12) (Fin 12) ℂ) * Qeo k *
      (eoMat (move g1) : Matrix (Fin 12) (Fin 12) ℂ) * Qeo s ≠ 0 := by
  rw [Qeo_eq_Peo, Qeo_eq_Peo, Qeo_eq_Peo, ← map_eoMat, ← map_eoMat]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  intro hz
  have h1 := (smul_eq_zero.mp hz).resolve_left (by norm_num [eoK])
  have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num [eoK])
  have hmap := (smul_eq_zero.mp h2).resolve_left (by norm_num [eoK])
  apply h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℂ => M i j) hmap
  simpa using hij

private theorem qcpRoute_ne_zero_of_scaled {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Pcp t * (permMat (move g2).cp : Matrix (Fin 8) (Fin 8) ℤ) * Pcp k *
      (permMat (move g1).cp : Matrix (Fin 8) (Fin 8) ℤ) * Pcp s ≠ 0) :
    Qcp t * (permMat (move g2).cp : Matrix (Fin 8) (Fin 8) ℂ) * Qcp k *
      (permMat (move g1).cp : Matrix (Fin 8) (Fin 8) ℂ) * Qcp s ≠ 0 := by
  rw [Qcp_eq_Pcp, Qcp_eq_Pcp, Qcp_eq_Pcp, ← map_perm_cp, ← map_perm_cp]
  simp only [Matrix.smul_mul, Matrix.mul_smul]
  rw [← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul, ← Matrix.map_mul]
  intro hz
  have h1 := (smul_eq_zero.mp hz).resolve_left (by norm_num [cpK])
  have h2 := (smul_eq_zero.mp h1).resolve_left (by norm_num [cpK])
  have hmap := (smul_eq_zero.mp h2).resolve_left (by norm_num [cpK])
  apply h
  ext i j
  have hij := congrArg (fun M : Matrix (Fin 8) (Fin 8) ℂ => M i j) hmap
  simpa using hij

/-! ## Lifting a nonzero small-block route to the 228-dimensional route -/

private theorem fullRoute_ne_of_ep {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Qep t * (permMat (move g2).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep k *
      (permMat (move g1).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep s ≠ 0) :
    Q t * rho g2 * Q k * rho g1 * Q s ≠ 0 := by
  intro hz
  have hdiag : blockDiag4
      ((Qcp t * permMat (move g2).cp * Qcp k * permMat (move g1).cp * Qcp s) ⊗ₖ
        (1 : Matrix (Fin 8) (Fin 8) ℂ))
      ((Qep t * (permMat (move g2).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep k *
        (permMat (move g1).ep : Matrix (Fin 12) (Fin 12) ℂ) * Qep s) ⊗ₖ
        (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Qco t * coMat (move g2) * Qco k * coMat (move g1) * Qco s)
      (Qeo t * eoMat (move g2) * Qeo k * eoMat (move g1) * Qeo s) = 0 := by
    simpa [Q, rho, blockDiag4_mul, ← mul_kronecker_mul] using hz
  have he := (blockDiag4_eq_zero_iff _ _ _ _).mp hdiag |>.2.1
  exact h ((kron_one_eq_zero_iff _).mp he)

private theorem fullRoute_ne_of_eo {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Qeo t * eoMat (move g2) * Qeo k * eoMat (move g1) * Qeo s ≠ 0) :
    Q t * rho g2 * Q k * rho g1 * Q s ≠ 0 := by
  intro hz
  have hdiag : blockDiag4
      ((Qcp t * permMat (move g2).cp * Qcp k * permMat (move g1).cp * Qcp s) ⊗ₖ
        (1 : Matrix (Fin 8) (Fin 8) ℂ))
      ((Qep t * permMat (move g2).ep * Qep k * permMat (move g1).ep * Qep s) ⊗ₖ
        (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Qco t * coMat (move g2) * Qco k * coMat (move g1) * Qco s)
      (Qeo t * eoMat (move g2) * Qeo k * eoMat (move g1) * Qeo s) = 0 := by
    simpa [Q, rho, blockDiag4_mul, ← mul_kronecker_mul] using hz
  exact h ((blockDiag4_eq_zero_iff _ _ _ _).mp hdiag).2.2.2

private theorem fullRoute_ne_of_cp {t k s : Fin 9} {g1 g2 : Fin 18}
    (h : Qcp t * permMat (move g2).cp * Qcp k * permMat (move g1).cp * Qcp s ≠ 0) :
    Q t * rho g2 * Q k * rho g1 * Q s ≠ 0 := by
  intro hz
  have hdiag : blockDiag4
      ((Qcp t * permMat (move g2).cp * Qcp k * permMat (move g1).cp * Qcp s) ⊗ₖ
        (1 : Matrix (Fin 8) (Fin 8) ℂ))
      ((Qep t * permMat (move g2).ep * Qep k * permMat (move g1).ep * Qep s) ⊗ₖ
        (1 : Matrix (Fin 12) (Fin 12) ℂ))
      (Qco t * coMat (move g2) * Qco k * coMat (move g1) * Qco s)
      (Qeo t * eoMat (move g2) * Qeo k * eoMat (move g1) * Qeo s) = 0 := by
    simpa [Q, rho, blockDiag4_mul, ← mul_kronecker_mul] using hz
  exact h ((kron_one_eq_zero_iff _).mp ((blockDiag4_eq_zero_iff _ _ _ _).mp hdiag).1)

/-! ## Fourteen exact endpoint witnesses -/

theorem route_S3_to_S2_active : Q 1 * rho 0 * Q 5 * rho 7 * Q 2 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S7_to_S2_active : Q 1 * rho 0 * Q 5 * rho 12 * Q 6 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S2_to_S3_active : Q 2 * rho 0 * Q 5 * rho 12 * Q 1 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S4_to_S3_active : Q 2 * rho 0 * Q 5 * rho 6 * Q 3 ≠ 0 := by
  apply fullRoute_ne_of_ep
  apply qepRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S5_to_S3_active : Q 2 * rho 0 * Q 5 * rho 12 * Q 4 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S3_to_S4_active : Q 3 * rho 0 * Q 5 * rho 7 * Q 2 ≠ 0 := by
  apply fullRoute_ne_of_ep
  apply qepRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S7_to_S4_active : Q 3 * rho 0 * Q 5 * rho 12 * Q 6 ≠ 0 := by
  apply fullRoute_ne_of_ep
  apply qepRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S3_to_S5_active : Q 4 * rho 0 * Q 5 * rho 7 * Q 2 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S7_to_S5_active : Q 4 * rho 0 * Q 5 * rho 12 * Q 6 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S2_to_S7_active : Q 6 * rho 0 * Q 5 * rho 6 * Q 1 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S4_to_S7_active : Q 6 * rho 0 * Q 5 * rho 6 * Q 3 ≠ 0 := by
  apply fullRoute_ne_of_ep
  apply qepRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S5_to_S7_active : Q 6 * rho 0 * Q 5 * rho 6 * Q 4 ≠ 0 := by
  apply fullRoute_ne_of_eo
  apply qeoRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S8_to_S7_active : Q 6 * rho 0 * Q 8 * rho 12 * Q 7 ≠ 0 := by
  apply fullRoute_ne_of_cp
  apply qcpRoute_ne_zero_of_scaled
  decide +kernel

theorem route_S7_to_S8_active : Q 7 * rho 0 * Q 8 * rho 6 * Q 6 ≠ 0 := by
  apply fullRoute_ne_of_cp
  apply qcpRoute_ne_zero_of_scaled
  decide +kernel

end Paper20
