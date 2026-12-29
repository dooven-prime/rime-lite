import Mathlib
import Paper21.Core

/-!
# Paper XXI v2.0 — Integral pole vectors (Section 3.1) and generic profile (Proposition 3.2)

* Integral lifts `liftMat : Label → Matrix (Fin 2) (Fin 2) ℤ` in `SL₂(ℤ)`.
* Prefix matrices `prefixMat w k`, unimodularity `det = 1`, primitive pole vectors
  `poleVec w k = (d_k, -c_k)`, nonzero reduction over every field `F`.
* Projective pole correspondence `prefixPole F w k = projOfVec F (poleVec w k)`
  and determinant collision criterion `z_i = z_j ↔ det(v_i, v_j) = 0` over every field `F`.
* Subword matrix entry identity `(G_j G_i⁻¹)_{21} = -det(v_i, v_j)`.
* **Proposition 3.2**: characteristic-zero generic profile `genericZeroRoutes d` over `ℚ`
  and exact count `|Z_d^gen| = 3^d F_{d+3} - ∑_w (c(w) + 1)`.
-/

namespace Paper21

open Formalization.UniformModularZeroRoute
open scoped Classical

/-! ## Section 3.1: Integral lifts and primitive pole vectors -/

/-- Integral `SL₂(ℤ)` lifts of `S, R, U = R⁻¹`. -/
def liftMat : Label → Matrix (Fin 2) (Fin 2) ℤ
  | .S => !![0, -1; 1, 0]
  | .R => !![0, -1; 1, 1]
  | .RInv => !![-1, -1; 1, 0]

@[simp] theorem det_liftMat (a : Label) : (liftMat a).det = 1 := by
  cases a <;> simp [liftMat, Matrix.det_fin_two]

/-- Auxiliary integral prefix matrix `G̃_k = ã_k ⋯ ã_1`. -/
def prefixMatAux {d : ℕ} (w : Word d) : ∀ k : ℕ, k ≤ d → Matrix (Fin 2) (Fin 2) ℤ
  | 0, _ => 1
  | k + 1, hk => liftMat (w ⟨k, hk⟩) * prefixMatAux w k (Nat.le_of_succ_le hk)

/-- Integral prefix matrix `G̃_k` for `k : Fin (d + 1)`. -/
def prefixMat {d : ℕ} (w : Word d) (k : Fin (d + 1)) : Matrix (Fin 2) (Fin 2) ℤ :=
  prefixMatAux w k.val (Nat.le_of_lt_succ k.isLt)

theorem det_prefixMatAux {d : ℕ} (w : Word d) :
    ∀ (k : ℕ) (hk : k ≤ d), (prefixMatAux w k hk).det = 1
  | 0, _ => by simp [prefixMatAux]
  | k + 1, hk => by
      simp [prefixMatAux, Matrix.det_mul, det_liftMat,
        det_prefixMatAux w k (Nat.le_of_succ_le hk)]

/-- Every integral prefix matrix is unimodular (`det G̃_k = 1`). -/
@[simp] theorem det_prefixMat {d : ℕ} (w : Word d) (k : Fin (d + 1)) :
    (prefixMat w k).det = 1 :=
  det_prefixMatAux w k.val (Nat.le_of_lt_succ k.isLt)

/-- Integral pole vector `v_k(w) = (d_k, -c_k)`. -/
def poleVec {d : ℕ} (w : Word d) (k : Fin (d + 1)) : ℤ × ℤ :=
  (prefixMat w k 1 1, -prefixMat w k 1 0)

/-- Each integral pole vector `v_k(w) = (d_k, -c_k)` is primitive (`gcd(d_k, -c_k) = 1`). -/
theorem poleVec_coprime {d : ℕ} (w : Word d) (k : Fin (d + 1)) :
    Int.gcd (poleVec w k).1 (poleVec w k).2 = 1 := by
  have hdet : prefixMat w k 0 0 * prefixMat w k 1 1 -
      prefixMat w k 0 1 * prefixMat w k 1 0 = 1 := by
    have h := det_prefixMat w k
    rwa [Matrix.det_fin_two] at h
  have hdvd : (Int.gcd (poleVec w k).1 (poleVec w k).2 : ℤ) ∣ 1 := by
    have h1 : (Int.gcd (poleVec w k).1 (poleVec w k).2 : ℤ) ∣ (poleVec w k).1 :=
      Int.gcd_dvd_left (poleVec w k).1 (poleVec w k).2
    have h2 : (Int.gcd (poleVec w k).1 (poleVec w k).2 : ℤ) ∣ (poleVec w k).2 :=
      Int.gcd_dvd_right (poleVec w k).1 (poleVec w k).2
    have h2' : (Int.gcd (poleVec w k).1 (poleVec w k).2 : ℤ) ∣ prefixMat w k 1 0 := by
      simpa [poleVec] using dvd_neg.mp h2
    have hcomb := dvd_sub (dvd_mul_of_dvd_right h1 (prefixMat w k 0 0))
      (dvd_mul_of_dvd_right h2' (prefixMat w k 0 1))
    simpa [poleVec, hdet] using hcomb
  exact Nat.eq_one_of_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))

/-- Every integral pole vector has nonzero reduction over every field `F`. -/
theorem poleVec_cast_ne_zero (F : Type*) [Field F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) :
    ((poleVec w k).1 : F) ≠ 0 ∨ ((poleVec w k).2 : F) ≠ 0 := by
  by_contra h
  push Not at h
  rcases h with ⟨h1, h2⟩
  have hdet : prefixMat w k 0 0 * prefixMat w k 1 1 -
      prefixMat w k 0 1 * prefixMat w k 1 0 = 1 := by
    have hd := det_prefixMat w k
    rwa [Matrix.det_fin_two] at hd
  have hcast : (prefixMat w k 0 0 : F) * (prefixMat w k 1 1 : F) -
      (prefixMat w k 0 1 : F) * (prefixMat w k 1 0 : F) = 1 := by
    have := congrArg (Int.cast (R := F)) hdet
    simpa using this
  have h2' : (prefixMat w k 1 0 : F) = 0 := by
    have : (-(prefixMat w k 1 0 : F)) = 0 := by simpa [poleVec] using h2
    exact neg_eq_zero.mp this
  have h1' : (prefixMat w k 1 1 : F) = 0 := by simpa [poleVec] using h1
  rw [h1', h2'] at hcast
  simp at hcast

/-- Projective point in `P¹(F)` represented by an integral vector `(u₁, u₂)`:
`∞` when `u₂ = 0` in `F`, and `u₁ / u₂` otherwise. -/
def projOfVec (F : Type*) [Field F] [DecidableEq F] (v : ℤ × ℤ) : ProjectivePoint F :=
  if (v.2 : F) = 0 then none else some ((v.1 : F) / (v.2 : F))

/-- Fractional-linear action of an integral `2 × 2` matrix on `P¹(F)`. -/
def evalMat (F : Type*) [Field F] [DecidableEq F] (M : Matrix (Fin 2) (Fin 2) ℤ) :
    ProjectivePoint F → ProjectivePoint F
  | none =>
      if (M 1 0 : F) = 0 then none else some ((M 0 0 : F) / (M 1 0 : F))
  | some x =>
      if (M 1 0 : F) * x + (M 1 1 : F) = 0 then none
      else some (((M 0 0 : F) * x + (M 0 1 : F)) / ((M 1 0 : F) * x + (M 1 1 : F)))

theorem evalMat_one (F : Type*) [Field F] [DecidableEq F] (x : ProjectivePoint F) :
    evalMat F 1 x = x := by
  cases x <;> simp [evalMat]

theorem evalMat_liftMat (F : Type*) [Field F] [DecidableEq F]
    (a : Label) (x : ProjectivePoint F) :
    evalMat F (liftMat a) x = evalGen F a x := by
  cases a with
  | S =>
      cases x with
      | none => simp [evalMat, liftMat, evalGen]
      | some x =>
          by_cases hx : x = 0 <;> simp [evalMat, liftMat, evalGen, hx, div_eq_mul_inv]
  | R =>
      cases x with
      | none => simp [evalMat, liftMat, evalGen]
      | some x =>
          by_cases hx : x = -1
          · subst hx; simp [evalMat, liftMat, evalGen]
          · have h1 : x + 1 ≠ 0 := by
              intro h; apply hx; linear_combination h
            simp [evalMat, liftMat, evalGen, hx, h1, div_eq_mul_inv]
  | RInv =>
      cases x with
      | none => simp [evalMat, liftMat, evalGen]
      | some x =>
          by_cases hx : x = 0
          · subst hx; simp [evalMat, liftMat, evalGen]
          · simp only [evalMat, liftMat, evalGen, hx, ↓reduceIte,
              Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
              Matrix.cons_val_one, Int.cast_neg, Int.cast_one, Int.cast_zero,
              one_mul, add_zero, neg_mul]
            congr 1
            field_simp [hx]
            ring

theorem evalMat_mul (F : Type*) [Field F] [DecidableEq F]
    {A B : Matrix (Fin 2) (Fin 2) ℤ} (_hA : A.det = 1) (hB : B.det = 1)
    (x : ProjectivePoint F) :
    evalMat F (A * B) x = evalMat F A (evalMat F B x) := by
  have hBF : (B 0 0 : F) * (B 1 1 : F) - (B 0 1 : F) * (B 1 0 : F) = 1 := by
    have h := hB; rw [Matrix.det_fin_two] at h
    have := congrArg (Int.cast (R := F)) h
    simpa using this
  have hAB00 : ((A * B) 0 0 : F) = (A 0 0 : F) * (B 0 0 : F) + (A 0 1 : F) * (B 1 0 : F) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAB01 : ((A * B) 0 1 : F) = (A 0 0 : F) * (B 0 1 : F) + (A 0 1 : F) * (B 1 1 : F) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAB10 : ((A * B) 1 0 : F) = (A 1 0 : F) * (B 0 0 : F) + (A 1 1 : F) * (B 1 0 : F) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hAB11 : ((A * B) 1 1 : F) = (A 1 0 : F) * (B 0 1 : F) + (A 1 1 : F) * (B 1 1 : F) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two]
  cases x with
  | none =>
      simp only [evalMat, hAB00, hAB10]
      by_cases hb10 : (B 1 0 : F) = 0
      · have hb00 : (B 0 0 : F) ≠ 0 := by
          intro h0; rw [h0, hb10] at hBF; simp at hBF
        by_cases ha10 : (A 1 0 : F) = 0
        · simp [hb10, ha10]
        · have hab : (A 1 0 : F) * (B 0 0 : F) + (A 1 1 : F) * (B 1 0 : F) ≠ 0 := by
            rw [hb10, mul_zero, add_zero]; exact mul_ne_zero ha10 hb00
          rw [if_pos hb10, if_neg hab]
          dsimp only [evalMat]
          rw [if_neg ha10]
          congr 1
          rw [hb10, mul_zero, add_zero, mul_zero, add_zero]
          field_simp [ha10, hb00]
      · rw [if_neg hb10]
        dsimp only [evalMat]
        have hden : (A 1 0 : F) * ((B 0 0 : F) / (B 1 0 : F)) + (A 1 1 : F) =
            ((A 1 0 : F) * (B 0 0 : F) + (A 1 1 : F) * (B 1 0 : F)) / (B 1 0 : F) := by
          field_simp [hb10]
        have hnum : (A 0 0 : F) * ((B 0 0 : F) / (B 1 0 : F)) + (A 0 1 : F) =
            ((A 0 0 : F) * (B 0 0 : F) + (A 0 1 : F) * (B 1 0 : F)) / (B 1 0 : F) := by
          field_simp [hb10]
        by_cases hab : (A 1 0 : F) * (B 0 0 : F) + (A 1 1 : F) * (B 1 0 : F) = 0
        · simp [hden, hab]
        · have hden_ne : (A 1 0 : F) * ((B 0 0 : F) / (B 1 0 : F)) + (A 1 1 : F) ≠ 0 := by
            rw [hden]; exact div_ne_zero hab hb10
          simp only [hab, ↓reduceIte, hden_ne, Option.some.injEq]
          rw [hnum, hden]
          field_simp [hb10, hab]
  | some x =>
      simp only [evalMat, hAB00, hAB01, hAB10, hAB11]
      set dB := (B 1 0 : F) * x + (B 1 1 : F)
      set nB := (B 0 0 : F) * x + (B 0 1 : F)
      have hABd :
          ((A 1 0 : F) * (B 0 0 : F) + (A 1 1 : F) * (B 1 0 : F)) * x +
          ((A 1 0 : F) * (B 0 1 : F) + (A 1 1 : F) * (B 1 1 : F)) =
            (A 1 0 : F) * nB + (A 1 1 : F) * dB := by
        dsimp [nB, dB]; ring
      have hABn :
          ((A 0 0 : F) * (B 0 0 : F) + (A 0 1 : F) * (B 1 0 : F)) * x +
          ((A 0 0 : F) * (B 0 1 : F) + (A 0 1 : F) * (B 1 1 : F)) =
            (A 0 0 : F) * nB + (A 0 1 : F) * dB := by
        dsimp [nB, dB]; ring
      rw [hABd, hABn]
      by_cases hdB : dB = 0
      · have hnB : nB ≠ 0 := by
          intro h0
          have : (B 0 0 : F) * dB - (B 1 0 : F) * nB =
              (B 0 0 : F) * (B 1 1 : F) - (B 0 1 : F) * (B 1 0 : F) := by
            dsimp [nB, dB]; ring
          rw [hdB, h0, hBF] at this
          simp at this
        rw [if_pos hdB]
        dsimp only [evalMat]
        rw [hdB, mul_zero, add_zero, mul_zero, add_zero]
        by_cases ha10 : (A 1 0 : F) = 0
        · simp [ha10]
        · have hne : (A 1 0 : F) * nB ≠ 0 := mul_ne_zero ha10 hnB
          simp only [ha10, ↓reduceIte, hne, Option.some.injEq]
          field_simp [ha10, hnB]
      · rw [if_neg hdB]
        dsimp only [evalMat]
        have hden : (A 1 0 : F) * (nB / dB) + (A 1 1 : F) =
            ((A 1 0 : F) * nB + (A 1 1 : F) * dB) / dB := by
          field_simp [hdB]
        have hnum : (A 0 0 : F) * (nB / dB) + (A 0 1 : F) =
            ((A 0 0 : F) * nB + (A 0 1 : F) * dB) / dB := by
          field_simp [hdB]
        by_cases hab : (A 1 0 : F) * nB + (A 1 1 : F) * dB = 0
        · simp [hden, hab]
        · have hden_ne : (A 1 0 : F) * (nB / dB) + (A 1 1 : F) ≠ 0 := by
            rw [hden]; exact div_ne_zero hab hdB
          simp only [hab, ↓reduceIte, hden_ne, Option.some.injEq]
          rw [hnum, hden]
          field_simp [hdB, hab]

theorem evalPrefixAux_eq_evalMat (F : Type*) [Field F] [DecidableEq F] {d : ℕ} (w : Word d) :
    ∀ (k : ℕ) (hk : k ≤ d) (x : ProjectivePoint F),
      evalPrefixAux F w k hk x = evalMat F (prefixMatAux w k hk) x
  | 0, _, x => (evalMat_one F x).symm
  | k + 1, hk, x => by
      simp only [evalPrefixAux, prefixMatAux]
      rw [evalPrefixAux_eq_evalMat F w k (Nat.le_of_succ_le hk) x,
        evalMat_mul F (det_liftMat _) (det_prefixMatAux w k (Nat.le_of_succ_le hk)),
        evalMat_liftMat]

/-- Prefix evaluation `G_k` agrees with the fractional-linear action of `G̃_k`. -/
theorem evalPrefix_eq_evalMat (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) (x : ProjectivePoint F) :
    evalPrefix F w k x = evalMat F (prefixMat w k) x :=
  evalPrefixAux_eq_evalMat F w k.val (Nat.le_of_lt_succ k.isLt) x

/-- The `k`-th prefix pole `z_k(w)` over any field `F` is represented by `v_k(w) = (d_k, -c_k)`. -/
theorem prefixPole_eq_projOfVec (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (k : Fin (d + 1)) :
    prefixPole F w k = projOfVec F (poleVec w k) := by
  symm
  rw [← evalPrefix_eq_none_iff F w k, evalPrefix_eq_evalMat]
  dsimp [projOfVec, poleVec]
  rw [Int.cast_neg]
  by_cases hc : (prefixMat w k 1 0 : F) = 0
  · simp [evalMat, hc]
  · have hnc : -(prefixMat w k 1 0 : F) ≠ 0 := neg_ne_zero.mpr hc
    rw [if_neg hnc]
    simp only [evalMat]
    have hzero : (prefixMat w k 1 0 : F) *
        ((prefixMat w k 1 1 : F) / -(prefixMat w k 1 0 : F)) +
        (prefixMat w k 1 1 : F) = 0 := by
      field_simp [hc]
      ring
    exact if_pos hzero

/-- Determinant `det(u, v) = u₁ v₂ - u₂ v₁` of two integral pole vectors. -/
def poleDet (u v : ℤ × ℤ) : ℤ := u.1 * v.2 - u.2 * v.1

theorem projOfVec_eq_iff_det_eq_zero (F : Type*) [Field F] [DecidableEq F]
    {u v : ℤ × ℤ} (hu : (u.1 : F) ≠ 0 ∨ (u.2 : F) ≠ 0)
    (hv : (v.1 : F) ≠ 0 ∨ (v.2 : F) ≠ 0) :
    projOfVec F u = projOfVec F v ↔ ((poleDet u v : ℤ) : F) = 0 := by
  dsimp [projOfVec, poleDet]
  push_cast
  by_cases hu2 : (u.2 : F) = 0
  · have hu1 : (u.1 : F) ≠ 0 := hu.resolve_right (not_not.mpr hu2)
    by_cases hv2 : (v.2 : F) = 0
    · simp [hu2, hv2]
    · simp [hu2, hv2, hu1]
  · by_cases hv2 : (v.2 : F) = 0
    · have hv1 : (v.1 : F) ≠ 0 := hv.resolve_right (not_not.mpr hv2)
      simp [hu2, hv2, hv1]
    · simp only [hu2, hv2, ↓reduceIte, Option.some.injEq]
      constructor
      · intro h
        have h' := (div_eq_div_iff hu2 hv2).mp h
        exact sub_eq_zero.mpr (by rw [h', mul_comm])
      · intro h
        have h' := sub_eq_zero.mp h
        exact (div_eq_div_iff hu2 hv2).mpr (by rw [h', mul_comm])

/-- **Section 3.1 determinant collision criterion**: over every field `F`,
`z_i(w) = z_j(w) ↔ det(v_i(w), v_j(w)) = 0` in `F`. -/
theorem prefixPole_eq_iff_det_eq_zero (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (i j : Fin (d + 1)) :
    prefixPole F w i = prefixPole F w j ↔
      ((poleDet (poleVec w i) (poleVec w j) : ℤ) : F) = 0 := by
  rw [prefixPole_eq_projOfVec, prefixPole_eq_projOfVec]
  exact projOfVec_eq_iff_det_eq_zero F (poleVec_cast_ne_zero F w i) (poleVec_cast_ne_zero F w j)

/-- Explicit `SL₂(ℤ)` inverse `adjugate`. -/
def invSL2 (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![M 1 1, -M 0 1; -M 1 0, M 0 0]

theorem prefixMat_mul_invSL2 {d : ℕ} (w : Word d) (i : Fin (d + 1)) :
    prefixMat w i * invSL2 (prefixMat w i) = 1 := by
  have hdet : prefixMat w i 0 0 * prefixMat w i 1 1 -
      prefixMat w i 0 1 * prefixMat w i 1 0 = 1 := by
    have h := det_prefixMat w i; rwa [Matrix.det_fin_two] at h
  ext r c
  fin_cases r <;> fin_cases c <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, invSL2] <;> linarith

/-- Subword entry identity `(G̃_j G̃_i⁻¹)_{21} = -det(v_i, v_j)` (Section 3.1). -/
theorem subword_entry21_eq_neg_poleDet {d : ℕ} (w : Word d) (i j : Fin (d + 1)) :
    (prefixMat w j * invSL2 (prefixMat w i)) 1 0 =
      -poleDet (poleVec w i) (poleVec w j) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, invSL2, poleDet, poleVec,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ## Section 3.2: Characteristic-zero generic profile and Proposition 3.2 -/

/-- Consecutive prefix poles never agree over any field `F`. -/
theorem consecutive_poles_ne (F : Type*) [Field F] [DecidableEq F] {d : ℕ}
    (w : Word d) (i : Fin d) :
    prefixPole F w i.castSucc ≠ prefixPole F w i.succ := by
  intro h
  have h1 : evalPrefix F w i.succ (prefixPole F w i.castSucc) = none := by
    rw [h]; exact evalPrefix_inv_right F w i.succ none
  rw [evalPrefix_succ] at h1
  have h0 : evalPrefix F w i.castSucc (prefixPole F w i.castSucc) = none :=
    evalPrefix_inv_right F w i.castSucc none
  rw [h0] at h1
  exact evalGen_ne_infinity_of_infinity F (w i) h1

/-- Supported sector paths of depth `d` have cardinality `F_{d+3}` (Lemma 2.2, pure kernel). -/
private theorem supportedPath_end_counts (d : ℕ) :
    ((Finset.univ.filter (fun s : SectorPath d => SupportedPath s ∧ s (Fin.last d) = 0)).card,
     (Finset.univ.filter (fun s : SectorPath d => SupportedPath s ∧ s (Fin.last d) = 1)).card) =
    (Nat.fib (d + 1), Nat.fib (d + 2)) := by
  induction d with
  | zero =>
      have h0 : (Finset.univ.filter (fun s : SectorPath 0 =>
          SupportedPath s ∧ s (Fin.last 0) = 0)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => 0, ?_⟩
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hs⟩
          funext i
          rw [Fin.eq_zero i]
          exact hs
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, rfl⟩
      have h1 : (Finset.univ.filter (fun s : SectorPath 0 =>
          SupportedPath s ∧ s (Fin.last 0) = 1)).card = 1 := by
        rw [Finset.card_eq_one]
        refine ⟨fun _ => 1, ?_⟩
        ext s
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hs⟩
          funext i
          rw [Fin.eq_zero i]
          exact hs
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, rfl⟩
      rw [h0, h1]
      rfl
  | succ d ih =>
      have ih0 := congrArg Prod.fst ih
      have ih1 := congrArg Prod.snd ih
      dsimp at ih0 ih1
      have h0_eq :
          (Finset.univ.filter (fun s : SectorPath (d + 1) =>
            SupportedPath s ∧ s (Fin.last (d + 1)) = 0)).card =
          (Finset.univ.filter (fun s : SectorPath d =>
            SupportedPath s ∧ s (Fin.last d) = 1)).card := by
        refine Finset.card_bij (fun s _ => Fin.init s) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          refine ⟨fun i => ?_, ?_⟩
          · have hi := hs.1 i.castSucc
            rw [Fin.succ_castSucc] at hi
            exact hi
          · have hlast := hs.1 (Fin.last d)
            rcases sector_cases (s (Fin.last d).castSucc) with hc | hc
            · exfalso
              exact hlast ⟨hc, hs.2⟩
            · simpa [Fin.init] using hc
        · intro s1 hs1 s2 hs2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hs1.2, hs2.2]
          · exact congrFun heq j
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨Fin.snoc (α := fun _ => Sector) t (0 : Sector), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
          refine ⟨fun i => ?_, trivial⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rintro ⟨hc, _⟩
            have : t (Fin.last d) = 0 := by simpa [Fin.snoc_castSucc] using hc
            rw [ht.2] at this
            exact absurd this (by decide)
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ht.1 j
      have h1_eq :
          (Finset.univ.filter (fun s : SectorPath (d + 1) =>
            SupportedPath s ∧ s (Fin.last (d + 1)) = 1)).card =
          (Finset.univ.filter (fun s : SectorPath d => SupportedPath s)).card := by
        refine Finset.card_bij (fun s _ => Fin.init s) ?_ ?_ ?_
        · intro s hs
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
          intro i
          have hi := hs.1 i.castSucc
          rw [Fin.succ_castSucc] at hi
          exact hi
        · intro s1 hs1 s2 hs2 heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs1 hs2
          funext i
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rw [hs1.2, hs2.2]
          · exact congrFun heq j
        · intro t ht
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
          refine ⟨Fin.snoc (α := fun _ => Sector) t (1 : Sector), ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.snoc_last]
          refine ⟨fun i => ?_, trivial⟩
          refine Fin.lastCases ?_ (fun j => ?_) i
          · rintro ⟨_, h1⟩
            simp [Fin.snoc_last] at h1
          · rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact ht j
      have hsplit :
          (Finset.univ.filter (fun s : SectorPath d => SupportedPath s)).card =
          (Finset.univ.filter (fun s : SectorPath d =>
            SupportedPath s ∧ s (Fin.last d) = 0)).card +
          (Finset.univ.filter (fun s : SectorPath d =>
            SupportedPath s ∧ s (Fin.last d) = 1)).card := by
        rw [← Finset.card_union_of_disjoint]
        · congr 1
          ext s
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          constructor
          · intro hs
            rcases sector_cases (s (Fin.last d)) with h0 | h1
            · exact Or.inl ⟨hs, h0⟩
            · exact Or.inr ⟨hs, h1⟩
          · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
        · rw [Finset.disjoint_left]
          intro s hs0 hs1
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs0 hs1
          rw [hs0.2] at hs1
          exact absurd hs1.2 (by decide)
      apply Prod.ext
      · dsimp
        rw [h0_eq, ih1]
      · dsimp
        rw [h1_eq, hsplit, ih0, ih1, ← Nat.fib_add_two]

/-- Number of supported sector paths of depth `d` is `F_{d+3}`. -/
theorem card_supportedPaths (d : ℕ) :
    (Finset.univ.filter (@SupportedPath d)).card = Nat.fib (d + 3) := by
  have h := supportedPath_end_counts d
  have h0 := congrArg Prod.fst h
  have h1 := congrArg Prod.snd h
  dsimp at h0 h1
  have hsplit :
      (Finset.univ.filter (@SupportedPath d)).card =
      (Finset.univ.filter (fun s : SectorPath d =>
        SupportedPath s ∧ s (Fin.last d) = 0)).card +
      (Finset.univ.filter (fun s : SectorPath d =>
        SupportedPath s ∧ s (Fin.last d) = 1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro hs
        rcases sector_cases (s (Fin.last d)) with h0' | h1'
        · exact Or.inl ⟨hs, h0'⟩
        · exact Or.inr ⟨hs, h1'⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    · rw [Finset.disjoint_left]
      intro s hs0 hs1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs0 hs1
      rw [hs0.2] at hs1
      exact absurd hs1.2 (by decide)
  rw [hsplit, h0, h1, ← Nat.fib_add_two]

/-- Supported labelled routes `ℬ_d`. -/
def supportedRoutes (d : ℕ) : Finset (Route d) :=
  Finset.univ.filter (fun r => SupportedPath r.2)

/-- `|ℬ_d| = 3^d F_{d+3}` (Lemma 2.2, pure kernel). -/
theorem card_supportedRoutes (d : ℕ) :
    (supportedRoutes d).card = 3 ^ d * Nat.fib (d + 3) := by
  have heq : supportedRoutes d =
      (Finset.univ : Finset (Word d)) ×ˢ (Finset.univ.filter (@SupportedPath d)) := by
    ext r
    simp [supportedRoutes]
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, card_supportedPaths]
  have hlabel : Fintype.card Label = 3 := by decide
  rw [hlabel]

/-- Characteristic-zero generic zero-route set `𝒵_d^{gen}` over `ℚ`. -/
noncomputable def genericZeroRoutes (d : ℕ) : Finset (Route d) :=
  Finset.univ.filter (fun r => SupportedPath r.2 ∧ Surv ℚ r.1 r.2 = ∅)

/-- Number of distinct rational prefix poles `c(w) = |{z_0(w), …, z_d(w)}|`. -/
def distinctRatPoleCount {d : ℕ} (w : Word d) : ℕ :=
  (Finset.univ.image (prefixPole ℚ w)).card

/-- All-finite sector path `11⋯1`. -/
def allFinitePath (d : ℕ) : SectorPath d := fun _ => 1

/-- Sector path induced by starting at a rational pole `p`. -/
def poleClassPath {d : ℕ} (w : Word d) (p : ProjectivePoint ℚ) : SectorPath d :=
  fun k => if prefixPole ℚ w k = p then 0 else 1

private theorem surv_allFinite_nonempty_rat {d : ℕ} (w : Word d) :
    (Surv ℚ w (allFinitePath d)).Nonempty := by
  have hempty : forcedIdx (allFinitePath d) = ∅ := by
    ext k
    simp [forcedIdx, allFinitePath]
  rw [theorem3_1_forced_empty ℚ w (allFinitePath d) hempty]
  have hfin : (Set.range (prefixPole ℚ w)).Finite := Set.finite_range _
  have hinf : (Set.univ : Set (ProjectivePoint ℚ)).Infinite := Set.infinite_univ
  obtain ⟨x, _, hx⟩ := (hinf.sdiff hfin).nonempty
  exact ⟨x, hx⟩

private theorem card_nonzeroPaths_for_word_rat {d : ℕ} (w : Word d) :
    (Finset.univ.filter (fun s : SectorPath d =>
      SupportedPath s ∧ (Surv ℚ w s).Nonempty)).card =
    distinctRatPoleCount w + 1 := by
  let P : Finset (ProjectivePoint ℚ) := Finset.univ.image (prefixPole ℚ w)
  let polePaths : Finset (SectorPath d) := P.image (poleClassPath w)
  have hnotmem : allFinitePath d ∉ polePaths := by
    simp only [polePaths, Finset.mem_image, P, Finset.mem_univ, true_and, not_exists]
    rintro p ⟨⟨k, hk⟩, heq⟩
    have hpk := congrFun heq k
    simp [poleClassPath, allFinitePath, hk] at hpk
  have hinj : Set.InjOn (poleClassPath w) (P : Set (ProjectivePoint ℚ)) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, P, Finset.mem_image, Finset.mem_univ, true_and] at hp1
    rcases hp1 with ⟨k, rfl⟩
    have hk := congrFun heq k
    simp only [poleClassPath, ↓reduceIte] at hk
    by_contra hne
    rw [if_neg hne] at hk
    exact absurd hk (by decide)
  have hset :
      Finset.univ.filter (fun s : SectorPath d =>
        SupportedPath s ∧ (Surv ℚ w s).Nonempty) =
      insert (allFinitePath d) polePaths := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      polePaths, Finset.mem_image, P]
    constructor
    · rintro ⟨_, ⟨x, hx⟩⟩
      by_cases hfor : (forcedIdx s).Nonempty
      · rcases hfor with ⟨k0, hk0⟩
        right
        refine ⟨prefixPole ℚ w k0, ⟨k0, rfl⟩, ?_⟩
        have hchar := (theorem3_1_forced_nonempty ℚ w s hk0).2
        have hcond : (∀ i ∈ forcedIdx s, prefixPole ℚ w i = prefixPole ℚ w k0) ∧
            (∀ j ∈ forbiddenIdx s, prefixPole ℚ w j ≠ prefixPole ℚ w k0) := by
          by_contra hnc
          have hem := hchar hnc
          rw [hem] at hx
          exact hx
        ext k
        rcases sector_cases (s k) with hsk | hsk
        · have heq := hcond.1 k hsk
          simp [poleClassPath, heq, hsk]
        · have hne := hcond.2 k hsk
          simp [poleClassPath, hne, hsk]
      · left
        ext k
        rcases sector_cases (s k) with hsk | hsk
        · exact absurd ⟨k, hsk⟩ hfor
        · simp [allFinitePath, hsk]
    · rintro (rfl | ⟨p, ⟨k0, rfl⟩, rfl⟩)
      · refine ⟨fun i ⟨h0, _⟩ => by simp [allFinitePath] at h0,
          surv_allFinite_nonempty_rat w⟩
      · refine ⟨fun i ⟨h0, h1⟩ => ?_, ?_⟩
        · simp only [poleClassPath] at h0 h1
          have hi0 : prefixPole ℚ w i.castSucc = prefixPole ℚ w k0 := by
            by_contra hne; rw [if_neg hne] at h0; exact absurd h0 (by decide)
          have hi1 : prefixPole ℚ w i.succ = prefixPole ℚ w k0 := by
            by_contra hne; rw [if_neg hne] at h1; exact absurd h1 (by decide)
          exact consecutive_poles_ne ℚ w i (hi0.trans hi1.symm)
        · have hk0 : k0 ∈ forcedIdx (poleClassPath w (prefixPole ℚ w k0)) := by
            simp [forcedIdx, poleClassPath]
          have hsurv := (theorem3_1_forced_nonempty ℚ w
            (poleClassPath w (prefixPole ℚ w k0)) hk0).1 ⟨?_, ?_⟩
          · rw [hsurv]; exact Set.singleton_nonempty _
          · intro i hi
            change poleClassPath w (prefixPole ℚ w k0) i = 0 at hi
            simp only [poleClassPath] at hi
            by_contra hne; rw [if_neg hne] at hi; exact absurd hi (by decide)
          · intro j hj
            change poleClassPath w (prefixPole ℚ w k0) j = 1 at hj
            simp only [poleClassPath] at hj
            intro heq; rw [if_pos heq] at hj; exact absurd hj (by decide)
  rw [hset, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injOn hinj]
  rfl

/-- **Proposition 3.2 (Generic zero-route count)**:
`|𝒵_d^{gen}| = 3^d F_{d+3} - ∑_{w ∈ A^d} (c(w) + 1)`. -/
theorem proposition3_2_generic_zero_count (d : ℕ) :
    (genericZeroRoutes d).card =
      3 ^ d * Nat.fib (d + 3) - ∑ w : Word d, (distinctRatPoleCount w + 1) := by
  let nzRoutes : Finset (Route d) :=
    Finset.univ.filter (fun r => SupportedPath r.2 ∧ (Surv ℚ r.1 r.2).Nonempty)
  have hdisj : Disjoint (genericZeroRoutes d) nzRoutes := by
    rw [Finset.disjoint_left]
    intro r h0 h1
    simp only [genericZeroRoutes, nzRoutes, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1
    rw [h0.2] at h1
    exact Set.not_nonempty_empty h1.2
  have hunion : genericZeroRoutes d ∪ nzRoutes = supportedRoutes d := by
    ext r
    simp only [Finset.mem_union, genericZeroRoutes, nzRoutes, supportedRoutes,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hne : (Surv ℚ r.1 r.2).Nonempty
      · exact Or.inr ⟨h, hne⟩
      · exact Or.inl ⟨h, Set.not_nonempty_iff_eq_empty.mp hne⟩
  have hsum : (genericZeroRoutes d).card + nzRoutes.card = 3 ^ d * Nat.fib (d + 3) := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_supportedRoutes]
  have hnz : nzRoutes.card = ∑ w : Word d, (distinctRatPoleCount w + 1) := by
    have hsigma :
        nzRoutes.card =
          ∑ w : Word d,
            (Finset.univ.filter (fun s : SectorPath d =>
              SupportedPath s ∧ (Surv ℚ w s).Nonempty)).card := by
      have hbi : nzRoutes =
          Finset.univ.biUnion (fun w : Word d =>
            (Finset.univ.filter (fun s : SectorPath d =>
              SupportedPath s ∧ (Surv ℚ w s).Nonempty)).image (fun s => (w, s))) := by
        ext ⟨w, s⟩
        simp [nzRoutes]
      rw [hbi, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun w _ => ?_
        rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]
      · intro w1 _ w2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        simp only [Finset.mem_image] at hr1 hr2
        rcases hr1 with ⟨s1, _, rfl⟩
        rcases hr2 with ⟨s2, _, heq⟩
        exact hne (Prod.mk.inj heq).1.symm
    rw [hsigma]
    refine Finset.sum_congr rfl fun w _ => card_nonzeroPaths_for_word_rat w
  omega

end Paper21
