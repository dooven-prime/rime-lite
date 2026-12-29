import Mathlib
import Paper21.IntegralPoles

/-!
# Paper XXI v2.0 — Fixed-depth stability (Theorem 4.1) and nested exclusion sets (Corollary 4.2)

* `detSpectrum d` (`D_d`): nonzero `|det(v_i(w), v_j(w))|` for `w ∈ A^d`, `0 ≤ i < j ≤ d`.
* `exclPrimes d` (`E_d`): prime divisors of elements of `D_d`.
* **Theorem 4.1**: if `char F ∉ E_d` and `|F| > d`, then `𝒵_d(F) = 𝒵_d^{gen}`.
* **Corollary 4.2**: `D_d ⊆ D_{d+1}` and `E_d ⊆ E_{d+1}` for every `d`.
-/

namespace Paper21

open Formalization.UniformModularZeroRoute
open scoped Classical

/-- Finite determinant spectrum `D_d` at depth `d`. -/
def detSpectrum (d : ℕ) : Finset ℕ :=
  Finset.univ.biUnion fun w : Word d =>
    Finset.univ.biUnion fun i : Fin (d + 1) =>
      (Finset.univ.filter fun j : Fin (d + 1) =>
        i < j ∧ poleDet (poleVec w i) (poleVec w j) ≠ 0).image
        (fun j => (poleDet (poleVec w i) (poleVec w j)).natAbs)

/-- Sufficient excluded prime set `E_d = {p prime : ∃ m ∈ D_d, p ∣ m}`. -/
def exclPrimes (d : ℕ) : Finset ℕ :=
  (detSpectrum d).biUnion Nat.primeFactors

/-- Zero-route set `𝒵_d(F)` over a finite field `F`. -/
noncomputable def zeroRoutesFin (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Route d) :=
  Finset.univ.filter (fun r => SupportedPath r.2 ∧ Surv F r.1 r.2 = ∅)

private theorem poleDet_antisymm (u v : ℤ × ℤ) : poleDet u v = -poleDet v u := by
  dsimp [poleDet]; ring

theorem pole_eq_iff_rat_of_not_mem_exclPrimes
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d)
    (w : Word d) (i j : Fin (d + 1)) :
    prefixPole F w i = prefixPole F w j ↔ prefixPole ℚ w i = prefixPole ℚ w j := by
  rw [prefixPole_eq_iff_det_eq_zero F, prefixPole_eq_iff_det_eq_zero ℚ]
  have hrat : ((poleDet (poleVec w i) (poleVec w j) : ℤ) : ℚ) = 0 ↔
      poleDet (poleVec w i) (poleVec w j) = 0 := Int.cast_eq_zero
  rw [hrat]
  constructor
  · intro hF
    by_contra hne
    have hlt_or : i < j ∨ j < i := by
      rcases lt_trichotomy i j with h | rfl | h
      · exact Or.inl h
      · exact absurd (by dsimp [poleDet]; ring) hne
      · exact Or.inr h
    have hmemD : (poleDet (poleVec w i) (poleVec w j)).natAbs ∈ detSpectrum d := by
      rcases hlt_or with hij | hji
      · simp only [detSpectrum, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_filter]
        exact ⟨w, i, j, ⟨hij, hne⟩, rfl⟩
      · have hne' : poleDet (poleVec w j) (poleVec w i) ≠ 0 := by
          rw [poleDet_antisymm] at hne; exact neg_ne_zero.mp hne
        have habs : (poleDet (poleVec w j) (poleVec w i)).natAbs =
            (poleDet (poleVec w i) (poleVec w j)).natAbs := by
          rw [poleDet_antisymm, Int.natAbs_neg]
        simp only [detSpectrum, Finset.mem_biUnion, Finset.mem_univ, true_and,
          Finset.mem_image, Finset.mem_filter]
        exact ⟨w, j, i, ⟨hji, hne'⟩, habs⟩
    have hp_prime : Nat.Prime (ringChar F) := by
      rcases CharP.char_is_prime_or_zero F (ringChar F) with hpr | h0
      · exact hpr
      · exfalso
        have : CharP F 0 := h0 ▸ ringChar.charP F
        have : CharZero F := CharP.charP_to_charZero F
        exact not_finite F
    have hdvd_int : (ringChar F : ℤ) ∣ poleDet (poleVec w i) (poleVec w j) :=
      (CharP.intCast_eq_zero_iff F (ringChar F) _).mp hF
    have hdvd_nat : ringChar F ∣ (poleDet (poleVec w i) (poleVec w j)).natAbs :=
      Int.natCast_dvd.mp hdvd_int
    have habs_ne : (poleDet (poleVec w i) (poleVec w j)).natAbs ≠ 0 :=
      Int.natAbs_ne_zero.mpr hne
    have hmemE : ringChar F ∈ exclPrimes d := by
      simp only [exclPrimes, Finset.mem_biUnion]
      exact ⟨(poleDet (poleVec w i) (poleVec w j)).natAbs, hmemD,
        Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd_nat, habs_ne⟩⟩
    exact hp hmemE
  · intro h0
    simp [h0]

/-- **Theorem 4.1 (Fixed-depth stability of the labelled zero-route set)**:
if `char F ∉ E_d` and `|F| > d`, then `𝒵_d(F) = 𝒵_d^{gen}`. -/
theorem theorem4_1_stability
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d) (hq : d < Fintype.card F) :
    zeroRoutesFin F d = genericZeroRoutes d := by
  ext ⟨w, s⟩
  simp only [zeroRoutesFin, genericZeroRoutes, Finset.mem_filter, Finset.mem_univ, true_and]
  apply and_congr_right
  intro _
  by_cases hfor : (forcedIdx s).Nonempty
  · rcases hfor with ⟨k0, hk0⟩
    have hiffF : Surv F w s = ∅ ↔
        ¬ ((∀ i ∈ forcedIdx s, prefixPole F w i = prefixPole F w k0) ∧
           (∀ j ∈ forbiddenIdx s, prefixPole F w j ≠ prefixPole F w k0)) := by
      constructor
      · intro hem hcond
        have hsing := (theorem3_1_forced_nonempty F w s hk0).1 hcond
        rw [hem] at hsing
        exact Set.singleton_ne_empty _ hsing.symm
      · exact (theorem3_1_forced_nonempty F w s hk0).2
    have hiffQ : Surv ℚ w s = ∅ ↔
        ¬ ((∀ i ∈ forcedIdx s, prefixPole ℚ w i = prefixPole ℚ w k0) ∧
           (∀ j ∈ forbiddenIdx s, prefixPole ℚ w j ≠ prefixPole ℚ w k0)) := by
      constructor
      · intro hem hcond
        have hsing := (theorem3_1_forced_nonempty ℚ w s hk0).1 hcond
        rw [hem] at hsing
        exact Set.singleton_ne_empty _ hsing.symm
      · exact (theorem3_1_forced_nonempty ℚ w s hk0).2
    rw [hiffF, hiffQ]
    apply not_congr
    apply and_congr
    · refine forall₂_congr fun i _ => pole_eq_iff_rat_of_not_mem_exclPrimes F hp w i k0
    · refine forall₂_congr fun j _ => not_congr (pole_eq_iff_rat_of_not_mem_exclPrimes F hp w j k0)
  · have hempty : forcedIdx s = ∅ := Set.not_nonempty_iff_eq_empty.mp hfor
    have hneQ : Surv ℚ w s ≠ ∅ := by
      rw [theorem3_1_forced_empty ℚ w s hempty]
      have hfin : (Set.range (prefixPole ℚ w)).Finite := Set.finite_range _
      have hinf : (Set.univ : Set (ProjectivePoint ℚ)).Infinite := Set.infinite_univ
      obtain ⟨x, _, hx⟩ := (hinf.sdiff hfin).nonempty
      exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
    have hneF : Surv F w s ≠ ∅ := by
      rw [theorem3_1_forced_empty F w s hempty]
      have hcard_img : (Finset.univ.image (prefixPole F w)).card ≤ d + 1 := by
        calc (Finset.univ.image (prefixPole F w)).card
            ≤ (Finset.univ : Finset (Fin (d + 1))).card := Finset.card_image_le
          _ = d + 1 := by simp
      have hcard_univ : d + 1 < (Finset.univ : Finset (ProjectivePoint F)).card := by
        rw [Finset.card_univ, Fintype.card_option]
        omega
      have hlt : (Finset.univ.image (prefixPole F w)).card <
          (Finset.univ : Finset (ProjectivePoint F)).card := lt_of_le_of_lt hcard_img hcard_univ
      obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      apply Set.nonempty_iff_ne_empty.mp
      refine ⟨x, ?_⟩
      simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
      intro k hk
      exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)
    simp [hneF, hneQ]

private theorem prefixMatAux_snoc {d : ℕ} (w : Word d) (a : Label) :
    ∀ (k : ℕ) (hk : k ≤ d),
      prefixMatAux (Fin.snoc (α := fun _ => Label) w a) k (Nat.le_succ_of_le hk) =
        prefixMatAux w k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [prefixMatAux]
      have hsnoc : (Fin.snoc (α := fun _ => Label) w a) ⟨k, Nat.le_succ_of_le hk⟩ = w ⟨k, hk⟩ :=
        Fin.snoc_castSucc (α := fun _ => Label) a w ⟨k, hk⟩
      rw [hsnoc, prefixMatAux_snoc w a k (Nat.le_of_succ_le hk)]

private theorem poleVec_snoc {d : ℕ} (w : Word d) (a : Label) (k : Fin (d + 1)) :
    poleVec (Fin.snoc (α := fun _ => Label) w a) k.castSucc = poleVec w k := by
  simp only [poleVec, prefixMat, Fin.val_castSucc]
  rw [prefixMatAux_snoc]

/-- **Corollary 4.2 (Monotonicity of `D_d`)**: `D_d ⊆ D_{d+1}` for all `d`. -/
theorem corollary4_2_detSpectrum_mono (d : ℕ) :
    detSpectrum d ⊆ detSpectrum (d + 1) := by
  intro m hm
  simp only [detSpectrum, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter] at hm ⊢
  rcases hm with ⟨w, i, j, ⟨hij, hne⟩, rfl⟩
  refine ⟨Fin.snoc (α := fun _ => Label) w .S, i.castSucc, j.castSucc, ⟨?_, ?_⟩, ?_⟩
  · exact Fin.castSucc_lt_castSucc_iff.mpr hij
  · rwa [poleVec_snoc, poleVec_snoc]
  · rw [poleVec_snoc, poleVec_snoc]

/-- **Corollary 4.2 (Monotonicity of `E_d`)**: `E_d ⊆ E_{d+1}` for all `d`. -/
theorem corollary4_2_exclPrimes_mono (d : ℕ) :
    exclPrimes d ⊆ exclPrimes (d + 1) := by
  intro p hp
  simp only [exclPrimes, Finset.mem_biUnion] at hp ⊢
  rcases hp with ⟨m, hm, hpm⟩
  exact ⟨m, corollary4_2_detSpectrum_mono d hm, hpm⟩

end Paper21
