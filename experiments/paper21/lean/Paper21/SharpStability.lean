import Mathlib
import Paper21.Stability
import Paper21.ReturnWordCount

/-!
# Paper XXI v2.0 — Sharp fixed-depth stability

* Necessity of the excluded prime set `E_d`.
* Sharp size test `q + 1 > c_max(d)`.
* Nontrivial finite extensions: profile equality iff `p ∉ E_d`.
-/

namespace Paper21

open Formalization.UniformModularZeroRoute
open scoped Classical

/-- Maximal number of distinct rational prefix poles at depth `d`. -/
def cMax (d : ℕ) : ℕ :=
  Finset.univ.sup (distinctRatPoleCount (d := d))

theorem distinctRatPoleCount_le_cMax {d : ℕ} (w : Word d) :
    distinctRatPoleCount w ≤ cMax d :=
  Finset.le_sup (Finset.mem_univ w)

theorem cMax_le_succ (d : ℕ) : cMax d ≤ d + 1 := by
  refine Finset.sup_le fun w _ => ?_
  exact (Finset.card_image_le (s := (Finset.univ : Finset (Fin (d + 1))))
    (f := prefixPole ℚ w)).trans_eq (by simp)

theorem exists_word_cMax (d : ℕ) : ∃ w : Word d, distinctRatPoleCount w = cMax d := by
  have hne : (Finset.univ : Finset (Word d)).Nonempty := ⟨fun _ => .S, Finset.mem_univ _⟩
  obtain ⟨w, _, hw⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Word d)) hne
    (distinctRatPoleCount (d := d))
  exact ⟨w, hw.symm⟩

/-- Pole-class sector path attached to a rational prefix pole is supported. -/
theorem supported_poleClassPath {d : ℕ} (w : Word d) (p : ProjectivePoint ℚ) :
    SupportedPath (poleClassPath w p) := by
  intro i h
  have hi0 : prefixPole ℚ w i.castSucc = p := by
    have := h.1
    simp only [poleClassPath] at this
    by_contra hne
    rw [if_neg hne] at this
    exact absurd this (by decide)
  have hi1 : prefixPole ℚ w i.succ = p := by
    have := h.2
    simp only [poleClassPath] at this
    by_contra hne
    rw [if_neg hne] at this
    exact absurd this (by decide)
  exact consecutive_poles_ne ℚ w i (hi0.trans hi1.symm)

theorem surv_poleClassPath_rat_nonempty {d : ℕ} (w : Word d) (k0 : Fin (d + 1)) :
    (Surv ℚ w (poleClassPath w (prefixPole ℚ w k0))).Nonempty := by
  let s := poleClassPath w (prefixPole ℚ w k0)
  have hk0 : k0 ∈ forcedIdx s := by
    simp [forcedIdx, s, poleClassPath]
  have hcond :
      (∀ i ∈ forcedIdx s, prefixPole ℚ w i = prefixPole ℚ w k0) ∧
      (∀ j ∈ forbiddenIdx s, prefixPole ℚ w j ≠ prefixPole ℚ w k0) := by
    constructor
    · intro i hi
      change s i = 0 at hi
      simp only [s, poleClassPath] at hi
      by_contra hne
      rw [if_neg hne] at hi
      exact absurd hi (by decide)
    · intro j hj
      change s j = 1 at hj
      simp only [s, poleClassPath] at hj
      intro heq
      rw [if_pos heq] at hj
      exact absurd hj (by decide)
  have hsurv := (theorem3_1_forced_nonempty ℚ w s hk0).1 hcond
  rw [hsurv]
  exact Set.singleton_nonempty _

/-- If `p ∈ E_d`, some rational pole distinction collapses after reduction. -/
theorem exists_reduced_collision_of_mem_exclPrimes
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∈ exclPrimes d) :
    ∃ (w : Word d) (i j : Fin (d + 1)),
      prefixPole ℚ w i ≠ prefixPole ℚ w j ∧
      prefixPole F w i = prefixPole F w j := by
  simp only [exclPrimes, Finset.mem_biUnion] at hp
  rcases hp with ⟨m, hm, hpm⟩
  simp only [detSpectrum, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_filter] at hm
  rcases hm with ⟨w, i, j, ⟨_, hne⟩, hmabs⟩
  have hdvd_nat : ringChar F ∣ m := (Nat.mem_primeFactors.mp hpm).2.1
  have hdvd_abs : ringChar F ∣ (poleDet (poleVec w i) (poleVec w j)).natAbs := by
    simpa [hmabs] using hdvd_nat
  have hdvd_int : (ringChar F : ℤ) ∣ poleDet (poleVec w i) (poleVec w j) :=
    Int.natCast_dvd.mpr hdvd_abs
  have hFdet : ((poleDet (poleVec w i) (poleVec w j) : ℤ) : F) = 0 :=
    (CharP.intCast_eq_zero_iff F (ringChar F) _).mpr hdvd_int
  refine ⟨w, i, j, ?_, (prefixPole_eq_iff_det_eq_zero F w i j).mpr hFdet⟩
  intro heq
  have hdetQ : ((poleDet (poleVec w i) (poleVec w j) : ℤ) : ℚ) = 0 :=
    (prefixPole_eq_iff_det_eq_zero ℚ w i j).mp heq
  exact hne (Int.cast_eq_zero.mp hdetQ)

/-- **Necessity of `E_d`**: an excluded characteristic changes the labelled profile. -/
theorem exclPrimes_necessary
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∈ exclPrimes d) :
    zeroRoutesFin F d ≠ genericZeroRoutes d := by
  rcases exists_reduced_collision_of_mem_exclPrimes F hp with ⟨w, i, j, hQ, hF⟩
  let s := poleClassPath w (prefixPole ℚ w i)
  have hsupp : SupportedPath s := supported_poleClassPath w _
  have hQnz : Surv ℚ w s ≠ ∅ :=
    Set.nonempty_iff_ne_empty.mp (surv_poleClassPath_rat_nonempty w i)
  have hsi : s i = 0 := by simp [s, poleClassPath]
  have hsj : s j = 1 := by
    simp [s, poleClassPath, Ne.symm hQ]
  have hFz : Surv F w s = ∅ := by
    refine (theorem3_1_forced_nonempty F w s (k0 := i) hsi).2 ?_
    rintro ⟨_, hforb⟩
    exact hforb j hsj hF.symm
  have hmemF : (w, s) ∈ zeroRoutesFin F d := by
    simp [zeroRoutesFin, hsupp, hFz]
  have hnotQ : (w, s) ∉ genericZeroRoutes d := by
    simp [genericZeroRoutes, hsupp, hQnz]
  intro heq
  exact hnotQ (heq ▸ hmemF)

theorem distinctPoleCount_eq_rat_of_not_mem_exclPrimes
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d) (w : Word d) :
    (Finset.univ.image (prefixPole F w)).card = distinctRatPoleCount w := by
  have hpred :
      (Finset.univ.filter fun k : Fin (d + 1) =>
        ∀ i, i < k → prefixPole F w i ≠ prefixPole F w k) =
      (Finset.univ.filter fun k : Fin (d + 1) =>
        ∀ i, i < k → prefixPole ℚ w i ≠ prefixPole ℚ w k) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h i hik heq
      exact h i hik ((pole_eq_iff_rat_of_not_mem_exclPrimes F hp w i k).mpr heq)
    · intro h i hik heq
      exact h i hik ((pole_eq_iff_rat_of_not_mem_exclPrimes F hp w i k).mp heq)
  calc
    (Finset.univ.image (prefixPole F w)).card
        = (Finset.univ.filter fun k : Fin (d + 1) =>
            ∀ i, i < k → prefixPole F w i ≠ prefixPole F w k).card :=
          card_image_eq_firstOccurrences (prefixPole F w)
    _ = (Finset.univ.filter fun k : Fin (d + 1) =>
            ∀ i, i < k → prefixPole ℚ w i ≠ prefixPole ℚ w k).card := by
          rw [hpred]
    _ = distinctRatPoleCount w :=
          (card_image_eq_firstOccurrences (prefixPole ℚ w)).symm

theorem allFinite_surv_nonempty_of_card
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d)
    (hcard : (Finset.univ.image (prefixPole F w)).card <
      Fintype.card (ProjectivePoint F)) :
    Surv F w (allFinitePath d) ≠ ∅ := by
  have hempty : forcedIdx (allFinitePath d) = ∅ := by
    ext k; simp [forcedIdx, allFinitePath]
  rw [theorem3_1_forced_empty F w (allFinitePath d) hempty]
  have hlt :
      (Finset.univ.image (prefixPole F w)).card <
        (Finset.univ : Finset (ProjectivePoint F)).card := by
    simpa [Finset.card_univ] using hcard
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine Set.nonempty_iff_ne_empty.mp ⟨x, ?_⟩
  simp only [Set.mem_compl_iff, Set.mem_range, not_exists]
  intro k hk
  exact hx (Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hk⟩)

theorem allFinite_surv_empty_of_card
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d)
    (hcard : Fintype.card (ProjectivePoint F) ≤
      (Finset.univ.image (prefixPole F w)).card) :
    Surv F w (allFinitePath d) = ∅ := by
  have hempty : forcedIdx (allFinitePath d) = ∅ := by
    ext k; simp [forcedIdx, allFinitePath]
  rw [theorem3_1_forced_empty F w (allFinitePath d) hempty]
  have himg : Finset.univ.image (prefixPole F w) = Finset.univ :=
    Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) hcard)
  ext x
  simp only [Set.mem_compl_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false,
    not_not]
  have : x ∈ Finset.univ.image (prefixPole F w) := by
    simp [himg]
  simpa [Finset.mem_image] using this

/-- Forced-sector routes agree with the rational profile once `p ∉ E_d`. -/
theorem forced_route_zero_iff_rat
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d)
    (w : Word d) (s : SectorPath d) (hfor : (forcedIdx s).Nonempty) :
    Surv F w s = ∅ ↔ Surv ℚ w s = ∅ := by
  rcases hfor with ⟨k0, hk0⟩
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

/-- **Sharp stability**: the labelled profile equals the generic profile iff
`p ∉ E_d` and `q + 1 > c_max(d)`. -/
theorem sharp_stability
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] {d : ℕ} :
    zeroRoutesFin F d = genericZeroRoutes d ↔
      ringChar F ∉ exclPrimes d ∧
        cMax d < Fintype.card (ProjectivePoint F) := by
  constructor
  · intro heq
    constructor
    · by_contra hp
      exact exclPrimes_necessary F hp heq
    · by_contra hle
      have hp : ringChar F ∉ exclPrimes d := by
        by_contra hp
        exact exclPrimes_necessary F hp heq
      obtain ⟨w, hw⟩ := exists_word_cMax d
      have hcount := distinctPoleCount_eq_rat_of_not_mem_exclPrimes F hp w
      have hcard : Fintype.card (ProjectivePoint F) ≤
          (Finset.univ.image (prefixPole F w)).card := by
        have : ¬ cMax d < Fintype.card (ProjectivePoint F) := hle
        rw [hcount, hw]
        exact Nat.le_of_not_gt this
      have hFz := allFinite_surv_empty_of_card F w hcard
      have hQnz : Surv ℚ w (allFinitePath d) ≠ ∅ := by
        have hempty : forcedIdx (allFinitePath d) = ∅ := by
          ext k; simp [forcedIdx, allFinitePath]
        rw [theorem3_1_forced_empty ℚ w (allFinitePath d) hempty]
        have hfin : (Set.range (prefixPole ℚ w)).Finite := Set.finite_range _
        have hinf : (Set.univ : Set (ProjectivePoint ℚ)).Infinite := Set.infinite_univ
        obtain ⟨x, _, hx⟩ := (hinf.sdiff hfin).nonempty
        exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      have hsupp : SupportedPath (allFinitePath d) := by
        intro i h; simp [allFinitePath] at h
      have hmemF : (w, allFinitePath d) ∈ zeroRoutesFin F d := by
        simp [zeroRoutesFin, hsupp, hFz]
      have hnotQ : (w, allFinitePath d) ∉ genericZeroRoutes d := by
        simp [genericZeroRoutes, hsupp, hQnz]
      exact hnotQ (heq ▸ hmemF)
  · rintro ⟨hp, hsize⟩
    ext ⟨w, s⟩
    simp only [zeroRoutesFin, genericZeroRoutes, Finset.mem_filter, Finset.mem_univ, true_and]
    apply and_congr_right
    intro _
    by_cases hfor : (forcedIdx s).Nonempty
    · exact forced_route_zero_iff_rat F hp w s hfor
    · have hempty : forcedIdx s = ∅ := Set.not_nonempty_iff_eq_empty.mp hfor
      have hs : s = allFinitePath d := by
        funext k
        have : s k ≠ 0 := by
          intro hk
          exact hfor ⟨k, hk⟩
        exact (sector_cases (s k)).elim (fun h0 => (this h0).elim) id
      subst hs
      have hneQ : Surv ℚ w (allFinitePath d) ≠ ∅ := by
        have hempty' : forcedIdx (allFinitePath d) = ∅ := hempty
        rw [theorem3_1_forced_empty ℚ w (allFinitePath d) hempty']
        have hfin : (Set.range (prefixPole ℚ w)).Finite := Set.finite_range _
        have hinf : (Set.univ : Set (ProjectivePoint ℚ)).Infinite := Set.infinite_univ
        obtain ⟨x, _, hx⟩ := (hinf.sdiff hfin).nonempty
        exact Set.nonempty_iff_ne_empty.mp ⟨x, hx⟩
      have hcount := distinctPoleCount_eq_rat_of_not_mem_exclPrimes F hp w
      have hlt : (Finset.univ.image (prefixPole F w)).card <
          Fintype.card (ProjectivePoint F) := by
        rw [hcount]
        exact lt_of_le_of_lt (distinctRatPoleCount_le_cMax w) hsize
      have hneF := allFinite_surv_nonempty_of_card F w hlt
      simp [hneF, hneQ]

/-- The older sufficient criterion is a corollary of the sharp test. -/
theorem sharp_stability_of_card_gt_depth
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d) (hq : d < Fintype.card F) :
    zeroRoutesFin F d = genericZeroRoutes d := by
  refine (sharp_stability F).mpr ⟨hp, ?_⟩
  have : cMax d ≤ d + 1 := cMax_le_succ d
  have hcard : Fintype.card (ProjectivePoint F) = Fintype.card F + 1 :=
    Fintype.card_option
  omega

/-! ## Nontrivial extensions -/

theorem ringChar_prime_of_fintype
    (F : Type*) [Field F] [Fintype F] : Nat.Prime (ringChar F) := by
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hpr | h0
  · exact hpr
  · exfalso
    have : CharP F 0 := h0 ▸ ringChar.charP F
    have : CharZero F := CharP.charP_to_charZero F
    exact not_finite F

/-- Projective points whose finite coordinate lies in the prime field. -/
noncomputable def primeProjPoints (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Finset (ProjectivePoint F) :=
  insert none ((Finset.range (ringChar F)).image fun n : ℕ => some (n : F))

theorem card_primeProjPoints
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    (primeProjPoints F).card = ringChar F + 1 := by
  have hinj : Set.InjOn (fun n : ℕ => some (n : F)) (Finset.range (ringChar F)) := by
    intro a ha b hb heq
    have ha' : a < ringChar F := Finset.mem_range.mp ha
    have hb' : b < ringChar F := Finset.mem_range.mp hb
    have hcast : (a : F) = (b : F) := Option.some.inj heq
    have hzero : (((a : ℤ) - b : ℤ) : F) = 0 := by
      simp [hcast]
    have hdvd : (ringChar F : ℤ) ∣ (a : ℤ) - b :=
      (CharP.intCast_eq_zero_iff F (ringChar F) _).mp hzero
    have habs : ((a : ℤ) - b).natAbs < ringChar F := by
      omega
    have hdiff : (a : ℤ) - b = 0 :=
      Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd (by
        simpa [Int.natAbs_natCast] using habs)
    omega
  have hnone : none ∉ (Finset.range (ringChar F)).image fun n : ℕ => some (n : F) := by
    simp
  rw [primeProjPoints, Finset.card_insert_of_notMem hnone, Finset.card_image_of_injOn hinj,
    Finset.card_range]

theorem prefixPole_mem_primeProjPoints
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (w : Word d) (k : Fin (d + 1)) :
    prefixPole F w k ∈ primeProjPoints F := by
  have hp : Nat.Prime (ringChar F) := ringChar_prime_of_fintype F
  have : Fact (Nat.Prime (ringChar F)) := ⟨hp⟩
  have : NeZero (ringChar F) := ⟨hp.ne_zero⟩
  rw [prefixPole_eq_projOfVec]
  dsimp [projOfVec, primeProjPoints]
  by_cases hden : ((poleVec w k).2 : F) = 0
  · simp [hden]
  · simp only [hden, ↓reduceIte]
    let a : ZMod (ringChar F) := (poleVec w k).1
    let b : ZMod (ringChar F) := (poleVec w k).2
    have hb : b ≠ 0 := by
      intro hb0
      apply hden
      have hcast : (ZMod.cast (R := F) b) = ((poleVec w k).2 : F) := by
        simp [b]
      simpa [hb0] using hcast.symm
    let φ := ZMod.castHom (dvd_refl (ringChar F)) F
    have hφa : φ a = ((poleVec w k).1 : F) := by
      simp [φ, a]
    have hφb : φ b = ((poleVec w k).2 : F) := by
      simp [φ, b]
    have hdiv : ((poleVec w k).1 : F) / ((poleVec w k).2 : F) = φ (a / b) := by
      rw [← hφa, ← hφb]
      exact (map_div₀ φ a b).symm
    have hval : φ (a / b) = (((a / b).val : ℕ) : F) := by
      rw [ZMod.castHom_apply, ZMod.cast_eq_val]
    have hlt : (a / b).val < ringChar F := ZMod.val_lt (a / b)
    refine Finset.mem_insert.mpr (Or.inr ?_)
    refine Finset.mem_image.mpr ⟨(a / b).val, Finset.mem_range.mpr hlt, ?_⟩
    simp [hdiv, hval]

theorem cMax_le_ringChar_succ
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d) :
    cMax d ≤ ringChar F + 1 := by
  obtain ⟨w, hw⟩ := exists_word_cMax d
  have hcount := distinctPoleCount_eq_rat_of_not_mem_exclPrimes F hp w
  have hsub :
      Finset.univ.image (prefixPole F w) ⊆ primeProjPoints F := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact prefixPole_mem_primeProjPoints F w k
  have hcard := Finset.card_le_card hsub
  rw [hcount, hw, card_primeProjPoints] at hcard
  exact hcard

/-- If `p ∉ E_d` and `|F| > p`, the labelled profile is already generic. -/
theorem sharp_stability_of_card_gt_char
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hp : ringChar F ∉ exclPrimes d)
    (hq : ringChar F < Fintype.card F) :
    zeroRoutesFin F d = genericZeroRoutes d := by
  refine (sharp_stability F).mpr ⟨hp, ?_⟩
  have hc : cMax d ≤ ringChar F + 1 := cMax_le_ringChar_succ F hp
  have hcard : Fintype.card (ProjectivePoint F) = Fintype.card F + 1 :=
    Fintype.card_option
  omega

/-- **Corollary 4.3**: a nontrivial extension is decided by the characteristic alone. -/
theorem nontrivial_extension_stability
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {d : ℕ} (hext : ringChar F < Fintype.card F) :
    zeroRoutesFin F d = genericZeroRoutes d ↔
      ringChar F ∉ exclPrimes d := by
  constructor
  · intro heq hp
    exact exclPrimes_necessary F hp heq
  · intro hp
    exact sharp_stability_of_card_gt_char F hp hext

end Paper21
