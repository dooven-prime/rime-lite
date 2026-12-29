import Paper22.Stabilization

/-!
# Sharp local stabilization

`redHat` is the unconditional projective reduction of a defect state. It does
not use `redFin`, which ceases to be a projective reduction when a denominator
vanishes modulo the characteristic.

The module proves that reduction commutes with every labelled transition,
that every cusp of a reachable rational state has a same-level path to
infinity, and that internal injectivity through deficit `k+1` yields the
labelled graph isomorphism through deficit `k`.
-/

namespace Rime.Paper22

/-- Unconditional reduction of a rational defect state. -/
def redHat (F : Type*) [Field F] [DecidableEq F] (D : Finset ℚ) : Finset F :=
  removeInf ((hatSet D).image (redProj F))

/-- Hatted defect update `B ↦ aB ∪ {∞}`. -/
def hatStep {K : Type*} [Field K] [DecidableEq K] (a : Alpha)
    (B : Finset (Option K)) : Finset (Option K) :=
  insert none (B.image (projAction (K := K) (alphaMat a)))

theorem hatSet_phiStep {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (D : Finset K) :
    hatSet (phiStep a D) = hatStep a (hatSet D) := by
  ext o
  cases o with
  | none => simp [hatStep]
  | some x => simp [hatStep, phiStep]

theorem redProj_none {F : Type*} [Field F] [DecidableEq F] :
    redProj F none = none := by
  simp [redProj, vecToProj, ratToPrim]

theorem hatSet_removeInf_of_none {K : Type*} [DecidableEq K]
    {S : Finset (Option K)} (h : none ∈ S) :
    hatSet (removeInf S) = S := by
  ext o
  cases o with
  | none => simp [h]
  | some x => simp

theorem none_mem_image_redProj {F : Type*} [Field F] [DecidableEq F]
    (D : Finset ℚ) :
    none ∈ (hatSet D).image (redProj F) :=
  Finset.mem_image.mpr ⟨none, mem_hatSet_none D, redProj_none⟩

theorem hatSet_redHat {F : Type*} [Field F] [DecidableEq F] (D : Finset ℚ) :
    hatSet (redHat F D) = (hatSet D).image (redProj F) := by
  unfold redHat
  exact hatSet_removeInf_of_none (none_mem_image_redProj D)

/-- Inverse letter in `{S, R, R⁻¹}`. -/
def alphaInv : Alpha → Alpha
  | .S => .S
  | .R => .Rinv
  | .Rinv => .R

def negMat (A : Mat2) : Mat2 := ⟨-A.a11, -A.a12, -A.a21, -A.a22⟩

theorem projAction_negMat {K : Type*} [Field K] [DecidableEq K]
    (A : Mat2) (x : Option K) :
    projAction (K := K) (negMat A) x = projAction (K := K) A x := by
  cases x with
  | none =>
      simp only [projAction, negMat, Int.cast_neg]
      by_cases h : (A.a21 : K) = 0
      · simp [h]
      · have h' : -(A.a21 : K) ≠ 0 := neg_ne_zero.mpr h
        simp [h, h']
  | some y =>
      simp only [projAction, negMat, Int.cast_neg]
      by_cases h : (A.a21 : K) * y + (A.a22 : K) = 0
      · have hneg : -(↑A.a21 * y) + -↑A.a22 = 0 := by
          linear_combination -h
        simp [h, hneg]
      · have hneg : -(↑A.a21 * y) + -↑A.a22 ≠ 0 := by
          intro hc
          apply h
          linear_combination -hc
        simp [h, hneg]
        field_simp [h, hneg]
        have hnum : -(↑A.a11 * y) + -↑A.a12 = -(↑A.a11 * y + ↑A.a12) := by ring
        have hden' : -(y * (A.a21 : K)) + -(A.a22 : K) =
            -((A.a21 : K) * y + (A.a22 : K)) := by ring
        rw [hnum, hden', neg_div_neg_eq, mul_comm (A.a21 : K) y]

theorem alphaMat_alphaInv_eq_neg_inv (a : Alpha) :
    alphaMat (alphaInv a) = negMat (matInvSL2 (alphaMat a)) := by
  cases a <;> rfl

theorem projAction_alphaInv {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (x : Option K) :
    projAction (K := K) (alphaMat (alphaInv a))
      (projAction (K := K) (alphaMat a) x) = x := by
  rw [alphaMat_alphaInv_eq_neg_inv, projAction_negMat]
  exact projAction_matInvSL2 (alphaMat_det a) x

theorem alphaInv_alphaInv (a : Alpha) : alphaInv (alphaInv a) = a := by
  cases a <;> rfl

theorem projAction_alpha_alphaInv {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (x : Option K) :
    projAction (K := K) (alphaMat a)
      (projAction (K := K) (alphaMat (alphaInv a)) x) = x := by
  simpa [alphaInv_alphaInv] using projAction_alphaInv (alphaInv a) x

/-- Under internal injectivity, safe reduction agrees with `redSet`. -/
theorem redHat_eq_redSet_of_inj {F : Type*} [Field F] [DecidableEq F]
    {D : Finset ℚ} (hinj : Set.InjOn (redProj F) (hatSet D)) :
    redHat F D = redSet F D := by
  ext y
  constructor
  · intro hy
    have hsome : some y ∈ (hatSet D).image (redProj F) := (mem_removeInf _ y).mp hy
    rcases Finset.mem_image.mp hsome with ⟨x, hx, hxy⟩
    cases x with
    | none =>
        simp [redProj_none] at hxy
    | some q =>
        have hq : q ∈ D := (mem_hatSet_some D q).mp hx
        have hne : redProj F (some q) ≠ none := by
          intro hnone
          have := hinj hx (mem_hatSet_none D) (hnone.trans redProj_none.symm)
          cases this
        have hfin : redProj F (some q) = some (redFin F q) := by
          unfold redProj vecToProj ratToPrim at hne ⊢
          split_ifs at hne ⊢ with hden
          · exact (hne rfl).elim
          · rfl
        exact Finset.mem_image.mpr ⟨q, hq, Option.some.inj (hfin.symm.trans hxy)⟩
  · intro hy
    rcases Finset.mem_image.mp hy with ⟨q, hq, rfl⟩
    have hx : some q ∈ hatSet D := (mem_hatSet_some D q).mpr hq
    have hne : redProj F (some q) ≠ none := by
      intro hnone
      have := hinj hx (mem_hatSet_none D) (hnone.trans redProj_none.symm)
      cases this
    have hfin : redProj F (some q) = some (redFin F q) := by
      unfold redProj vecToProj ratToPrim at hne ⊢
      split_ifs at hne ⊢ with hden
      · exact (hne rfl).elim
      · rfl
    exact (mem_removeInf _ _).mpr (Finset.mem_image.mpr ⟨some q, hx, hfin⟩)

/-- Hatted reduction commutes with every labelled transition. -/
theorem hatStep_reduction_commutes {F : Type*} [Field F] [DecidableEq F]
    (a : Alpha) (D : Finset ℚ) :
    (hatSet (phiStep a D)).image (redProj F) =
      hatStep a ((hatSet D).image (redProj F)) := by
  rw [hatSet_phiStep]
  ext o
  constructor
  · intro ho
    rcases Finset.mem_image.mp ho with ⟨x, hx, rfl⟩
    simp only [hatStep, Finset.mem_insert, Finset.mem_image] at hx ⊢
    rcases hx with rfl | ⟨y, hy, rfl⟩
    · exact Or.inl redProj_none
    · exact Or.inr ⟨redProj F y, ⟨y, hy, rfl⟩, (redProj_projAction F (alphaMat_det a) y).symm⟩
  · intro ho
    simp only [hatStep, Finset.mem_insert, Finset.mem_image] at ho
    rcases ho with rfl | ⟨z, hz, rfl⟩
    · exact Finset.mem_image.mpr ⟨none, by simp [hatStep], redProj_none⟩
    · rcases hz with ⟨y, hy, rfl⟩
      refine Finset.mem_image.mpr ⟨projAction (alphaMat a) y, ?_, redProj_projAction F (alphaMat_det a) y⟩
      simp [hatStep]
      exact Or.inr ⟨y, hy, rfl⟩

/-- Safe reduction commutes with every labelled transition. -/
theorem redHat_phiStep {F : Type*} [Field F] [DecidableEq F]
    (a : Alpha) (D : Finset ℚ) :
    redHat F (phiStep a D) = phiStep a (redHat F D) := by
  apply Finset.ext
  intro y
  constructor
  · intro hy
    have hsome : some y ∈ (hatSet (phiStep a D)).image (redProj F) :=
      (mem_removeInf _ y).mp hy
    rw [hatStep_reduction_commutes] at hsome
    have : some y ∈ hatStep a (hatSet (redHat F D)) := by
      simpa [hatSet_redHat] using hsome
    simp only [hatStep, Finset.mem_insert, Finset.mem_image] at this
    rcases this with hnone | himg
    · cases hnone
    · exact (mem_removeInf _ y).mpr (by
        simpa [phiStep] using himg)
  · intro hy
    have himg : some y ∈ (hatSet (redHat F D)).image (projAction (alphaMat a)) := by
      simpa [phiStep] using (mem_removeInf _ y).mp hy
    have : some y ∈ hatStep a ((hatSet D).image (redProj F)) := by
      simp only [hatStep, Finset.mem_insert, Finset.mem_image]
      right
      rcases Finset.mem_image.mp himg with ⟨z, hz, hzimg⟩
      refine ⟨z, ?_, hzimg⟩
      simpa [hatSet_redHat] using hz
    have hsome : some y ∈ (hatSet (phiStep a D)).image (redProj F) := by
      rwa [hatStep_reduction_commutes]
    exact (mem_removeInf _ y).mpr hsome

/-- Chronological execution with the last letter written first. -/
def runWord {K : Type*} [Field K] [DecidableEq K] :
    List Alpha → Finset K → Finset K
  | [], D => D
  | a :: w, D => phiStep a (runWord w D)

theorem reachable_runWord {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} (h : Reachable K D) (w : List Alpha) :
    Reachable K (runWord w D) := by
  induction w generalizing D with
  | nil => exact h
  | cons a w ih => exact Reachable.step a (ih h)

theorem reachable_exists_word {K : Type*} [Field K] [DecidableEq K]
    {D : Finset K} (h : Reachable K D) :
    ∃ w : List Alpha, runWord w ∅ = D := by
  induction h with
  | empty => exact ⟨[], rfl⟩
  | step a _ ih =>
      rcases ih with ⟨w, rfl⟩
      exact ⟨a :: w, rfl⟩

theorem redHat_reachable {F : Type*} [Field F] [DecidableEq F]
    {D : Finset ℚ} (h : Reachable ℚ D) : Reachable F (redHat F D) := by
  induction h with
  | empty =>
      have : redHat F (∅ : Finset ℚ) = ∅ := by
        ext y
        simp [redHat, hatSet, redProj_none]
      simpa [this] using Reachable.empty (K := F)
  | step a _ ih =>
      simpa [redHat_phiStep] using Reachable.step a ih

/-- Images of infinity under the suffixes of a word written last-letter-first. -/
def suffixOrbit : List Alpha → Finset (Option ℚ)
  | [] => {none}
  | a :: w => insert none ((suffixOrbit w).image (projAction (alphaMat a)))

theorem hatSet_runWord_suffix (w : List Alpha) :
    hatSet (runWord w (∅ : Finset ℚ)) = suffixOrbit w := by
  induction w with
  | nil =>
      ext o
      cases o <;> simp [runWord, suffixOrbit, hatSet]
  | cons a w ih =>
      simp [runWord, suffixOrbit, hatSet_phiStep, hatStep, ih]

/-- Reachable hatted states are suffix orbits of a generating word. -/
theorem reachable_hat_eq_suffix_orbit {D : Finset ℚ} (h : Reachable ℚ D) :
    ∃ w : List Alpha, runWord w ∅ = D ∧ hatSet D = suffixOrbit w := by
  rcases reachable_exists_word h with ⟨w, rfl⟩
  exact ⟨w, rfl, hatSet_runWord_suffix w⟩

/-- Apply a word to a projective point, first letter first. -/
def applyPath {K : Type*} [Field K] [DecidableEq K] :
    List Alpha → Option K → Option K
  | [], x => x
  | a :: w, x => applyPath w (projAction (alphaMat a) x)

/-- Execute a labelled path, first letter first. -/
def runPath {K : Type*} [Field K] [DecidableEq K] :
    List Alpha → Finset K → Finset K
  | [], D => D
  | a :: w, D => runPath w (phiStep a D)

def reverseWord (w : List Alpha) : List Alpha :=
  w.map alphaInv

/-- Same-level execution: every letter preserves cardinality. -/
def SameLevelPath {K : Type*} [Field K] [DecidableEq K] :
    List Alpha → Finset K → Prop
  | [], _ => True
  | a :: w, D =>
      (phiStep a D).card = D.card ∧ SameLevelPath w (phiStep a D)

theorem applyPath_injective {K : Type*} [Field K] [DecidableEq K]
    (v : List Alpha) : Function.Injective (applyPath (K := K) v) := by
  induction v with
  | nil => intro x y h; exact h
  | cons a v ih =>
      intro x y h
      exact projAction_injective (alphaMat_det a) (ih h)

theorem phiStep_image_infty {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (D : Finset K) :
    projAction (K := K) (alphaMat a) none ∈ hatSet (phiStep a D) := by
  rw [hatSet_phiStep]
  simp [hatStep]
  exact Or.inr ⟨none, mem_hatSet_none D, rfl⟩

theorem image_hat_subset_phi {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (D : Finset K) :
    (hatSet D).image (projAction (alphaMat a)) ⊆ hatSet (phiStep a D) := by
  intro x hx
  rw [hatSet_phiStep]
  simp only [hatStep, Finset.mem_insert, Finset.mem_image]
  exact Or.inr (Finset.mem_image.mp hx)

/-- Same-level steps act by the modular image on the hatted state. -/
theorem hatSet_phiStep_of_sameLevel {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (D : Finset K) (h : (phiStep a D).card = D.card) :
    hatSet (phiStep a D) = (hatSet D).image (projAction (alphaMat a)) := by
  have hcard : (hatSet (phiStep a D)).card =
      ((hatSet D).image (projAction (alphaMat a))).card := by
    rw [card_hatSet, h, Finset.card_image_of_injective _
      (projAction_injective (alphaMat_det a)), card_hatSet]
  exact (Finset.eq_of_subset_of_card_le (image_hat_subset_phi a D) hcard.le).symm

theorem sameLevel_of_pole {K : Type*} [Field K] [DecidableEq K]
    (a : Alpha) (D : Finset K)
    (hpole : projAction (K := K) (alphaMat a) none ∈ hatSet D) :
    (phiStep (alphaInv a) D).card = D.card := by
  have hhat : hatSet (phiStep (alphaInv a) D) =
      (hatSet D).image (projAction (alphaMat (alphaInv a))) := by
    rw [hatSet_phiStep]
    ext o
    constructor
    · intro ho
      simp only [hatStep, Finset.mem_insert, Finset.mem_image] at ho
      rcases ho with rfl | himg
      · exact Finset.mem_image.mpr
          ⟨projAction (alphaMat a) none, hpole, projAction_alphaInv a none⟩
      · exact Finset.mem_image.mpr himg
    · intro ho
      rcases Finset.mem_image.mp ho with ⟨x, hx, rfl⟩
      by_cases hnone : projAction (alphaMat (alphaInv a)) x = none
      · simp [hatStep, hnone]
      · simp [hatStep, Finset.mem_image]
        exact Or.inr ⟨x, hx, rfl⟩
  have hcard : (hatSet (phiStep (alphaInv a) D)).card = (hatSet D).card := by
    rw [hhat, Finset.card_image_of_injective _ (projAction_injective (alphaMat_det (alphaInv a)))]
  simpa [card_hatSet] using hcard

theorem hatSet_runPath_of_sameLevel {K : Type*} [Field K] [DecidableEq K]
    (v : List Alpha) (D : Finset K) (h : SameLevelPath v D) :
    hatSet (runPath v D) = (hatSet D).image (applyPath v) := by
  induction v generalizing D with
  | nil =>
      ext o
      simp [runPath, applyPath]
  | cons a v ih =>
      rcases h with ⟨hcard, htail⟩
      rw [runPath, ih (phiStep a D) htail, hatSet_phiStep_of_sameLevel a D hcard,
        Finset.image_image]
      rfl

theorem redHat_runPath {F : Type*} [Field F] [DecidableEq F]
    (v : List Alpha) (D : Finset ℚ) :
    redHat F (runPath v D) = runPath v (redHat F D) := by
  induction v generalizing D with
  | nil => rfl
  | cons a v ih =>
      simp [runPath, redHat_phiStep, ih]

theorem card_redHat_of_inj {F : Type*} [Field F] [DecidableEq F]
    {D : Finset ℚ} (hinj : Set.InjOn (redProj F) (hatSet D)) :
    (redHat F D).card = D.card := by
  have hhat : (hatSet (redHat F D)).card = (hatSet D).card := by
    rw [hatSet_redHat, Finset.card_image_of_injOn hinj]
  simpa [card_hatSet] using hhat

theorem card_redHat_lt_of_not_inj {F : Type*} [Field F] [DecidableEq F]
    {D : Finset ℚ} (hni : ¬ Set.InjOn (redProj F) (hatSet D)) :
    (redHat F D).card < D.card := by
  have hle : ((hatSet D).image (redProj F)).card ≤ (hatSet D).card :=
    Finset.card_image_le
  have hne : ((hatSet D).image (redProj F)).card ≠ (hatSet D).card := by
    intro heq
    exact hni (Finset.injOn_of_card_image_eq heq)
  have hhat : (hatSet (redHat F D)).card < (hatSet D).card := by
    rw [hatSet_redHat]
    exact lt_of_le_of_ne hle hne
  simpa [card_hatSet] using hhat

theorem sameLevel_inj_preserved {F : Type*} [Field F] [DecidableEq F]
    (a : Alpha) {D : Finset ℚ}
    (hstep : (phiStep a D).card = D.card)
    (hinj : Set.InjOn (redProj F) (hatSet D)) :
    Set.InjOn (redProj F) (hatSet (phiStep a D)) := by
  intro x hx y hy hxy
  rw [hatSet_phiStep_of_sameLevel a D hstep] at hx hy
  rcases Finset.mem_image.mp hx with ⟨x0, hx0, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨y0, hy0, rfl⟩
  have hxred : redProj F (projAction (alphaMat a) x0) =
      projAction (alphaMat a) (redProj F x0) :=
    redProj_projAction F (alphaMat_det a) x0
  have hyred : redProj F (projAction (alphaMat a) y0) =
      projAction (alphaMat a) (redProj F y0) :=
    redProj_projAction F (alphaMat_det a) y0
  have hact : projAction (K := F) (alphaMat a) (redProj F x0) =
      projAction (K := F) (alphaMat a) (redProj F y0) := by
    rw [← hxred, ← hyred, hxy]
  have := hinj hx0 hy0 (projAction_injective (K := F) (alphaMat_det a) hact)
  simp [this]

/-- Reverse letters remain same-level on any state containing the generating hat. -/
theorem reverseWord_sameLevel_of_subset (w : List Alpha) (E : Finset ℚ)
    (hsub : hatSet (runWord w (∅ : Finset ℚ)) ⊆ hatSet E) :
    SameLevelPath (reverseWord w) E := by
  induction w generalizing E with
  | nil => simp [reverseWord, SameLevelPath]
  | cons a w ih =>
      have hpole : projAction (alphaMat a) none ∈ hatSet E :=
        hsub (phiStep_image_infty a (runWord w ∅))
      have hcard := sameLevel_of_pole a E hpole
      refine ⟨hcard, ih (phiStep (alphaInv a) E) ?_⟩
      intro x hx
      have himg : projAction (alphaMat a) x ∈ hatSet (runWord (a :: w) ∅) :=
        image_hat_subset_phi a (runWord w ∅) (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
      have hxE : projAction (alphaMat a) x ∈ hatSet E := hsub himg
      have : x ∈ (hatSet E).image (projAction (alphaMat (alphaInv a))) :=
        Finset.mem_image.mpr ⟨projAction (alphaMat a) x, hxE, projAction_alphaInv a x⟩
      rwa [← hatSet_phiStep_of_sameLevel (alphaInv a) E hcard] at this

theorem reverseWord_sameLevel (w : List Alpha) :
    SameLevelPath (reverseWord w) (runWord w (∅ : Finset ℚ)) :=
  reverseWord_sameLevel_of_subset w _ (Finset.Subset.rfl)

/-- A prefix of the reverse word sends any chosen cusp to infinity. -/
theorem exists_reroot_of_subset (w : List Alpha) (E : Finset ℚ)
    (hsub : hatSet (runWord w (∅ : Finset ℚ)) ⊆ hatSet E)
    {x : Option ℚ} (hx : x ∈ hatSet (runWord w (∅ : Finset ℚ))) :
    ∃ v : List Alpha,
      v <+: reverseWord w ∧ SameLevelPath v E ∧ applyPath v x = none := by
  induction w generalizing E x with
  | nil =>
      have hxnone : x = none := by
        simpa [runWord, hatSet] using hx
      exact ⟨[], List.nil_prefix, trivial, by simp [applyPath, hxnone]⟩
  | cons a w ih =>
      have hx' : x ∈ insert none
          ((hatSet (runWord w ∅)).image (projAction (alphaMat a))) := by
        simpa [runWord, hatSet_phiStep, hatStep] using hx
      by_cases hnone : x = none
      · exact ⟨[], List.nil_prefix, trivial, by simp [applyPath, hnone]⟩
      · have himg : x ∈ (hatSet (runWord w ∅)).image (projAction (alphaMat a)) := by
          simpa [hnone] using hx'
        rcases Finset.mem_image.mp himg with ⟨y, hy, rfl⟩
        have hpole : projAction (alphaMat a) none ∈ hatSet E :=
          hsub (phiStep_image_infty a (runWord w ∅))
        have hcard := sameLevel_of_pole a E hpole
        have hsub' : hatSet (runWord w ∅) ⊆ hatSet (phiStep (alphaInv a) E) := by
          intro z hz
          have himgZ : projAction (alphaMat a) z ∈ hatSet (runWord (a :: w) ∅) :=
            image_hat_subset_phi a (runWord w ∅) (Finset.mem_image.mpr ⟨z, hz, rfl⟩)
          have : z ∈ (hatSet E).image (projAction (alphaMat (alphaInv a))) :=
            Finset.mem_image.mpr ⟨projAction (alphaMat a) z, hsub himgZ, projAction_alphaInv a z⟩
          rwa [← hatSet_phiStep_of_sameLevel (alphaInv a) E hcard] at this
        rcases ih (phiStep (alphaInv a) E) hsub' hy with ⟨v, hpref, hpath, happ⟩
        refine ⟨alphaInv a :: v, ?_, ⟨hcard, hpath⟩, ?_⟩
        · exact List.cons_prefix_cons.mpr ⟨rfl, hpref⟩
        · simpa [applyPath, projAction_alphaInv] using happ

/-- Every cusp of a reachable rational state has a same-level path to infinity. -/
theorem exists_sameLevel_reroot {D : Finset ℚ} (hD : Reachable ℚ D)
    {x : Option ℚ} (hx : x ∈ hatSet D) :
    ∃ v : List Alpha, SameLevelPath v D ∧ applyPath v x = none := by
  rcases reachable_hat_eq_suffix_orbit hD with ⟨w, rfl, hhat⟩
  rcases exists_reroot_of_subset w (runWord w ∅) (by simp [hhat]) (by simpa [hhat] using hx) with
    ⟨v, _, hpath, happ⟩
  exact ⟨v, hpath, happ⟩

/-- Internal injectivity of reduction on every reachable state of deficit at most `j`. -/
def LocalInj (F : Type*) [Field F] [DecidableEq F] (j : Nat) : Prop :=
  ∀ D, InCumulative ℚ j D → Set.InjOn (redProj F) (hatSet D)

theorem localInj_mono {F : Type*} [Field F] [DecidableEq F] {i j : Nat}
    (hij : i ≤ j) (h : LocalInj F j) : LocalInj F i :=
  fun D hD => h D ⟨hD.1, hD.2.trans hij⟩

theorem card_redHat_of_localInj {F : Type*} [Field F] [DecidableEq F]
    {j : Nat} (hloc : LocalInj F j) {D : Finset ℚ} (hD : InCumulative ℚ j D) :
    (redHat F D).card = D.card :=
  card_redHat_of_inj (hloc D hD)

/-- A same-level path on `B` remains same-level on `C` when the reduced states agree. -/
theorem sameLevelPath_of_redHat_eq
    {F : Type*} [Field F] [DecidableEq F] {k : Nat} (hloc : LocalInj F (k + 1)) :
    ∀ (v : List Alpha) {B C : Finset ℚ},
      InCumulative ℚ k B → InCumulative ℚ k C →
      redHat F B = redHat F C → SameLevelPath v B → SameLevelPath v C := by
  intro v
  induction v with
  | nil =>
      intro B C _ _ _ _
      trivial
  | cons a v ih =>
      intro B C hB hC heq hpath
      rcases hpath with ⟨hcardBstep, htailB⟩
      have hBsucc : InCumulative ℚ k (phiStep a B) :=
        ⟨Reachable.step a hB.1, by simpa [hcardBstep] using hB.2⟩
      have hCsucc_le : (phiStep a C).card ≤ k + 1 :=
        (card_phiStep_bounds a C).2.trans (Nat.succ_le_succ hC.2)
      have hCsucc : InCumulative ℚ (k + 1) (phiStep a C) :=
        ⟨Reachable.step a hC.1, hCsucc_le⟩
      have hredB : (redHat F (phiStep a B)).card = (phiStep a B).card :=
        card_redHat_of_localInj (localInj_mono (Nat.le_succ k) hloc) hBsucc
      have hredC : (redHat F (phiStep a C)).card = (phiStep a C).card :=
        card_redHat_of_localInj hloc hCsucc
      have hredEq : redHat F (phiStep a B) = redHat F (phiStep a C) := by
        simp [redHat_phiStep, heq]
      have hcardCstep : (phiStep a C).card = C.card := by
        have hredCards : (redHat F (phiStep a B)).card = (redHat F (phiStep a C)).card :=
          congrArg Finset.card hredEq
        have hBcard : (phiStep a B).card = B.card := hcardBstep
        have hBloc : (redHat F B).card = B.card :=
          card_redHat_of_localInj (localInj_mono (Nat.le_succ k) hloc) hB
        have hCloc : (redHat F C).card = C.card :=
          card_redHat_of_localInj (localInj_mono (Nat.le_succ k) hloc) hC
        have : (redHat F B).card = (redHat F C).card := congrArg Finset.card heq
        omega
      have hCsucc_k : InCumulative ℚ k (phiStep a C) :=
        ⟨Reachable.step a hC.1, by simpa [hcardCstep] using hC.2⟩
      exact ⟨hcardCstep, ih hBsucc hCsucc_k hredEq htailB⟩

theorem mem_of_sameLevel_reroot {C : Finset ℚ} {v : List Alpha} {q : ℚ}
    (hpath : SameLevelPath v C) (happ : applyPath v (some q) = none) :
    q ∈ C := by
  have hhat := hatSet_runPath_of_sameLevel v C hpath
  have hnone : none ∈ (hatSet C).image (applyPath v) := by
    rw [← hhat]
    exact mem_hatSet_none _
  rcases Finset.mem_image.mp hnone with ⟨z, hz, hzapp⟩
  have hzq : z = some q := applyPath_injective v (hzapp.trans happ.symm)
  exact (mem_hatSet_some C q).mp (hzq ▸ hz)

/-- Local injectivity through deficit `k+1` implies injectivity of reduction on
reachable states of deficit at most `k`. -/
theorem local_injectivity_implies_state_injectivity
    {F : Type*} [Field F] [DecidableEq F] {k : Nat} (hloc : LocalInj F (k + 1))
    {B C : Finset ℚ} (hB : InCumulative ℚ k B) (hC : InCumulative ℚ k C)
    (heq : redHat F B = redHat F C) : B = C := by
  have hcardB := card_redHat_of_localInj (localInj_mono (Nat.le_succ k) hloc) hB
  have hcardC := card_redHat_of_localInj (localInj_mono (Nat.le_succ k) hloc) hC
  have hcards : B.card = C.card := by
    rw [← hcardB, ← hcardC, heq]
  have hsub : B ⊆ C := by
    intro r hr
    have hxR : some r ∈ hatSet B := (mem_hatSet_some B r).mpr hr
    rcases exists_sameLevel_reroot hB.1 hxR with ⟨vR, hpathBR, happR⟩
    exact mem_of_sameLevel_reroot
      (sameLevelPath_of_redHat_eq hloc vR hB hC heq hpathBR) happR
  exact Finset.eq_of_subset_of_card_le hsub (le_of_eq hcards.symm)

theorem exists_first_collision {F : Type*} [Field F] [DecidableEq F]
    {E : Finset ℚ} (hE : Reachable ℚ E)
    (hcol : ¬ Set.InjOn (redProj F) (hatSet E)) :
    ∃ E' D a, Reachable ℚ E' ∧ E'.card ≤ E.card ∧
      ¬ Set.InjOn (redProj F) (hatSet E') ∧
      Reachable ℚ D ∧ E' = phiStep a D ∧ D.card + 1 = E'.card ∧
      Set.InjOn (redProj F) (hatSet D) := by
  induction hE with
  | empty =>
      have hinj : Set.InjOn (redProj F) (hatSet (∅ : Finset ℚ)) := by
        intro x hx y hy _
        have hx' : x = none := by simpa [hatSet] using hx
        have hy' : y = none := by simpa [hatSet] using hy
        simp [hx', hy']
      exact (hcol hinj).elim
  | @step D a hD ih =>
      by_cases hDcol : Set.InjOn (redProj F) (hatSet D)
      · have hgrowth : (phiStep a D).card = D.card + 1 := by
          have hb := card_phiStep_bounds a D
          by_contra hne
          have hsame : (phiStep a D).card = D.card := by omega
          exact hcol (sameLevel_inj_preserved a hsame hDcol)
        exact ⟨phiStep a D, D, a, Reachable.step a hD, le_rfl, hcol, hD, rfl,
          hgrowth.symm, hDcol⟩
      · rcases ih hDcol with ⟨E', D0, b, hE', hle, hcol', hD0, hEq, hcard, hinj⟩
        refine ⟨E', D0, b, hE', ?_, hcol', hD0, hEq, hcard, hinj⟩
        exact hle.trans (card_phiStep_bounds a D).1

/-- Labelled truncated graph isomorphism induced by safe reduction. -/
def SharpGraphIso (F : Type*) [Field F] [DecidableEq F] (k : Nat) : Prop :=
  (∀ D, InCumulative ℚ k D →
      InCumulative F k (redHat F D) ∧ (redHat F D).card = D.card) ∧
    (∀ D₁ D₂, InCumulative ℚ k D₁ → InCumulative ℚ k D₂ →
      redHat F D₁ = redHat F D₂ → D₁ = D₂) ∧
    (∀ E, InCumulative F k E → ∃ D, InCumulative ℚ k D ∧ redHat F D = E) ∧
    (∀ D D', InCumulative ℚ k D → InCumulative ℚ k D' → ∀ a : Alpha,
      InGraph ℚ k D a D' ↔ InGraph F k (redHat F D) a (redHat F D')) ∧
    (∀ D, InCumulative ℚ k D → ∀ a : Alpha,
      (phiStep a D).card ≤ k ↔ (phiStep a (redHat F D)).card ≤ k)

theorem sharp_graph_iso_of_localInj
    {F : Type*} [Field F] [DecidableEq F] {k : Nat}
    (hloc : LocalInj F (k + 1)) : SharpGraphIso F k := by
  have hlocK := localInj_mono (Nat.le_succ k) hloc
  have hforward : ∀ D, InCumulative ℚ k D →
      InCumulative F k (redHat F D) ∧ (redHat F D).card = D.card := by
    intro D hD
    have hcard := card_redHat_of_localInj hlocK hD
    exact ⟨⟨redHat_reachable hD.1, by rw [hcard]; exact hD.2⟩, hcard⟩
  have hinjStates :
      ∀ D₁ D₂, InCumulative ℚ k D₁ → InCumulative ℚ k D₂ →
        redHat F D₁ = redHat F D₂ → D₁ = D₂ :=
    fun D₁ D₂ hD₁ hD₂ heq =>
      local_injectivity_implies_state_injectivity hloc hD₁ hD₂ heq
  have hsurj : ∀ E, InCumulative F k E → ∃ D, InCumulative ℚ k D ∧ redHat F D = E := by
    intro E hE
    induction hE.1 with
    | empty =>
        refine ⟨∅, ⟨Reachable.empty, by simp⟩, ?_⟩
        ext y
        simp [redHat, hatSet, redProj_none]
    | @step E0 a hE0 ih =>
        have hle0 : E0.card ≤ k := (card_phiStep_bounds a E0).1.trans hE.2
        rcases ih ⟨hE0, hle0⟩ with ⟨D0, hD0, rfl⟩
        have hsuccF : (phiStep a (redHat F D0)).card ≤ k := by
          simpa [redHat_phiStep] using hE.2
        have hDsucc : InCumulative ℚ (k + 1) (phiStep a D0) :=
          ⟨Reachable.step a hD0.1,
            (card_phiStep_bounds a D0).2.trans (Nat.succ_le_succ hD0.2)⟩
        have hcardSucc := card_redHat_of_localInj hloc hDsucc
        have hle : (phiStep a D0).card ≤ k := by
          have : (redHat F (phiStep a D0)).card ≤ k := by
            simpa [redHat_phiStep] using hsuccF
          omega
        exact ⟨phiStep a D0, ⟨Reachable.step a hD0.1, hle⟩, redHat_phiStep a D0⟩
  refine ⟨hforward, hinjStates, hsurj, ?_, ?_⟩
  · intro D D' hD hD' a
    constructor
    · rintro ⟨_, _, hEq⟩
      subst hEq
      have hDsucc : InCumulative ℚ k (phiStep a D) := hD'
      have hcard := card_redHat_of_localInj hlocK hDsucc
      refine ⟨(hforward D hD).1, (hforward (phiStep a D) hDsucc).1, ?_⟩
      exact redHat_phiStep a D
    · rintro ⟨_, _, hEqF⟩
      have hDsucc_le : (phiStep a D).card ≤ k + 1 :=
        (card_phiStep_bounds a D).2.trans (Nat.succ_le_succ hD.2)
      have hDsucc : InCumulative ℚ (k + 1) (phiStep a D) :=
        ⟨Reachable.step a hD.1, hDsucc_le⟩
      have hcardSucc := card_redHat_of_localInj hloc hDsucc
      have hredD' : redHat F D' = redHat F (phiStep a D) := by
        simpa [redHat_phiStep] using hEqF
      have hcardPhi : (phiStep a D).card ≤ k := by
        have hD'card : (redHat F D').card = D'.card := (hforward D' hD').2
        have hcards : (redHat F D').card = (redHat F (phiStep a D)).card :=
          congrArg Finset.card hredD'
        have : D'.card ≤ k := hD'.2
        omega
      have hphi : InCumulative ℚ k (phiStep a D) :=
        ⟨Reachable.step a hD.1, hcardPhi⟩
      exact ⟨hD, hD', (hinjStates D' (phiStep a D) hD' hphi hredD').symm ▸ rfl⟩
  · intro D hD a
    have hDsucc : InCumulative ℚ (k + 1) (phiStep a D) :=
      ⟨Reachable.step a hD.1,
        (card_phiStep_bounds a D).2.trans (Nat.succ_le_succ hD.2)⟩
    have hcard := card_redHat_of_localInj hloc hDsucc
    have hred : (phiStep a (redHat F D)).card = (phiStep a D).card := by
      simpa [redHat_phiStep] using hcard
    constructor
    · intro h
      omega
    · intro h
      omega

theorem not_sharp_graph_iso_of_not_localInj
    {F : Type*} [Field F] [DecidableEq F] {k : Nat}
    (hni : ¬ LocalInj F (k + 1)) : ¬ SharpGraphIso F k := by
  intro hiso
  rcases hiso with ⟨hforward, _, _, _, hfront⟩
  have : ∃ E, InCumulative ℚ (k + 1) E ∧ ¬ Set.InjOn (redProj F) (hatSet E) := by
    simpa [LocalInj] using hni
  rcases this with ⟨E, hE, hcol⟩
  rcases exists_first_collision hE.1 hcol with
    ⟨E', D, a, hE'reach, hE'le, hcol', hDreach, hEq, hcard, _hinjD⟩
  have hE'card : E'.card ≤ k + 1 := hE'le.trans hE.2
  have hDcard : D.card ≤ k := by omega
  have hDcum : InCumulative ℚ k D := ⟨hDreach, hDcard⟩
  by_cases hEret : E'.card ≤ k
  · have hEcum : InCumulative ℚ k E' := ⟨hE'reach, hEret⟩
    have hcardE := (hforward E' hEcum).2
    have hlt := card_redHat_lt_of_not_inj hcol'
    omega
  · have hEcard : E'.card = k + 1 := by omega
    have hlt := card_redHat_lt_of_not_inj hcol'
    have hredE : (redHat F E').card ≤ k := by omega
    have hfrontE : (phiStep a (redHat F D)).card ≤ k := by
      simpa [← redHat_phiStep, hEq] using hredE
    have hle : (phiStep a D).card ≤ k := (hfront D hDcum a).mpr hfrontE
    have : (phiStep a D).card = k + 1 := by rw [← hEq, hEcard]
    omega

/-- Exact local stabilization: the truncated labelled graph is isomorphic if
and only if reduction is internally injective through deficit `k+1`. -/
theorem sharp_local_stabilization_iff
    {F : Type*} [Field F] [DecidableEq F] {k : Nat} :
    LocalInj F (k + 1) ↔ SharpGraphIso F k := by
  constructor
  · exact sharp_graph_iso_of_localInj
  · intro hiso
    by_contra hni
    exact not_sharp_graph_iso_of_not_localInj hni hiso

theorem redProj_eq_iff_dvd {F : Type*} [Field F] [DecidableEq F]
    {p : Nat} [CharP F p] (x y : Option ℚ) :
    redProj F x = redProj F y ↔
      (p : Int) ∣ detPair (ratToPrim x) (ratToPrim y) := by
  have h := vecToProj_eq_iff_det_zero (K := F)
    (ratToPrim_isPrimitive x) (ratToPrim_isPrimitive y)
  simpa [redProj, CharP.intCast_eq_zero_iff F p] using h

/-- Local injectivity is equivalent to the absence of internal determinant
collisions through the same deficit. -/
theorem localInj_iff_no_dvd
    {F : Type*} [Field F] [DecidableEq F] {p : Nat} [CharP F p] (j : Nat) :
    LocalInj F j ↔
      ∀ D, InCumulative ℚ j D → ∀ x ∈ hatSet D, ∀ y ∈ hatSet D, x ≠ y →
        ¬ (p : Int) ∣ detPair (ratToPrim x) (ratToPrim y) := by
  constructor
  · intro hloc D hD x hx y hy hne hdvd
    exact hne (hloc D hD hx hy ((redProj_eq_iff_dvd x y).mpr hdvd))
  · intro hdiv D hD x hx y hy hxy
    by_contra hne
    exact hdiv D hD x hx y hy hne ((redProj_eq_iff_dvd x y).mp hxy)

/-- Internal determinant bound on reachable states of deficit at most `j`. -/
def InternalDetBound (j B : Nat) : Prop :=
  ∀ D, InCumulative ℚ j D → ∀ x ∈ hatSet D, ∀ y ∈ hatSet D,
    |detPair (ratToPrim x) (ratToPrim y)| ≤ (B : Int)

theorem localInj_of_internal_bound
    {F : Type*} [Field F] [DecidableEq F] {j p B : Nat} [CharP F p]
    (hp : p.Prime) (hBp : B < p) (hbound : InternalDetBound j B) :
    LocalInj F j := by
  intro D hD x hx y hy hxy
  have hQ : vecToProj ℚ (ratToPrim x) = vecToProj ℚ (ratToPrim y) := by
    have := red_injective_of_det_bound (F := F) hp hBp
      (ratToPrim_isPrimitive x) (ratToPrim_isPrimitive y)
      (hbound D hD x hx y hy) hxy
    exact this
  simpa [vecToProj_ratToPrim] using hQ

/-- If every internal determinant through deficit `k+1` is at most `F_{k+1}`
and `p > F_{k+1}`, reduction stabilizes the truncated graph. -/
theorem internal_fibonacci_stabilization
    {F : Type*} [Field F] [DecidableEq F] {k p : Nat} [CharP F p]
    (hp : p.Prime) (hpk : Nat.fib (k + 1) < p)
    (hbound : InternalDetBound (k + 1) (Nat.fib (k + 1))) :
    SharpGraphIso F k :=
  sharp_graph_iso_of_localInj (localInj_of_internal_bound hp hpk hbound)

end Rime.Paper22
