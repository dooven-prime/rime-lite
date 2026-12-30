import Paper27.Lossy.Defs

namespace Rime.Paper27.Lossy

/-! ### Modular arithmetic helpers -/

theorem div_mod_succ_lt {x n : Nat} (hn : n > 0) (h : x % n + 1 < n) :
    (x + 1) / n = x / n ∧ (x + 1) % n = x % n + 1 := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.div_add_mod (x + 1) n
  have hm2 := Nat.mod_lt (x + 1) hn
  have hq : (x + 1) / n = x / n := by
    by_cases hlt : (x + 1) / n < x / n
    · have : n * ((x + 1) / n + 1) ≤ n * (x / n) := Nat.mul_le_mul_left n hlt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · by_cases hgt : x / n < (x + 1) / n
      · have : n * (x / n + 1) ≤ n * ((x + 1) / n) := Nat.mul_le_mul_left n hgt
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · omega
  rw [hq] at h2
  exact ⟨hq, by omega⟩

theorem div_mod_succ_eq {x n : Nat} (hn : n > 0) (h : x % n + 1 = n) :
    (x + 1) / n = x / n + 1 ∧ (x + 1) % n = 0 := by
  have h1 := Nat.div_add_mod x n
  have h2 := Nat.div_add_mod (x + 1) n
  have hm2 := Nat.mod_lt (x + 1) hn
  have hq : (x + 1) / n = x / n + 1 := by
    by_cases hlt : (x + 1) / n < x / n + 1
    · have : n * ((x + 1) / n) ≤ n * (x / n) := Nat.mul_le_mul_left n (by omega)
      omega
    · by_cases hgt : x / n + 1 < (x + 1) / n
      · have : n * (x / n + 2) ≤ n * ((x + 1) / n) := Nat.mul_le_mul_left n hgt
        rw [Nat.mul_add] at this; omega
      · omega
  rw [hq, Nat.mul_add, Nat.mul_one] at h2
  exact ⟨hq, by omega⟩

theorem div_mod_pred_pos {x n : Nat} (hn : n > 0) (h : x % n > 0) :
    (x - 1) / n = x / n ∧ (x - 1) % n = x % n - 1 := by
  have h1 := Nat.div_add_mod x n
  have hxge : x ≥ 1 := by omega
  have h2 := Nat.div_add_mod (x - 1) n
  have hm1 := Nat.mod_lt x hn
  have hm2 := Nat.mod_lt (x - 1) hn
  have hq : (x - 1) / n = x / n := by
    by_cases hlt : (x - 1) / n < x / n
    · have : n * ((x - 1) / n + 1) ≤ n * (x / n) := Nat.mul_le_mul_left n hlt
      rw [Nat.mul_add, Nat.mul_one] at this; omega
    · by_cases hgt : x / n < (x - 1) / n
      · have : n * (x / n + 1) ≤ n * ((x - 1) / n) := Nat.mul_le_mul_left n hgt
        rw [Nat.mul_add, Nat.mul_one] at this; omega
      · omega
  rw [hq] at h2
  exact ⟨hq, by omega⟩

/-! ### Helper lemmas for repeated p-shifts -/

theorem runAct_replicate_p (n k : Nat) (x : Fin n) :
    runAct n (List.replicate k .p) x = ⟨(x.val + k) % n, Nat.mod_lt _ (by have := x.isLt; omega)⟩ := by
  induction k generalizing x with
  | zero =>
    apply Fin.ext
    simp [runAct, Nat.mod_eq_of_lt x.isLt]
  | succ k ih =>
    rw [List.replicate_succ, runAct_cons, ih]
    apply Fin.ext
    simp only [act, actP]
    have hmod : ((x.val + 1) % n + k) % n = (x.val + (k + 1)) % n := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      congr 1; omega
    exact hmod

def shiftBack (n k : Nat) (y : Fin n) : Fin n :=
  ⟨(y.val + (n - k % n)) % n, Nat.mod_lt _ (by have := y.isLt; omega)⟩

theorem prevFin_eq_shiftBack1 (n : Nat) (y : Fin n) :
    prevFin n y = ⟨(y.val + n - 1) % n, Nat.mod_lt _ (by have := y.isLt; omega)⟩ := by
  apply Fin.ext
  have hy := y.isLt
  simp only [prevFin]
  by_cases hy0 : y.val = 0
  · simp [hy0, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
  · simp [hy0]
    have h1 : y.val + n - 1 = (y.val - 1) + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem runMass_replicate_p (n k : Nat) (m : Mass n) (y : Fin n) :
    runMass n (List.replicate k .p) m y = m (shiftBack n k y) := by
  induction k generalizing m y with
  | zero =>
    simp only [List.replicate_zero, runMass_nil]
    congr 1
    apply Fin.ext
    simp only [shiftBack, Nat.zero_mod, Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]
  | succ k ih =>
    rw [List.replicate_succ, runMass_cons, ih, stepMass_p]
    congr 1
    apply Fin.ext
    rw [prevFin_eq_shiftBack1]
    simp only [shiftBack]
    have hy := y.isLt
    have hnpos : n > 0 := by omega
    have h1 : (y.val + (n - k % n)) % n + n - 1 = (y.val + (n - k % n)) % n + (n - 1) := by omega
    rw [h1, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have hkm := Nat.mod_lt k hnpos
    by_cases hk : k % n + 1 = n
    · have hkp := (div_mod_succ_eq hnpos hk).2
      rw [hkp, Nat.sub_zero]
      have heq : y.val + (n - k % n) + (n - 1) = y.val + n := by omega
      rw [heq]
    · have hlt : k % n + 1 < n := by omega
      have hkp := (div_mod_succ_lt hnpos hlt).2
      rw [hkp]
      have heq : y.val + (n - k % n) + (n - 1) = y.val + (n - (k % n + 1)) + n := by omega
      rw [heq, Nat.add_mod_right]

theorem rankPreserving_replicate_p (n k : Nat) (hn : n ≥ 1) (m : Mass n) :
    RankPreserving n m (List.replicate k .p) := by
  induction k generalizing m with
  | zero => trivial
  | succ k ih =>
    rw [List.replicate_succ]
    exact ⟨rank_stepMass_p n hn m, ih (stepMass n .p m)⟩

/-! ### Explicit carrier mass m0Spec, pre-exit state mPreSpec, and target mtSpec -/

def m0Spec (n : Nat) (y : Fin n) : Nat :=
  if y.val = 0 ∨ y.val = 2 ∨ y.val = 4 then 2
  else if y.val = 1 ∨ y.val = 3 ∨ y.val = n - 1 then 0
  else 1

def mPreSpec (n : Nat) (y : Fin n) : Nat :=
  if y.val = 3 ∨ y.val = 4 ∨ y.val = 6 then 2
  else if y.val = 1 ∨ y.val = 2 ∨ y.val = 5 then 0
  else 1

def mtSpec (n : Nat) : Mass n := stepMass n .d (mPreSpec n)

macro "solve_ite" : tactic => `(tactic| ((try dsimp only); repeat (first | omega | rfl | (simp at *; omega) | split | simp)))

theorem carrierMass_eq_m0Spec (n : Nat) (hn : n ≥ 8) :
    carrierMass n = m0Spec n := by
  funext y
  have hy := y.isLt
  unfold carrierMass carrierWord
  simp only [runMass_cons, runMass_nil]
  have hm1 : ∀ x : Fin n, stepMass n .d (uniformMass n) x =
      if x.val = 0 then 2 else if x.val = n - 1 then 0 else 1 := by
    intro x; rw [stepMass_d n (by omega)]; unfold uniformMass; solve_ite
  have hm2 : ∀ x : Fin n, stepMass n .p (stepMass n .p (stepMass n .d (uniformMass n))) x =
      if x.val = 2 then 2 else if x.val = 1 then 0 else 1 := by
    intro x; have hx := x.isLt
    rw [stepMass_p, stepMass_p, hm1]; simp only [prevFin]; solve_ite
  have hm3 : ∀ x : Fin n,
      stepMass n .d (stepMass n .p (stepMass n .p (stepMass n .d (uniformMass n)))) x =
      if x.val = 0 ∨ x.val = 2 then 2 else if x.val = 1 ∨ x.val = n - 1 then 0 else 1 := by
    intro x; have hx := x.isLt
    rw [stepMass_d n (by omega)]; simp only [hm2]; solve_ite
  have hm4 : ∀ x : Fin n,
      stepMass n .p (stepMass n .p (stepMass n .d (stepMass n .p (stepMass n .p (stepMass n .d (uniformMass n)))))) x =
      if x.val = 2 ∨ x.val = 4 then 2 else if x.val = 1 ∨ x.val = 3 then 0 else 1 := by
    intro x; have hx := x.isLt
    rw [stepMass_p, stepMass_p, hm3]; simp only [prevFin]; solve_ite
  rw [stepMass_d n (by omega)]
  simp only [hm4, m0Spec]
  solve_ite

/-! ### Explicit witness words w1Gen and w2Gen for n ≥ 9 -/

def w1Pre (n : Nat) : List Letter := List.replicate (n - 1) .p ++ [.d, .d, .p, .p, .p]
def w2Pre (n : Nat) : List Letter := [.p, .d] ++ List.replicate (n - 2) .p ++ [.d, .p, .p, .p]
def w1Gen (n : Nat) : List Letter := w1Pre n ++ [.d]
def w2Gen (n : Nat) : List Letter := w2Pre n ++ [.d]

theorem w1Gen_length (n : Nat) (hn : n ≥ 9) : (w1Gen n).length = n + 5 := by
  simp [w1Gen, w1Pre]; omega

theorem w2Gen_length (n : Nat) (hn : n ≥ 9) : (w2Gen n).length = n + 5 := by
  simp [w2Gen, w2Pre]; omega

theorem runMass_w1Pre (n : Nat) (hn : n ≥ 9) :
    runMass n (w1Pre n) (m0Spec n) = mPreSpec n ∧ RankPreserving n (m0Spec n) (w1Pre n) := by
  have hshift : ∀ y : Fin n,
      runMass n (List.replicate (n - 1) .p) (m0Spec n) y =
        if y.val = n - 1 ∨ y.val = 1 ∨ y.val = 3 then 2
        else if y.val = 0 ∨ y.val = 2 ∨ y.val = n - 2 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [runMass_replicate_p]
    simp only [shiftBack, m0Spec, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
    have hsub : n - (n - 1) = 1 := by omega
    rw [hsub]
    by_cases hyn : y.val + 1 = n
    · rw [hyn, Nat.mod_self]; solve_ite
    · rw [Nat.mod_eq_of_lt (by omega : y.val + 1 < n)]; solve_ite
  have hd1 : ∀ y : Fin n,
      stepMass n .d (runMass n (List.replicate (n - 1) .p) (m0Spec n)) y =
        if y.val = 0 ∨ y.val = 1 ∨ y.val = 3 then 2
        else if y.val = 2 ∨ y.val = n - 3 ∨ y.val = n - 1 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [stepMass_d n (by omega)]; simp only [hshift]; solve_ite
  have hd2 : ∀ y : Fin n,
      stepMass n .d (stepMass n .d (runMass n (List.replicate (n - 1) .p) (m0Spec n))) y =
        if y.val = 0 ∨ y.val = 1 ∨ y.val = 3 then 2
        else if y.val = 2 ∨ y.val = n - 2 ∨ y.val = n - 1 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [stepMass_d n (by omega)]; simp only [hd1]; solve_ite
  constructor
  · funext y; have hy := y.isLt
    unfold w1Pre
    rw [runMass_append]
    simp only [runMass_cons, runMass_nil, stepMass_p, hd2, mPreSpec, prevFin]
    solve_ite
  · unfold w1Pre
    rw [rankPreserving_append]
    refine ⟨rankPreserving_replicate_p n (n - 1) (by omega) (m0Spec n), ?_⟩
    simp only [RankPreserving]
    refine ⟨?_, ?_, rank_stepMass_p n (by omega) _, rank_stepMass_p n (by omega) _,
            rank_stepMass_p n (by omega) _, trivial⟩
    · apply (rank_stepMass_d n (by omega) _).1
      left; rw [hshift]; solve_ite
    · apply (rank_stepMass_d n (by omega) _).1
      right; rw [hd1]; solve_ite

theorem runMass_w2Pre (n : Nat) (hn : n ≥ 9) :
    runMass n (w2Pre n) (m0Spec n) = mPreSpec n ∧ RankPreserving n (m0Spec n) (w2Pre n) := by
  have hp1 : ∀ y : Fin n,
      stepMass n .p (m0Spec n) y =
        if y.val = 1 ∨ y.val = 3 ∨ y.val = 5 then 2
        else if y.val = 2 ∨ y.val = 4 ∨ y.val = 0 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [stepMass_p]; simp only [m0Spec, prevFin]; solve_ite
  have hd1 : ∀ y : Fin n,
      stepMass n .d (stepMass n .p (m0Spec n)) y =
        if y.val = 1 ∨ y.val = 3 ∨ y.val = 5 then 2
        else if y.val = 2 ∨ y.val = 4 ∨ y.val = n - 1 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [stepMass_d n (by omega)]
    have h0 : stepMass n .p (m0Spec n) ⟨0, by omega⟩ = 0 := by rw [hp1]; solve_ite
    have h1 : stepMass n .p (m0Spec n) ⟨n - 1, by omega⟩ = 1 := by rw [hp1]; solve_ite
    have h2 : stepMass n .p (m0Spec n) ⟨n - 2, by omega⟩ = 1 := by rw [hp1]; solve_ite
    have h3 : stepMass n .p (m0Spec n) ⟨n - 3, by omega⟩ = 1 := by rw [hp1]; solve_ite
    rw [h0, h1, h2, h3, hp1]; solve_ite
  have hshift : ∀ y : Fin n,
      runMass n (List.replicate (n - 2) .p) (stepMass n .d (stepMass n .p (m0Spec n))) y =
        if y.val = n - 1 ∨ y.val = 1 ∨ y.val = 3 then 2
        else if y.val = 0 ∨ y.val = 2 ∨ y.val = n - 3 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [runMass_replicate_p, hd1]
    simp only [shiftBack, Nat.mod_eq_of_lt (by omega : n - 2 < n)]
    have hsub : n - (n - 2) = 2 := by omega
    rw [hsub]
    by_cases hy2 : y.val + 2 < n
    · rw [Nat.mod_eq_of_lt hy2]; solve_ite
    · have hmod : (y.val + 2) % n = y.val + 2 - n := by
        have h1 : y.val + 2 = (y.val + 2 - n) + n := by omega
        have hm : (y.val + 2) % n = ((y.val + 2 - n) + n) % n := congrArg (· % n) h1
        rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hmod]; solve_ite
  have hd2 : ∀ y : Fin n,
      stepMass n .d (runMass n (List.replicate (n - 2) .p) (stepMass n .d (stepMass n .p (m0Spec n)))) y =
        if y.val = 0 ∨ y.val = 1 ∨ y.val = 3 then 2
        else if y.val = 2 ∨ y.val = n - 2 ∨ y.val = n - 1 then 0
        else 1 := by
    intro y; have hy := y.isLt
    rw [stepMass_d n (by omega)]; simp only [hshift]; solve_ite
  constructor
  · funext y; have hy := y.isLt
    unfold w2Pre
    rw [runMass_append, runMass_append]
    simp only [runMass_cons, runMass_nil, stepMass_p, hd2, mPreSpec, prevFin]
    solve_ite
  · unfold w2Pre
    rw [rankPreserving_append, rankPreserving_append]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp only [RankPreserving]
      refine ⟨rank_stepMass_p n (by omega) _, ?_, trivial⟩
      apply (rank_stepMass_d n (by omega) _).1
      left; rw [hp1]; solve_ite
    · exact rankPreserving_replicate_p n (n - 2) (by omega) _
    · simp only [runMass_append, runMass_cons, runMass_nil, RankPreserving]
      refine ⟨?_, rank_stepMass_p n (by omega) _, rank_stepMass_p n (by omega) _,
              rank_stepMass_p n (by omega) _, trivial⟩
      apply (rank_stepMass_d n (by omega) _).1
      left; rw [hshift]; solve_ite

theorem w1Gen_isStrictExit (n : Nat) (hn : n ≥ 9) :
    IsStrictExit n (carrierMass n) (mtSpec n) (w1Gen n) := by
  rw [carrierMass_eq_m0Spec n (by omega)]
  have ⟨hrun, hrp⟩ := runMass_w1Pre n hn
  refine ⟨w1Pre n, .d, rfl, hrp, ?_, ?_⟩
  · unfold w1Gen; rw [runMass_append, hrun]; rfl
  · have hrank_pre := rank_of_rankPreserving hrp
    rw [hrun] at hrank_pre
    rw [← hrank_pre]
    unfold mtSpec
    apply (rank_stepMass_d n (by omega) (mPreSpec n)).2
    simp only [mPreSpec]; constructor <;> solve_ite

theorem w2Gen_isStrictExit (n : Nat) (hn : n ≥ 9) :
    IsStrictExit n (carrierMass n) (mtSpec n) (w2Gen n) := by
  rw [carrierMass_eq_m0Spec n (by omega)]
  have ⟨hrun, hrp⟩ := runMass_w2Pre n hn
  refine ⟨w2Pre n, .d, rfl, hrp, ?_, ?_⟩
  · unfold w2Gen; rw [runMass_append, hrun]; rfl
  · have hrank_pre := rank_of_rankPreserving hrp
    rw [hrun] at hrank_pre
    rw [← hrank_pre]
    unfold mtSpec
    apply (rank_stepMass_d n (by omega) (mPreSpec n)).2
    simp only [mPreSpec]; constructor <;> solve_ite

/-! ### Source-addressed packet separation for all n ≥ 9 -/

theorem packet_separation_ge9 (n : Nat) (hn : n ≥ 9) :
    packetAt n (w2Gen n) ⟨0, by omega⟩ ⟨n - 8, by omega⟩ ∧
    ¬ packetAt n (w1Gen n) ⟨0, by omega⟩ ⟨n - 8, by omega⟩ := by
  have hactD_id : ∀ x : Fin n, x.val ≠ n - 1 → x.val ≠ n - 3 → x.val ≠ n - 2 → actD n x = x := by
    intro x h1 h3 h2; apply Fin.ext; rw [actD_val, if_neg h1, if_neg h3, if_neg h2]
  have hactP_lt : ∀ (k : Nat) (hk : k + 1 < n), actP n ⟨k, by omega⟩ = ⟨k + 1, hk⟩ := by
    intro k hk; apply Fin.ext; simp [actP, Nat.mod_eq_of_lt hk]
  have hp87 : actP n ⟨n - 8, by omega⟩ = ⟨n - 7, by omega⟩ :=
    (hactP_lt (n - 8) (by omega)).trans (Fin.ext (by simp; omega))
  have hp76 : actP n ⟨n - 7, by omega⟩ = ⟨n - 6, by omega⟩ :=
    (hactP_lt (n - 7) (by omega)).trans (Fin.ext (by simp; omega))
  have hp65 : actP n ⟨n - 6, by omega⟩ = ⟨n - 5, by omega⟩ :=
    (hactP_lt (n - 6) (by omega)).trans (Fin.ext (by simp; omega))
  have hp54 : actP n ⟨n - 5, by omega⟩ = ⟨n - 4, by omega⟩ :=
    (hactP_lt (n - 5) (by omega)).trans (Fin.ext (by simp; omega))
  have hp43 : actP n ⟨n - 4, by omega⟩ = ⟨n - 3, by omega⟩ :=
    (hactP_lt (n - 4) (by omega)).trans (Fin.ext (by simp; omega))
  have hp32 : actP n ⟨n - 3, by omega⟩ = ⟨n - 2, by omega⟩ :=
    (hactP_lt (n - 3) (by omega)).trans (Fin.ext (by simp; omega))
  have hp21 : actP n ⟨n - 2, by omega⟩ = ⟨n - 1, by omega⟩ :=
    (hactP_lt (n - 2) (by omega)).trans (Fin.ext (by simp; omega))
  have hd_n8 : actD n ⟨n - 8, by omega⟩ = ⟨n - 8, by omega⟩ :=
    hactD_id _ (by simp; omega) (by simp; omega) (by simp; omega)
  have hd_n6 : actD n ⟨n - 6, by omega⟩ = ⟨n - 6, by omega⟩ :=
    hactD_id _ (by simp; omega) (by simp; omega) (by simp; omega)
  have hd_n5 : actD n ⟨n - 5, by omega⟩ = ⟨n - 5, by omega⟩ :=
    hactD_id _ (by simp; omega) (by simp; omega) (by simp; omega)
  have hd_n4 : actD n ⟨n - 4, by omega⟩ = ⟨n - 4, by omega⟩ :=
    hactD_id _ (by simp; omega) (by simp; omega) (by simp; omega)
  have hcarr : runAct n carrierWord ⟨n - 8, by omega⟩ = ⟨n - 4, by omega⟩ := by
    unfold carrierWord
    simp only [runAct_cons, runAct_nil, act]
    rw [hd_n8, hp87, hp76, hd_n6, hp65, hp54, hd_n4]
  constructor
  · -- w2Gen sends n - 8 to 0
    unfold packetAt w2Gen w2Pre
    rw [runAct_append, hcarr, runAct_append, runAct_append, runAct_append]
    simp only [runAct_cons, runAct_nil, act]
    rw [hp43]
    have hd1 : actD n ⟨n - 3, by omega⟩ = ⟨n - 2, by omega⟩ := by
      apply Fin.ext; rw [actD_val, if_neg (by simp; omega), if_pos rfl]
    rw [hd1, runAct_replicate_p]
    have hmod : (n - 2 + (n - 2)) % n = n - 4 := by
      have h1 : n - 2 + (n - 2) = (n - 4) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(n - 2 + (n - 2)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 4, by omega⟩ :=
      Fin.ext hmod
    rw [hfin, hd_n4, hp43, hp32, hp21]
    apply Fin.ext; rw [actD_val, if_pos rfl]
  · -- w1Gen sends n - 8 to n - 3 ≠ 0
    unfold packetAt w1Gen w1Pre
    rw [runAct_append, hcarr, runAct_append, runAct_append, runAct_replicate_p]
    have hmod : (n - 4 + (n - 1)) % n = n - 5 := by
      have h1 : n - 4 + (n - 1) = (n - 5) + n := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(n - 4 + (n - 1)) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 5, by omega⟩ :=
      Fin.ext hmod
    rw [hfin]
    simp only [runAct_cons, runAct_nil, act]
    rw [hd_n5, hd_n5, hp54, hp43, hp32]
    intro heq
    have hv : (actD n ⟨n - 2, by omega⟩).val = 0 := congrArg Fin.val heq
    rw [actD_val, if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl] at hv
    omega

/-! ### Symbolic shortest-length lower bound for all n ≥ 10 -/

/-- Lifted position dynamics on N tracking mass-2 tokens along a rank-preserving word. -/
def liftStep (n : Nat) : Letter → Nat → Nat
  | .p, x => x + 1
  | .d, x =>
    if x % n = n - 3 then x + 1
    else if x % n = n - 2 then x - 1
    else if x % n = n - 1 then x + 1
    else x

def liftRun (n : Nat) (w : List Letter) (x : Nat) : Nat :=
  w.foldl (fun cur ℓ => liftStep n ℓ cur) x

theorem liftRun_nil (n : Nat) (x : Nat) : liftRun n [] x = x := rfl

theorem liftRun_cons (n : Nat) (ℓ : Letter) (w : List Letter) (x : Nat) :
    liftRun n (ℓ :: w) x = liftRun n w (liftStep n ℓ x) := rfl

def countP : List Letter → Nat
  | [] => 0
  | .p :: w => countP w + 1
  | .d :: w => countP w

/-- d-invariant potential Φ(q*n + r) counting p-only edges below x. -/
def phi (n : Nat) (x : Nat) : Nat :=
  (x / n) * (n - 2) + if x % n ≤ n - 3 then x % n else if x % n = n - 2 then n - 3 else n - 2

theorem liftStep_le (n : Nat) (ℓ : Letter) (x : Nat) : liftStep n ℓ x ≤ x + 1 := by
  cases ℓ with
  | p => simp [liftStep]
  | d => simp only [liftStep]; solve_ite

theorem liftRun_le_add_len (n : Nat) (w : List Letter) (x : Nat) :
    liftRun n w x ≤ x + w.length := by
  induction w generalizing x with
  | nil => simp [liftRun]
  | cons ℓ w ih =>
    rw [liftRun_cons, List.length_cons]
    have h1 := ih (liftStep n ℓ x)
    have h2 := liftStep_le n ℓ x
    omega

theorem phi_liftStep_d (n : Nat) (hn : n ≥ 4) (x : Nat) :
    phi n (liftStep n .d x) = phi n x := by
  simp only [phi, liftStep]
  have hnpos : n > 0 := by omega
  have hmod := Nat.mod_lt x hnpos
  by_cases h3 : x % n = n - 3
  · simp only [if_pos h3]
    have ⟨hq, hr⟩ := div_mod_succ_lt hnpos (by omega : x % n + 1 < n)
    have hr' : (x + 1) % n = n - 2 := by omega
    simp only [hq, hr', h3]; solve_ite
  · simp only [if_neg h3]
    by_cases h2 : x % n = n - 2
    · simp only [if_pos h2]
      have ⟨hq, hr⟩ := div_mod_pred_pos hnpos (by omega : x % n > 0)
      have hr' : (x - 1) % n = n - 3 := by omega
      simp only [hq, hr', h2]; solve_ite
    · simp only [if_neg h2]
      by_cases h1 : x % n = n - 1
      · simp only [if_pos h1]
        have ⟨hq, hr⟩ := div_mod_succ_eq hnpos (by omega : x % n + 1 = n)
        simp only [hq, hr, h1, Nat.add_mul, Nat.one_mul]; solve_ite
      · simp only [if_neg h1]; solve_ite

theorem phi_liftStep_p (n : Nat) (hn : n ≥ 4) (x : Nat) :
    phi n (liftStep n .p x) ≤ phi n x + 1 := by
  simp only [phi, liftStep]
  have hnpos : n > 0 := by omega
  have hmod := Nat.mod_lt x hnpos
  by_cases h1 : x % n = n - 1
  · have ⟨hq, hr⟩ := div_mod_succ_eq hnpos (by omega : x % n + 1 = n)
    simp only [hq, hr, h1, Nat.add_mul, Nat.one_mul]; solve_ite
  · have ⟨hq, hr⟩ := div_mod_succ_lt hnpos (by omega : x % n + 1 < n)
    simp only [hq, hr]; solve_ite

theorem phi_liftRun_le (n : Nat) (hn : n ≥ 4) (w : List Letter) (x : Nat) :
    phi n (liftRun n w x) ≤ phi n x + countP w := by
  induction w generalizing x with
  | nil => simp [liftRun, countP]
  | cons ℓ w ih =>
    rw [liftRun_cons]
    have h1 := ih (liftStep n ℓ x)
    cases ℓ with
    | p =>
      simp only [countP]
      have h2 := phi_liftStep_p n hn x
      omega
    | d =>
      simp only [countP]
      rw [phi_liftStep_d n hn x] at h1
      exact h1

/-- Barrier lemma: once x ≥ n - 3, liftRun can never drop below n - 3. -/
theorem liftStep_ge_barrier (n : Nat) (hn : n ≥ 4) (ℓ : Letter) (x : Nat) (hx : x ≥ n - 3) :
    liftStep n ℓ x ≥ n - 3 := by
  cases ℓ with
  | p => simp [liftStep]; omega
  | d =>
    simp only [liftStep]
    by_cases h3 : x % n = n - 3
    · simp only [if_pos h3]; omega
    · simp only [if_neg h3]
      by_cases h2 : x % n = n - 2
      · simp only [if_pos h2]
        have hdiv := Nat.div_add_mod x n
        omega
      · rw [if_neg h2]; solve_ite

theorem liftRun_ge_barrier (n : Nat) (hn : n ≥ 4) (w : List Letter) (x : Nat) (hx : x ≥ n - 3) :
    liftRun n w x ≥ n - 3 := by
  induction w generalizing x with
  | nil => exact hx
  | cons ℓ w ih =>
    exact ih (liftStep n ℓ x) (liftStep_ge_barrier n hn ℓ x hx)

/-- If liftRun stays strictly below n - 3 at the end, it never crossed the barrier,
    so d never moved it and liftRun n w x = x + countP w. -/
theorem liftRun_lt_barrier (n : Nat) (hn : n ≥ 4) (w : List Letter) (x : Nat)
    (hlt : liftRun n w x < n - 3) :
    liftRun n w x = x + countP w := by
  induction w generalizing x with
  | nil => simp [liftRun, countP]
  | cons ℓ w ih =>
    have hxlt : x < n - 3 := by
      by_cases h : x ≥ n - 3
      · have := liftRun_ge_barrier n hn (ℓ :: w) x h; omega
      · omega
    rw [liftRun_cons] at hlt ⊢
    cases ℓ with
    | p =>
      simp only [countP, liftStep] at hlt ⊢
      have := ih (x + 1) hlt
      omega
    | d =>
      simp only [countP]
      have hd : liftStep n .d x = x := by
        simp only [liftStep]
        have hmod : x % n = x := Nat.mod_eq_of_lt (by omega)
        rw [hmod, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      rw [hd] at hlt ⊢
      exact ih x hlt

/-- Key invariant: liftRun tracks every mass-2 coordinate along any rank-preserving word. -/
theorem liftStep_two_invariant (n : Nat) (hn : n ≥ 4) (m : Mass n) (ℓ : Letter) (x : Nat)
    (hrp : rank n (stepMass n ℓ m) = rank n m)
    (hm : m ⟨x % n, Nat.mod_lt _ (by omega)⟩ = 2) :
    stepMass n ℓ m ⟨liftStep n ℓ x % n, Nat.mod_lt _ (by omega)⟩ = 2 := by
  have hnpos : n > 0 := by omega
  cases ℓ with
  | p =>
    rw [stepMass_p]
    have hprev : prevFin n ⟨liftStep n .p x % n, Nat.mod_lt _ hnpos⟩ =
        ⟨x % n, Nat.mod_lt _ hnpos⟩ := by
      apply Fin.ext
      rw [prevFin_eq_shiftBack1]
      simp only [liftStep]
      have hmod := Nat.mod_lt x hnpos
      by_cases h1 : x % n = n - 1
      · have hxp := (div_mod_succ_eq hnpos (by omega : x % n + 1 = n)).2
        rw [hxp, h1]; simp [Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      · have hxp := (div_mod_succ_lt hnpos (by omega : x % n + 1 < n)).2
        rw [hxp]
        have heq : x % n + 1 + n - 1 = x % n + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hmod]
    rw [hprev]; exact hm
  | d =>
    have h01 : m ⟨0, by omega⟩ = 0 ∨ m ⟨n - 1, by omega⟩ = 0 := by
      by_cases h0 : m ⟨0, by omega⟩ = 0
      · exact Or.inl h0
      · by_cases h1 : m ⟨n - 1, by omega⟩ = 0
        · exact Or.inr h1
        · have hdrop := (rank_stepMass_d n hn m).2 ⟨by omega, by omega⟩
          omega
    have hmod := Nat.mod_lt x hnpos
    by_cases h3 : x % n = n - 3
    · have hls : liftStep n .d x = x + 1 := by simp only [liftStep, if_pos h3]
      have hxr : liftStep n .d x % n = n - 2 := by
        rw [hls]; have := (div_mod_succ_lt hnpos (by omega : x % n + 1 < n)).2; omega
      have hfin : (⟨liftStep n .d x % n, Nat.mod_lt _ hnpos⟩ : Fin n) = ⟨n - 2, by omega⟩ := Fin.ext hxr
      rw [hfin, stepMass_d n hn m]
      simp only [if_neg (by omega : n - 2 ≠ 0), if_neg (by omega : n - 2 ≠ n - 1),
                 if_neg (by omega : n - 2 ≠ n - 3), ↓reduceIte]
      have : (⟨n - 3, by omega⟩ : Fin n) = ⟨x % n, Nat.mod_lt _ hnpos⟩ := Fin.ext h3.symm
      rw [this]; exact hm
    · by_cases h2 : x % n = n - 2
      · have hls : liftStep n .d x = x - 1 := by simp only [liftStep, if_neg h3, if_pos h2]
        have hxr : liftStep n .d x % n = n - 3 := by
          rw [hls]; have := (div_mod_pred_pos hnpos (by omega : x % n > 0)).2; omega
        have hfin : (⟨liftStep n .d x % n, Nat.mod_lt _ hnpos⟩ : Fin n) = ⟨n - 3, by omega⟩ := Fin.ext hxr
        rw [hfin, stepMass_d n hn m]
        simp only [if_neg (by omega : n - 3 ≠ 0), if_neg (by omega : n - 3 ≠ n - 1), ↓reduceIte]
        have : (⟨n - 2, by omega⟩ : Fin n) = ⟨x % n, Nat.mod_lt _ hnpos⟩ := Fin.ext h2.symm
        rw [this]; exact hm
      · by_cases h1 : x % n = n - 1
        · have hls : liftStep n .d x = x + 1 := by simp only [liftStep, if_neg h3, if_neg h2, if_pos h1]
          have hxr : liftStep n .d x % n = 0 := by
            rw [hls]; exact (div_mod_succ_eq hnpos (by omega : x % n + 1 = n)).2
          have hfin : (⟨liftStep n .d x % n, Nat.mod_lt _ hnpos⟩ : Fin n) = ⟨0, by omega⟩ := Fin.ext hxr
          rw [hfin, stepMass_d n hn m]
          simp only [↓reduceIte]
          have hm1 : m ⟨n - 1, by omega⟩ = 2 := by
            have : (⟨n - 1, by omega⟩ : Fin n) = ⟨x % n, Nat.mod_lt _ hnpos⟩ := Fin.ext h1.symm
            rw [this]; exact hm
          rcases h01 with h0 | h1z <;> omega
        · have hls : liftStep n .d x = x := by simp only [liftStep, if_neg h3, if_neg h2, if_neg h1]
          have hfin : (⟨liftStep n .d x % n, Nat.mod_lt _ hnpos⟩ : Fin n) = ⟨x % n, Nat.mod_lt _ hnpos⟩ :=
            Fin.ext (by rw [hls])
          rw [hfin, stepMass_d n hn m]
          by_cases h0 : x % n = 0
          · simp only [h0, ↓reduceIte]
            have hm0 : m ⟨0, by omega⟩ = 2 := by
              have : (⟨0, by omega⟩ : Fin n) = ⟨x % n, Nat.mod_lt _ hnpos⟩ := Fin.ext h0.symm
              rw [this]; exact hm
            rcases h01 with h0z | h1z <;> omega
          · simp only [if_neg h0, if_neg h1, if_neg h3, if_neg h2]
            exact hm

theorem liftRun_two_invariant (n : Nat) (hn : n ≥ 4) (m : Mass n) (w : List Letter) (x : Nat)
    (hrp : RankPreserving n m w)
    (hm : m ⟨x % n, Nat.mod_lt _ (by omega)⟩ = 2) :
    runMass n w m ⟨liftRun n w x % n, Nat.mod_lt _ (by omega)⟩ = 2 := by
  induction w generalizing m x with
  | nil => exact hm
  | cons ℓ w ih =>
    exact ih (stepMass n ℓ m) (liftStep n ℓ x) hrp.2
      (liftStep_two_invariant n hn m ℓ x hrp.1 hm)

/-- Characterization of words that achieve maximal advance liftRun n w x = x + w.length. -/
theorem liftRun_eq_add_len_forall (n : Nat) (w : List Letter) (x : Nat)
    (h : liftRun n w x = x + w.length) :
    ∀ i (hi : i < w.length), liftStep n (w[i]'hi) (x + i) = x + i + 1 := by
  induction w generalizing x with
  | nil => intro i hi; simp at hi
  | cons ℓ w ih =>
    rw [liftRun_cons, List.length_cons] at h
    have h1 := liftRun_le_add_len n w (liftStep n ℓ x)
    have h2 := liftStep_le n ℓ x
    have hstep : liftStep n ℓ x = x + 1 := by omega
    rw [hstep] at h
    intro i hi
    cases i with
    | zero => exact hstep
    | succ j =>
      have hj : j < w.length := by simp at hi; omega
      have hrec := ih (x + 1) (by omega) j hj
      have heq : x + 1 + j = x + (j + 1) := by omega
      rw [heq] at hrec
      exact hrec

/-- Helper: if a word of length n + 3 has letter p everywhere except possibly indices n-3 and n-1,
    then it is one of the 4 words p^(n-3) a p b p^3. -/
theorem word_shape_of_forced_p (n : Nat) (hn : n ≥ 10) (w : List Letter)
    (hlen : w.length = n + 3)
    (hp : ∀ i (hi : i < w.length), i ≠ n - 3 → i ≠ n - 1 → w[i]'hi = .p) :
    ∃ a b : Letter, w = List.replicate (n - 3) .p ++ [a, .p, b, .p, .p, .p] := by
  let a : Letter := w[n - 3]'(by omega)
  let b : Letter := w[n - 1]'(by omega)
  refine ⟨a, b, ?_⟩
  apply List.ext_getElem
  · simp; omega
  · intro i h1 h2
    by_cases hlt : i < n - 3
    · rw [List.getElem_append_left (by simp; omega), List.getElem_replicate]
      exact hp i h1 (by omega) (by omega)
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_replicate]
      have hcases : i - (n - 3) = 0 ∨ i - (n - 3) = 1 ∨ i - (n - 3) = 2 ∨
                    i - (n - 3) = 3 ∨ i - (n - 3) = 4 ∨ i - (n - 3) = 5 := by omega
      rcases hcases with h0 | h1' | h2' | h3' | h4' | h5'
      · have hi : i = n - 3 := by omega
        simp [a, hi]
      · have hpi := hp i h1 (by omega) (by omega); simp [h1', hpi]
      · have hi : i = n - 1 := by omega
        simp only [h2', List.getElem_cons_succ, List.getElem_cons_zero]
        simp [b, hi]
      · have hpi := hp i h1 (by omega) (by omega); simp [h3', hpi]
      · have hpi := hp i h1 (by omega) (by omega); simp [h4', hpi]
      · have hpi := hp i h1 (by omega) (by omega); simp [h5', hpi]

/-- None of the 4 candidate length-(n+3) words maps m0Spec to mPreSpec (for n ≥ 10). -/
theorem four_words_ne_mPreSpec (n : Nat) (hn : n ≥ 10) (a b : Letter) :
    runMass n (List.replicate (n - 3) .p ++ [a, .p, b, .p, .p, .p]) (m0Spec n) ≠ mPreSpec n := by
  have hprev_succ : ∀ k (hk : k + 1 < n), prevFin n ⟨k + 1, hk⟩ = ⟨k, by omega⟩ := by
    intro k hk; apply Fin.ext; simp [prevFin]
  have hprev0 : prevFin n ⟨0, by omega⟩ = ⟨n - 1, by omega⟩ := by apply Fin.ext; simp [prevFin]
  have hprev_n1 : prevFin n ⟨n - 1, by omega⟩ = ⟨n - 2, by omega⟩ := by
    apply Fin.ext; simp only [prevFin, if_neg (by omega : n - 1 ≠ 0)]; omega
  have hprev_n2 : prevFin n ⟨n - 2, by omega⟩ = ⟨n - 3, by omega⟩ := by
    apply Fin.ext; simp only [prevFin, if_neg (by omega : n - 2 ≠ 0)]; omega
  have hprev_n3 : prevFin n ⟨n - 3, by omega⟩ = ⟨n - 4, by omega⟩ := by
    apply Fin.ext; simp only [prevFin, if_neg (by omega : n - 3 ≠ 0)]; omega
  have hshift3 : ∀ y : Fin n,
      runMass n (List.replicate (n - 3) .p) (m0Spec n) y = m0Spec n ⟨(y.val + 3) % n, Nat.mod_lt _ (by omega)⟩ := by
    intro y; rw [runMass_replicate_p]
    congr 1; apply Fin.ext
    simp only [shiftBack, Nat.mod_eq_of_lt (by omega : n - 3 < n)]
    have : n - (n - 3) = 3 := by omega
    rw [this]
  intro heq
  cases a <;> cases b
  · -- (p, p): evaluate at 5
    have hval := congrFun heq ⟨5, by omega⟩
    rw [runMass_append] at hval
    simp only [runMass_cons, runMass_nil, stepMass_p] at hval
    rw [hprev_succ 4 (by omega), hprev_succ 3 (by omega), hprev_succ 2 (by omega),
        hprev_succ 1 (by omega), hprev_succ 0 (by omega), hprev0, hshift3] at hval
    have hm : (n - 1 + 3) % n = 2 := by
      have : n - 1 + 3 = 2 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hfin : (⟨(n - 1 + 3) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext hm
    rw [hfin] at hval
    simp only [m0Spec, mPreSpec] at hval; simp at hval
  · -- (p, d): evaluate at 0
    have hval := congrFun heq ⟨0, by omega⟩
    rw [runMass_append] at hval
    simp only [runMass_cons, runMass_nil, stepMass_p] at hval
    rw [hprev0, hprev_n1, hprev_n2, stepMass_d n (by omega)] at hval
    rw [if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl] at hval
    rw [stepMass_p, stepMass_p, hprev_n2, hprev_n3, hshift3] at hval
    have hm : (n - 4 + 3) % n = n - 1 := by
      rw [Nat.mod_eq_of_lt (by omega : n - 4 + 3 < n)]; omega
    have hfin : (⟨(n - 4 + 3) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨n - 1, by omega⟩ := Fin.ext hm
    rw [hfin] at hval
    simp only [m0Spec, mPreSpec] at hval
    rw [if_neg (by omega : ¬(n - 1 = 0 ∨ n - 1 = 2 ∨ n - 1 = 4))] at hval
    simp at hval
  · -- (d, p): evaluate at 5
    have hval := congrFun heq ⟨5, by omega⟩
    rw [runMass_append] at hval
    simp only [runMass_cons, runMass_nil, stepMass_p] at hval
    rw [hprev_succ 4 (by omega), hprev_succ 3 (by omega), hprev_succ 2 (by omega),
        hprev_succ 1 (by omega), hprev_succ 0 (by omega), stepMass_d n (by omega)] at hval
    rw [if_pos rfl, hshift3, hshift3] at hval
    have hm0 : (0 + 3) % n = 3 := Nat.mod_eq_of_lt (by omega)
    have hm1 : (n - 1 + 3) % n = 2 := by
      have : n - 1 + 3 = 2 + n := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    have hf0 : (⟨(0 + 3) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨3, by omega⟩ := Fin.ext hm0
    have hf1 : (⟨(n - 1 + 3) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨2, by omega⟩ := Fin.ext hm1
    rw [hf0, hf1] at hval
    simp only [m0Spec, mPreSpec] at hval; simp at hval
  · -- (d, d): evaluate at 5
    have hval := congrFun heq ⟨5, by omega⟩
    rw [runMass_append] at hval
    simp only [runMass_cons, runMass_nil, stepMass_p] at hval
    rw [hprev_succ 4 (by omega), hprev_succ 3 (by omega), hprev_succ 2 (by omega),
        stepMass_d n (by omega)] at hval
    rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)] at hval
    rw [stepMass_p, hprev_succ 1 (by omega), stepMass_d n (by omega)] at hval
    rw [if_neg (by simp), if_neg (by simp; omega), if_neg (by simp; omega), if_neg (by simp; omega)] at hval
    rw [hshift3] at hval
    have hm : (1 + 3) % n = 4 := Nat.mod_eq_of_lt (by omega)
    have hf : (⟨(1 + 3) % n, Nat.mod_lt _ (by omega)⟩ : Fin n) = ⟨4, by omega⟩ := Fin.ext hm
    rw [hf] at hval
    simp only [m0Spec, mPreSpec] at hval; simp at hval

/-- Unique preimage lemma: for n ≥ 10, if stepMass d m' = mtSpec n with m'(0) > 0 and m'(n-1) > 0,
    then m' = mPreSpec n. -/
theorem preimage_mtSpec_eq_mPreSpec (n : Nat) (hn : n ≥ 10) (m' : Mass n)
    (hstep : stepMass n .d m' = mtSpec n)
    (h0 : m' ⟨0, by omega⟩ > 0) (h1 : m' ⟨n - 1, by omega⟩ > 0) :
    m' = mPreSpec n := by
  have hm01 : m' ⟨0, by omega⟩ + m' ⟨n - 1, by omega⟩ = 2 := by
    have h := congrFun hstep ⟨0, by omega⟩
    unfold mtSpec at h
    rw [stepMass_d n (by omega), stepMass_d n (by omega), if_pos rfl, if_pos rfl] at h
    simp only [mPreSpec] at h
    have hpre0 : (if (0 : Nat) = 3 ∨ (0 : Nat) = 4 ∨ (0 : Nat) = 6 then 2 else if (0 : Nat) = 1 ∨ (0 : Nat) = 2 ∨ (0 : Nat) = 5 then 0 else 1) = 1 := rfl
    have hpre1 : (if n - 1 = 3 ∨ n - 1 = 4 ∨ n - 1 = 6 then 2 else if n - 1 = 1 ∨ n - 1 = 2 ∨ n - 1 = 5 then 0 else 1) = 1 := by solve_ite
    rw [hpre0, hpre1] at h
    omega
  funext y
  have hy := y.isLt
  by_cases hy0 : y.val = 0
  · have : y = ⟨0, by omega⟩ := Fin.ext hy0
    rw [this]; simp only [mPreSpec]; solve_ite
  · by_cases hy1 : y.val = n - 1
    · have : y = ⟨n - 1, by omega⟩ := Fin.ext hy1
      rw [this]; simp only [mPreSpec]; solve_ite
    · by_cases hy3 : y.val = n - 3
      · have h := congrFun hstep ⟨n - 2, by omega⟩
        unfold mtSpec at h
        rw [stepMass_d n (by omega), stepMass_d n (by omega)] at h
        rw [if_neg (by simp; omega), if_neg (by simp; omega),
            if_neg (by simp; omega), if_pos rfl,
            if_neg (by simp; omega), if_neg (by simp; omega),
            if_neg (by simp; omega), if_pos rfl] at h
        have : y = ⟨n - 3, by omega⟩ := Fin.ext hy3
        rw [this, h]
      · by_cases hy2 : y.val = n - 2
        · have h := congrFun hstep ⟨n - 3, by omega⟩
          unfold mtSpec at h
          rw [stepMass_d n (by omega), stepMass_d n (by omega)] at h
          rw [if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl,
              if_neg (by simp; omega), if_neg (by simp; omega), if_pos rfl] at h
          have : y = ⟨n - 2, by omega⟩ := Fin.ext hy2
          rw [this, h]
        · have h := congrFun hstep y
          unfold mtSpec at h
          rw [stepMass_d n (by omega), stepMass_d n (by omega),
              if_neg hy0, if_neg hy1, if_neg hy3, if_neg hy2,
              if_neg hy0, if_neg hy1, if_neg hy3, if_neg hy2] at h
          exact h

/-- Main symbolic shortest-length lower bound: for ALL n ≥ 10, every strict exit
    from carrierMass n to mtSpec n has length ≥ n + 5. -/
theorem strictExit_length_ge_ge10 (n : Nat) (hn : n ≥ 10) (w : List Letter)
    (hw : IsStrictExit n (carrierMass n) (mtSpec n) w) :
    n + 5 ≤ w.length := by
  rw [carrierMass_eq_m0Spec n (by omega)] at hw
  rcases strictExit_last_d (by omega) hw with ⟨w_pre, hweq, hrp, hstep, h0, h1⟩
  have hmpre : runMass n w_pre (m0Spec n) = mPreSpec n :=
    preimage_mtSpec_eq_mPreSpec n hn _ hstep h0 h1
  by_cases hlen : w_pre.length ≥ n + 4
  · rw [hweq]; simp; omega
  · exfalso
    have hle : w_pre.length ≤ n + 3 := by omega
    have htok : ∀ x₀ : Nat, x₀ = 0 ∨ x₀ = 2 ∨ x₀ = 4 →
        liftRun n w_pre x₀ % n = 3 ∨ liftRun n w_pre x₀ % n = 4 ∨ liftRun n w_pre x₀ % n = 6 := by
      intro x₀ hx₀
      have hm0x : m0Spec n ⟨x₀ % n, Nat.mod_lt _ (by omega)⟩ = 2 := by
        simp only [m0Spec]
        rcases hx₀ with rfl | rfl | rfl
        · simp [Nat.mod_eq_of_lt (by omega : 0 < n)]
        · simp [Nat.mod_eq_of_lt (by omega : 2 < n)]
        · simp [Nat.mod_eq_of_lt (by omega : 4 < n)]
      have hinv := liftRun_two_invariant n (by omega) (m0Spec n) w_pre x₀ hrp hm0x
      rw [hmpre] at hinv
      simp only [mPreSpec] at hinv
      split at hinv
      · assumption
      · split at hinv <;> omega
    have ha := htok 0 (Or.inl rfl)
    have hb := htok 2 (Or.inr (Or.inl rfl))
    have hc := htok 4 (Or.inr (Or.inr rfl))
    by_cases hlt_any : liftRun n w_pre 0 < n - 3 ∨ liftRun n w_pre 2 < n - 3 ∨ liftRun n w_pre 4 < n - 3
    · -- Case A: at least one token stayed below n - 3, so countP w_pre ≤ 6
      have hP : countP w_pre ≤ 6 := by
        rcases hlt_any with ha' | hb' | hc'
        · have heq := liftRun_lt_barrier n (by omega) w_pre 0 ha'
          have hmod : liftRun n w_pre 0 % n = liftRun n w_pre 0 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at ha; omega
        · have heq := liftRun_lt_barrier n (by omega) w_pre 2 hb'
          have hmod : liftRun n w_pre 2 % n = liftRun n w_pre 2 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hb; omega
        · have heq := liftRun_lt_barrier n (by omega) w_pre 4 hc'
          have hmod : liftRun n w_pre 4 % n = liftRun n w_pre 4 := Nat.mod_eq_of_lt (by omega)
          rw [hmod] at hc; omega
      have hlt_all : ∀ x₀ : Nat, x₀ = 0 ∨ x₀ = 2 ∨ x₀ = 4 → liftRun n w_pre x₀ < n - 3 := by
        intro x₀ hx₀
        have hphi_le := phi_liftRun_le n (by omega) w_pre x₀
        have hphi0 : phi n x₀ ≤ 4 := by
          unfold phi
          rcases hx₀ with rfl | rfl | rfl
          · simp
          · rw [Nat.div_eq_of_lt (by omega : 2 < n), Nat.mod_eq_of_lt (by omega : 2 < n)]; solve_ite
          · rw [Nat.div_eq_of_lt (by omega : 4 < n), Nat.mod_eq_of_lt (by omega : 4 < n)]; solve_ite
        have hmod := htok x₀ hx₀
        by_cases hge : liftRun n w_pre x₀ ≥ n
        · have hq : liftRun n w_pre x₀ / n ≥ 1 := by
            have hdiv := Nat.div_add_mod (liftRun n w_pre x₀) n
            have hm := Nat.mod_lt (liftRun n w_pre x₀) (by omega : 0 < n)
            by_cases hq0 : liftRun n w_pre x₀ / n = 0
            · rw [hq0, Nat.mul_zero, Nat.zero_add] at hdiv; omega
            · exact Nat.pos_of_ne_zero hq0
          have hphi_ge : phi n (liftRun n w_pre x₀) ≥ n + 1 := by
            unfold phi
            have hr3 : liftRun n w_pre x₀ % n ≥ 3 := by omega
            have hrn : liftRun n w_pre x₀ % n ≤ n - 3 := by omega
            rw [if_pos hrn]
            have hmul : (liftRun n w_pre x₀ / n) * (n - 2) ≥ 1 * (n - 2) :=
              Nat.mul_le_mul_right (n - 2) hq
            omega
          omega
        · have hm : liftRun n w_pre x₀ % n = liftRun n w_pre x₀ := Nat.mod_eq_of_lt (by omega)
          rw [hm] at hmod; omega
      have ha_eq := liftRun_lt_barrier n (by omega) w_pre 0 (hlt_all 0 (Or.inl rfl))
      have hb_eq := liftRun_lt_barrier n (by omega) w_pre 2 (hlt_all 2 (Or.inr (Or.inl rfl)))
      have hc_eq := liftRun_lt_barrier n (by omega) w_pre 4 (hlt_all 4 (Or.inr (Or.inr rfl)))
      have ha_lt := hlt_all 0 (Or.inl rfl)
      have hb_lt := hlt_all 2 (Or.inr (Or.inl rfl))
      have hc_lt := hlt_all 4 (Or.inr (Or.inr rfl))
      rw [Nat.mod_eq_of_lt (by omega : liftRun n w_pre 0 < n)] at ha
      rw [Nat.mod_eq_of_lt (by omega : liftRun n w_pre 2 < n)] at hb
      rw [Nat.mod_eq_of_lt (by omega : liftRun n w_pre 4 < n)] at hc
      omega
    · -- Case B: all three tokens are ≥ n - 3, so a ≥ n + 3
      have ha_ge : liftRun n w_pre 0 ≥ n - 3 := by omega
      have ha_ge_n3 : liftRun n w_pre 0 ≥ n + 3 := by
        have hdiv := Nat.div_add_mod (liftRun n w_pre 0) n
        by_cases hq : liftRun n w_pre 0 / n = 0
        · rw [hq, Nat.mul_zero, Nat.zero_add] at hdiv; omega
        · have hq1 : liftRun n w_pre 0 / n ≥ 1 := Nat.pos_of_ne_zero hq
          have hmul : n * (liftRun n w_pre 0 / n) ≥ n * 1 := Nat.mul_le_mul_left n hq1
          omega
      have ha_le : liftRun n w_pre 0 ≤ 0 + w_pre.length := liftRun_le_add_len n w_pre 0
      have hwlen : w_pre.length = n + 3 := by omega
      have ha_eq : liftRun n w_pre 0 = 0 + w_pre.length := by omega
      have hsteps := liftRun_eq_add_len_forall n w_pre 0 ha_eq
      have hforced : ∀ i (hi : i < w_pre.length), i ≠ n - 3 → i ≠ n - 1 → w_pre[i]'hi = .p := by
        intro i hi h3 h1
        have hst := hsteps i hi
        simp only [Nat.zero_add] at hst
        cases hwi : w_pre[i]'hi with
        | p => rfl
        | d =>
          rw [hwi] at hst
          simp only [liftStep] at hst
          have hmod : i % n = if i < n then i else i - n := by
            by_cases hlt : i < n
            · rw [if_pos hlt, Nat.mod_eq_of_lt hlt]
            · rw [if_neg hlt]
              have hsub : i = (i - n) + n := by omega
              have hm : i % n = ((i - n) + n) % n := congrArg (· % n) hsub
              rw [hm, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod] at hst
          by_cases hlt : i < n
          · rw [if_pos hlt] at hst
            rw [if_neg h3] at hst
            by_cases h2 : i = n - 2
            · rw [if_pos h2] at hst; omega
            · rw [if_neg h2, if_neg h1] at hst; omega
          · rw [if_neg hlt] at hst
            rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hst; omega
      rcases word_shape_of_forced_p n hn w_pre hwlen hforced with ⟨la, lb, hwshape⟩
      rw [hwshape] at hmpre
      exact four_words_ne_mPreSpec n hn la lb hmpre

theorem w1Gen_isShortestStrictExit (n : Nat) (hn : n ≥ 10) :
    IsShortestStrictExit n (carrierMass n) (mtSpec n) (w1Gen n) := by
  refine ⟨w1Gen_isStrictExit n (by omega), fun w' hw' => ?_⟩
  rw [w1Gen_length n (by omega)]
  exact strictExit_length_ge_ge10 n hn w' hw'

theorem w2Gen_isShortestStrictExit (n : Nat) (hn : n ≥ 10) :
    IsShortestStrictExit n (carrierMass n) (mtSpec n) (w2Gen n) := by
  refine ⟨w2Gen_isStrictExit n (by omega), fun w' hw' => ?_⟩
  rw [w2Gen_length n (by omega)]
  exact strictExit_length_ge_ge10 n hn w' hw'

end Rime.Paper27.Lossy
