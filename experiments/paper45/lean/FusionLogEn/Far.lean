import FusionLogEn.Endpoint

/-! # The farthest joint object

The unique farthest joint (complete ordered log, literal
endpoint) object from the singleton start is the all-right object with every
atom relabelled by `x ↦ x + 1`: the carrier `{1}` absorbs `{2}`, `{3}`, …,
`{n-1}` and finally `{0}`, and the full packet ends at site `n - 1`.

Its shortest-word distance is exactly
`(3n(n-1))/2 - 1 + (n - 1) = (3n-4)(n+1)/2`, attained only by
`p^(n-1) W_n`.  The proof reduces to the all-R theorems through
atom-relabelling equivariance: before the first fusion only `p` letters can
occur (rank `n`), the first record forces the rotation count `m ≡ -1`, and
`p^m` applied to the singleton start is the relabelled singleton start.

The all-rank upper bound and unique radius attainer are assembled in
`JointRadiusCompression.lean`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Atom relabelling `x ↦ x + 1`. -/
def shift (n : ℕ) : ZMod n ↪ ZMod n := (Equiv.addRight (1 : ZMod n)).toEmbedding

def mapRec (τ : ZMod n ↪ ZMod n) (r : FusionRecord (ZMod n)) : FusionRecord (ZMod n) :=
  ⟨r.left.map τ, r.right.map τ, r.result.map τ⟩

def mapPlaced (τ : ZMod n ↪ ZMod n) (P : Placement n (Finset (ZMod n))) :
    Placement n (Finset (ZMod n)) :=
  fun q => (P q).map (Finset.map τ)

theorem mapRec_injective (τ : ZMod n ↪ ZMod n) : Function.Injective (mapRec τ) := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [mapRec, FusionRecord.mk.injEq, Finset.map_inj] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

theorem mapPlaced_injective (τ : ZMod n ↪ ZMod n) : Function.Injective (mapPlaced τ) := by
  intro P Q h
  funext q
  have := congrFun h q
  simp only [mapPlaced] at this
  exact Option.map_injective (Finset.map_injective τ) this

/-- The relabelled all-R log: the conjectured farthest log. -/
def farLog (n : ℕ) : List (FusionRecord (ZMod n)) := (allRLog n).map (mapRec (shift n))

/-- Joint target: complete ordered log `farLog n`, literal endpoint
`allREndpoint` (full packet at site `n-1`). -/
structure RealizesFar (word : List Letter) : Prop where
  log_eq : completeFusionLog (allRSelectedPair n) (singletonExecution n) word = farLog n
  endpoint_eq : (run (allRSelectedPair n) (singletonExecution n) word).placed = allREndpoint

/-! ## Equivariance -/

theorem step_placed_map (τ : ZMod n ↪ ZMod n) (F F' : Finset (ZMod n))
    (s s' : Execution n (ZMod n)) (h : s'.placed = mapPlaced τ s.placed) (a : Letter) :
    (step F' s' a).placed = mapPlaced τ (step F s a).placed := by
  cases a with
  | p =>
      funext q
      simp [step, rotate, h, mapPlaced]
  | d =>
      change (stepDefect F' s').placed = mapPlaced τ (stepDefect F s).placed
      rw [stepDefect_placed, stepDefect_placed, h]
      funext q
      simp only [fusionPlacement, mapPlaced]
      split_ifs
      · cases s.placed 0 <;> cases s.placed 1 <;> simp [Finset.map_union]
      · rfl
      · rfl

theorem run_placed_map (τ : ZMod n ↪ ZMod n) (F F' : Finset (ZMod n))
    (s s' : Execution n (ZMod n)) (h : s'.placed = mapPlaced τ s.placed) (w : List Letter) :
    (run F' s' w).placed = mapPlaced τ (run F s w).placed := by
  induction w generalizing s s' with
  | nil => exact h
  | cons a w ih => exact ih (step F s a) (step F' s' a) (step_placed_map τ F F' s s' h a)

theorem completeFusionLog_map (τ : ZMod n ↪ ZMod n) (F F' : Finset (ZMod n))
    (s s' : Execution n (ZMod n)) (h : s'.placed = mapPlaced τ s.placed) (w : List Letter) :
    completeFusionLog F' s' w = (completeFusionLog F s w).map (mapRec τ) := by
  induction w generalizing s s' with
  | nil => rfl
  | cons a w ih =>
      have hs := step_placed_map τ F F' s s' h a
      cases a with
      | p => exact ih _ _ hs
      | d =>
          have h0 : s'.placed 0 = (s.placed 0).map (Finset.map τ) := by rw [h]; rfl
          have h1 : s'.placed 1 = (s.placed 1).map (Finset.map τ) := by rw [h]; rfl
          simp only [completeFusionLog]
          cases e0 : s.placed 0 <;> cases e1 : s.placed 1 <;>
            simp only [e0, e1, Option.map_none, Option.map_some] at h0 h1 <;>
            simp only [h0, h1, List.map_cons] <;> rw [ih _ _ hs]
          simp [mapRec, Finset.map_union]

/-! ## Rotations of the singleton start -/

theorem pWord_eq_replicate (k : ℕ) : pWord k = List.replicate k .p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pWord, ih, ← List.replicate_succ']

theorem completeFusionLog_pWord (F : Finset (ZMod n)) (s : Execution n (ZMod n)) (k : ℕ) :
    completeFusionLog F s (List.replicate k .p) = [] := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => exact ih _

theorem run_replicate_placed (F : Finset (ZMod n)) (k : ℕ) (q : ZMod n) :
    (run F (singletonExecution n) (List.replicate k .p)).placed q = some {q - k} := by
  rw [← pWord_eq_replicate, run_pWord]
  simp [rotate, singletonExecution]

theorem rotated_seed_eq_map (F : Finset (ZMod n)) (k : ℕ) (hk : (k : ZMod n) = -1) :
    (run F (singletonExecution n) (List.replicate k .p)).placed =
      mapPlaced (shift n) (singletonExecution n).placed := by
  funext q
  rw [run_replicate_placed, hk]
  simp [mapPlaced, singletonExecution, shift]

/-- Every word is a block of `p`'s followed by nothing or a `d`. -/
theorem leading_p_decomp (w : List Letter) :
    ∃ m rest, w = List.replicate m .p ++ rest ∧ (rest = [] ∨ ∃ r, rest = .d :: r) := by
  induction w with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons a w ih =>
      cases a with
      | d => exact ⟨0, .d :: w, rfl, Or.inr ⟨w, rfl⟩⟩
      | p =>
          obtain ⟨m, rest, hw, hr⟩ := ih
          exact ⟨m + 1, rest, by rw [hw, List.replicate_succ]; rfl, hr⟩

/-! ## Distance of the conjectured farthest object -/

/-- The farthest-object word `p^(n-1) W_n`. -/
def farWord (n : ℕ) : List Letter := pWord (n - 1) ++ allRCanonicalWord n

theorem farWord_length (hn : 3 ≤ n) :
    (farWord n).length = (3 * n * (n - 1)) / 2 - 1 + (n - 1) := by
  rw [farWord, List.length_append, pWord_length, allRCanonicalWord_length hn]
  omega

/-- The closed form `(3n-4)(n+1)/2`. -/
theorem farLength_closed (hn : 3 ≤ n) :
    (3 * n * (n - 1)) / 2 - 1 + (n - 1) = (3 * n - 4) * (n + 1) / 2 := by
  have hev : 2 ∣ 3 * n * (n - 1) := by
    simpa [Nat.mul_assoc] using
      (dvd_mul_of_dvd_right (Nat.even_mul_pred_self n).two_dvd 3)
  obtain ⟨a, ha⟩ := hev
  have hb : (3 * n - 4) * (n + 1) = 2 * (a + n - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
    have : 3 * (m + 3) - 4 = 3 * m + 5 := by omega
    rw [this]
    have : m + 3 - 1 = m + 2 := by omega
    rw [this] at ha
    have e : a + (m + 3) - 2 = a + m + 1 := by omega
    rw [e]
    nlinarith
  rw [ha, hb]
  have : 3 * n * (n - 1) ≥ 18 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hn) (by omega : 2 ≤ n - 1)
    omega
  omega

theorem farWord_realizes (hn : 3 ≤ n) : RealizesFar (n := n) (farWord n) := by
  have hk : ((n - 1 : ℕ) : ZMod n) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp
  have hrot := rotated_seed_eq_map (allRSelectedPair n) (n - 1) hk
  have hW := allRCanonicalWord_realizes (n := n) hn
  constructor
  · rw [farWord, completeFusionLog_append, pWord_eq_replicate, completeFusionLog_pWord,
      List.nil_append]
    rw [completeFusionLog_map (shift n) (allRSelectedPair n) (allRSelectedPair n) _ _ hrot,
      hW.log_eq]
    rfl
  · rw [farWord, run_append, pWord_eq_replicate,
      run_placed_map (shift n) (allRSelectedPair n) (allRSelectedPair n) _ _ hrot, hW.endpoint_eq]
    funext q
    simp [mapPlaced, allREndpoint]

/-- Core reduction: a word realizing the far object is `p^m u` with
`m ≡ -1 (mod n)` and `u` realizing the all-R object. -/
theorem RealizesFar.decompose (hn : 3 ≤ n) {w : List Letter} (h : RealizesFar (n := n) w) :
    ∃ m u, w = List.replicate m .p ++ u ∧ ((m : ZMod n) = -1) ∧ RealizesAllR (n := n) u := by
  obtain ⟨m, rest, hw, hrest⟩ := leading_p_decomp w
  let F := allRSelectedPair n
  have hlog := h.log_eq
  rw [hw, completeFusionLog_append, completeFusionLog_pWord, List.nil_append] at hlog
  have hfarLen : (farLog n).length = n - 1 := by
    simp [farLog, allRLog, allRPostLog_length]; omega
  rcases hrest with rfl | ⟨r, rfl⟩
  · simp [completeFusionLog] at hlog
    rw [hlog] at hfarLen; simp at hfarLen; omega
  · -- the first letter after the rotations is a fusion of `{-m}` and `{1-m}`
    have h0 : (run (allRSelectedPair n) (singletonExecution n) (List.replicate m .p)).placed 0 =
        some {(0 : ZMod n) - (m : ZMod n)} := run_replicate_placed _ m 0
    have h1 : (run (allRSelectedPair n) (singletonExecution n) (List.replicate m .p)).placed 1 =
        some {(1 : ZMod n) - (m : ZMod n)} := run_replicate_placed _ m 1
    have hhead := hlog
    simp only [completeFusionLog] at hhead
    rw [h0, h1] at hhead
    simp only [farLog, allRLog, List.map_cons, List.cons.injEq] at hhead
    obtain ⟨hrec, -⟩ := hhead
    simp only [mapRec, allRRegistration, FusionRecord.mk.injEq] at hrec
    obtain ⟨hl, -, -⟩ := hrec
    have hm : (m : ZMod n) = -1 := by
      simp [shift] at hl
      linear_combination -hl
    refine ⟨m, .d :: r, hw, hm, ?_⟩
    have hrot : (run F (singletonExecution n) (List.replicate m .p)).placed = mapPlaced (shift n) (singletonExecution n).placed :=
      rotated_seed_eq_map F m hm
    constructor
    · rw [completeFusionLog_map (shift n) F F _ _ hrot] at hlog
      exact List.map_injective_iff.mpr (mapRec_injective (shift n)) hlog
    · have he := h.endpoint_eq
      rw [hw, run_append, run_placed_map (shift n) F F _ _ hrot] at he
      apply mapPlaced_injective (shift n)
      rw [he]
      funext q
      simp [mapPlaced, allREndpoint]

/-- Lower bound: the far object costs at least `(3n-4)(n+1)/2`. -/
theorem RealizesFar.length_lower_bound (hn : 3 ≤ n) {w : List Letter}
    (h : RealizesFar (n := n) w) : (3 * n - 4) * (n + 1) / 2 ≤ w.length := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h.decompose hn
  have hu' := hu.word_length_lower_bound hn
  have hmge : n - 1 ≤ m := by
    have : ((m + 1 : ℕ) : ZMod n) = 0 := by push_cast; rw [hm]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [← farLength_closed hn, List.length_append, List.length_replicate]
  omega

/-- Uniqueness: the only word of that length realizing the far object is `p^(n-1) W_n`. -/
theorem RealizesFar.eq_farWord_of_length (hn : 3 ≤ n) {w : List Letter}
    (h : RealizesFar (n := n) w) (hlen : w.length = (3 * n - 4) * (n + 1) / 2) :
    w = farWord n := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h.decompose hn
  have hu' := hu.word_length_lower_bound hn
  have hmge : n - 1 ≤ m := by
    have : ((m + 1 : ℕ) : ZMod n) = 0 := by push_cast; rw [hm]; ring
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by omega) this
    omega
  rw [← farLength_closed hn, List.length_append, List.length_replicate] at hlen
  have hm' : m = n - 1 := by omega
  have hul : u.length = (3 * n * (n - 1)) / 2 - 1 := by omega
  rw [farWord, hm', hu.eq_canonical_of_minimum_length hn hul, pWord_eq_replicate]

/-- **Theorem.** The conjectured farthest object has distance exactly
`(3n-4)(n+1)/2` from the singleton start, with a unique shortest word. -/
theorem far_existsUnique_minimum_word (hn : 3 ≤ n) :
    (∀ w : List Letter, RealizesFar (n := n) w → (3 * n - 4) * (n + 1) / 2 ≤ w.length) ∧
    ∃! w : List Letter, RealizesFar (n := n) w ∧ w.length = (3 * n - 4) * (n + 1) / 2 :=
  ⟨fun _ hw => hw.length_lower_bound hn,
   ⟨farWord n, ⟨farWord_realizes hn, by rw [farWord_length hn, farLength_closed hn]⟩,
    fun _ hw => hw.1.eq_farWord_of_length hn hw.2⟩⟩

end FusionLogEn
