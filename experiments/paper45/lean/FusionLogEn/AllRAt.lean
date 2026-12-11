import FusionLogEn.Far

/-! # All-R object with a general rank-one endpoint

`RealizesAllR` fixes the endpoint at site `n-1`. For the carrier-chain radius
programme we need the same complete log with the full packet at an arbitrary
site `e`. The body `allRBody = [.d] ++ allRStages (n-2)` realizes the log and
leaves the packet at site `0`; appending `pWord e.val` then reaches site `e`.

Lower bound: any such word, followed by `p^(n-1-e.val)`, realizes the ordinary
all-R object, so its length is at least `L_R(n) - (n-1) + e.val`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- The all-R word without the final `p^(n-1)` tail. Leaves the full packet at site 0. -/
def allRBody (n : ℕ) : List Letter := [.d] ++ allRStages n (n - 2)

theorem allRCanonicalWord_eq_body_tail (n : ℕ) :
    allRCanonicalWord n = allRBody n ++ pWord (n - 1) := rfl

/-- Rank-one endpoint with the full packet at site `e`. -/
def endpointAt {n : ℕ} [NeZero n] (e : ZMod n) : Placement n (Finset (ZMod n)) :=
  fun q => if q = e then some Finset.univ else none

theorem allREndpoint_eq_endpointAt :
    allREndpoint (n := n) = endpointAt ((n - 1 : ℕ) : ZMod n) := rfl

theorem endpointAt_rotate (e : ZMod n) (k : ℕ) :
    rotate (k : ZMod n) (endpointAt e) = endpointAt (e + (k : ZMod n)) := by
  funext q
  simp only [rotate, endpointAt]
  by_cases hq : q - (k : ZMod n) = e
  · have heq : q = e + (k : ZMod n) := by rw [← hq]; ring
    simp [heq]
  · have hne : q ≠ e + (k : ZMod n) := by
      intro heq; apply hq; rw [heq]; ring
    simp [hq, hne]

structure RealizesAllRAt (e : ZMod n) (word : List Letter) : Prop where
  log_eq : completeFusionLog (allRSelectedPair n) (singletonExecution n) word = allRLog n
  endpoint_eq : (run (allRSelectedPair n) (singletonExecution n) word).placed = endpointAt e

/-- Body realizes the all-R log and leaves the packet at site 0. -/
theorem allRBody_realizes (hn : 3 ≤ n) :
    RealizesAllRAt (n := n) (0 : ZMod n) (allRBody n) := by
  have hcan := allRCanonicalWord_realizes (n := n) hn
  have hsplit := allRCanonicalWord_eq_body_tail n
  have hlog : completeFusionLog (allRSelectedPair n) (singletonExecution n) (allRBody n) =
      allRLog n := by
    have := hcan.log_eq
    rw [hsplit, completeFusionLog_append] at this
    have htail : completeFusionLog (allRSelectedPair n)
        (run (allRSelectedPair n) (singletonExecution n) (allRBody n)) (pWord (n - 1)) = [] :=
      (completeFusionLog_eq_nil_iff_fusionFree _ _ _).2 (fusionFree_pWord _ _ _)
    simpa [htail] using this
  refine ⟨hlog, ?_⟩
  have hep := hcan.endpoint_eq
  rw [hsplit, run_append, run_pWord] at hep
  -- hep: rotate (n-1) (run body).placed = allREndpoint
  funext q
  have hEq := congrFun hep (q + ((n - 1 : ℕ) : ZMod n))
  simp only [rotate] at hEq
  have hcancel : q + ((n - 1 : ℕ) : ZMod n) - ((n - 1 : ℕ) : ZMod n) = q := by ring
  rw [hcancel] at hEq
  -- hEq: (run body).placed q = allREndpoint (q + (n-1))
  rw [hEq, allREndpoint_eq_endpointAt]
  simp only [endpointAt]
  by_cases h0 : q = 0
  · subst q
    have : (0 : ZMod n) + ((n - 1 : ℕ) : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by ring
    simp [this]
  · have : q + ((n - 1 : ℕ) : ZMod n) ≠ ((n - 1 : ℕ) : ZMod n) := by
      intro h; apply h0; linear_combination h
    simp [h0, this]

def allRAtWord (n : ℕ) (e : ZMod n) : List Letter := allRBody n ++ pWord e.val

theorem allRAtWord_realizes (hn : 3 ≤ n) (e : ZMod n) :
    RealizesAllRAt (n := n) e (allRAtWord n e) := by
  have hbody := allRBody_realizes (n := n) hn
  refine ⟨?_, ?_⟩
  · rw [allRAtWord, completeFusionLog_append, hbody.log_eq]
    have : completeFusionLog (allRSelectedPair n)
        (run (allRSelectedPair n) (singletonExecution n) (allRBody n)) (pWord e.val) = [] :=
      (completeFusionLog_eq_nil_iff_fusionFree _ _ _).2 (fusionFree_pWord _ _ _)
    simp [this]
  · rw [allRAtWord, run_append, run_pWord, hbody.endpoint_eq, endpointAt_rotate]
    have : (0 : ZMod n) + (e.val : ZMod n) = e := by simp
    rw [this]

/-- `L_R(n) - (n-1) = n(n-2) + n(n-1)/2`, written without a trailing subtraction. -/
theorem allRBody_length_closed (hn : 3 ≤ n) :
    (allRBody n).length = (3 * n * (n - 1)) / 2 - 1 - (n - 1) := by
  have hcan : (allRCanonicalWord n).length = (3 * n * (n - 1)) / 2 - 1 :=
    allRCanonicalWord_length hn
  have hsplit : (allRCanonicalWord n).length = (allRBody n).length + (n - 1) := by
    rw [allRCanonicalWord_eq_body_tail, List.length_append, pWord_length]
  omega

theorem allRAtWord_length (_hn : 3 ≤ n) (e : ZMod n) :
    (allRAtWord n e).length = (allRBody n).length + e.val := by
  simp [allRAtWord, pWord_length]

/-- Lower bound for the all-R log with endpoint at `e`. -/
theorem RealizesAllRAt.length_lower_bound (hn : 3 ≤ n) {e : ZMod n} {w : List Letter}
    (h : RealizesAllRAt (n := n) e w) :
    (allRBody n).length + e.val ≤ w.length := by
  have hle : e.val ≤ n - 1 := Nat.le_pred_of_lt (ZMod.val_lt e)
  let tailLen := n - 1 - e.val
  let tail := pWord tailLen
  have hreal : RealizesAllR (n := n) (w ++ tail) := by
    refine ⟨?_, ?_⟩
    · rw [completeFusionLog_append, h.log_eq]
      have : completeFusionLog (allRSelectedPair n)
          (run (allRSelectedPair n) (singletonExecution n) w) tail = [] :=
        (completeFusionLog_eq_nil_iff_fusionFree _ _ _).2 (fusionFree_pWord _ _ _)
      simp [this, tail]
    · rw [run_append, run_pWord (k := tailLen), h.endpoint_eq, endpointAt_rotate]
      have heq : e + (tailLen : ZMod n) = ((n - 1 : ℕ) : ZMod n) := by
        simp only [tailLen]
        have hv : (e.val : ZMod n) = e := ZMod.natCast_zmod_val e
        rw [Nat.cast_sub hle, hv]
        ring
      rw [heq, ← allREndpoint_eq_endpointAt]
  have hLR : (allRCanonicalWord n).length ≤ w.length + tailLen := by
    have h1 := hreal.word_length_lower_bound hn
    have h2 : (allRCanonicalWord n).length = (3 * n * (n - 1)) / 2 - 1 :=
      allRCanonicalWord_length hn
    rw [h2]; simpa [tail, pWord_length] using h1
  have hbody_tail : (allRBody n).length + (n - 1) = (allRCanonicalWord n).length := by
    rw [allRCanonicalWord_eq_body_tail, List.length_append, pWord_length]
  have hsum : e.val + tailLen = n - 1 := Nat.add_sub_of_le hle
  -- body + e.val + tailLen = body + (n-1) = canonical length ≤ w.length + tailLen
  have : (allRBody n).length + e.val + tailLen ≤ w.length + tailLen := by
    rw [Nat.add_assoc, hsum, hbody_tail]
    exact hLR
  exact Nat.le_of_add_le_add_right this

theorem allRAt_exists_minimum (hn : 3 ≤ n) (e : ZMod n) :
    (∀ w, RealizesAllRAt (n := n) e w → (allRBody n).length + e.val ≤ w.length) ∧
    ∃ w, RealizesAllRAt (n := n) e w ∧ w.length = (allRBody n).length + e.val :=
  ⟨fun _ => RealizesAllRAt.length_lower_bound hn,
    ⟨allRAtWord n e, allRAtWord_realizes hn e, allRAtWord_length hn e⟩⟩

end FusionLogEn
