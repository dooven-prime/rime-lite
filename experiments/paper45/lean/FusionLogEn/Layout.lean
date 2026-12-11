import FusionLogEn.Interval
import FusionLogEn.RankOneBound

/-! # Lemma 2.1 layout kernel from site geometry

`stageWord_spec_of_adjacentPorts`: if parents sit at adjacent ports with the
intervening holes empty, then `stageWordFrom v k` fuses them — `RideInv` is
derived, not assumed.

Also: the singleton seed admits any adjacent-singleton first stage.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Rotation amount putting site `v` at port 1. -/
def rotToPort1 (v : ZMod n) : ℕ := (1 - v).val

/-- Stage word: rotate right parent to port 1, then ride across `k-1` holes. -/
def stageWordFrom (v : ZMod n) (k : ℕ) : List Letter :=
  stageWord (rotToPort1 v) k

theorem stageWordFrom_length (v : ZMod n) {k : ℕ} (hk : 1 ≤ k) :
    (stageWordFrom v k).length = rotToPort1 v + 2 * k - 1 := by
  simpa [stageWordFrom, rotToPort1] using stageWord_length (rotToPort1 v) k hk

theorem stageWordFrom_length_leg_k (v : ZMod n) {k : ℕ} (hk : 1 ≤ k) :
    (stageWordFrom v k).length = (rotToPort1 v + k - 1) + k := by
  rw [stageWordFrom_length v hk]; omega

theorem rotToPort1_lt (v : ZMod n) : rotToPort1 v < n := ZMod.val_lt _

/-- Core of Lemma 2.1 without a `RideInv` hypothesis. -/
theorem stageWord_spec_of_adjacentPorts (hn : 2 ≤ n) (F : Finset (ZMod n))
    (s : Execution n (ZMod n)) (U V : Finset (ZMod n)) (u : ZMod n) (k : ℕ)
    (h : AdjacentPorts s.placed U V u k) :
    completeFusionLog F s (stageWordFrom (u + (k : ZMod n)) k) = [⟨U, V, U ∪ V⟩] ∧
      (run F s (stageWordFrom (u + (k : ZMod n)) k)).placed 0 = some (U ∪ V) ∧
      (run F s (stageWordFrom (u + (k : ZMod n)) k)).placed 1 = none := by
  set v : ZMod n := u + (k : ZMod n)
  have hride : RideInv (rotate (1 - v) s.placed) U V k :=
    h.rideInv_after_rotate
  have hw : stageWordFrom v k = pWord (rotToPort1 v) ++ rideWord k := rfl
  rw [hw, completeFusionLog_append, run_append]
  let s' : Execution n (ZMod n) := { s with placed := rotate (1 - v) s.placed }
  have hs' : run F s (pWord (rotToPort1 v)) = s' := by
    simpa [rotToPort1, s'] using run_rotation F s (1 - v)
  rw [hs']
  have hride' : RideInv s'.placed U V k := hride
  have ⟨hlog, h0, h1⟩ := rideWord_spec hn F s' U V k hride'
  refine ⟨?_, h0, h1⟩
  have hfree : completeFusionLog F s (pWord (rotToPort1 v)) = [] := by
    simpa [rotToPort1, pWord_eq_replicate] using
      completeFusionLog_pWord F s (rotToPort1 v)
  simp [hfree, hlog]

theorem singleton_seed_at (q : ZMod n) :
    (singletonExecution n).placed q = some {q} := by
  simp [singletonExecution]

theorem singleton_seed_adjacent (a : ZMod n) (hn : 2 ≤ n) :
    AdjacentPorts (singletonExecution n).placed {a} {a + 1} a 1 := by
  refine ⟨by omega, by omega, singleton_seed_at a, ?_, ?_⟩
  · have : a + (1 : ℕ) = a + 1 := by simp
    simpa [this] using singleton_seed_at (a + 1)
  · intro i hi hik; omega

/-- First stage from the seed: fuse adjacent singletons `{a}` and `{a+1}`. -/
theorem first_stage_adjacent_singletons (hn : 2 ≤ n) (F : Finset (ZMod n))
    (a : ZMod n) :
    completeFusionLog F (singletonExecution n) (stageWordFrom (a + 1) 1) =
        [⟨{a}, {a + 1}, {a} ∪ {a + 1}⟩] ∧
      (run F (singletonExecution n) (stageWordFrom (a + 1) 1)).placed 0 =
        some ({a} ∪ {a + 1}) ∧
      (run F (singletonExecution n) (stageWordFrom (a + 1) 1)).placed 1 = none := by
  have h := stageWord_spec_of_adjacentPorts hn F (singletonExecution n)
    {a} {a + 1} a 1 (singleton_seed_adjacent a hn)
  -- a + (1 : ZMod n) = a + 1
  simpa using h

theorem first_stage_length_as_leg (a : ZMod n) :
    (stageWordFrom (a + 1) 1).length = rotToPort1 (a + 1) + 1 := by
  have := stageWordFrom_length_leg_k (a + 1) (k := 1) (by omega)
  omega

/-- First-stage cost is `leg + 1` with `leg = rotToPort1 (a+1) ≤ n-1`. -/
theorem first_stage_leg_le (a : ZMod n) :
    rotToPort1 (a + 1) ≤ n - 1 := by
  have := rotToPort1_lt (a + 1)
  omega

end FusionLogEn
