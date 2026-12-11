import Mathlib

/-! # First terminal times for monotone packet trajectories

This file isolates the discrete-time argument used by the proposed last-pull
proof. It assumes integer configuration coordinates, monotone motion toward a
terminal coordinate, strict packet order, and that one letter moves at most
one tracked packet. Callers should index only a tracked family whose members
remain in distinct packets; the hypotheses are not intended to hold for atoms
inside a merged carrier. The file does not identify these abstract trajectories
with a particular extremal circle execution.
-/

namespace FusionLogEn

/-- The next finite index, when it exists.  Keeping the bound as an explicit
argument avoids hiding the boundary proof inside dependent notation. -/
def nextIndex (i : Fin count) (hi : i.val + 1 < count) : Fin count :=
  ⟨i.val + 1, hi⟩

/-- A stepwise nonincreasing trajectory is nonincreasing between any two
times. -/
theorem trajectory_antitone_of_step
    (position : ι → ℕ → ℤ)
    (hstep : ∀ i t, position i (t + 1) ≤ position i t)
    (i : ι) (a b : ℕ) (hab : a ≤ b) :
    position i b ≤ position i a := by
  induction b with
  | zero =>
      have : a = 0 := by omega
      subst a
      exact le_rfl
  | succ b ih =>
      by_cases hab' : a ≤ b
      · exact (hstep i b).trans (ih hab')
      · have ha : a = b + 1 := by omega
        subst a
        exact le_rfl

/-- The first time a trajectory reaches its terminal coordinate. -/
noncomputable def firstTargetTime
    (position : ι → ℕ → ℤ) (target : ι → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i) (i : ι) : ℕ :=
  Nat.find (p := fun t => position i t = target i) ⟨finalTime, hfinal i⟩

theorem firstTargetTime_spec
    (position : ι → ℕ → ℤ) (target : ι → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i) (i : ι) :
    position i (firstTargetTime position target finalTime hfinal i) = target i :=
  Nat.find_spec (p := fun t => position i t = target i) ⟨finalTime, hfinal i⟩

theorem firstTargetTime_le_of_hit
    (position : ι → ℕ → ℤ) (target : ι → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i) (i : ι) (t : ℕ)
    (hit : position i t = target i) :
    firstTargetTime position target finalTime hfinal i ≤ t :=
  Nat.find_min' (p := fun t => position i t = target i)
    ⟨finalTime, hfinal i⟩ hit

theorem firstTargetTime_not_hit_before
    (position : ι → ℕ → ℤ) (target : ι → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i) (i : ι) (t : ℕ)
    (ht : t < firstTargetTime position target finalTime hfinal i) :
    position i t ≠ target i :=
  Nat.find_min (p := fun t => position i t = target i)
    ⟨finalTime, hfinal i⟩ ht

/-- Once a nonincreasing trajectory reaches its terminal value, it stays
there. -/
theorem firstTargetTime_stable
    (position : ι → ℕ → ℤ) (target : ι → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i)
    (hstep : ∀ i t, position i (t + 1) ≤ position i t)
    (i : ι) (t : ℕ)
    (ht : firstTargetTime position target finalTime hfinal i ≤ t)
    (htFinal : t ≤ finalTime) :
    position i t = target i := by
  have hfirst := firstTargetTime_spec position target finalTime hfinal i
  have hfirstToT := trajectory_antitone_of_step position hstep i
    (firstTargetTime position target finalTime hfinal i) t ht
  have hTToFinal := trajectory_antitone_of_step position hstep i t finalTime htFinal
  rw [hfinal i] at hTToFinal
  omega

/-- If terminal coordinates are consecutive and the packets remain strictly
ordered, the earlier packet reaches its terminal coordinate no later than
the next packet. -/
theorem firstTargetTime_le_next_of_consecutive_targets
    (position : Fin count → ℕ → ℤ) (target : Fin count → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i)
    (hstep : ∀ i t, position i (t + 1) ≤ position i t)
    (horder : ∀ i j t, i.val < j.val →
      position i t < position j t)
    (hconsecutive : ∀ (i : Fin count) (hi : i.val + 1 < count),
      target (nextIndex i hi) = target i + 1)
    (i : Fin count) (hi : i.val + 1 < count) :
    firstTargetTime position target finalTime hfinal i ≤
    firstTargetTime position target finalTime hfinal (nextIndex i hi) := by
  let next : Fin count := nextIndex i hi
  let τ := fun k => firstTargetTime position target finalTime hfinal k
  have hτbound : τ next ≤ finalTime :=
    firstTargetTime_le_of_hit position target finalTime hfinal next finalTime
      (hfinal next)
  have hposLower : target i ≤ position i (τ next) := by
    have hanti := trajectory_antitone_of_step position hstep i (τ next) finalTime hτbound
    rw [hfinal i] at hanti
    exact hanti
  have hnextHit := firstTargetTime_spec position target finalTime hfinal next
  have hlt : i.val < next.val := by
    simp [next, nextIndex]
  have hstrict := horder i next (τ next) hlt
  have hcon : target next = target i + 1 := by
    simpa [next] using hconsecutive i hi
  rw [hnextHit, hcon] at hstrict
  have hhit : position i (τ next) = target i := by omega
  exact firstTargetTime_le_of_hit position target finalTime hfinal i (τ next) hhit

/-- Consecutive terminal coordinates have strictly ordered first-hit times if
one step can move at most one tracked packet and both packets must move to
reach their targets. -/
theorem firstTargetTimes_strictlyOrdered
    (position : Fin count → ℕ → ℤ) (target : Fin count → ℤ) (finalTime : ℕ)
    (hfinal : ∀ i, position i finalTime = target i)
    (hstep : ∀ i t, position i (t + 1) ≤ position i t)
    (hstart : ∀ i, target i < position i 0)
    (honePacket : ∀ t i j, i ≠ j →
      position i (t + 1) ≠ position i t →
      position j (t + 1) = position j t)
    (horder : ∀ i j t, i.val < j.val →
      position i t < position j t)
    (hconsecutive : ∀ (i : Fin count) (hi : i.val + 1 < count),
      target (nextIndex i hi) = target i + 1)
    (i : Fin count) (hi : i.val + 1 < count) :
    firstTargetTime position target finalTime hfinal i <
    firstTargetTime position target finalTime hfinal (nextIndex i hi) := by
  let next : Fin count := nextIndex i hi
  let τ := fun k => firstTargetTime position target finalTime hfinal k
  have hle := firstTargetTime_le_next_of_consecutive_targets
    position target finalTime hfinal hstep horder hconsecutive i hi
  have hpos : 0 < τ i := by
    by_contra h
    have hzero : τ i = 0 := by omega
    have hhit := firstTargetTime_spec position target finalTime hfinal i
    change position i (τ i) = target i at hhit
    rw [hzero] at hhit
    have hstartI := hstart i
    omega
  by_contra hnot
  have heq : τ i = τ next := by dsimp [next, τ] at *; omega
  let t := τ i - 1
  have htI : t < τ i := by dsimp [t]; omega
  have htNext : t < τ next := by dsimp [t]; omega
  have hprevI : position i t ≠ target i :=
    firstTargetTime_not_hit_before position target finalTime hfinal i t htI
  have hprevNext : position next t ≠ target next :=
    firstTargetTime_not_hit_before position target finalTime hfinal next t htNext
  have hplus : t + 1 = τ i := by dsimp [t]; omega
  have hhitI : position i (t + 1) = target i := by
    rw [hplus]
    exact firstTargetTime_spec position target finalTime hfinal i
  have hmoveI : position i (t + 1) ≠ position i t := by
    intro heqPos
    exact hprevI (heqPos.symm.trans hhitI)
  have hneq : i ≠ next := by
    intro heqFin
    have := congrArg Fin.val heqFin
    simp [next, nextIndex] at this
  have hsameNext := honePacket t i next hneq hmoveI
  have hhitNext : position next (t + 1) = target next := by
    rw [hplus, heq]
    exact firstTargetTime_spec position target finalTime hfinal next
  exact hprevNext (hsameNext.symm.trans hhitNext)

end FusionLogEn
