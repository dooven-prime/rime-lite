import FusionLogEn.LiftedPullAccounting

/-! # Integer displacements at the packed carrier-prefix endpoint

Use integer representatives `1, …, n` for the source atoms, so that the
outside singleton at the end of the source order is represented by `n`.
At the packed endpoint the carrier is at site `j`, and atom `q` outside it
is at site `q - 1`. Monotonicity and periodicity of the lift determine the
integer distances from the carrier.
-/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression

variable {n : ℕ} [NeZero n]

/-- If atom `1` is in the carrier and atoms `j+1, …, n` occupy consecutive
sites starting at the carrier, their configuration coordinates are
consecutive, anchored at the configuration coordinate of atom `1`. -/
theorem configurationAtomPosition_packed_endpoint (word : List Letter)
    (j : ℕ) (hj : j + 2 ≤ n)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) =
      (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n))
    (q : ℤ) (hqlo : (j : ℤ) + 1 ≤ q) (hqhi : q ≤ n) :
    configurationAtomPosition n word q =
      configurationAtomPosition n word 1 + (q - (j : ℤ) - 1) := by
  have hsite : forwardMapRun (fun x : ZMod n => x) word
      ((n : ℤ) : ZMod n) ≠ forwardMapRun (fun x : ZMod n => x) word 1 := by
    have hlast : forwardMapRun (fun x : ZMod n => x) word
        ((n : ℤ) : ZMod n) = -1 := by
      simpa [Int.cast_sub, Int.cast_natCast, ZMod.natCast_self] using
        hpacked (n : ℤ) (by omega) le_rfl
    rw [hlast, hfirst]
    intro heq
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    have hval := congrArg ZMod.val heq
    have hjlt : j < m.succ := by omega
    rw [ZMod.val_neg_one, ZMod.val_natCast,
      Nat.mod_eq_of_lt hjlt] at hval
    omega
  have hstrict : liftedAtomPosition n word n < liftedAtomPosition n word (1 + n) := by
    apply liftedAtomPosition_strict_of_distinct_sites word (by omega)
    simpa [Int.cast_add, Int.cast_natCast, ZMod.natCast_self] using hsite
  have hperiod := liftedAtomPosition_periodic (n := n) word 1 1
  simp only [one_mul] at hperiod
  rw [hperiod] at hstrict
  have hlo : 0 ≤ liftedAtomPosition n word q - liftedAtomPosition n word 1 :=
    sub_nonneg.mpr (liftedAtomPosition_monotone word (by omega))
  have hhi : liftedAtomPosition n word q - liftedAtomPosition n word 1 < n := by
    have hq' : liftedAtomPosition n word q ≤ liftedAtomPosition n word n :=
      liftedAtomPosition_monotone word hqhi
    omega
  have hmod : (liftedAtomPosition n word q - liftedAtomPosition n word 1) % n =
      (q - (j : ℤ) - 1) % n := by
    apply (ZMod.intCast_eq_intCast_iff' _ _ n).mp
    simp only [Int.cast_sub, Int.cast_natCast, Int.cast_one, liftedAtomPosition_intCast]
    rw [hpacked q hqlo hqhi, hfirst]
    rw [Int.cast_sub, Int.cast_one]
    ring
  rw [Int.emod_eq_of_lt hlo hhi, Int.emod_eq_of_lt (by omega) (by omega)] at hmod
  unfold configurationAtomPosition
  omega

def packedAtom {n : ℕ} (j : ℕ) (i : Fin (n - j)) : ℤ :=
  (j : ℤ) + 1 + (i.val : ℤ)

theorem packedAtom_strictMono (n j : ℕ) :
    StrictMono (packedAtom (n := n) j) := by
  intro i k hik
  change i.val < k.val at hik
  unfold packedAtom
  omega

omit [NeZero n] in
theorem packedAtom_final_sites_injective {word : List Letter} {j : ℕ}
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n)) :
    Function.Injective (fun i : Fin (n - j) =>
      forwardMapRun (fun x : ZMod n => x) word ((packedAtom j i : ℤ) : ZMod n)) := by
  intro i k heq
  have hi := i.isLt
  have hk := k.isLt
  change forwardMapRun (fun x : ZMod n => x) word
      ((packedAtom j i : ℤ) : ZMod n) =
    forwardMapRun (fun x : ZMod n => x) word
      ((packedAtom j k : ℤ) : ZMod n) at heq
  have hi_site := hpacked (packedAtom j i) (by unfold packedAtom; omega)
    (by unfold packedAtom; omega)
  have hk_site := hpacked (packedAtom j k) (by unfold packedAtom; omega)
    (by unfold packedAtom; omega)
  rw [hi_site, hk_site] at heq
  have hmod := (ZMod.intCast_eq_intCast_iff' _ _ n).mp heq
  rw [Int.emod_eq_of_lt (by unfold packedAtom; omega) (by unfold packedAtom; omega),
    Int.emod_eq_of_lt (by unfold packedAtom; omega) (by unfold packedAtom; omega)] at hmod
  apply Fin.ext
  unfold packedAtom at hmod
  omega

theorem packedAtom_final_position (word : List Letter) (j : ℕ) (hj : j + 2 ≤ n)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) =
      (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n))
    (i : Fin (n - j)) :
    configurationAtomPosition n word (packedAtom j i) =
      configurationAtomPosition n word 1 + i.val := by
  have hi := i.isLt
  have h := configurationAtomPosition_packed_endpoint word j hj hfirst hpacked
    (packedAtom j i) (by unfold packedAtom; omega) (by unfold packedAtom; omega)
  unfold packedAtom at *
  omega

theorem packedAtom_final_lt_initial (word : List Letter) (j : ℕ)
    (hj_pos : 1 ≤ j) (hj : j + 2 ≤ n)
    (hfirst : forwardMapRun (fun x : ZMod n => x) word (1 : ZMod n) =
      (j : ZMod n))
    (hpacked : ∀ q : ℤ, (j : ℤ) + 1 ≤ q → q ≤ n →
      forwardMapRun (fun x : ZMod n => x) word (q : ZMod n) =
        ((q - 1 : ℤ) : ZMod n))
    (i : Fin (n - j)) :
    configurationAtomPosition n word (packedAtom j i) <
      configurationAtomPosition n [] (packedAtom j i) := by
  have hbase := configurationAtomPosition_append_le_of_suffix
    (n := n) [] word 1
  have hbase' : configurationAtomPosition n word 1 ≤ 1 := by
    simpa [configurationAtomPosition, liftedAtomPosition, liftedWord,
      SourceOrderLift.seed, SourceOrderLift.map] using hbase
  rw [packedAtom_final_position word j hj hfirst hpacked]
  change configurationAtomPosition n word 1 + i.val < packedAtom j i
  unfold packedAtom
  omega

end FusionLogEn
