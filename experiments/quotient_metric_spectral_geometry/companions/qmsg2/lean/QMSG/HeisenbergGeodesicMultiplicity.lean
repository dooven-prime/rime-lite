import QMSG.FourLiftReduction
import QMSG.GeodesicStratumCoefficients

namespace QMSG.Heisenberg

open Letter
open scoped BigOperators

/-- A finite search box for intrinsic strata of length `L`. The two
booleans select signed horizontal lifts. The area code covers
the integer interval from `-L^2` through `L^2`. -/
@[ext] structure GeodesicIndex (L : ℕ) where
  sx : Bool
  sy : Bool
  u : Fin (L + 1)
  v : Fin (L + 1)
  areaCode : Fin (2 * (L * L) + 1)
  deriving DecidableEq, Fintype

def GeodesicIndex.A {L : ℕ} (I : GeodesicIndex L) : ℤ :=
  (I.areaCode.val : ℤ) - (L : ℤ) * L

def liftMagnitude {m : ℕ} (z : ZMod m) (neg : Bool) : ℕ :=
  if neg then m - z.val else z.val

def signedInt (neg : Bool) (a : ℤ) : ℤ := if neg then -a else a

private theorem signed_lift {m : ℕ} [NeZero m] (z : ZMod m) (neg : Bool) :
    signedInt neg (liftMagnitude z neg) = if neg then (z.val : ℤ) - m else (z.val : ℤ) := by
  cases neg
  · simp [signedInt, liftMagnitude]
  · simp [signedInt, liftMagnitude, Nat.cast_sub (ZMod.val_lt z).le]

private theorem signed_lift_mod {m : ℕ} [NeZero m] (z : ZMod m) (neg : Bool) :
    (signedInt neg (liftMagnitude z neg) : ZMod m) = z := by
  rw [signed_lift]
  cases neg <;> simp

private theorem signed_lift_injective {m : ℕ} [NeZero m] (z : ZMod m) :
    Function.Injective fun sx => signedInt sx (liftMagnitude z sx) := by
  intro s t h
  have hm : 0 < m := NeZero.pos m
  change signedInt s (liftMagnitude z s) = signedInt t (liftMagnitude z t) at h
  rw [signed_lift, signed_lift] at h
  cases s <;> cases t <;> simp_all
  omega

private theorem signedInt_twice (s : Bool) (a : ℤ) : signedInt s (signedInt s a) = a := by
  cases s <;> simp [signedInt]

private theorem changeSigns_twice (sx sy : Bool) (w : List Letter) :
    changeSigns sx sy (changeSigns sx sy w) = w := by
  induction w with
  | nil => cases sx <;> cases sy <;> rfl
  | cons c w ih =>
    cases sx <;> cases sy <;> cases c <;> simp_all [changeSigns, reflectX, reflectY]

private def signedPoint {m : ℕ} (sx sy : Bool) (p : Point (ZMod m)) : Point (ZMod m) :=
  let q := if sx then pointReflectX p else p
  if sy then pointReflectY q else q

private theorem finiteValue_changeSigns {m : ℕ} (sx sy : Bool) (w : List Letter) :
    finiteValue m (changeSigns sx sy w) = signedPoint sx sy (finiteValue m w) := by
  obtain ⟨hx, hy, ha, _⟩ := changeSigns_coordinates sx sy w
  rw [finiteValue_coordinates, finiteValue_coordinates, hx, hy, ha]
  cases sx <;> cases sy <;> simp [signedPoint, pointReflectX, pointReflectY]

private theorem wordLength_changeSigns (m : ℕ) [NeZero m] (sx sy : Bool) (w : List Letter) :
    (finiteAlphabet m).wordLength (finiteValue m (changeSigns sx sy w)) =
      (finiteAlphabet m).wordLength (finiteValue m w) := by
  rw [finiteValue_changeSigns]
  cases sx <;> cases sy <;> simp [signedPoint, wordLength_reflectX, wordLength_reflectY]

def ValidGeodesicIndex {m L : ℕ} (p : Point (ZMod m)) (I : GeodesicIndex L) : Prop :=
  let a := liftMagnitude p.px I.sx
  let b := liftMagnitude p.py I.sy
  a + b + 2 * (I.u.val + I.v.val) = L ∧
    ((signedInt (I.sx != I.sy) I.A : ℤ) : ZMod m) = p.pz ∧
    (a : ℤ) * b - (a + I.u.val : ℤ) * (b + I.v.val : ℤ) ≤ I.A ∧
    I.A ≤ (a + I.u.val : ℤ) * (b + I.v.val : ℤ)

abbrev GeodesicKeys {m : ℕ} (p : Point (ZMod m)) (L : ℕ) :=
  {I : GeodesicIndex L // ValidGeodesicIndex p I}

abbrev WordsAt {m : ℕ} (p : Point (ZMod m)) (L : ℕ) :=
  {w : List Letter // w.length = L ∧ finiteValue m w = p}

abbrev KeyWords {m L : ℕ} (p : Point (ZMod m)) (I : GeodesicKeys p L) :=
  IntegerCountStratum (liftMagnitude p.px I.val.sx) (liftMagnitude p.py I.val.sy)
    I.val.u.val I.val.v.val I.val.A

private def decodeKeyWord (m : ℕ) [NeZero m] {L : ℕ} (p : Point (ZMod m))
    (s : Σ I : GeodesicKeys p L, KeyWords p I) : WordsAt p L := by
  let I := s.1
  let w := s.2
  have h := changeSigns_coordinates I.val.sx I.val.sy w.val
  refine ⟨changeSigns I.val.sx I.val.sy w.val, ?_, ?_⟩
  · rw [h.2.2.2, fixed_counts_length w.property.1]
    exact I.property.1
  · obtain ⟨hx, hy⟩ := counts_xy w.property.1
    apply (finite_word_lift_iff m _ p).2
    rw [h.1, h.2.1, h.2.2.1, hx, hy, w.property.2]
    exact ⟨signed_lift_mod p.px _, signed_lift_mod p.py _, I.property.2.1⟩

private theorem decodeKeyWord_injective (m : ℕ) [NeZero m] {L : ℕ} (p : Point (ZMod m)) :
    Function.Injective (decodeKeyWord m p (L := L)) := by
  rintro ⟨I, w⟩ ⟨J, v⟩ h
  have hword : changeSigns I.val.sx I.val.sy w.val = changeSigns J.val.sx J.val.sy v.val :=
    congrArg Subtype.val h
  have cw := changeSigns_coordinates I.val.sx I.val.sy w.val
  have cv := changeSigns_coordinates J.val.sx J.val.sy v.val
  obtain ⟨hwx, hwy⟩ := counts_xy w.property.1
  obtain ⟨hvx, hvy⟩ := counts_xy v.property.1
  have hsx := congrArg x hword
  have hsy := congrArg y hword
  rw [cw.1, cv.1, hwx, hvx] at hsx
  rw [cw.2.1, cv.2.1, hwy, hvy] at hsy
  have hx := signed_lift_injective p.px hsx
  have hy := signed_lift_injective p.py hsy
  have he : w.val = v.val := by
    have hsame := congrArg₂ (fun s t => changeSigns s t v.val) hx.symm hy.symm
    have he := congrArg (changeSigns I.val.sx I.val.sy) (hword.trans hsame)
    simpa only [changeSigns_twice] using he
  have hu : I.val.u = J.val.u := Fin.ext (w.property.1.2.1.symm.trans ((congrArg (List.count xm) he).trans v.property.1.2.1))
  have hv : I.val.v = J.val.v := Fin.ext (w.property.1.2.2.2.symm.trans ((congrArg (List.count ym) he).trans v.property.1.2.2.2))
  have hA : I.val.A = J.val.A := w.property.2.symm.trans ((congrArg area he).trans v.property.2)
  have hcode : I.val.areaCode = J.val.areaCode := Fin.ext (by unfold GeodesicIndex.A at hA; omega)
  have hI : I = J := Subtype.ext (GeodesicIndex.ext hx hy hu hv hcode)
  subst J
  exact congrArg (Sigma.mk I) (Subtype.ext he)

private theorem choose_lift {m : ℕ} [NeZero m] (z : ZMod m) (c : ℤ) (h : IsNearLift z c) :
    ∃ sx : Bool, c = signedInt sx (liftMagnitude z sx) := by
  rcases h with he | he
  · exact ⟨false, he.trans (signed_lift z false).symm⟩
  · exact ⟨true, he.trans (signed_lift z true).symm⟩

private theorem decodeKeyWord_surjective (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) :
    Function.Surjective (decodeKeyWord m p (L := (finiteAlphabet m).wordLength p)) := by
  let L := (finiteAlphabet m).wordLength p
  intro w
  have hn := shortest_word_near_lifts m hm p w.val w.property.2 w.property.1
  obtain ⟨sx, hsx⟩ := choose_lift p.px (x w.val) hn.1
  obtain ⟨sy, hsy⟩ := choose_lift p.py (y w.val) hn.2
  let t := changeSigns sx sy w.val
  let a := liftMagnitude p.px sx
  let b := liftMagnitude p.py sy
  let u := t.count xm
  let v := t.count ym
  have coord := changeSigns_coordinates sx sy w.val
  have hx : x t = a := by
    change x (changeSigns sx sy w.val) = _
    rw [coord.1, hsx]
    exact signedInt_twice sx a
  have hy : y t = b := by
    change y (changeSigns sx sy w.val) = _
    rw [coord.2.1, hsy]
    exact signedInt_twice sy b
  have hcounts : HasCounts a b u v t := by
    rw [x_counts] at hx
    rw [y_counts] at hy
    change t.count xp = a + u ∧ t.count xm = u ∧ t.count yp = b + v ∧ t.count ym = v
    dsimp only [u, v]
    omega
  have hlen := fixed_counts_length hcounts
  have htlen : t.length = L := coord.2.2.2.trans w.property.1
  rw [htlen] at hlen
  have hband := fixed_counts_bounds hcounts
  have hmul : ((a + u : ℕ) : ℤ) * ((b + v : ℕ) : ℤ) ≤ (L : ℤ) * L := by
    exact_mod_cast Nat.mul_le_mul (show a + u ≤ L by omega) (show b + v ≤ L by omega)
  push_cast at hmul
  have hlow : 0 ≤ area t + (L : ℤ) * L := by
    have hp : 0 ≤ (a : ℤ) * b := by positivity
    have := hband.1
    omega
  have hhigh : area t + (L : ℤ) * L ≤ (2 * (L * L : ℕ) : ℕ) := by
    push_cast
    have := hband.2
    omega
  let k := (area t + (L : ℤ) * L).toNat
  have hk : (k : ℤ) = area t + (L : ℤ) * L := Int.toNat_of_nonneg hlow
  let I : GeodesicIndex L := ⟨sx, sy, ⟨u, by omega⟩, ⟨v, by omega⟩, ⟨k, by omega⟩⟩
  have hA : I.A = area t := by
    unfold GeodesicIndex.A
    change (k : ℤ) - (L : ℤ) * L = _
    omega
  have hI : ValidGeodesicIndex p I := by
    refine ⟨hlen.symm, ?_, ?_⟩
    · have hz := ((finite_word_lift_iff m w.val p).1 w.property.2).2.2
      rw [hA]
      change (signedInt (sx != sy) (area t) : ZMod m) = _
      -- The same sign applied twice restores the original residue.
      have htz : area t = signedInt (sx != sy) (area w.val) := coord.2.2.1
      rw [htz, signedInt_twice]
      exact hz
    · rw [hA]
      exact hband
  let J : GeodesicKeys p L := ⟨I, hI⟩
  refine ⟨⟨J, ⟨t, hcounts, hA.symm⟩⟩, Subtype.ext ?_⟩
  exact changeSigns_twice sx sy w.val

/-- Every actual shortest marked word belongs to precisely one of the
bounded signed lift/count/area strata. No stratum is defined by an
additional reachability test. -/
noncomputable def geodesicWordsEquivStrata (m : ℕ) [NeZero m] (hm : 12 ≤ m)
    (p : Point (ZMod m)) :
    (Σ I : GeodesicKeys p ((finiteAlphabet m).wordLength p), KeyWords p I) ≃
      WordsAt p ((finiteAlphabet m).wordLength p) :=
  Equiv.ofBijective (decodeKeyWord m p)
    ⟨decodeKeyWord_injective m p, decodeKeyWord_surjective m hm p⟩

noncomputable def allGeodesicCoefficient (m : ℕ) [NeZero m] (p : Point (ZMod m)) : ℕ := by
  classical
  exact ∑ I : GeodesicKeys p ((finiteAlphabet m).wordLength p),
    geodesicStratumCoefficient (liftMagnitude p.px I.val.sx) (liftMagnitude p.py I.val.sy)
      I.val.u.val I.val.v.val I.val.A

/-- Exact multiplicity of shortest literal marked words at every element
of every finite Heisenberg group of modulus at least twelve. -/
theorem markedShortestCount_eq_allGeodesicCoefficient (m : ℕ) [NeZero m]
    (hm : 12 ≤ m) (p : Point (ZMod m)) :
    markedWordCount m ((finiteAlphabet m).wordLength p) p = allGeodesicCoefficient m p := by
  classical
  let L := (finiteAlphabet m).wordLength p
  have h := card_words_of_length L (fun w => finiteValue m w = p)
  change Nat.card (WordsAt p L) = markedWordCount m L p at h
  rw [← h, Nat.card_congr (geodesicWordsEquivStrata m hm p).symm]
  let inst (I : GeodesicKeys p L) : Finite (KeyWords p I) :=
    Finite.of_injective (fun w => (⟨w.val, (mem_markedWords _ _).2 (fixed_counts_length w.property.1)⟩ :
      {w // w ∈ markedWords (liftMagnitude p.px I.val.sx + liftMagnitude p.py I.val.sy +
        2 * (I.val.u.val + I.val.v.val))})) (fun _ _ h => Subtype.ext (Subtype.mk.inj h))
  rw [Nat.card_sigma]
  unfold allGeodesicCoefficient
  apply Finset.sum_congr rfl
  intro I _
  apply card_geodesicStratum_eq_coefficient m _ _ _ _ _ I.property.2.2
  intro w
  have hd := (decodeKeyWord m p ⟨I, w⟩).property.2
  change finiteValue m (changeSigns I.val.sx I.val.sy w.val) = p at hd
  have hg := wordLength_changeSigns m I.val.sx I.val.sy w.val
  rw [hd] at hg
  rw [fixed_counts_length w.property.1]
  exact I.property.1.trans hg

end QMSG.Heisenberg
