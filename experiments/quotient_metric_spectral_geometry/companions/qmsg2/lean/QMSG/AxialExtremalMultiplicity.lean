import QMSG.MarkedAreaPolynomial

/-! Exact marked count transfer from a centre to its adjacent axis.
This identity does not need a short horizontal lift or a special modulus. -/

namespace QMSG.Heisenberg

def quarterTurn : Letter ≃ Letter where
  toFun := fun
    | .xp => .yp | .yp => .xm | .xm => .ym | .ym => .xp
  invFun := fun
    | .xp => .ym | .ym => .xm | .xm => .yp | .yp => .xp
  left_inv c := by cases c <;> rfl
  right_inv c := by cases c <;> rfl

private def turnPoint {R : Type*} [CommRing R] (p : Point R) : Point R :=
  ⟨-p.py, p.px, p.pz - p.px * p.py⟩

private theorem turnPoint_injective {R : Type*} [CommRing R] :
    Function.Injective (turnPoint (R := R)) := by
  intro p q h
  have hx : p.px = q.px := congrArg Point.py h
  have hy : p.py = q.py := neg_injective (congrArg Point.px h)
  have hz := congrArg Point.pz h
  change p.pz - p.px * p.py = q.pz - q.px * q.py at hz
  rw [hx, hy] at hz
  exact Point.ext hx hy (sub_left_inj.mp hz)

private theorem finiteValue_quarterTurn (m : ℕ) (w : List Letter) :
    finiteValue m (w.map quarterTurn) = turnPoint (finiteValue m w) := by
  induction w with
  | nil => ext <;> simp [finiteValue, turnPoint]
  | cons c w ih =>
    change letterValue (quarterTurn c) * finiteValue m (w.map quarterTurn) =
      turnPoint (letterValue c * finiteValue m w)
    rw [ih]
    cases c <;> ext <;> simp [quarterTurn, turnPoint, letterValue, dx, dy] <;> ring

private theorem rotated_markedWords_perm (L : ℕ) :
    ((markedWords L).map (List.map quarterTurn)).Perm (markedWords L) := by
  have hinj : Function.Injective (List.map quarterTurn) := by
    intro u v h
    simpa [List.map_map, Function.comp_def] using congrArg (List.map quarterTurn.symm) h
  apply List.perm_of_nodup_nodup_toFinset_eq ((markedWords_nodup L).map hinj) (markedWords_nodup L)
  ext w
  simp only [List.mem_toFinset, List.mem_map, mem_markedWords]
  constructor
  · rintro ⟨u, hu, rfl⟩
    simpa using hu
  · intro h
    exact ⟨w.map quarterTurn.symm, by simpa, by simp [List.map_map, Function.comp_def]⟩

private theorem markedWordCount_quarterTurn (m L : ℕ) (p : Point (ZMod m)) :
    markedWordCount m L (turnPoint p) = markedWordCount m L p := by
  unfold markedWordCount
  rw [← (rotated_markedWords_perm L).countP_eq, List.countP_map]
  congr 1
  funext w
  simp [finiteValue_quarterTurn, turnPoint_injective.eq_iff]

/-- The four possible marked last steps of a centre word have equal counts. -/
theorem centre_count_succ_eq_four_mul_axis_count (m L : ℕ) (z : ZMod m) :
    markedWordCount m (L + 1) ⟨0, 0, z⟩ = 4 * markedWordCount m L ⟨1, 0, z⟩ := by
  have h1 := markedWordCount_quarterTurn m L ⟨1, 0, z⟩
  have h2 := markedWordCount_quarterTurn m L ⟨0, 1, z⟩
  have h3 := markedWordCount_quarterTurn m L ⟨-1, 0, z⟩
  simp [turnPoint] at h1 h2 h3
  have h := congrArg (fun P : AreaRing m => P.coeff z)
    (markedAreaPolynomial_recurrence m L 0 0)
  have hz : areaMonomial m 0 = 1 := rfl
  simp only [zero_sub, zero_add, neg_zero, hz, one_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    markedAreaPolynomial_coeff] at h
  rw [h3, h2, h1] at h
  omega

theorem axis_wordLength_add_one_eq_centre (m : ℕ) [NeZero m] (z : ZMod m) (hz : z ≠ 0) :
    (finiteAlphabet m).wordLength ⟨1, 0, z⟩ + 1 =
      (finiteAlphabet m).wordLength ⟨0, 0, z⟩ := by
  have hmin (p : Point (ZMod m)) :
      IsLeast {L : ℕ | 0 < markedWordCount m L p} ((finiteAlphabet m).wordLength p) := by
    obtain ⟨w, hw, hl⟩ := (finiteAlphabet m).wordLength_attained p
    exact ⟨(markedWordCount_pos_iff m _ p).mpr ⟨w, hl, hw⟩, fun L hL =>
      (wordLength_le_iff_positive_count m p L).mpr ⟨L, le_rfl, hL⟩⟩
  have hc := hmin ⟨0, 0, z⟩
  have ha := hmin ⟨1, 0, z⟩
  have hnonzero : (finiteAlphabet m).wordLength ⟨0, 0, z⟩ ≠ 0 := by
    intro h
    have hp : 0 < markedWordCount m ((finiteAlphabet m).wordLength ⟨0, 0, z⟩) ⟨0, 0, z⟩ := hc.1
    rw [h] at hp
    obtain ⟨w, hw, hv⟩ := (markedWordCount_pos_iff m 0 _).mp hp
    rw [List.length_eq_zero_iff.mp hw] at hv
    exact hz (congrArg Point.pz hv).symm
  obtain ⟨L, hL⟩ := Nat.exists_eq_succ_of_ne_zero hnonzero
  have hp : 0 < markedWordCount m (L + 1) ⟨0, 0, z⟩ := by
    have hp : 0 < markedWordCount m ((finiteAlphabet m).wordLength ⟨0, 0, z⟩) ⟨0, 0, z⟩ := hc.1
    rwa [hL] at hp
  rw [centre_count_succ_eq_four_mul_axis_count] at hp
  have hlow : (finiteAlphabet m).wordLength ⟨1, 0, z⟩ ≤ L := ha.2 (by
    change 0 < markedWordCount m L ⟨1, 0, z⟩
    omega)
  have hhigh : (finiteAlphabet m).wordLength ⟨0, 0, z⟩ ≤
      (finiteAlphabet m).wordLength ⟨1, 0, z⟩ + 1 := hc.2 (by
    change 0 < markedWordCount m (_ + 1) ⟨0, 0, z⟩
    rw [centre_count_succ_eq_four_mul_axis_count]
    exact Nat.mul_pos (by decide) ha.1)
  omega

theorem centre_shortestCount_eq_four_mul_axis_shortestCount (m : ℕ) [NeZero m]
    (z : ZMod m) (hz : z ≠ 0) :
    markedWordCount m ((finiteAlphabet m).wordLength ⟨0, 0, z⟩) ⟨0, 0, z⟩ =
      4 * markedWordCount m ((finiteAlphabet m).wordLength ⟨1, 0, z⟩) ⟨1, 0, z⟩ := by
  rw [← axis_wordLength_add_one_eq_centre m z hz, centre_count_succ_eq_four_mul_axis_count]

end QMSG.Heisenberg
