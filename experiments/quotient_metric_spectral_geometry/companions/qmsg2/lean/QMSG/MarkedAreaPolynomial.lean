import QMSG.FiniteAreaLift
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! Exact marked-word counting in the integer group ring of the cyclic
centre. Coefficients are actual word counts; no complex approximation occurs.
The group-ring presentation is `ℤ[ZMod m]`, the cyclic exponent model. -/

namespace QMSG.Heisenberg

def markedWords : ℕ → List (List Letter)
  | 0 => [[]]
  | n + 1 =>
      (markedWords n).map (fun w => w ++ [.xp]) ++
      (markedWords n).map (fun w => w ++ [.xm]) ++
      (markedWords n).map (fun w => w ++ [.yp]) ++
      (markedWords n).map (fun w => w ++ [.ym])

theorem markedWords_length (n : ℕ) : (markedWords n).length = 4 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [markedWords, List.length_append, List.length_map, ih, pow_succ]; omega

theorem mem_markedWords (n : ℕ) (w : List Letter) : w ∈ markedWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [markedWords]
  | succ n ih =>
    constructor
    · intro h
      simp only [markedWords, List.mem_append, List.mem_map] at h
      rcases h with ((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩) | ⟨u, hu, rfl⟩ <;>
        simp [(ih u).mp hu]
    · intro h
      have hne : w ≠ [] := by intro hw; simp [hw] at h
      rcases List.eq_nil_or_concat w with hw | ⟨u, c, hw⟩
      · exact (hne hw).elim
      rw [List.concat_eq_append] at hw
      subst w
      have hu : u ∈ markedWords n := (ih u).mpr (by simpa using h)
      cases c <;> simp [markedWords, hu]

private theorem append_single_injective (c : Letter) :
    Function.Injective (fun w : List Letter => w ++ [c]) := List.append_left_injective _

private theorem append_classes_disjoint (l : List (List Letter)) (c d : Letter) (hcd : c ≠ d) :
    List.Disjoint (l.map (fun w => w ++ [c])) (l.map (fun w => w ++ [d])) := by
  intro w hw hc
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hw
  obtain ⟨v, _, hv⟩ := List.mem_map.mp hc
  have hh := congrArg List.getLast? hv
  simp at hh
  exact hcd hh.symm

theorem markedWords_nodup (n : ℕ) : (markedWords n).Nodup := by
  induction n with
  | zero => simp [markedWords]
  | succ n ih =>
    have hp := ih.map (append_single_injective .xp)
    have hm := ih.map (append_single_injective .xm)
    have hq := ih.map (append_single_injective .yp)
    have hr := ih.map (append_single_injective .ym)
    simp only [markedWords, List.nodup_append', hp, hm, hq, hr,
      List.disjoint_append_left, true_and]
    repeat' constructor
    all_goals apply append_classes_disjoint
    all_goals decide

noncomputable section

abbrev AreaRing (m : ℕ) := AddMonoidAlgebra ℤ (ZMod m)

def areaMonomial (m : ℕ) (z : ZMod m) : AreaRing m := AddMonoidAlgebra.single z 1

def areaWordTerm (m : ℕ) (w : List Letter) (u v : ZMod m) : AreaRing m :=
  if (x w : ZMod m) = u ∧ (y w : ZMod m) = v then areaMonomial m (area w) else 0

def markedAreaPolynomial (m L : ℕ) (u v : ZMod m) : AreaRing m :=
  ((markedWords L).map (fun w => areaWordTerm m w u v)).sum

def markedWordCount (m L : ℕ) (p : Point (ZMod m)) : ℕ :=
  (markedWords L).countP (fun w => decide (finiteValue m w = p))

private theorem term_coeff (m : ℕ) (w : List Letter) (u v z : ZMod m) :
    (areaWordTerm m w u v).coeff z = if finiteValue m w = ⟨u, v, z⟩ then 1 else 0 := by
  by_cases h : (x w : ZMod m) = u ∧ (y w : ZMod m) = v
  · simp [areaWordTerm, areaMonomial, h, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, finite_word_lift_iff]
  · simp [areaWordTerm, h, finite_word_lift_iff]
    intro hx hy
    exact (h ⟨hx, hy⟩).elim

private theorem sum_term_coeff (m : ℕ) (l : List (List Letter)) (u v z : ZMod m) :
    ((l.map (fun w => areaWordTerm m w u v)).sum).coeff z =
      (l.countP fun w => decide (finiteValue m w = ⟨u, v, z⟩) : ℕ) := by
  induction l with
  | nil => simp
  | cons w l ih =>
    simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, term_coeff, ih, List.countP_cons]
    split_ifs <;> simp_all [add_comm]

/-- Coefficients are exact counts of distinct actual four-letter words.
This also preserves duplicate letter values at modulus two. -/
theorem markedAreaPolynomial_coeff (m L : ℕ) (u v z : ZMod m) :
    (markedAreaPolynomial m L u v).coeff z = (markedWordCount m L ⟨u, v, z⟩ : ℤ) :=
  sum_term_coeff m (markedWords L) u v z

theorem markedWordCount_pos_iff (m L : ℕ) (p : Point (ZMod m)) :
    0 < markedWordCount m L p ↔ ∃ w : List Letter, w.length = L ∧ finiteValue m w = p := by
  simp only [markedWordCount, List.countP_pos_iff, decide_eq_true_eq, mem_markedWords]

theorem wordLength_le_iff_positive_count (m : ℕ) [NeZero m] (p : Point (ZMod m)) (L : ℕ) :
    (finiteAlphabet m).wordLength p ≤ L ↔ ∃ k ≤ L, 0 < markedWordCount m k p := by
  rw [finite_wordLength_le_iff]
  constructor
  · rintro ⟨w, hw, hl⟩
    exact ⟨w.length, hl, (markedWordCount_pos_iff m _ p).mpr ⟨w, rfl, hw⟩⟩
  · rintro ⟨k, hk, hc⟩
    obtain ⟨w, hw, hp⟩ := (markedWordCount_pos_iff m k p).mp hc
    exact ⟨w, hp, by omega⟩

private theorem append_xp_term (m : ℕ) (w : List Letter) (u v : ZMod m) :
    areaWordTerm m (w ++ [.xp]) u v = areaWordTerm m w (u - 1) v := by
  have hx : (x w + 1 : ZMod m) = u ↔ (x w : ZMod m) = u - 1 := by constructor <;> intro h <;> linear_combination h
  simp only [areaWordTerm, x_append, y_append, area_append, x_cons, x_nil,
    y_cons, y_nil, area_cons, area_nil, dx, dy, add_zero, mul_zero,
    Int.cast_add, Int.cast_one, hx]

private theorem append_xm_term (m : ℕ) (w : List Letter) (u v : ZMod m) :
    areaWordTerm m (w ++ [.xm]) u v = areaWordTerm m w (u + 1) v := by
  have hx : (x w - 1 : ZMod m) = u ↔ (x w : ZMod m) = u + 1 := by constructor <;> intro h <;> linear_combination h
  simp only [areaWordTerm, x_append, y_append, area_append, x_cons, x_nil,
    y_cons, y_nil, area_cons, area_nil, dx, dy, add_zero, mul_zero,
    ← sub_eq_add_neg, Int.cast_sub, Int.cast_one, hx]

private theorem append_yp_term (m : ℕ) (w : List Letter) (u v : ZMod m) :
    areaWordTerm m (w ++ [.yp]) u v = areaMonomial m u * areaWordTerm m w u (v - 1) := by
  have hy : (y w + 1 : ZMod m) = v ↔ (y w : ZMod m) = v - 1 := by constructor <;> intro h <;> linear_combination h
  simp only [areaWordTerm, x_append, y_append, area_append, x_cons, x_nil,
    y_cons, y_nil, area_cons, area_nil, dx, dy, add_zero, mul_one, mul_zero,
    Int.cast_add, Int.cast_one]
  by_cases hx : (x w : ZMod m) = u
  · by_cases hv : (y w : ZMod m) = v - 1
    · simp [hx, hv, areaMonomial, add_comm]
    · simp [hy, hx, hv]
  · simp only [hx, false_and, if_false, mul_zero]

private theorem append_ym_term (m : ℕ) (w : List Letter) (u v : ZMod m) :
    areaWordTerm m (w ++ [.ym]) u v = areaMonomial m (-u) * areaWordTerm m w u (v + 1) := by
  have hy : (y w - 1 : ZMod m) = v ↔ (y w : ZMod m) = v + 1 := by constructor <;> intro h <;> linear_combination h
  simp only [areaWordTerm, x_append, y_append, area_append, x_cons, x_nil,
    y_cons, y_nil, area_cons, area_nil, dx, dy, add_zero, mul_neg_one, mul_zero,
    ← sub_eq_add_neg, Int.cast_sub, Int.cast_one]
  by_cases hx : (x w : ZMod m) = u
  · by_cases hv : (y w : ZMod m) = v + 1
    · simp [hx, hv, areaMonomial, sub_eq_add_neg, add_comm]
    · simp [hy, hx, hv]
  · simp only [hx, false_and, if_false, mul_zero]

/-- Exact integer cyclic-group-ring recurrence from actual marked words.
The four summands retain the four letters even when their values coincide. -/
theorem markedAreaPolynomial_recurrence (m L : ℕ) (u v : ZMod m) :
    markedAreaPolynomial m (L + 1) u v =
      markedAreaPolynomial m L (u - 1) v + markedAreaPolynomial m L (u + 1) v +
      areaMonomial m u * markedAreaPolynomial m L u (v - 1) +
      areaMonomial m (-u) * markedAreaPolynomial m L u (v + 1) := by
  simp only [markedAreaPolynomial, markedWords, List.map_append, List.sum_append, List.map_map,
    Function.comp_def, append_xp_term, append_xm_term, append_yp_term, append_ym_term,
    List.sum_map_mul_left]

/-- Any exact ring evaluation transports the same recurrence. Character
evaluation is a specialization; no floating Fourier inversion is assumed. -/
theorem evaluated_area_recurrence {R : Type*} [Semiring R] (m L : ℕ)
    (ev : AreaRing m →+* R) (u v : ZMod m) :
    ev (markedAreaPolynomial m (L + 1) u v) =
      ev (markedAreaPolynomial m L (u - 1) v) + ev (markedAreaPolynomial m L (u + 1) v) +
      ev (areaMonomial m u) * ev (markedAreaPolynomial m L u (v - 1)) +
      ev (areaMonomial m (-u)) * ev (markedAreaPolynomial m L u (v + 1)) := by
  rw [markedAreaPolynomial_recurrence]
  simp only [map_add, map_mul]

end

end QMSG.Heisenberg
