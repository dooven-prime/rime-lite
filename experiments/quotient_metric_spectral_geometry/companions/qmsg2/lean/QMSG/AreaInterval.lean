import Mathlib.Data.List.Infix
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! Integer Heisenberg area of actual four-letter words.  The area is
the third coordinate for multiplication (x,y,z)(a,b,c)=(x+a,y+b,z+c+x*b).
The main interval theorem quantifies over every ordering of fixed counts. -/

namespace QMSG.Heisenberg

inductive Letter where
  | xp | xm | yp | ym
  deriving DecidableEq, Repr

open Letter

def dx : Letter → ℤ
  | xp => 1 | xm => -1 | yp => 0 | ym => 0

def dy : Letter → ℤ
  | xp => 0 | xm => 0 | yp => 1 | ym => -1

def x (w : List Letter) : ℤ := (w.map dx).sum
def y (w : List Letter) : ℤ := (w.map dy).sum

def area : List Letter → ℤ
  | [] => 0
  | c :: w => area w + dx c * y w

@[simp] theorem x_nil : x [] = 0 := rfl
@[simp] theorem y_nil : y [] = 0 := rfl
@[simp] theorem area_nil : area [] = 0 := rfl
@[simp] theorem x_cons (c : Letter) (w : List Letter) : x (c :: w) = dx c + x w := rfl
@[simp] theorem y_cons (c : Letter) (w : List Letter) : y (c :: w) = dy c + y w := rfl
@[simp] theorem area_cons (c : Letter) (w : List Letter) :
    area (c :: w) = area w + dx c * y w := rfl

@[simp] theorem x_append (u v : List Letter) : x (u ++ v) = x u + x v := by
  simp [x]

@[simp] theorem y_append (u v : List Letter) : y (u ++ v) = y u + y v := by
  simp [y]

theorem area_append (u v : List Letter) :
    area (u ++ v) = area u + area v + x u * y v := by
  induction u with
  | nil => simp
  | cons c u ih => simp only [List.cons_append, area_cons, x_cons, y_append, ih]; ring

theorem x_counts (w : List Letter) : x w = (w.count xp : ℤ) - w.count xm := by
  induction w with
  | nil => simp
  | cons c w ih => cases c <;> simp [dx, ih] <;> omega

theorem y_counts (w : List Letter) : y w = (w.count yp : ℤ) - w.count ym := by
  induction w with
  | nil => simp
  | cons c w ih => cases c <;> simp [dy, ih] <;> omega

theorem area_reverse (w : List Letter) : area w.reverse = x w * y w - area w := by
  induction w with
  | nil => simp
  | cons c w ih =>
      simp only [List.reverse_cons, area_append, area_cons, y_cons,
        y_nil, area_nil, mul_zero, add_zero, x_cons, ih]
      have hx : x w.reverse = x w := by simp [x]
      rw [hx]
      cases c <;> simp [dx, dy] <;> ring

theorem x_le_positive (w : List Letter) : x w ≤ w.count xp := by
  rw [x_counts]; omega

theorem neg_x_le_negative (w : List Letter) : -x w ≤ w.count xm := by
  rw [x_counts]; omega

/-- The range of all horizontal prefixes is at most the positive count when
the net horizontal displacement is nonnegative. -/
theorem prefix_range (w u v : List Letter) (hu : u <+: w) (hv : v <+: w)
    (hnet : 0 ≤ x w) : x v - x u ≤ w.count xp := by
  rcases List.prefix_or_prefix_of_prefix hu hv with huv | hvu
  · obtain ⟨t, rfl⟩ := huv
    have ht : t.count xp ≤ w.count xp := by
      have h := hv.count_le xp
      simp only [List.count_append] at h
      omega
    have hx := x_le_positive t
    simp only [x_append]
    exact_mod_cast (by omega : x u + x t - x u ≤ (w.count xp : ℤ))
  · obtain ⟨t, rfl⟩ := hvu
    have ht : t.count xm ≤ w.count xm := by
      have h := hu.count_le xm
      simp only [List.count_append] at h
      omega
    have hcounts : w.count xm ≤ w.count xp := by rw [x_counts] at hnet; omega
    have hx := neg_x_le_negative t
    simp only [x_append]
    omega

/-- A fixed horizontal strip bounds the signed area, charging positive and
negative vertical letters at the two corresponding sides of the strip. -/
theorem area_le_strip (w : List Letter) (lo hi : ℤ)
    (hstrip : ∀ u, u <+: w → lo ≤ x u ∧ x u ≤ hi) :
    area w ≤ (w.count yp : ℤ) * hi - (w.count ym : ℤ) * lo := by
  induction w generalizing lo hi with
  | nil => simp
  | cons c w ih =>
      have hzero := hstrip [] List.nil_prefix
      have htail : ∀ u, u <+: w → lo - dx c ≤ x u ∧ x u ≤ hi - dx c := by
        intro u hu
        have hcu : c :: u <+: c :: w := by
          obtain ⟨t, rfl⟩ := hu
          exact ⟨t, rfl⟩
        have hb := hstrip (c :: u) hcu
        simp only [x_cons] at hb
        omega
      have h := ih (lo - dx c) (hi - dx c) htail
      have hy := y_counts w
      cases c <;> simp [area_cons, dx] at h ⊢ <;> simp at hzero <;> nlinarith

/-- Upper area capacity for arbitrary words with nonnegative horizontal
and vertical net displacements. -/
theorem area_le_capacity (w : List Letter) (hx : 0 ≤ x w) (hy : 0 ≤ y w) :
    area w ≤ (w.count xp : ℤ) * w.count yp := by
  let prefixes := w.inits.toFinset
  have hne : prefixes.Nonempty := ⟨[], by simp [prefixes]⟩
  obtain ⟨u, hu, hmin⟩ := prefixes.exists_min_image x hne
  obtain ⟨v, hv, hmax⟩ := prefixes.exists_max_image x hne
  have hup : u <+: w := (List.mem_inits _ _).mp (by simpa [prefixes] using hu)
  have hvp : v <+: w := (List.mem_inits _ _).mp (by simpa [prefixes] using hv)
  have hstrip : ∀ t, t <+: w → x u ≤ x t ∧ x t ≤ x v := by
    intro t ht
    have hm : t ∈ prefixes := by simpa [prefixes] using (List.mem_inits _ _).mpr ht
    exact ⟨hmin t hm, hmax t hm⟩
  have ha := area_le_strip w (x u) (x v) hstrip
  have hr := prefix_range w u v hup hvp hx
  have hp : x v ≤ (w.count xp : ℤ) := by
    have hh := x_le_positive v
    exact le_trans hh (by exact_mod_cast hvp.count_le xp)
  have hvertical : 0 ≤ (w.count yp : ℤ) - w.count ym := by simpa [y_counts] using hy
  have h1 := mul_nonneg hvertical (sub_nonneg.mpr hp)
  have h2 := mul_nonneg (show (0 : ℤ) ≤ w.count ym by omega) (sub_nonneg.mpr hr)
  nlinarith

def HasCounts (a b i j : ℕ) (w : List Letter) : Prop :=
  w.count xp = a + i ∧ w.count xm = i ∧ w.count yp = b + j ∧ w.count ym = j

theorem length_eq_counts (w : List Letter) :
    w.length = w.count xp + w.count xm + w.count yp + w.count ym := by
  induction w with
  | nil => simp
  | cons c w ih => cases c <;> simp [ih] <;> omega

theorem fixed_counts_length {a b i j : ℕ} {w : List Letter}
    (hc : HasCounts a b i j w) : w.length = a + b + 2 * (i + j) := by
  rcases hc with ⟨hp, hn, hq, hm⟩
  rw [length_eq_counts, hp, hn, hq, hm]
  omega

theorem fixed_counts_bounds {a b i j : ℕ} {w : List Letter}
    (hc : HasCounts a b i j w) :
    (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ area w ∧
      area w ≤ (a + i : ℤ) * (b + j) := by
  rcases hc with ⟨hp, hn, hq, hm⟩
  have hx : x w = a := by rw [x_counts, hp, hn]; push_cast; ring
  have hy : y w = b := by rw [y_counts, hq, hm]; push_cast; ring
  have hu := area_le_capacity w (by rw [hx]; omega) (by rw [hy]; omega)
  have hxrev : x w.reverse = a := by simpa only [x, List.map_reverse, List.sum_reverse] using hx
  have hyrev : y w.reverse = b := by simpa only [y, List.map_reverse, List.sum_reverse] using hy
  have hr := area_le_capacity w.reverse (by rw [hxrev]; omega) (by rw [hyrev]; omega)
  simp only [List.count_reverse, hp, hq, Nat.cast_add] at hu hr
  rw [area_reverse, hx, hy] at hr
  constructor <;> nlinarith

theorem x_replicate (n : ℕ) (c : Letter) : x (List.replicate n c) = n * dx c := by
  simp [x]

theorem y_replicate (n : ℕ) (c : Letter) : y (List.replicate n c) = n * dy c := by
  simp [y]

theorem area_replicate (n : ℕ) (c : Letter) : area (List.replicate n c) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ, area_cons, ih, y_replicate]
      cases c <;> simp [dx, dy]

def upperWord (a b i j : ℕ) : List Letter :=
  List.replicate j ym ++ List.replicate (a + i) xp ++
    List.replicate (b + j) yp ++ List.replicate i xm

theorem upperWord_counts (a b i j : ℕ) : HasCounts a b i j (upperWord a b i j) := by
  simp [HasCounts, upperWord, List.count_replicate]

theorem upperWord_area (a b i j : ℕ) :
    area (upperWord a b i j) = (a + i : ℤ) * (b + j) := by
  simp [upperWord, area_append, area_replicate, x_replicate, y_replicate, dx, dy]

theorem area_swap (p s : List Letter) (c d : Letter) :
    area (p ++ c :: d :: s) - area (p ++ d :: c :: s) =
      dx c * dy d - dx d * dy c := by
  simp only [area_append, area_cons, y_cons]
  ring

theorem area_swap_small (p s : List Letter) (c d : Letter) :
    |area (p ++ c :: d :: s) - area (p ++ d :: c :: s)| ≤ 1 := by
  rw [area_swap]
  cases c <;> cases d <;> norm_num [dx, dy]

/-- An integer-valued function with adjacent-swap increments at most one has
no gaps on a permutation class. This is a discrete intermediate-value lemma. -/
theorem perm_intermediate {α : Type*} (f : List α → ℤ)
    (hs : ∀ (p s : List α) (c d : α),
      |f (p ++ c :: d :: s) - f (p ++ d :: c :: s)| ≤ 1)
    {u v : List α} (hp : u.Perm v) (z : ℤ)
    (hz : min (f u) (f v) ≤ z) (hz' : z ≤ max (f u) (f v)) :
    ∃ w, u.Perm w ∧ f w = z := by
  induction hp generalizing f with
  | nil => exact ⟨[], List.Perm.refl _, by simpa using le_antisymm hz hz'⟩
  | @cons c u v hp ih =>
      have hs' : ∀ (p s : List α) (a b : α),
          |f (c :: (p ++ a :: b :: s)) - f (c :: (p ++ b :: a :: s))| ≤ 1 := by
        intro p s a b
        exact hs (c :: p) s a b
      obtain ⟨w, hw, heq⟩ := ih (fun w => f (c :: w)) hs' hz hz'
      exact ⟨c :: w, hw.cons c, heq⟩
  | swap c d s =>
      have h := hs [] s d c
      simp only [List.nil_append, abs_le] at h
      by_cases hcz : f (d :: c :: s) = z
      · exact ⟨d :: c :: s, List.Perm.refl _, hcz⟩
      · refine ⟨c :: d :: s, List.Perm.swap _ _ _, ?_⟩
        omega
  | @trans u v w huv hvw ih1 ih2 =>
      by_cases hmid : min (f u) (f v) ≤ z ∧ z ≤ max (f u) (f v)
      · exact ih1 f hs hmid.1 hmid.2
      · have hm : min (f v) (f w) ≤ z ∧ z ≤ max (f v) (f w) := by omega
        obtain ⟨t, ht, heq⟩ := ih2 f hs hm.1 hm.2
        exact ⟨t, huv.trans ht, heq⟩

/-- Exact interval of integer central coordinates for the declared counts.
This theorem supplies an actual word, not merely an arithmetic interval. -/
theorem fixed_counts_area_iff (a b i j : ℕ) (z : ℤ) :
    (∃ w : List Letter, HasCounts a b i j w ∧ area w = z) ↔
      (a : ℤ) * b - (a + i : ℤ) * (b + j) ≤ z ∧
        z ≤ (a + i : ℤ) * (b + j) := by
  constructor
  · rintro ⟨w, hc, rfl⟩
    exact fixed_counts_bounds hc
  · rintro ⟨hl, hu⟩
    let w := upperWord a b i j
    have hc := upperWord_counts a b i j
    have hx : x w = a := by rcases hc with ⟨hp, hn, _, _⟩; rw [x_counts, hp, hn]; push_cast; ring
    have hy : y w = b := by rcases hc with ⟨_, _, hp, hn⟩; rw [y_counts, hp, hn]; push_cast; ring
    have ha : area w = (a + i : ℤ) * (b + j) := upperWord_area a b i j
    have hr : area w.reverse = (a : ℤ) * b - (a + i : ℤ) * (b + j) := by
      rw [area_reverse, hx, hy, ha]
    obtain ⟨t, ht, heq⟩ := perm_intermediate area area_swap_small
      (List.reverse_perm w) z (by rw [ha, hr]; omega) (by rw [ha, hr]; omega)
    refine ⟨t, ?_, heq⟩
    have hcounts : ∀ c : Letter, t.count c = w.count c := by
      intro c
      simpa using (ht.count_eq c).symm
    simpa only [HasCounts, hcounts] using hc

end QMSG.Heisenberg
