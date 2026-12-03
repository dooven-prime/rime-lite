import QMSG.CanonicalCornerWords

/-! A literal slot pays distance from the north or south maximizing
side, at the actual abscissa of its separator prefix. -/

namespace QMSG.Heisenberg

open Letter

def tapePositions (start : ℤ) : List Letter → List ℤ
  | [] => [start]
  | c :: t => start :: tapePositions (start + dx c) t

def positionedGaps (start : ℤ) (tape : List Letter) (gaps : List (List Letter)) :
    List (ℤ × List Letter) :=
  (tapePositions start tape).zip gaps

def literalGapCharge (lo hi : ℤ) (g : ℤ × List Letter) : ℤ :=
  (hi - g.1) * g.2.count yp + (g.1 - lo) * g.2.count ym

private theorem cornerTape_horizontal (i : ℕ) (c : Letter) (hc : c ∈ cornerTape i) :
    horizontalLetter c = true := by
  simp only [cornerTape, List.mem_append] at hc
  rcases hc with h | h
  · rw [List.eq_of_mem_replicate h]; rfl
  · rw [List.eq_of_mem_replicate h]; rfl

private theorem stripDefect_append (lo hi start : ℤ) (u v : List Letter) :
    stripDefect lo hi start (u ++ v) =
      stripDefect lo hi start u + stripDefect lo hi (start + x u) v := by
  induction u generalizing start with
  | nil => simp [stripDefect]
  | cons c u ih =>
    simp only [List.cons_append, stripDefect, ih, x_cons, add_assoc]

private theorem vertical_only_coordinates (g : List Letter)
    (hg : ∀ c ∈ g, horizontalLetter c = false) : x g = 0 ∧ area g = 0 := by
  induction g with
  | nil => simp
  | cons c g ih =>
    have hc := hg c List.mem_cons_self
    have h := ih (fun d hd => hg d (List.mem_cons_of_mem c hd))
    cases c <;> simp_all [horizontalLetter, dx]

theorem fillVerticalGaps_stripDefect (lo hi start : ℤ) (t : List Letter)
    (G : VerticalGapData horizontalLetter t)
    (ht : ∀ c ∈ t, horizontalLetter c = true) :
    stripDefect lo hi start (fillVerticalGaps t G.val) =
      ((positionedGaps start t G.val).map (literalGapCharge lo hi)).sum := by
  induction t generalizing start with
  | nil =>
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp G.property.1
    have hcoord := vertical_only_coordinates g (G.property.2 g (by simp [hg]))
    simp [fillVerticalGaps, positionedGaps, tapePositions, literalGapCharge, hg,
      stripDefect_eq, hcoord.2, mul_comm]
  | cons c t ih =>
    obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil (l := G.val) (by
      intro hnil
      have hlen := G.property.1
      simp [hnil] at hlen)
    have hh := ht c List.mem_cons_self
    have hcoord := vertical_only_coordinates g (G.property.2 g (by simp [hg]))
    let rest : VerticalGapData horizontalLetter t :=
      ⟨gs, by simpa [hg] using G.property.1,
        fun b hb => G.property.2 b (by simp [hg, hb])⟩
    have hrec := ih (start + dx c) rest (fun d hd => ht d (List.mem_cons_of_mem c hd))
    dsimp only [rest] at hrec
    have he : fillVerticalGaps (c :: t) G.val = g ++ c :: fillVerticalGaps t gs := by
      simp [fillVerticalGaps, hg, List.append_assoc]
    rw [he, hg, stripDefect_append, hcoord.1, add_zero]
    have hz : stripDefect lo hi start (c :: fillVerticalGaps t gs) =
        stripDefect lo hi (start + dx c) (fillVerticalGaps t gs) := by
      cases c <;> simp_all [horizontalLetter, stripDefect]
    rw [hz, hrec]
    rw [stripDefect_eq g lo hi start]
    simp [positionedGaps, tapePositions, literalGapCharge, hcoord.2, mul_comm]

private theorem tapePositions_length (start : ℤ) (t : List Letter) :
    (tapePositions start t).length = t.length + 1 := by
  induction t generalizing start with
  | nil => rfl
  | cons c t ih => simp [tapePositions, ih]

private theorem tapePositions_at (start : ℤ) (t : List Letter) {k : ℕ} (hk : k ≤ t.length) :
    (tapePositions start t)[k]? = some (start + x (t.take k)) := by
  induction t generalizing start k with
  | nil =>
    have hz : k = 0 := by simpa using hk
    simp [hz, tapePositions]
  | cons c t ih =>
    cases k with
    | zero => simp [tapePositions]
    | succ k =>
      simpa [tapePositions, List.take_succ_cons, add_assoc] using
        ih (start + dx c) (show k ≤ t.length by simpa using hk)

private theorem cornerTape_prefix_x (i k : ℕ) (hk : k ≤ 2 * i) :
    x ((cornerTape i).take k) = (min k (2 * i - k) : ℕ) := by
  by_cases h : k ≤ i
  · have hm : min k (2 * i - k) = k := by omega
    rw [cornerTape, List.take_append_of_le_length (by simpa using h)]
    simp [Nat.min_eq_left h, x_replicate, dx, hm]
  · have he : min k i = i := by omega
    have hf : min (k - i) i = k - i := by omega
    have hm : min k (2 * i - k) = 2 * i - k := by omega
    simp only [cornerTape, List.take_append, List.take_replicate, List.length_replicate,
      he, hf, hm, x_append, x_replicate, dx, Int.mul_one, mul_neg_one]
    omega

theorem positionedCornerGap_at (i : ℕ) (G : RootedVerticalGaps i) {k : ℕ} (hk : k ≤ 2 * i)
    (g : List Letter) (hg : G.val.val[k]? = some g) :
    (positionedGaps 0 (cornerTape i) G.val.val)[k]? =
      some (((min k (2 * i - k) : ℕ) : ℤ), g) := by
  apply List.getElem?_zip_eq_some.mpr
  refine ⟨?_, hg⟩
  rw [tapePositions_at _ _ (by simpa using hk), cornerTape_prefix_x i k hk, zero_add]

theorem positionedCornerGaps_length (i : ℕ) (G : RootedVerticalGaps i) :
    (positionedGaps 0 (cornerTape i) G.val.val).length = 2 * i + 1 := by
  simp [positionedGaps, tapePositions_length, G.val.property.1]

theorem rooted_corner_defect_eq (i : ℕ) (G : RootedVerticalGaps i) :
    let w := fillVerticalGaps (cornerTape i) G.val.val
    (i : ℤ) * w.count yp - area w =
      ((positionedGaps 0 (cornerTape i) G.val.val).map (literalGapCharge 0 i)).sum := by
  let w := fillVerticalGaps (cornerTape i) G.val.val
  have h := fillVerticalGaps_stripDefect 0 (i : ℤ) 0 (cornerTape i) G.val (cornerTape_horizontal i)
  change (i : ℤ) * w.count yp - area w = _
  rw [← h, stripDefect_eq]
  ring

private theorem corner_position_bounds (i : ℕ) (G : RootedVerticalGaps i)
    {g : ℤ × List Letter} (hg : g ∈ positionedGaps 0 (cornerTape i) G.val.val) :
    0 ≤ g.1 ∧ g.1 ≤ i := by
  obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hg
  have hp := (List.getElem?_zip_eq_some.mp hk).1
  have hlt := (List.getElem?_eq_some_iff.mp hp).choose
  rw [tapePositions_length, cornerTape_length] at hlt
  have hcoord := tapePositions_at 0 (cornerTape i) (k := k) (by simpa using (show k ≤ 2 * i by omega))
  rw [cornerTape_prefix_x _ _ (by omega), zero_add, hp, Option.some.injEq] at hcoord
  omega

/-- The actual gap cannot mix signs or put a letter against the wrong
outer edge: either error alone would spend the entire span. -/
theorem rooted_corner_gap_constraints (i : ℕ) (G : RootedVerticalGaps i)
    (hδ : let w := fillVerticalGaps (cornerTape i) G.val.val
          (i : ℤ) * w.count yp - area w < i)
    {g : ℤ × List Letter} (hg : g ∈ positionedGaps 0 (cornerTape i) G.val.val) :
    (g.2.count yp = 0 ∨ g.2.count ym = 0) ∧
      (g.1 = 0 → g.2.count yp = 0) ∧ (g.1 = i → g.2.count ym = 0) := by
  have hsum := rooted_corner_defect_eq i G
  have hbound : literalGapCharge 0 i g <
      (i : ℤ) := by
    dsimp only at hsum hδ
    rw [hsum] at hδ
    apply lt_of_le_of_lt _ hδ
    apply List.single_le_sum (x := literalGapCharge 0 i g)
    · intro c hc
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
      obtain ⟨hl, hr⟩ := corner_position_bounds i G hd
      simp only [literalGapCharge, sub_zero]
      exact add_nonneg (mul_nonneg (sub_nonneg.mpr hr) (by positivity)) (mul_nonneg hl (by positivity))
    · exact List.mem_map_of_mem hg
  obtain ⟨hl, hr⟩ := corner_position_bounds i G hg
  have ncharge (h : 0 < g.2.count yp) : (i : ℤ) - g.1 ≤ (i - g.1) * g.2.count yp := by
    have hn : (0 : ℤ) ≤ (g.2.count yp : ℤ) - 1 := by omega
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) hn]
  have scharge (h : 0 < g.2.count ym) : g.1 ≤ g.1 * g.2.count ym := by
    have hn : (0 : ℤ) ≤ (g.2.count ym : ℤ) - 1 := by omega
    nlinarith [mul_nonneg hl hn]
  simp only [literalGapCharge, sub_zero] at hbound
  refine ⟨?_, ?_, ?_⟩
  · by_contra! h
    linarith [ncharge (by omega : 0 < g.2.count yp), scharge (by omega : 0 < g.2.count ym)]
  · intro h
    by_contra! hn
    linarith [ncharge (by omega : 0 < g.2.count yp), mul_nonneg hl (show (0 : ℤ) ≤ g.2.count ym by positivity)]
  · intro h
    by_contra! hn
    linarith [scharge (by omega : 0 < g.2.count ym),
      mul_nonneg (sub_nonneg.mpr hr) (show (0 : ℤ) ≤ g.2.count yp by positivity)]

private theorem slot_is_vertical (i : ℕ) (G : RootedVerticalGaps i)
    {g : ℤ × List Letter} (hg : g ∈ positionedGaps 0 (cornerTape i) G.val.val) :
    ∀ c ∈ g.2, horizontalLetter c = false := by
  obtain ⟨_, hk⟩ := List.mem_iff_getElem?.mp hg
  exact G.val.property.2 g.2 (List.mem_iff_getElem?.mpr ⟨_, (List.getElem?_zip_eq_some.mp hk).2⟩)

/-- In the strict strip the literal block is recovered from its
two counts, not just equivalent by an unordered permutation. -/
theorem rooted_corner_gap_eq_replicates (i : ℕ) (G : RootedVerticalGaps i)
    (hδ : let w := fillVerticalGaps (cornerTape i) G.val.val
          (i : ℤ) * w.count yp - area w < i)
    {g : ℤ × List Letter} (hg : g ∈ positionedGaps 0 (cornerTape i) G.val.val) :
    g.2 = List.replicate (g.2.count yp) yp ++ List.replicate (g.2.count ym) ym := by
  have hv := slot_is_vertical i G hg
  rcases (rooted_corner_gap_constraints i G hδ hg).1 with hn | hs
  · have hall : ∀ c ∈ g.2, c = ym := by
      intro c hc
      have h := hv c hc
      cases c <;> simp_all [horizontalLetter, List.count_eq_zero]
    have he := List.eq_replicate_of_mem hall
    rw [hn, List.replicate_zero, List.nil_append]
    conv_rhs => rw [he, List.count_replicate_self]
    exact he
  · have hall : ∀ c ∈ g.2, c = yp := by
      intro c hc
      have h := hv c hc
      cases c <;> simp_all [horizontalLetter, List.count_eq_zero]
    have he := List.eq_replicate_of_mem hall
    rw [hs, List.replicate_zero, List.append_nil]
    conv_rhs => rw [he, List.count_replicate_self]
    exact he

private theorem fillVerticalGaps_vertical_count (c : Letter) (hc : horizontalLetter c = false)
    (start : ℤ) (t : List Letter) (G : VerticalGapData horizontalLetter t)
    (ht : ∀ d ∈ t, horizontalLetter d = true) :
    ((positionedGaps start t G.val).map (fun g => (g.2.count c : ℤ))).sum =
      (fillVerticalGaps t G.val).count c := by
  induction t generalizing start with
  | nil =>
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp G.property.1
    simp [positionedGaps, tapePositions, fillVerticalGaps, hg]
  | cons a t ih =>
    obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil (l := G.val) (by
      intro hn
      have hlen := G.property.1
      simp [hn] at hlen)
    let R : VerticalGapData horizontalLetter t :=
      ⟨gs, by simpa [hg] using G.property.1, fun b hb => G.property.2 b (by simp [hg, hb])⟩
    have hr := ih (start + dx a) R (fun d hd => ht d (List.mem_cons_of_mem a hd))
    dsimp only [R] at hr
    have ha : a ≠ c := by
      intro he
      have hh := ht a List.mem_cons_self
      simp [he, hc] at hh
    have he : fillVerticalGaps (a :: t) G.val = g ++ a :: fillVerticalGaps t gs := by
      simp [fillVerticalGaps, hg, List.append_assoc]
    rw [he]
    unfold positionedGaps at hr
    simp [positionedGaps, tapePositions, hg, List.count_append, ha, hr]

/-- Every vertical letter is in exactly one parsed gap, including the
final left-boundary gap. -/
theorem rooted_corner_vertical_count_sum (i : ℕ) (G : RootedVerticalGaps i)
    (c : Letter) (hc : horizontalLetter c = false) :
    (G.val.val.map (fun g => g.count c)).sum =
      (fillVerticalGaps (cornerTape i) G.val.val).count c := by
  have h := fillVerticalGaps_vertical_count c hc 0 (cornerTape i) G.val (cornerTape_horizontal i)
  have hlen : G.val.val.length ≤ (tapePositions 0 (cornerTape i)).length := by
    rw [tapePositions_length, G.val.property.1]
  have hn := List.map_snd_zip (l₁ := tapePositions 0 (cornerTape i)) (l₂ := G.val.val) hlen
  unfold positionedGaps at h
  have he : ((tapePositions 0 (cornerTape i)).zip G.val.val).map
      (fun g => (g.2.count c : ℤ)) = G.val.val.map (fun g => (g.count c : ℤ)) := by
    simpa only [List.map_map, Function.comp_def] using
      congrArg (List.map (fun g : List Letter => (g.count c : ℤ))) hn
  rw [he] at h
  have hcast (l : List (List Letter)) :
      (((l.map (fun g => g.count c)).sum : ℕ) : ℤ) = (l.map (fun g => (g.count c : ℤ))).sum := by
    induction l <;> simp [*]
  exact Int.ofNat.inj ((hcast G.val.val).trans h)

private theorem sum_map_le_of_pointwise {α : Type*} (l : List α) (f g : α → ℤ)
    (hle : ∀ a ∈ l, f a ≤ g a) : (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    exact add_le_add (hle a List.mem_cons_self) (ih (fun b hb => hle b (List.mem_cons_of_mem a hb)))

private theorem gap_count_le_charge_of_unit_offset {i : ℕ} {g : ℤ × List Letter}
    (h0 : 0 ≤ g.1) (hi : g.1 ≤ i) :
    (1 ≤ (i : ℤ) - g.1 → (g.2.count yp : ℤ) ≤ literalGapCharge 0 i g) ∧
      (1 ≤ g.1 → (g.2.count ym : ℤ) ≤ literalGapCharge 0 i g) := by
  have hn : (0 : ℤ) ≤ g.2.count yp := by positivity
  have hs : (0 : ℤ) ≤ g.2.count ym := by positivity
  simp only [literalGapCharge, sub_zero]
  exact ⟨fun h => by nlinarith [mul_nonneg (sub_nonneg.mpr h) hn, mul_nonneg h0 hs],
    fun h => by nlinarith [mul_nonneg (sub_nonneg.mpr h) hs, mul_nonneg (sub_nonneg.mpr hi) hn]⟩

theorem rooted_corner_interior_letters_le_defect (i : ℕ) (G : RootedVerticalGaps i) :
    let l := positionedGaps 0 (cornerTape i) G.val.val
    let w := fillVerticalGaps (cornerTape i) G.val.val
    (l.map (fun g => if 0 < g.1 ∧ g.1 < (i : ℤ) then (g.2.count yp : ℤ) + g.2.count ym else 0)).sum
      ≤ (i : ℤ) * w.count yp - area w := by
  dsimp only
  rw [rooted_corner_defect_eq]
  apply sum_map_le_of_pointwise
  intro g hg
  obtain ⟨h0, hi⟩ := corner_position_bounds i G hg
  have hn : (0 : ℤ) ≤ g.2.count yp := by positivity
  have hs : (0 : ℤ) ≤ g.2.count ym := by positivity
  simp only [literalGapCharge, sub_zero]
  split_ifs with h
  · have hw : 0 ≤ (i : ℤ) - g.1 - 1 := by omega
    have he : 0 ≤ g.1 - 1 := by omega
    nlinarith [mul_nonneg hw hn, mul_nonneg he hs]
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hi) hn) (mul_nonneg h0 hs)

theorem rooted_corner_boundary_letters_exist (i : ℕ) (G : RootedVerticalGaps i)
    (hδ : let w := fillVerticalGaps (cornerTape i) G.val.val
      (i : ℤ) * w.count yp - area w < w.count yp ∧
      (i : ℤ) * w.count yp - area w < w.count ym) :
    let gaps := positionedGaps 0 (cornerTape i) G.val.val
    (∃ g ∈ gaps, g.1 = i ∧ 0 < g.2.count yp) ∧
      (∃ g ∈ gaps, g.1 = 0 ∧ 0 < g.2.count ym) := by
  let l := positionedGaps 0 (cornerTape i) G.val.val
  let w := fillVerticalGaps (cornerTape i) G.val.val
  let charge := literalGapCharge 0 i
  have hd : (i : ℤ) * w.count yp - area w = (l.map charge).sum := rooted_corner_defect_eq i G
  change (i : ℤ) * w.count yp - area w < w.count yp ∧
    (i : ℤ) * w.count yp - area w < w.count ym at hδ
  rw [hd] at hδ
  constructor
  · by_contra! h
    have hc := fillVerticalGaps_vertical_count yp rfl 0 (cornerTape i) G.val (cornerTape_horizontal i)
    have hle := sum_map_le_of_pointwise l (fun g => (g.2.count yp : ℤ)) charge (by
      intro g hg
      obtain ⟨hl, hr⟩ := corner_position_bounds i G hg
      by_cases he : g.1 = i
      · have hz : g.2.count yp = 0 := by have := h g hg he; omega
        simp only [hz, Nat.cast_zero, charge, literalGapCharge, sub_zero, mul_zero, zero_add]
        positivity
      · exact (gap_count_le_charge_of_unit_offset hl hr).1 (by omega))
    exact (not_le_of_gt hδ.1) (hc ▸ hle)
  · by_contra! h
    have hc := fillVerticalGaps_vertical_count ym rfl 0 (cornerTape i) G.val (cornerTape_horizontal i)
    have hle := sum_map_le_of_pointwise l (fun g => (g.2.count ym : ℤ)) charge (by
      intro g hg
      obtain ⟨hl, hr⟩ := corner_position_bounds i G hg
      by_cases he : g.1 = 0
      · have hz : g.2.count ym = 0 := by have := h g hg he; omega
        simp only [hz, Nat.cast_zero, charge, literalGapCharge, sub_zero, mul_zero, add_zero]
        exact mul_nonneg (sub_nonneg.mpr hr) (by positivity)
      · exact (gap_count_le_charge_of_unit_offset hl hr).2 (by omega))
    exact (not_le_of_gt hδ.2) (hc ▸ hle)

end QMSG.Heisenberg
