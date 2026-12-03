import QMSG.MarkedSuffixEnumeration
import Init.Data.List.SplitOn.Lemmas

/-! The literal word layer of the corner construction. The horizontal
tape fixes the separators; the slots retain every vertical letter. -/

namespace QMSG.Heisenberg

open Letter

def horizontalLetter : Letter → Bool
  | xp | xm => true
  | yp | ym => false

def cornerTape (i : ℕ) : List Letter :=
  List.replicate i xp ++ List.replicate i xm

def fillVerticalGaps {α : Type*} (tape : List α) (gaps : List (List α)) : List α :=
  (gaps.zipWith (· ++ ·) ((tape.map fun c => [c]) ++ [[]])).flatten

def VerticalGapData {α : Type*} (p : α → Bool) (tape : List α) :=
  { gaps : List (List α) // gaps.length = tape.length + 1 ∧
    ∀ g ∈ gaps, ∀ c ∈ g, p c = false }

private theorem splitOnP_verticalGap_spec {α : Type*} (p : α → Bool) (w : List α) :
    (w.splitOnP p).length = (w.filter p).length + 1 ∧
      ∀ g ∈ w.splitOnP p, ∀ c ∈ g, p c = false := by
  induction w with
  | nil => simp [List.splitOnP_nil]
  | cons a w ih =>
    rw [List.splitOnP_cons_eq_if_modifyHead, List.filter_cons]
    cases h : p a with
    | true => simpa [h, ih.1] using ih.2
    | false =>
      cases hg : w.splitOnP p with
      | nil => exact (List.splitOnP_ne_nil p w hg).elim
      | cons g gs =>
        have hv := ih.2
        rw [hg] at hv
        have hl := ih.1
        rw [hg] at hl
        simp only [Bool.false_eq_true, if_false, List.modifyHead_cons, List.length_cons,
          List.mem_cons] at hl ⊢
        refine ⟨hl, ?_⟩
        rintro b (rfl | hb) c hc
        · rcases List.mem_cons.mp hc with rfl | hc
          · exact h
          · exact hv g List.mem_cons_self c hc
        · exact hv b (List.mem_cons_of_mem g hb) c hc

theorem fillVerticalGaps_roundtrip {α : Type*} (p : α → Bool)
    (tape : List α) (gaps : VerticalGapData p tape)
    (htape : ∀ c ∈ tape, p c = true) :
    (fillVerticalGaps tape gaps.val).filter p = tape ∧
      (fillVerticalGaps tape gaps.val).splitOnP p = gaps.val := by
  induction tape with
  | nil =>
    obtain ⟨g, hg⟩ := List.length_eq_one_iff.mp gaps.property.1
    have hv : ∀ c ∈ g, p c = false := gaps.property.2 g (by simp [hg])
    have he : fillVerticalGaps [] gaps.val = g := by simp [fillVerticalGaps, hg]
    rw [he, List.splitOnP_eq_singleton hv, hg]
    exact ⟨List.filter_eq_nil_iff.mpr (by simpa using hv), rfl⟩
  | cons c tape ih =>
    obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil (l := gaps.val) (by
      intro he
      have h := gaps.property.1
      simp [he] at h)
    have hlen : gs.length = tape.length + 1 := by
      simpa [hg] using gaps.property.1
    have hv : ∀ a ∈ g, p a = false := gaps.property.2 g (by simp [hg])
    let rest : VerticalGapData p tape :=
      ⟨gs, hlen, fun b hb => gaps.property.2 b (by simp [hg, hb])⟩
    have hrest := ih rest (fun a ha => htape a (List.mem_cons_of_mem c ha))
    dsimp only [rest] at hrest
    have hc := htape c List.mem_cons_self
    have he : fillVerticalGaps (c :: tape) gaps.val = g ++ c :: fillVerticalGaps tape gs := by
      simp [fillVerticalGaps, hg, List.append_assoc]
    have hfilter : g.filter p = [] := List.filter_eq_nil_iff.mpr (by simpa using hv)
    rw [he, hg, List.splitOnP_append_cons_of_forall_mem hv c hc _]
    simp [List.filter_append, hc, hfilter, hrest.1, hrest.2]

/-- A fixed literal horizontal tape and its intervening vertical words
determine one another. Empty slots are genuine entries. -/
noncomputable def verticalGapsEquivTapeWords {α : Type*} (p : α → Bool)
    (tape : List α) (htape : ∀ c ∈ tape, p c = true) :
    VerticalGapData p tape ≃ {w : List α // w.filter p = tape} where
  toFun G := ⟨fillVerticalGaps tape G.val, (fillVerticalGaps_roundtrip p tape G htape).1⟩
  invFun w := ⟨w.val.splitOnP p, by
    have h := splitOnP_verticalGap_spec p w.val
    exact ⟨h.1.trans (congrArg (fun s : List α => s.length + 1) w.property), h.2⟩⟩
  left_inv G := Subtype.ext (fillVerticalGaps_roundtrip p tape G htape).2
  right_inv w := Subtype.ext (by
    change fillVerticalGaps tape (w.val.splitOnP p) = w.val
    calc
      _ = fillVerticalGaps (w.val.filter p) (w.val.splitOnP p) :=
        congrArg (fun s => fillVerticalGaps s (w.val.splitOnP p)) w.property.symm
      _ = _ := List.splitOnP_spec (p := p) w.val)

def CanonicalTapeWord (i : ℕ) :=
  {w : List Letter // w.head? = some xp ∧ w.filter horizontalLetter = cornerTape i}

def RootedVerticalGaps (i : ℕ) :=
  {G : VerticalGapData horizontalLetter (cornerTape i) // G.val.head? = some []}

theorem cornerTape_is_horizontal (i : ℕ) (c : Letter) (hc : c ∈ cornerTape i) :
    horizontalLetter c = true := by
  simp only [cornerTape, List.mem_append] at hc
  rcases hc with h | h
  · rw [List.eq_of_mem_replicate h]; rfl
  · rw [List.eq_of_mem_replicate h]; rfl

/-- The canonical cut has an empty leading gap. All vertical letters
at the left boundary then occupy the single trailing gap. -/
noncomputable def rootedVerticalGapsEquivTapeWords (i : ℕ) (hi : 0 < i) :
    RootedVerticalGaps i ≃ CanonicalTapeWord i where
  toFun G := by
    let E := verticalGapsEquivTapeWords horizontalLetter (cornerTape i) (cornerTape_is_horizontal i)
    refine ⟨(E G.val).val, ?_, (E G.val).property⟩
    have hg := G.property
    obtain ⟨gs, hgs⟩ := List.head?_eq_some_iff.mp hg
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    change (fillVerticalGaps _ G.val.val).head? = some xp
    simp [fillVerticalGaps, hgs, cornerTape, List.replicate_succ]
  invFun w := by
    let E := verticalGapsEquivTapeWords horizontalLetter (cornerTape i) (cornerTape_is_horizontal i)
    refine ⟨E.symm ⟨w.val, w.property.2⟩, ?_⟩
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp w.property.1
    change (w.val.splitOnP horizontalLetter).head? = some []
    simp [hv, List.splitOnP_cons_eq_if_modifyHead, horizontalLetter]
  left_inv G := by
    apply Subtype.ext
    exact (verticalGapsEquivTapeWords horizontalLetter (cornerTape i)
      (cornerTape_is_horizontal i)).symm_apply_apply G.val
  right_inv w := by
    apply Subtype.ext
    exact congrArg (fun u : {v : List Letter // v.filter horizontalLetter = cornerTape i} => u.val)
      ((verticalGapsEquivTapeWords horizontalLetter (cornerTape i)
      (cornerTape_is_horizontal i)).apply_symm_apply ⟨w.val, w.property.2⟩)

private theorem horizontal_filter_eq_east (w : List Letter) (h : w.count xm = 0) :
    w.filter horizontalLetter = List.replicate (w.count xp) xp := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp_all [List.filter_cons, horizontalLetter, List.replicate_succ]

private theorem horizontal_filter_eq_west (w : List Letter) (h : w.count xp = 0) :
    w.filter horizontalLetter = List.replicate (w.count xm) xm := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    cases c <;> simp_all [List.filter_cons, horizontalLetter, List.replicate_succ]

private theorem first_east_split (w : List Letter) (h : (w.filter horizontalLetter).head? = some xp) :
    ∃ p t, w = p ++ xp :: t ∧ p.filter horizontalLetter = [] := by
  induction w with
  | nil => simp at h
  | cons c w ih =>
    cases c with
    | xp => exact ⟨[], w, rfl, rfl⟩
    | xm => simp [horizontalLetter] at h
    | yp =>
      obtain ⟨p, t, hp, hnil⟩ := ih (by simpa [horizontalLetter] using h)
      exact ⟨yp :: p, t, by simp [hp], by simp [horizontalLetter, hnil]⟩
    | ym =>
      obtain ⟨p, t, hp, hnil⟩ := ih (by simpa [horizontalLetter] using h)
      exact ⟨ym :: p, t, by simp [hp], by simp [horizontalLetter, hnil]⟩

theorem lowDefect_has_canonicalTapeWord (w : List Letter) (hx : x w = 0) (hy : y w = 0)
    (hi : 0 < w.count xp) (hδ : (w.count xp : ℤ) * w.count yp - area w < w.count yp) :
    ∃ u : CanonicalTapeWord (w.count xp), List.IsRotated w u.val := by
  obtain ⟨e, f, hr, hep, hem, hfp, hfm⟩ := lowDefect_cyclic_two_legs w hx hy hδ
  have hE := (horizontal_filter_eq_east e hem).trans (congrArg (List.replicate · xp) hep)
  have hW := (horizontal_filter_eq_west f hfp).trans (congrArg (List.replicate · xm) hfm)
  have hh : (e.filter horizontalLetter).head? = some xp := by
    rw [hE]
    simp [List.head?_replicate, hi.ne']
  obtain ⟨p, t, he, hp⟩ := first_east_split e hh
  let u := ((xp :: t) ++ f) ++ p
  have hrotate : List.IsRotated (e ++ f) u := by
    simpa only [u, he, List.append_assoc] using
      (List.isRotated_append (l := p) (l' := (xp :: t) ++ f))
  have htape : u.filter horizontalLetter = cornerTape (w.count xp) := by
    have he' : (xp :: t).filter horizontalLetter = List.replicate (w.count xp) xp := by
      simpa only [he, List.filter_append, hp, List.nil_append] using hE
    unfold u
    rw [List.filter_append, List.filter_append, he', hW, hp, List.append_nil]
    rfl
  exact ⟨⟨u, rfl, htape⟩, hr.trans hrotate⟩

@[simp] theorem cornerTape_length (i : ℕ) : (cornerTape i).length = 2 * i := by
  simp [cornerTape, two_mul]

private theorem cornerTape_get_east {i k : ℕ} (h : k < i) :
    (cornerTape i)[k]? = some xp := by
  rw [cornerTape, List.getElem?_append_left (by simpa using h), List.getElem?_replicate_of_lt h]

private theorem cornerTape_get_west {i k : ℕ} (h : i ≤ k) (hk : k < 2 * i) :
    (cornerTape i)[k]? = some xm := by
  rw [cornerTape, List.getElem?_append_right (by simpa using h), List.length_replicate,
    List.getElem?_replicate_of_lt (by omega)]

private theorem cornerTape_period_zero {i k : ℕ} (hk : k < 2 * i)
    (he : (cornerTape i).rotate k = cornerTape i) : k = 0 := by
  by_contra hn
  let j := i - min i k
  have hji : j < i := by dsimp [j]; omega
  have hidx : i ≤ j + k := by dsimp [j]; omega
  have hidx' : j + k < 2 * i := by dsimp [j]; omega
  have hslot := List.getElem?_rotate (l := cornerTape i) (n := k) (m := j) (by simpa using (show j < 2 * i by omega))
  rw [he, cornerTape_length, Nat.mod_eq_of_lt hidx', cornerTape_get_east hji,
    cornerTape_get_west hidx hidx'] at hslot
  cases hslot

private theorem filter_rotate_le {α : Type*} (p : α → Bool) (w : List α) {n : ℕ}
    (hn : n ≤ w.length) :
    (w.rotate n).filter p = (w.filter p).rotate ((w.take n).filter p).length := by
  rw [List.rotate_eq_drop_append_take hn, List.filter_append]
  have he : (w.take n).filter p ++ (w.drop n).filter p = w.filter p := by
    rw [← List.filter_append, List.take_append_drop]
  rw [← he]
  simp [List.rotate_eq_drop_append_take (by simp : ((w.take n).filter p).length ≤
    (((w.take n).filter p) ++ ((w.drop n).filter p)).length)]

private theorem filter_nonempty_of_east_head {w : List Letter} (h : w.head? = some xp) :
    0 < (w.filter horizontalLetter).length := by
  obtain ⟨v, rfl⟩ := List.head?_eq_some_iff.mp h
  simp [horizontalLetter]

/-- An in-range rotation from one canonical cut to another is the zero cut. -/
theorem canonicalTapeWord_cut_zero {i : ℕ} (w : CanonicalTapeWord i) {n : ℕ}
    (hn : n < w.val.length) (hhead : (w.val.rotate n).head? = some xp)
    (htape : (w.val.rotate n).filter horizontalLetter = cornerTape i) : n = 0 := by
  by_contra hn0
  let k := ((w.val.take n).filter horizontalLetter).length
  have hfold : (w.val.take n).filter horizontalLetter ++ (w.val.drop n).filter horizontalLetter =
      cornerTape i := by rw [← List.filter_append, List.take_append_drop, w.property.2]
  have hk' := congrArg List.length hfold
  rw [cornerTape_length, List.length_append] at hk'
  have hdrop : (w.val.drop n).head? = some xp := by
    rwa [List.head?_rotate hn, ← List.head?_drop] at hhead
  have hdpos := filter_nonempty_of_east_head hdrop
  have htake : (w.val.take n).head? = some xp := by
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp w.property.1
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    simp [hv]
  have htpos := filter_nonempty_of_east_head htake
  have hk : k < 2 * i := by dsimp [k]; omega
  have he : (cornerTape i).rotate k = cornerTape i := by
    calc
      _ = (w.val.rotate n).filter horizontalLetter := by
        rw [filter_rotate_le horizontalLetter w.val hn.le, w.property.2]
      _ = _ := htape
  exact (Nat.ne_of_gt htpos) (cornerTape_period_zero hk he)

theorem canonicalTapeWord_unique_rotation {i : ℕ} (w u : CanonicalTapeWord i)
    (h : List.IsRotated w.val u.val) : w = u := by
  obtain ⟨n, hn⟩ := h
  have hpos : 0 < w.val.length := by
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp w.property.1
    simp [hv]
  have hr : w.val.rotate (n % w.val.length) = u.val := (List.rotate_mod w.val n).trans hn
  have hz := canonicalTapeWord_cut_zero w (Nat.mod_lt _ hpos)
    (hr.symm ▸ u.property.1) (hr.symm ▸ u.property.2)
  apply Subtype.ext
  simpa [hz] using hr

theorem canonicalTapeWord_primitive {i : ℕ} (w : CanonicalTapeWord i) :
    Function.Injective fun n : Fin w.val.length => w.val.rotate n.val := by
  intro a b he
  apply Fin.ext
  change w.val.rotate a.val = w.val.rotate b.val at he
  have zeroPeriod (n : ℕ) (hr : w.val.rotate n = w.val) : n % w.val.length = 0 := by
    have hr' := (List.rotate_mod w.val n).trans hr
    exact canonicalTapeWord_cut_zero w (Nat.mod_lt _ (a.val.zero_le.trans_lt a.isLt))
      (hr'.symm ▸ w.property.1) (hr'.symm ▸ w.property.2)
  rcases le_total a.val b.val with h | h
  · have hr : (w.val.rotate a.val).rotate (b.val - a.val) = w.val.rotate a.val := by
      rw [List.rotate_rotate, show a.val + (b.val - a.val) = b.val by omega, ← he]
    have hh : w.val.rotate (b.val - a.val) = w.val := by
      apply List.rotate_injective a.val
      simpa only [List.rotate_rotate, Nat.add_comm] using hr
    have hz := zeroPeriod _ hh
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega
  · have hr : (w.val.rotate b.val).rotate (a.val - b.val) = w.val.rotate b.val := by
      rw [List.rotate_rotate, show b.val + (a.val - b.val) = a.val by omega, he]
    have hh : w.val.rotate (a.val - b.val) = w.val := by
      apply List.rotate_injective b.val
      simpa only [List.rotate_rotate, Nat.add_comm] using hr
    have hz := zeroPeriod _ hh
    rw [Nat.mod_eq_of_lt (by omega)] at hz
    omega

/-- Re-rooting is a cut of the same closed integer path, so preserves
signed area as well as the homogeneous displacements. -/
theorem closed_rotation_preserves_coordinates {w u : List Letter} (h : List.IsRotated w u)
    (hx : x w = 0) (hy : y w = 0) :
    x u = 0 ∧ y u = 0 ∧ area u = area w := by
  obtain ⟨n, hn, rfl⟩ := List.isRotated_iff_mod.mp h
  let a := w.take n
  let b := w.drop n
  have hab : a ++ b = w := List.take_append_drop ..
  have hba : w.rotate n = b ++ a := List.rotate_eq_drop_append_take hn
  rw [← hab, x_append] at hx
  rw [← hab, y_append] at hy
  have hxb : x b = -x a := by omega
  have hyb : y b = -y a := by omega
  rw [hba, ← hab, x_append, y_append, area_append, area_append]
  refine ⟨by omega, by omega, ?_⟩
  rw [hxb, hyb]
  ring

/-- The actual low-defect cycle has exactly one canonical word, and
therefore exactly one literal rooted gap array. -/
theorem lowDefect_has_unique_rooted_gaps (w : List Letter) (hx : x w = 0) (hy : y w = 0)
    (hi : 0 < w.count xp) (hδ : (w.count xp : ℤ) * w.count yp - area w < w.count yp) :
    ∃! G : RootedVerticalGaps (w.count xp),
      let u := (rootedVerticalGapsEquivTapeWords _ hi G).val
      List.IsRotated w u ∧ x u = 0 ∧ y u = 0 ∧ area u = area w := by
  let E := rootedVerticalGapsEquivTapeWords (w.count xp) hi
  obtain ⟨u, hu⟩ := lowDefect_has_canonicalTapeWord w hx hy hi hδ
  have hge := closed_rotation_preserves_coordinates hu hx hy
  refine ⟨E.symm u, ?_, ?_⟩
  · change List.IsRotated w (E (E.symm u)).val ∧
      x (E (E.symm u)).val = 0 ∧ y (E (E.symm u)).val = 0 ∧ area (E (E.symm u)).val = area w
    rw [E.apply_symm_apply]
    exact ⟨hu, hge⟩
  · intro G hg
    change List.IsRotated w (E G).val ∧ _ at hg
    apply E.injective
    rw [E.apply_symm_apply]
    exact canonicalTapeWord_unique_rotation (E G) u (hg.1.symm.trans hu)

/-- On the canonical tape the primitive-cycle premise of the general
suffix interface is discharged by the proved root uniqueness. -/
noncomputable def canonicalTapeSuffixEquiv {i : ℕ} (w : CanonicalTapeWord i) (η : List Letter) :
    {n : Fin w.val.length // η <:+ w.val.rotate n.val} ≃
      {u : List Letter // List.IsRotated w.val u ∧ η <:+ u} :=
  markedCycleSuffixEquiv w.val η (by
    obtain ⟨v, hv⟩ := List.head?_eq_some_iff.mp w.property.1
    simp [hv]) (canonicalTapeWord_primitive w)

section Regression

-- An interior empty slot stays empty; the left-boundary S is the last gap.
example :
    fillVerticalGaps (cornerTape 2) [[], [ym], [yp, yp], [], [ym]] =
      [xp, ym, xp, yp, yp, xm, xm, ym] := rfl

example :
    ([xp, ym, xp, yp, yp, xm, xm, ym] : List Letter).splitOnP horizontalLetter =
      [[], [ym], [yp, yp], [], [ym]] := rfl

end Regression

end QMSG.Heisenberg
