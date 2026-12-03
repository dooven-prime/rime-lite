import QMSG.LiteralOffsetEquivalence

/-! Literal, marked occurrences of a west run followed by a south run.
The window is indexed by the abscissa of its last west step. -/

namespace QMSG.Heisenberg

open Letter

def westSouthSuffix (a b : ℕ) : List Letter := List.replicate a xm ++ List.replicate b ym

def WestSouthWindow {i : ℕ} (G : RootedVerticalGaps i) (a b x : ℕ) : Prop :=
  x + a ≤ i ∧
  (∀ k, 2 * i - (x + a) < k → k < 2 * i - x → G.val.val[k]? = some []) ∧
  List.replicate b ym <+: G.val.val[2 * i - x]?.getD []

def LinearSuffixCut (w η : List Letter) :=
  {k : ℕ // 0 < k ∧ k ≤ w.length ∧ η <:+ w.take k}

private theorem suffix_rotate_iff_take {w η : List Letter} {c : Letter} {k : ℕ}
    (hc : w.head? = some c) (havoid : c ∉ η) (hk : 0 < k) (hl : k ≤ w.length) :
    η <:+ w.rotate k ↔ η <:+ w.take k := by
  rw [List.rotate_eq_drop_append_take hl]
  refine ⟨fun hs => ?_, fun hs => List.suffix_append_of_suffix hs⟩
  by_contra! hn
  have ht : w.take k <:+ (w.drop k ++ w.take k) := List.suffix_append _ _
  have hsub : w.take k <:+ η := (List.suffix_or_suffix_of_suffix hs ht).resolve_left hn
  apply havoid
  apply hsub.sublist.subset
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hc
  cases k with
  | zero => omega
  | succ k => simp

/-- The root cut is represented linearly by the end of the whole word.
All other rotations end at their in-range prefix length. -/
def linearSuffixCutEquivRotation (w η : List Letter) (c : Letter)
    (hc : w.head? = some c) (havoid : c ∉ η) :
    LinearSuffixCut w η ≃ {n : Fin w.length // η <:+ w.rotate n.val} := by
  have hpos : 0 < w.length := by
    obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp hc
    simp
  exact
    { toFun := fun k => ⟨⟨k.val % w.length, Nat.mod_lt _ hpos⟩,
        (List.rotate_mod w k.val).symm ▸
          (suffix_rotate_iff_take hc havoid k.property.1 k.property.2.1).2 k.property.2.2⟩
      invFun := fun n =>
        if hz : n.val.val = 0 then
          ⟨w.length, hpos, le_rfl, by simpa [hz] using n.property⟩
        else
          ⟨n.val.val, Nat.pos_of_ne_zero hz, n.val.isLt.le,
            (suffix_rotate_iff_take hc havoid (Nat.pos_of_ne_zero hz) n.val.isLt.le).1 n.property⟩
      left_inv := by
        intro k
        apply Subtype.ext
        rcases k.property.2.1.lt_or_eq with h | h
        · simp [Nat.mod_eq_of_lt h, k.property.1.ne']
        · simp [h]
      right_inv := by
        intro n
        apply Subtype.ext
        apply Fin.ext
        by_cases hz : n.val.val = 0
        · simp [hz]
        · simp [hz, Nat.mod_eq_of_lt n.val.isLt] }

private theorem split_length (s : List Letter) :
    (s.splitOnP horizontalLetter).length = (s.filter horizontalLetter).length + 1 := by
  induction s with
  | nil => simp [List.splitOnP_nil]
  | cons c s ih =>
    rw [List.splitOnP_cons_eq_if_modifyHead, List.filter_cons]
    by_cases hc : horizontalLetter c = true <;> simp [hc, ih]

private theorem exists_horizontal_at (s : List Letter) (k : ℕ)
    (hk : k < (s.filter horizontalLetter).length) :
    ∃ u c v, s = u ++ c :: v ∧ horizontalLetter c = true ∧
      (u.filter horizontalLetter).length = k := by
  induction s generalizing k with
  | nil => simp at hk
  | cons c s ih =>
    by_cases hc : horizontalLetter c = true
    · cases k with
      | zero => exact ⟨[], c, s, rfl, hc, rfl⟩
      | succ k =>
        obtain ⟨u, d, v, h, hd, hu⟩ := ih k (by simpa [hc] using hk)
        exact ⟨c :: u, d, v, congrArg (List.cons c) h, hd, by simp [hc, hu]⟩
    · obtain ⟨u, d, v, h, hd, hu⟩ := ih k (by simpa [hc] using hk)
      exact ⟨c :: u, d, v, congrArg (List.cons c) h, hd, by simp [hc, hu]⟩

private theorem horizontal_prefix_unique (u v s t : List Letter) (c d : Letter)
    (hc : horizontalLetter c = true) (hd : horizontalLetter d = true)
    (h : u ++ c :: s = v ++ d :: t)
    (hk : (u.filter horizontalLetter).length = (v.filter horizontalLetter).length) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons f v =>
      have hf : c = f := (List.cons.inj h).1
      simp [← hf, hc] at hk
  | cons e u ih =>
    cases v with
    | nil =>
      have hf : e = d := (List.cons.inj h).1
      simp [hf, hd] at hk
    | cons f v =>
      obtain ⟨rfl, hr⟩ := List.cons.inj h
      have hv : (u.filter horizontalLetter).length = (v.filter horizontalLetter).length := by
        by_cases he : horizontalLetter e = true <;> simpa [he] using hk
      rw [ih v hr hv]

private theorem south_prefix_iff_first_slot (s : List Letter) (b : ℕ) :
    List.replicate b ym <+: s ↔
      List.replicate b ym <+: (s.splitOnP horizontalLetter)[0]?.getD [] := by
  induction b generalizing s with
  | zero => simp
  | succ b ih =>
    cases s with
    | nil => simp [List.splitOnP_nil, List.replicate_succ]
    | cons c s =>
      obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil
        (List.splitOnP_ne_nil (p := horizontalLetter) (xs := s))
      cases c <;>
        simp [List.splitOnP_cons_eq_if_modifyHead, horizontalLetter, hg, List.replicate_succ,
          show (List.replicate b ym <+: s) ↔ (List.replicate b ym <+: g) by simpa [hg] using ih s]

private theorem westSouth_prefix_iff (s : List Letter) (n b : ℕ)
    (h : List.replicate n xm <+: s.filter horizontalLetter) :
    westSouthSuffix n b <+: s ↔
      (∀ k < n, (s.splitOnP horizontalLetter)[k]? = some []) ∧
        List.replicate b ym <+: (s.splitOnP horizontalLetter)[n]?.getD [] := by
  induction n generalizing s with
  | zero => simpa [westSouthSuffix] using south_prefix_iff_first_slot s b
  | succ n ih =>
    cases s with
    | nil => simp [List.replicate_succ] at h
    | cons c s =>
      by_cases hc : horizontalLetter c = true
      · have h' : c = xm ∧ List.replicate n xm <+: s.filter horizontalLetter := by
          simpa [hc, List.replicate_succ, eq_comm] using h
        obtain ⟨rfl, h'⟩ := h'
        have he (k : ℕ) :
            ((xm :: s).splitOnP horizontalLetter)[k + 1]? =
              (s.splitOnP horizontalLetter)[k]? := by
          simp [List.splitOnP_cons_eq_if_modifyHead, horizontalLetter]
        rw [show westSouthSuffix (n + 1) b = xm :: westSouthSuffix n b by
          simp [westSouthSuffix, List.replicate_succ], List.cons_prefix_cons, ih s h', he]
        simp only [true_and]
        constructor
        · rintro ⟨hempty, hb⟩
          refine ⟨fun k hk => ?_, hb⟩
          cases k with
          | zero => simp [List.splitOnP_cons_eq_if_modifyHead, horizontalLetter]
          | succ k => exact (he k).trans (hempty k (by omega))
        · rintro ⟨hempty, hb⟩
          exact ⟨fun k hk => (he k).symm.trans (hempty (k + 1) (by omega)), hb⟩
      · obtain ⟨g, gs, hg⟩ := List.exists_cons_of_ne_nil
          (List.splitOnP_ne_nil (p := horizontalLetter) (xs := s))
        have hne : xm ≠ c := by rintro rfl; contradiction
        have hm : ((c :: s).splitOnP horizontalLetter)[0]? = some (c :: g) := by
          simp [List.splitOnP_cons_eq_if_modifyHead, hc, hg]
        constructor
        · intro hf
          exact (hne (List.cons_prefix_cons.mp (by simpa [westSouthSuffix, List.replicate_succ]
            using hf)).1).elim
        · rintro ⟨hempty, _⟩
          have hx := hempty 0 (Nat.zero_lt_succ n)
          simp [hm] at hx

def rootedCornerWord {i : ℕ} (G : RootedVerticalGaps i) : List Letter :=
  fillVerticalGaps (cornerTape i) G.val.val

private theorem rootedCornerWord_spec {i : ℕ} (G : RootedVerticalGaps i) :
    (rootedCornerWord G).filter horizontalLetter = cornerTape i ∧
      (rootedCornerWord G).splitOnP horizontalLetter = G.val.val :=
  fillVerticalGaps_roundtrip horizontalLetter (cornerTape i) G.val (cornerTape_is_horizontal i)

private theorem rooted_horizontal_at {i : ℕ} (G : RootedVerticalGaps i)
    {u v : List Letter} {c : Letter} (hc : horizontalLetter c = true)
    (h : rootedCornerWord G = u ++ c :: v) :
    (cornerTape i)[(u.filter horizontalLetter).length]? = some c := by
  have hf := congrArg (List.filter horizontalLetter) h
  rw [(rootedCornerWord_spec G).1, List.filter_append, List.filter_cons, if_pos hc] at hf
  rw [hf, List.getElem?_append_right (by rfl), Nat.sub_self]
  rfl

private theorem cornerTape_east_at {i k : ℕ} (hk : k < i) :
    (cornerTape i)[k]? = some xp := by
  rw [cornerTape, List.getElem?_append_left (by simpa using hk), List.getElem?_replicate_of_lt hk]

private theorem cornerTape_west_at {i k : ℕ} (hl : i ≤ k) (hk : k < 2 * i) :
    (cornerTape i)[k]? = some xm := by
  rw [cornerTape, List.getElem?_append_right (by simpa using hl), List.length_replicate,
    List.getElem?_replicate_of_lt (by omega)]

private theorem window_iff_west_tail {i n b : ℕ} (G : RootedVerticalGaps i)
    {u v : List Letter} (h : rootedCornerWord G = u ++ xm :: v)
    (k : ℕ) (hk : (u.filter horizontalLetter).length = k)
    (hki : i ≤ k) (hkn : k + (n + 1) ≤ 2 * i) :
    WestSouthWindow G (n + 1) b (2 * i - (k + (n + 1))) ↔
      westSouthSuffix n b <+: v := by
  have hf := congrArg (List.filter horizontalLetter) h
  rw [(rootedCornerWord_spec G).1, List.filter_append, List.filter_cons,
    if_pos (show horizontalLetter xm = true from rfl)] at hf
  have hv : v.filter horizontalLetter = List.replicate (2 * i - (k + 1)) xm := by
    have hd := congrArg (List.drop (k + 1)) hf
    have hlen : ((u.filter horizontalLetter) ++ [xm]).length = k + 1 := by simp [hk]
    have hright : (u.filter horizontalLetter) ++ xm :: v.filter horizontalLetter =
        ((u.filter horizontalLetter) ++ [xm]) ++ v.filter horizontalLetter := by simp
    rw [hright, ← hlen, List.drop_append_length] at hd
    rw [hlen, cornerTape, List.drop_append, List.length_replicate,
      List.drop_replicate, List.drop_replicate] at hd
    have he : i - (k + 1) = 0 := by omega
    have hw : i - (k + 1 - i) = 2 * i - (k + 1) := by omega
    simpa [he, hw] using hd.symm
  have hwp : List.replicate n xm <+: v.filter horizontalLetter := by
    rw [hv, List.prefix_replicate_iff]
    simp only [List.length_replicate]
    exact ⟨by omega, trivial⟩
  have hs := congrArg (List.splitOnP horizontalLetter) h
  rw [(rootedCornerWord_spec G).2, List.splitOnP_append_cons u v
    (show horizontalLetter xm = true from rfl)] at hs
  have hslots (l : ℕ) : G.val.val[k + 1 + l]? = (v.splitOnP horizontalLetter)[l]? := by
    rw [hs, List.getElem?_append_right (by rw [split_length, hk]; omega), split_length, hk,
      show k + 1 + l - (k + 1) = l by omega]
  rw [westSouth_prefix_iff _ _ _ hwp]
  unfold WestSouthWindow
  rw [show 2 * i - (2 * i - (k + (n + 1)) + (n + 1)) = k by omega,
    show 2 * i - (2 * i - (k + (n + 1))) = k + 1 + n by omega, hslots]
  refine ⟨fun ⟨_, he, hb⟩ => ⟨?_, hb⟩, fun ⟨he, hb⟩ => ⟨by omega, ?_, hb⟩⟩
  · intro l hl
    rw [← hslots]
    exact he (k + 1 + l) (by omega) (by omega)
  · intro l hstart hend
    have hl : l = k + 1 + (l - (k + 1)) := by omega
    conv_lhs => rw [hl, hslots]
    exact he (l - (k + 1)) (by omega)

private theorem cut_factor {w η : List Letter} (K : LinearSuffixCut w η) :
    ∃ u v, w = u ++ η ++ v ∧ K.val = u.length + η.length := by
  obtain ⟨u, hu⟩ := K.property.2.2
  refine ⟨u, w.drop K.val, ?_, ?_⟩
  · rw [hu, List.take_append_drop]
  · have hl := congrArg List.length hu
    simpa [Nat.min_eq_left K.property.2.1] using hl.symm

private theorem cut_of_factor {w η u v : List Letter}
    (h : w = u ++ η ++ v) (hη : 0 < η.length) :
    ∃ K : LinearSuffixCut w η, K.val = u.length + η.length := by
  refine ⟨⟨u.length + η.length, by omega, ?_, ?_⟩, rfl⟩
  · rw [h, List.length_append, List.length_append]
    omega
  · rw [h, ← List.length_append, List.take_left]
    exact List.suffix_append _ _

private def cutStart {w : List Letter} (a b : ℕ) (K : LinearSuffixCut w (westSouthSuffix a b)) : ℕ :=
  ((w.take (K.val - (a + b))).filter horizontalLetter).length

private theorem cutStart_of_factor {w u v : List Letter} {a b : ℕ}
    (K : LinearSuffixCut w (westSouthSuffix a b))
    (h : w = u ++ westSouthSuffix a b ++ v) (hK : K.val = u.length + (a + b)) :
    cutStart a b K = (u.filter horizontalLetter).length := by
  unfold cutStart
  rw [hK, Nat.add_sub_cancel, h, List.append_assoc, List.take_left]

private theorem westSouth_factor (u v : List Letter) (n b : ℕ) :
    u ++ westSouthSuffix (n + 1) b ++ v =
      u ++ xm :: (westSouthSuffix n b ++ v) := by
  simp only [westSouthSuffix, List.replicate_succ, List.cons_append, List.append_assoc]

private theorem west_cut_spec {i n b : ℕ} (G : RootedVerticalGaps i)
    (K : LinearSuffixCut (rootedCornerWord G) (westSouthSuffix (n + 1) b)) :
    i ≤ cutStart (n + 1) b K ∧ cutStart (n + 1) b K + (n + 1) ≤ 2 * i ∧
      WestSouthWindow G (n + 1) b (2 * i - (cutStart (n + 1) b K + (n + 1))) := by
  obtain ⟨u, v, he, hK⟩ := cut_factor K
  have hlen : (westSouthSuffix (n + 1) b).length = n + 1 + b := by simp [westSouthSuffix]
  rw [hlen] at hK
  rw [cutStart_of_factor K he hK]
  let k := (u.filter horizontalLetter).length
  have hs : rootedCornerWord G = u ++ xm :: (westSouthSuffix n b ++ v) := by
    exact he.trans (westSouth_factor u v n b)
  have hki : i ≤ k := by
    by_contra! hl
    have hxm := rooted_horizontal_at G (show horizontalLetter xm = true from rfl) hs
    rw [cornerTape_east_at (show (u.filter horizontalLetter).length < i from hl)] at hxm
    contradiction
  have hkn : k + (n + 1) ≤ 2 * i := by
    have hf := congrArg (fun l : List Letter => (l.filter horizontalLetter).length) he
    simp [rootedCornerWord_spec, westSouthSuffix, List.filter_append, List.filter_replicate,
      horizontalLetter] at hf
    change k + (n + 1) ≤ 2 * i
    omega
  exact ⟨hki, hkn, (window_iff_west_tail G hs k rfl hki hkn).2 (List.prefix_append _ _)⟩

noncomputable def linearWestSouthCutEquivWindows {i : ℕ} (G : RootedVerticalGaps i)
    (a b : ℕ) (ha : 0 < a) :
    LinearSuffixCut (rootedCornerWord G) (westSouthSuffix a b) ≃
      {x : ℕ // WestSouthWindow G a b x} := by
  cases a
  · omega
  rename_i n
  refine Equiv.ofBijective
    (fun K => ⟨2 * i - (cutStart (n + 1) b K + (n + 1)), (west_cut_spec G K).2.2⟩)
    ⟨?_, ?_⟩
  · intro K J h
    have hval := congrArg Subtype.val h
    have hK := (west_cut_spec G K).2.1
    have hJ := (west_cut_spec G J).2.1
    have hstart : cutStart (n + 1) b K = cutStart (n + 1) b J := by
      change 2 * i - (cutStart (n + 1) b K + (n + 1)) =
        2 * i - (cutStart (n + 1) b J + (n + 1)) at hval
      omega
    obtain ⟨u, v, hu, hk⟩ := cut_factor K
    obtain ⟨u', v', hu', hj⟩ := cut_factor J
    have hlen : (westSouthSuffix (n + 1) b).length = n + 1 + b := by simp [westSouthSuffix]
    rw [hlen] at hk hj
    rw [cutStart_of_factor K hu hk, cutStart_of_factor J hu' hj] at hstart
    have he : u ++ xm :: (westSouthSuffix n b ++ v) =
        u' ++ xm :: (westSouthSuffix n b ++ v') := by
      rw [← westSouth_factor, ← westSouth_factor, ← hu, ← hu']
    have heq := horizontal_prefix_unique u u' _ _ xm xm rfl rfl he hstart
    exact Subtype.ext (by rw [hk, hj, heq])
  · intro X
    obtain ⟨x, hx⟩ := X
    let k := 2 * i - (x + (n + 1))
    have hxi := hx.1
    have hklt : k < ((rootedCornerWord G).filter horizontalLetter).length := by
      rw [(rootedCornerWord_spec G).1, cornerTape_length]
      dsimp [k]
      omega
    have hki : i ≤ k := by dsimp [k]; omega
    have hkn : k + (n + 1) ≤ 2 * i := by dsimp [k]; omega
    obtain ⟨u, c, v, hu, hc, hk⟩ := exists_horizontal_at _ k hklt
    have hat := rooted_horizontal_at G hc hu
    rw [hk, cornerTape_west_at hki (by simpa [(rootedCornerWord_spec G).1] using hklt)] at hat
    obtain rfl := Option.some.inj hat
    have hxx : 2 * i - (k + (n + 1)) = x := by dsimp [k]; omega
    have hp := (window_iff_west_tail G hu k hk hki hkn).1 (hxx.symm ▸ hx)
    obtain ⟨t, ht⟩ := hp
    have hfact : rootedCornerWord G = u ++ westSouthSuffix (n + 1) b ++ t := by
      rw [westSouth_factor, ht, hu]
    have hlen : (westSouthSuffix (n + 1) b).length = n + 1 + b := by simp [westSouthSuffix]
    obtain ⟨K, hK⟩ := cut_of_factor hfact (by rw [hlen]; omega)
    rw [hlen] at hK
    apply Exists.intro K
    apply Subtype.ext
    change 2 * i - (cutStart (n + 1) b K + (n + 1)) = x
    rw [cutStart_of_factor K hfact hK, hk, hxx]

/-- Occurrence positions, not just distinct suffix strings, are in bijection
with westward windows. Strict low defect is not needed for this literal step. -/
noncomputable def westSouthRotationCutsEquivWindows {i : ℕ} (G : RootedVerticalGaps i)
    (hi : 0 < i) (a b : ℕ) (ha : 0 < a) :
    {n : Fin (rootedCornerWord G).length //
      westSouthSuffix a b <:+ (rootedCornerWord G).rotate n.val} ≃
      {x : ℕ // WestSouthWindow G a b x} := by
  have hhead : (rootedCornerWord G).head? = some xp :=
    ((rootedVerticalGapsEquivTapeWords i hi) G).property.1
  exact (linearSuffixCutEquivRotation _ _ xp hhead (by simp [westSouthSuffix])).symm.trans
    (linearWestSouthCutEquivWindows G a b ha)

def WestSouthOffsetWindow {i δ : ℕ} (F : CornerSlots i δ) (j a b x : ℕ) : Prop :=
  x + a ≤ i ∧
  (∀ r, x < r → r < x + a → F.val .westNorth (i - r) = 0 ∧ F.val .westSouth r = 0) ∧
  (if x = 0 then b + interiorSouth i F.val ≤ j else b ≤ F.val .westSouth x)

theorem westSouthWindow_iff_offsets {i j δ a b x : ℕ} (hi : δ < i) (hj : δ < j)
    (G : AdmissibleLiteralCorners i j δ) (ha : 0 < a) :
    WestSouthWindow G.val a b x ↔ WestSouthOffsetWindow (literalCornerOffsets hi G) j a b x := by
  let F := literalCornerOffsets hi G
  unfold WestSouthWindow WestSouthOffsetWindow
  apply and_congr_right
  intro hbound
  have gapEmpty (r : ℕ) (hr : 0 < r) (hri : r < i) :
      G.val.val.val[2 * i - r]? = some [] ↔
        F.val .westNorth (i - r) = 0 ∧ F.val .westSouth r = 0 := by
    rw [westInterior_gap_eq_offsets hi hj G hr hri]
    simp [F]
  apply and_congr
  · constructor
    · intro he r hr hri
      exact (gapEmpty r (by omega) (by omega)).1 (he (2 * i - r) (by omega) (by omega))
    · intro he k hk hki
      have hh := (gapEmpty (2 * i - k) (by omega) (by omega)).2
        (he (2 * i - k) (by omega) (by omega))
      rwa [show 2 * i - (2 * i - k) = k by omega] at hh
  · by_cases hx : x = 0
    · subst x
      simpa only [Nat.sub_zero, if_true] using terminal_south_prefix_iff_offset_capacity hi hj G b
    · have hxp : 0 < x := Nat.pos_of_ne_zero hx
      have hxi : x < i := by omega
      rw [if_neg hx, westInterior_gap_eq_offsets hi hj G hxp hxi, Option.getD_some]
      change List.replicate b ym <+:
        (List.replicate (F.val .westNorth (i - x)) yp ++ List.replicate (F.val .westSouth x) ym) ↔
          b ≤ F.val .westSouth x
      rcases cornerSlots_complementary_offsets_disjoint F hi
        (show CornerColour.westNorth ≠ .westSouth from by decide)
        (show (i - x) + x = i by omega) with hn | hs
      · simp [hn, List.prefix_replicate_iff]
      · rw [hs]
        cases b with
        | zero => simp
        | succ b =>
          cases hN : F.val .westNorth (i - x) with
          | zero => simp [List.replicate_succ]
          | succ c => simp [List.replicate_succ]

/-- A marked cyclic cut is recovered uniquely from its abscissa, with
the window and capacity conditions stated entirely on offset counts. -/
noncomputable def westSouthRotationCutsEquivOffsetWindows {i j δ : ℕ}
    (hi : δ < i) (hj : δ < j) (G : AdmissibleLiteralCorners i j δ)
    (a b : ℕ) (ha : 0 < a) :
    {n : Fin (rootedCornerWord G.val).length //
      westSouthSuffix a b <:+ (rootedCornerWord G.val).rotate n.val} ≃
      {x : ℕ // WestSouthOffsetWindow (literalCornerOffsets hi G) j a b x} :=
  (westSouthRotationCutsEquivWindows G.val (by omega) a b ha).trans
    (Equiv.subtypeEquivRight (fun _ => westSouthWindow_iff_offsets hi hj G ha))

/-- The input still records the literal rotated word. Primitivity of
the canonical cycle rules out identifying two different marked cuts. -/
noncomputable def westSouthRotatedWordsEquivOffsetWindows {i j δ : ℕ}
    (hi : δ < i) (hj : δ < j) (G : AdmissibleLiteralCorners i j δ)
    (a b : ℕ) (ha : 0 < a) :
    {u : List Letter // List.IsRotated (rootedCornerWord G.val) u ∧ westSouthSuffix a b <:+ u} ≃
      {x : ℕ // WestSouthOffsetWindow (literalCornerOffsets hi G) j a b x} :=
  (canonicalTapeSuffixEquiv ((rootedVerticalGapsEquivTapeWords i (by omega)) G.val)
      (westSouthSuffix a b)).symm.trans
    (westSouthRotationCutsEquivOffsetWindows hi hj G a b ha)

/-- The full fixed-stratum input for coefficient counting, with one
chosen literal rotation per canonical cycle and valid window. -/
noncomputable def westSouthStratumEquivOffsetWindows {i j δ : ℕ}
    (hi : δ < i) (hj : δ < j) (a b : ℕ) (ha : 0 < a) :
    (Σ G : AdmissibleLiteralCorners i j δ,
      {u : List Letter // List.IsRotated (rootedCornerWord G.val) u ∧ westSouthSuffix a b <:+ u}) ≃
    (Σ F : CornerSlots i δ, {x : ℕ // WestSouthOffsetWindow F j a b x}) :=
  Equiv.sigmaCongr (admissibleLiteralCornersEquivOffsets hi hj)
    (fun G => westSouthRotatedWordsEquivOffsetWindows hi hj G a b ha)

end QMSG.Heisenberg
