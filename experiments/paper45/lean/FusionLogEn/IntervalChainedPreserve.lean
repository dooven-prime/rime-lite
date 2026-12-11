import FusionLogEn.IntervalGeometry

/-! # `IntervalChained` preserved by `fusionPlacement` -/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR
open Finset

variable {n : ℕ} [NeZero n]

private theorem zmod_coe_ne_zero {k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k : ZMod n) ≠ 0 := by
  intro hz
  have := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_zero] at this
  omega

private theorem zmod_coe_ne_one {k : ℕ} (hk : k ≠ 1) (hkn : k < n) (hn : 2 ≤ n) :
    (k : ZMod n) ≠ 1 := by
  intro hz
  have : Fact (1 < n) := ⟨by omega⟩
  have := congrArg ZMod.val hz
  rw [ZMod.val_natCast_of_lt hkn, ZMod.val_one n] at this
  exact hk this

/-- Real fusion restores full `IntervalChained`. -/
theorem IntervalChained.fusion (hn : 2 ≤ n) {s : Placement n (Finset (ZMod n))}
    (h : IntervalChained s) {U V : Finset (ZMod n)}
    (hU : s 0 = some U) (hV : s 1 = some V) :
    IntervalChained (fusionPlacement s) := by
  obtain ⟨a, kU, kV, hkU0, hkUn, hkV0, hsum, rfl, rfl⟩ :=
    h.chained 0 U V 1 (by omega) (by omega) hU (by simpa using hV)
      (fun _ _ hik => by omega)
  have hunion := cyclicInterval_union a kU kV
  have hf0 : fusionPlacement s 0 = some (cyclicInterval a (kU + kV)) := by
    simpa [hunion] using fusionPlacement_both s hU hV
  have hf1 := fusionPlacement_port1_none hn s
  refine ⟨(h.toCyclicAdjacent hn).fusion_cyclic hn hU hV, ?_,
    h.fusion_disjoint hn hU hV⟩
  intro q X Y k hk0 hkn hX hY hholes
  have off : ∀ z : ZMod n, z ≠ 0 → z ≠ 1 → fusionPlacement s z = s z :=
    fun z hz0 hz1 => fusionPlacement_preserves_off_ports s z hz0 hz1
  by_cases hsq : q = 0
  · subst hsq
    have hXeq : X = cyclicInterval a (kU + kV) :=
      Option.some.inj (hX.symm.trans hf0)
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      subst this; simp [hf1] at hY
    have hz0 := zmod_coe_ne_zero hk0 hkn
    have hz1 := zmod_coe_ne_one (by omega) hkn hn
    have hYfp : fusionPlacement s (k : ZMod n) = some Y := by
      simpa using hY
    have hYold : s (k : ZMod n) = some Y := by rwa [off _ hz0 hz1] at hYfp
    have hdist : (1 : ZMod n) + ((k - 1 : ℕ) : ZMod n) = (k : ZMod n) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      push_cast; ring
    have hholesV : ∀ i, 1 ≤ i → i < k - 1 →
        s ((1 : ZMod n) + (i : ZMod n)) = none := by
      intro i hi hik
      have hempty : fusionPlacement s ((i + 1 : ℕ) : ZMod n) = none := by
        simpa using hholes (i + 1) (by omega) (by omega)
      have hidx : ((i + 1 : ℕ) : ZMod n) = (1 : ZMod n) + (i : ZMod n) := by
        push_cast; ring
      rw [hidx] at hempty
      have hi1n : i + 1 < n := by omega
      have hne0 : (1 : ZMod n) + (i : ZMod n) ≠ 0 := by
        intro hz
        have : Fact (1 < n) := ⟨by omega⟩
        have hval := congrArg ZMod.val hz
        have hform : ((1 : ZMod n) + (i : ZMod n)).val = 1 + i := by
          rw [ZMod.val_add, ZMod.val_one n, ZMod.val_natCast_of_lt (by omega : i < n)]
          exact Nat.mod_eq_of_lt (by omega : 1 + i < n)
        rw [hform, ZMod.val_zero] at hval
        omega
      have hne1 : (1 : ZMod n) + (i : ZMod n) ≠ 1 := by
        intro hz
        have : (i : ZMod n) = 0 :=
          add_left_cancel (a := (1 : ZMod n)) (by simpa using hz)
        have hival := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by omega : i < n), ZMod.val_zero] at hival
        omega
      rwa [off _ hne0 hne1] at hempty
    obtain ⟨a2, kV', kY, hkV0', hkVn', hkY0, hsum2, hVeq, hYeq⟩ :=
      h.chained 1 (cyclicInterval (a + (kU : ZMod n)) kV) Y (k - 1)
        (by omega) (by omega) hV (by simpa [hdist] using hYold) hholesV
    have hkVeq : kV = kV' :=
      cyclicInterval_eq_card (by omega) (Nat.le_of_lt hkVn') hVeq
    subst hkVeq
    have ha2 : a + (kU : ZMod n) = a2 :=
      cyclicInterval_start_unique hkV0 hkVn' hVeq
    subst ha2
    have hdY : Disjoint (cyclicInterval a (kU + kV)) Y :=
      h.fusion_disjoint hn hU hV 0 (k : ZMod n)
        (cyclicInterval a (kU + kV)) Y (Ne.symm hz0) hf0 hYfp
    obtain ⟨aY, kY', hkY0', hkYn', hYcic⟩ := h.cyclic (k : ZMod n) Y hYold
    have hkYeq : kY = kY' := by
      have : cyclicInterval (a + (kU : ZMod n) + (kV : ZMod n)) kY =
          cyclicInterval aY kY' := by
        rw [← hYeq, hYcic]
      exact cyclicInterval_eq_card (by omega) hkYn' this
    have hsumY : kU + kV + kY ≤ n := by
      have hcu :
          (cyclicInterval a (kU + kV) ∪ Y).card = kU + kV + kY := by
        rw [Finset.card_union_of_disjoint hdY, cyclicInterval_card a hsum, hkYeq,
          hYcic, cyclicInterval_card aY hkYn']
      have := Finset.card_le_univ (cyclicInterval a (kU + kV) ∪ Y)
      rwa [hcu, ZMod.card n] at this
    have hmerge_lt : kU + kV < n := by omega
    refine ⟨a, kU + kV, kY, by omega, hmerge_lt, hkY0, hsumY, hXeq, ?_⟩
    convert hYeq using 2
    simp [Nat.cast_add, add_assoc]
  · by_cases he0 : q + (k : ZMod n) = 0
    · have hf0' : fusionPlacement s (q + (k : ZMod n)) =
          some (cyclicInterval a (kU + kV)) := by rwa [he0]
      have hYeq : Y = cyclicInterval a (kU + kV) :=
        Option.some.inj (hY.symm.trans hf0')
      have hq1 : q ≠ 1 := by intro hq1; subst q; simp [hf1] at hX
      have hXold : s q = some X := by rwa [off q hsq hq1] at hX
      have hUat : s (q + (k : ZMod n)) = some (cyclicInterval a kU) := by
        simpa [he0] using hU
      have hholesold : ∀ i, 1 ≤ i → i < k →
          s (q + (i : ZMod n)) = none := by
        intro i hi hik
        have hempty := hholes i hi hik
        have hne0 : q + (i : ZMod n) ≠ 0 := by
          intro hz
          have heq : (i : ZMod n) = (k : ZMod n) :=
            add_left_cancel (hz.trans he0.symm)
          have := congrArg ZMod.val heq
          rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hkn]
            at this
          omega
        have hne1 : q + (i : ZMod n) ≠ 1 := by
          intro hz
          have hsumz : (1 : ZMod n) + ((k - i : ℕ) : ZMod n) = 0 := by
            calc (1 : ZMod n) + ↑(k - i)
                = (q + ↑i) + ↑(k - i) := by rw [hz]
              _ = q + (↑i + ↑(k - i)) := by ring
              _ = q + ↑(i + (k - i)) := by congr 1; rw [← Nat.cast_add]
              _ = q + ↑k := by simp [Nat.add_sub_of_le (Nat.le_of_lt hik)]
              _ = 0 := he0
          have : Fact (1 < n) := ⟨by omega⟩
          have hki : 0 < k - i := by omega
          have hkimod : k - i < n := by omega
          have hsumlt : 1 + (k - i) < n := by omega
          have hval := congrArg ZMod.val hsumz
          have hform : ((1 : ZMod n) + ↑(k - i)).val = 1 + (k - i) := by
            rw [ZMod.val_add, ZMod.val_one n, ZMod.val_natCast_of_lt hkimod]
            exact Nat.mod_eq_of_lt hsumlt
          rw [hform, ZMod.val_zero] at hval
          omega
        rwa [off _ hne0 hne1] at hempty
      obtain ⟨aX, kX, kU', hkX0, hkXn, hkU'0, hsumX, hXeq, hUeq⟩ :=
        h.chained q X (cyclicInterval a kU) k hk0 hkn hXold hUat hholesold
      have hkUlt : kU' < n := by
        have hle : kX + kU' ≤ n := hsumX
        have hpos : 0 < kX := hkX0
        omega
      have hkUeq : kU = kU' :=
        cyclicInterval_eq_card (Nat.le_of_lt hkUn) (Nat.le_of_lt hkUlt) hUeq
      subst hkUeq
      have haeq : a = aX + (kX : ZMod n) :=
        cyclicInterval_start_unique hkU0 hkUlt hUeq
      have hsum3 : kX + kU + kV ≤ n := by
        have dXU := h.disjoint q 0 X (cyclicInterval a kU) hsq hXold hU
        have dXV := h.disjoint q 1 X
          (cyclicInterval (a + (kU : ZMod n)) kV)
          (by intro hq; subst q; exact hq1 rfl) hXold hV
        have dUV := cyclicInterval_adjacent_disjoint a hsum
        rw [hXeq] at dXU dXV
        exact cyclicInterval_triple_card_le aX a (a + (kU : ZMod n))
          (Nat.le_of_lt hkXn) (Nat.le_of_lt hkUn) (Nat.le_trans (Nat.le_add_left kV kU) hsum)
          dXU dXV dUV
      subst haeq
      refine ⟨aX, kX, kU + kV, hkX0, hkXn, by omega, ?_, hXeq, ?_⟩
      · simpa [add_assoc] using hsum3
      · simp [hYeq]
    · have hq1 : q ≠ 1 := by intro hq1; subst q; simp [hf1] at hX
      have hy1 : q + (k : ZMod n) ≠ 1 := by
        intro hz; rw [hz] at hY; simp [hf1] at hY
      have hXold : s q = some X := by rwa [off q hsq hq1] at hX
      have hYold : s (q + (k : ZMod n)) = some Y := by rwa [off _ he0 hy1] at hY
      have hholesold : ∀ i, 1 ≤ i → i < k →
          s (q + (i : ZMod n)) = none := by
        intro i hi hik
        have hempty := hholes i hi hik
        have hne0 : q + (i : ZMod n) ≠ 0 := by
          intro hz
          have : fusionPlacement s 0 = none := by
            convert hempty; exact hz.symm
          simp [hf0] at this
        have hne1 : q + (i : ZMod n) ≠ 1 := by
          intro hz
          have hi0 : 1 < i := by
            by_contra hile
            have : i = 1 := by omega
            subst this
            have : q + (1 : ZMod n) = (0 : ZMod n) + 1 := by simpa using hz
            exact hsq (add_right_cancel (b := (1 : ZMod n)) this)
          have hz0 : q + ((i - 1 : ℕ) : ZMod n) = 0 := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            have hz' : q + ((i' + 1 : ℕ) : ZMod n) = 1 := by simpa using hz
            have hsum' : q + (i' : ZMod n) + 1 = 1 := by
              push_cast at hz'; convert hz' using 1; ring
            have : q + (i' : ZMod n) + 1 = 0 + 1 := by simpa using hsum'
            exact add_right_cancel (b := (1 : ZMod n)) this
          have hempty0 := hholes (i - 1) (by omega) (by omega)
          have : fusionPlacement s 0 = none := by
            convert hempty0; exact hz0.symm
          simp [hf0] at this
        rwa [off _ hne0 hne1] at hempty
      exact h.chained q X Y k hk0 hkn hXold hYold hholesold


/-- Slide restores full `IntervalChained`. -/
theorem IntervalChained.slide (hn : 2 ≤ n) {s : Placement n (Finset (ZMod n))}
    (h : IntervalChained s) {Wpkt : Finset (ZMod n)}
    (h0 : s 0 = none) (h1 : s 1 = some Wpkt) :
    IntervalChained (fusionPlacement s) := by
  have ⟨hf0, hf1⟩ := fusionPlacement_slide hn s h0 h1
  obtain ⟨hcyc, hdisj⟩ := h.slide_cyclic_disjoint hn h0 h1
  refine ⟨hcyc, ?_, hdisj⟩
  intro q X Y k hk0 hkn hX hY hholes
  have off : ∀ z : ZMod n, z ≠ 0 → z ≠ 1 → fusionPlacement s z = s z :=
    fun z a b => fusionPlacement_preserves_off_ports s z a b
  by_cases hsq : q = 0
  · subst hsq
    have hXeq : X = Wpkt := Option.some.inj (hX.symm.trans hf0)
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have : k = 1 := by omega
      subst this
      have : fusionPlacement s (1 : ZMod n) = some Y := by simpa using hY
      simp [hf1] at this
    have hz0 := zmod_coe_ne_zero hk0 hkn
    have hz1 := zmod_coe_ne_one (by omega) hkn hn
    have hYfp : fusionPlacement s (k : ZMod n) = some Y := by simpa using hY
    have hYold : s (k : ZMod n) = some Y := by rwa [off _ hz0 hz1] at hYfp
    have hdist : (1 : ZMod n) + ((k - 1 : ℕ) : ZMod n) = (k : ZMod n) := by
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      push_cast; ring
    have hholesV : ∀ i, 1 ≤ i → i < k - 1 →
        s ((1 : ZMod n) + (i : ZMod n)) = none := by
      intro i hi hik
      have hempty : fusionPlacement s ((i + 1 : ℕ) : ZMod n) = none := by
        simpa using hholes (i + 1) (by omega) (by omega)
      have hidx : ((i + 1 : ℕ) : ZMod n) = (1 : ZMod n) + (i : ZMod n) := by
        push_cast; ring
      rw [hidx] at hempty
      have hne0 : (1 : ZMod n) + (i : ZMod n) ≠ 0 := by
        intro hz
        have : Fact (1 < n) := ⟨by omega⟩
        have hval := congrArg ZMod.val hz
        have hform : ((1 : ZMod n) + (i : ZMod n)).val = 1 + i := by
          rw [ZMod.val_add, ZMod.val_one n, ZMod.val_natCast_of_lt (by omega)]
          exact Nat.mod_eq_of_lt (by omega : 1 + i < n)
        rw [hform, ZMod.val_zero] at hval; omega
      have hne1 : (1 : ZMod n) + (i : ZMod n) ≠ 1 := by
        intro hz
        have : (i : ZMod n) = 0 :=
          add_left_cancel (a := (1 : ZMod n)) (by simpa using hz)
        have := congrArg ZMod.val this
        rw [ZMod.val_natCast_of_lt (by omega : i < n), ZMod.val_zero] at this
        omega
      rwa [off _ hne0 hne1] at hempty
    rw [hXeq]
    exact h.chained 1 Wpkt Y (k - 1) (by omega) (by omega) h1
      (by simpa [hdist] using hYold) hholesV
  · by_cases he0 : q + (k : ZMod n) = 0
    · have hf0' : fusionPlacement s (q + (k : ZMod n)) = some Wpkt := by
        rwa [he0]
      have hYeq : Y = Wpkt := Option.some.inj (hY.symm.trans hf0')
      have hq1 : q ≠ 1 := by intro hq1; subst q; simp [hf1] at hX
      have hXold : s q = some X := by rwa [off q hsq hq1] at hX
      have hkn1 : k + 1 < n := by
        by_contra hge
        have hkEq : k = n - 1 := by omega
        have : q = (1 : ZMod n) := by
          have hkcast : (k : ZMod n) = (-1 : ZMod n) := by
            have : k = n - 1 := hkEq
            rw [this, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one,
              ZMod.natCast_self]
            ring
          have : q - 1 = 0 := by
            have := he0
            rwa [hkcast, show q + (-1 : ZMod n) = q - 1 from by ring] at this
          exact eq_of_sub_eq_zero this
        exact hq1 this
      have hpos : q + ((k + 1 : ℕ) : ZMod n) = (1 : ZMod n) := by
        have : q + (k : ZMod n) + 1 = 1 := by rw [he0]; ring
        push_cast; convert this using 1; ring
      have hVat : s (q + ((k + 1 : ℕ) : ZMod n)) = some Wpkt := by
        rwa [hpos]
      have hholesold : ∀ i, 1 ≤ i → i < k + 1 →
          s (q + (i : ZMod n)) = none := by
        intro i hi hik
        by_cases hik0 : i < k
        · have hempty := hholes i hi hik0
          have hne0 : q + (i : ZMod n) ≠ 0 := by
            intro hz
            have heq : (i : ZMod n) = (k : ZMod n) :=
              add_left_cancel (hz.trans he0.symm)
            have := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt hkn]
              at this
            omega
          have hne1 : q + (i : ZMod n) ≠ 1 := by
            intro hz
            have heq : (i : ZMod n) = ((k + 1 : ℕ) : ZMod n) :=
              add_left_cancel (hz.trans hpos.symm)
            have := congrArg ZMod.val heq
            rw [ZMod.val_natCast_of_lt (by omega : i < n),
              ZMod.val_natCast_of_lt hkn1] at this
            omega
          rwa [off _ hne0 hne1] at hempty
        · have : i = k := by omega
          subst this
          simpa [he0] using h0
      rw [hYeq]
      exact h.chained q X Wpkt (k + 1) (by omega) hkn1 hXold hVat hholesold
    · have hq1 : q ≠ 1 := by intro hq1; subst q; simp [hf1] at hX
      have hy1 : q + (k : ZMod n) ≠ 1 := by
        intro hz; rw [hz] at hY; simp [hf1] at hY
      have hXold : s q = some X := by rwa [off q hsq hq1] at hX
      have hYold : s (q + (k : ZMod n)) = some Y := by rwa [off _ he0 hy1] at hY
      have hholesold : ∀ i, 1 ≤ i → i < k →
          s (q + (i : ZMod n)) = none := by
        intro i hi hik
        have hempty := hholes i hi hik
        have hne0 : q + (i : ZMod n) ≠ 0 := by
          intro hz
          have : fusionPlacement s 0 = none := by
            convert hempty; exact hz.symm
          simp [hf0] at this
        have hne1 : q + (i : ZMod n) ≠ 1 := by
          intro hz
          have hi0 : 1 < i := by
            by_contra hile
            have : i = 1 := by omega
            subst this
            have : q + (1 : ZMod n) = 0 + 1 := by simpa using hz
            exact hsq (add_right_cancel (b := (1 : ZMod n)) this)
          have hz0 : q + ((i - 1 : ℕ) : ZMod n) = 0 := by
            obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
            have hz' : q + ((i' + 1 : ℕ) : ZMod n) = 1 := by simpa using hz
            have hsum' : q + (i' : ZMod n) + 1 = 1 := by
              push_cast at hz'; convert hz' using 1; ring
            have : q + (i' : ZMod n) + 1 = 0 + 1 := by simpa using hsum'
            exact add_right_cancel (b := (1 : ZMod n)) this
          have hempty0 := hholes (i - 1) (by omega) (by omega)
          have : fusionPlacement s 0 = none := by
            convert hempty0; exact hz0.symm
          simp [hf0] at this
        rwa [off _ hne0 hne1] at hempty
      exact h.chained q X Y k hk0 hkn hXold hYold hholesold




/-- `s 1 = none`: occupied packets unchanged, so `IntervalChained` is preserved. -/
theorem IntervalChained.right_hole (hn : 2 ≤ n) {s : Placement n (Finset (ZMod n))}
    (h : IntervalChained s) (h1 : s 1 = none) :
    IntervalChained (fusionPlacement s) := by
  have hone : (1 : ZMod n) ≠ 0 := by
    intro hz; have := ZMod.one_eq_zero_iff.mp hz; omega
  have hf1 : fusionPlacement s 1 = none := by simp [fusionPlacement, hone]
  have fp0 : fusionPlacement s 0 = s 0 := by
    cases h0 : s 0 <;> simp [fusionPlacement, h0, h1]
  refine ⟨?_, ?_, ?_⟩
  · intro q B hq
    by_cases hq0 : q = 0
    · subst q; rw [fp0] at hq; exact h.cyclic 0 B hq
    · by_cases hq1 : q = 1
      · subst q; simp [hf1] at hq
      · rw [fusionPlacement_preserves_off_ports s q hq0 hq1] at hq
        exact h.cyclic q B hq
  · intro q X Y k hk0 hkn hX hY hholes
    have off : ∀ z, z ≠ 0 → z ≠ 1 → fusionPlacement s z = s z :=
      fun z a b => fusionPlacement_preserves_off_ports s z a b
    have hq1 : q ≠ 1 := by intro hq1; subst q; simp [hf1] at hX
    have hy1 : q + (k : ZMod n) ≠ 1 := by
      intro hz; rw [hz] at hY; simp [hf1] at hY
    have lift : ∀ z B, z ≠ 1 → fusionPlacement s z = some B → s z = some B := by
      intro z B hz1 hz
      by_cases hz0 : z = 0
      · subst z; rwa [← fp0]
      · rwa [off z hz0 hz1] at hz
    have hXold := lift q X hq1 hX
    have hYold := lift (q + ↑k) Y hy1 hY
    have hholesold : ∀ i, 1 ≤ i → i < k → s (q + ↑i) = none := by
      intro i hi hik
      have hempty := hholes i hi hik
      by_cases hzi1 : q + (i : ZMod n) = 1
      · simp [hzi1, h1]
      · by_cases hzi0 : q + (i : ZMod n) = 0
        · have hfp0none : fusionPlacement s 0 = none := by
            convert hempty; exact hzi0.symm
          have hs0none : s 0 = none := by rwa [fp0] at hfp0none
          simpa [hzi0] using hs0none
        · rwa [off _ hzi0 hzi1] at hempty
    exact h.chained q X Y k hk0 hkn hXold hYold hholesold
  · intro q₁ q₂ B₁ B₂ hne h1' h2'
    have lift : ∀ z B, z ≠ 1 → fusionPlacement s z = some B → s z = some B := by
      intro z B hz1 hz
      by_cases hz0 : z = 0
      · subst z; rwa [← fp0]
      · rwa [fusionPlacement_preserves_off_ports s z hz0 hz1] at hz
    have hq1ne1 : q₁ ≠ 1 := by intro hq; subst q₁; simp [hf1] at h1'
    have hq2ne1 : q₂ ≠ 1 := by intro hq; subst q₂; simp [hf1] at h2'
    exact h.disjoint q₁ q₂ B₁ B₂ hne (lift _ _ hq1ne1 h1') (lift _ _ hq2ne1 h2')

/-- `fusionPlacement` preserves `IntervalChained` in all port cases. -/
theorem IntervalChained.fusionPlacement_preserve (hn : 2 ≤ n)
    {s : Placement n (Finset (ZMod n))} (h : IntervalChained s) :
    IntervalChained (fusionPlacement s) := by
  cases h0 : s 0 with
  | none =>
      cases h1 : s 1 with
      | none => exact IntervalChained.right_hole hn h h1
      | some V => exact IntervalChained.slide hn h h0 h1
  | some U =>
      cases h1 : s 1 with
      | none => exact IntervalChained.right_hole hn h h1
      | some V => exact IntervalChained.fusion hn h h0 h1

/-- One letter preserves `IntervalChained`.
Named outside the `IntervalChained` namespace so `cases` on `Letter` resolves. -/
theorem intervalChained_step (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalChained s.placed) (letter : Letter) :
    IntervalChained (step F s letter).placed := by
  cases letter with
  | p =>
      change IntervalChained (rotate (1 : ZMod n) s.placed)
      exact IntervalChained.rotate hs (1 : ZMod n)
  | d =>
      have hplaced : (step F s Letter.d).placed = fusionPlacement s.placed := by
        simp [step, stepDefect_placed]
      rw [hplaced]
      exact IntervalChained.fusionPlacement_preserve hn hs

/-- Alias matching the `IntervalChained.*` naming used elsewhere. -/
theorem IntervalChained.step_letter (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalChained s.placed) (letter : Letter) :
    IntervalChained (step F s letter).placed :=
  intervalChained_step hn F hs letter

/-- `run` preserves `IntervalChained`. -/
theorem intervalChained_run (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalChained s.placed) (w : List Letter) :
    IntervalChained (run F s w).placed := by
  induction w generalizing s with
  | nil => simpa [run] using hs
  | cons letter rest ih =>
      have hs' := intervalChained_step hn F hs letter
      simpa [run] using ih (s := step F s letter) hs'

/-- Every record of any `completeFusionLog` from an `IntervalChained` state
is an interval fusion record. -/
theorem completeFusionLog_records_isInterval (hn : 2 ≤ n) (F : Finset (ZMod n))
    {s : Execution n (ZMod n)} (hs : IntervalChained s.placed)
    (w : List Letter) (r : FusionRecord (ZMod n))
    (hr : r ∈ completeFusionLog F s w) :
    IsIntervalFusionRecord r := by
  induction w generalizing s with
  | nil => cases hr
  | cons letter rest ih =>
      cases letter with
      | p =>
          have hs' : IntervalChained (step F s Letter.p).placed :=
            intervalChained_step hn F hs Letter.p
          exact ih (s := step F s Letter.p) hs' hr
      | d =>
          match h0 : s.placed 0, h1 : s.placed 1 with
          | some A, some B =>
              simp only [completeFusionLog, h0, h1, List.mem_cons] at hr
              rcases hr with rfl | hr
              · exact IntervalChained.fusion_record hn hs h0 h1
              · have hs' : IntervalChained (step F s Letter.d).placed :=
                  intervalChained_step hn F hs Letter.d
                exact ih (s := step F s Letter.d) hs' hr
          | none, some B =>
              simp only [completeFusionLog, h0] at hr
              have hs' : IntervalChained (step F s Letter.d).placed :=
                intervalChained_step hn F hs Letter.d
              exact ih (s := step F s Letter.d) hs' hr
          | some A, none =>
              simp only [completeFusionLog, h0, h1] at hr
              have hs' : IntervalChained (step F s Letter.d).placed :=
                intervalChained_step hn F hs Letter.d
              exact ih (s := step F s Letter.d) hs' hr
          | none, none =>
              simp only [completeFusionLog, h0] at hr
              have hs' : IntervalChained (step F s Letter.d).placed :=
                intervalChained_step hn F hs Letter.d
              exact ih (s := step F s Letter.d) hs' hr

/-- Every fusion record in any seed-started `completeFusionLog` is an interval record. -/
theorem seed_completeFusionLog_records_isInterval (hn : 2 ≤ n)
    (F : Finset (ZMod n)) (w : List Letter) (r : FusionRecord (ZMod n))
    (hr : r ∈ completeFusionLog F (singletonExecution n) w) :
    IsIntervalFusionRecord r :=
  completeFusionLog_records_isInterval hn F (seed_intervalChained hn) w r hr

end FusionLogEn
