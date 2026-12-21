import WitnessGeometry.RankBudgetEmbedding
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.EquivFin

/-! Compact near-orthogonal label codes from finite exponential potentials. -/

namespace WitnessGeometry.NearOrthogonalCode

open scoped BigOperators

noncomputable section

/-- A `B`-bit message represented as a function into the two-element field. -/
abbrev BinaryMessage (B : ℕ) := Fin B → ZMod 2

/-- The standard binary character pairing. -/
def binaryDot {B : ℕ} (x y : BinaryMessage B) : ZMod 2 :=
  ∑ i, x i * y i

/-- Convert a binary character value to its real sign. -/
def binarySign (x : ZMod 2) : ℝ := if x = 0 then 1 else -1

private theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  have hx := x.val_lt
  by_cases hx0 : x.val = 0
  · exact Or.inl ((ZMod.val_eq_zero x).mp hx0)
  · have hx1 : x.val = 1 := by omega
    exact Or.inr ((ZMod.val_eq_one (by norm_num) x).mp hx1)

private theorem binarySign_sq (x : ZMod 2) : binarySign x ^ 2 = 1 := by
  rcases zmod_two_eq_zero_or_one x with hx | hx <;> simp [binarySign, hx]

private theorem binarySign_add (x y : ZMod 2) :
    binarySign (x + y) = binarySign x * binarySign y := by
  rcases zmod_two_eq_zero_or_one x with hx | hx <;>
    rcases zmod_two_eq_zero_or_one y with hy | hy
  · simp [binarySign, hx, hy]
  · simp [binarySign, hx, hy]
  · simp [binarySign, hx, hy]
  · have htwo : (1 : ZMod 2) + 1 = 0 := ZModModule.add_self 1
    simp [binarySign, hx, hy, htwo]

private theorem binaryDot_add_left {B : ℕ} (x y z : BinaryMessage B) :
    binaryDot (x + y) z = binaryDot x z + binaryDot y z := by
  simp [binaryDot, Finset.sum_add_distrib, add_mul]

private theorem binaryDot_add_right {B : ℕ} (x y z : BinaryMessage B) :
    binaryDot x (y + z) = binaryDot x y + binaryDot x z := by
  simp [binaryDot, Finset.sum_add_distrib, mul_add]

private theorem binaryDot_flip {B : ℕ} (z w : BinaryMessage B) (i : Fin B) :
    binaryDot z (w + Pi.single (M := fun _ : Fin B => ZMod 2) i 1) =
      binaryDot z w + z i := by
  unfold binaryDot
  have hsum : (∑ j, z j * (w j + Pi.single (M := fun _ : Fin B => ZMod 2) i 1 j)) =
      (∑ j, z j * w j) +
        (∑ j, z j * Pi.single (M := fun _ : Fin B => ZMod 2) i 1 j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  change (∑ j, z j * (w j + Pi.single (M := fun _ : Fin B => ZMod 2) i 1 j)) = _
  rw [hsum]
  simp [Pi.single_apply, Finset.sum_ite_eq']

private theorem binarySign_flip {B : ℕ} {z : BinaryMessage B} (w : BinaryMessage B)
    (i : Fin B) (hi : z i = 1) :
    binarySign (binaryDot z (w + Pi.single i (1 : ZMod 2))) =
      -binarySign (binaryDot z w) := by
  rw [binaryDot_flip, hi]
  rcases zmod_two_eq_zero_or_one (binaryDot z w) with h | h
  · simp [binarySign, h]
  · have htwo : (1 : ZMod 2) + 1 = 0 := ZModModule.add_self 1
    simp [binarySign, h, htwo]

private theorem exists_nonzero_coordinate {B : ℕ} {z : BinaryMessage B} (hz : z ≠ 0) :
    ∃ i, z i = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  rcases zmod_two_eq_zero_or_one (z i) with hzero | hone
  · exact False.elim (hi hzero)
  · exact ⟨i, hone⟩

private theorem sum_exp_binarySign_eq (B : ℕ) (lambda : ℝ) (z : BinaryMessage B)
    (hz : z ≠ 0) :
    (∑ w : BinaryMessage B, Real.exp (lambda * binarySign (binaryDot z w))) =
      (Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda := by
  obtain ⟨i, hi⟩ := exists_nonzero_coordinate hz
  let flip : BinaryMessage B ≃ BinaryMessage B :=
    Equiv.addRight (Pi.single (M := fun _ : Fin B => ZMod 2) i 1)
  have hflip (w : BinaryMessage B) :
      flip w = w + Pi.single (M := fun _ : Fin B => ZMod 2) i 1 := rfl
  have hsign (w : BinaryMessage B) : binarySign (binaryDot z (flip w)) =
      -binarySign (binaryDot z w) := by rw [hflip]; exact binarySign_flip w i hi
  have hreindex :
    (∑ w : BinaryMessage B, Real.exp (lambda * binarySign (binaryDot z w))) =
        ∑ w : BinaryMessage B, Real.exp (-lambda * binarySign (binaryDot z w)) := by
    calc
      _ = ∑ w : BinaryMessage B,
          Real.exp (lambda * binarySign (binaryDot z (flip w))) := by
        rw [← Equiv.sum_comp flip]
      _ = _ := by
        apply Fintype.sum_congr
        intro w
        rw [hsign]
        apply congrArg Real.exp
        ring
  have hpair :
      (∑ w : BinaryMessage B,
        (Real.exp (lambda * binarySign (binaryDot z w)) +
          Real.exp (-lambda * binarySign (binaryDot z w)))) =
        (Fintype.card (BinaryMessage B) : ℝ) *
          (Real.exp lambda + Real.exp (-lambda)) := by
    calc
      _ = ∑ w : BinaryMessage B, (Real.exp lambda + Real.exp (-lambda)) := by
        apply Fintype.sum_congr
        intro w
        rcases zmod_two_eq_zero_or_one (binaryDot z w) with h | h
        · simp [binarySign, h]
        · simp [binarySign, h, add_comm]
      _ = _ := by simp; ring
  have htotal :
      (∑ w : BinaryMessage B,
        Real.exp (lambda * binarySign (binaryDot z w))) +
        (∑ w : BinaryMessage B,
          Real.exp (lambda * binarySign (binaryDot z w))) =
      (Fintype.card (BinaryMessage B) : ℝ) * (Real.exp lambda + Real.exp (-lambda)) := by
    calc
      _ = (∑ w : BinaryMessage B,
            Real.exp (lambda * binarySign (binaryDot z w))) +
          (∑ w : BinaryMessage B,
            Real.exp (-lambda * binarySign (binaryDot z w))) := by rw [hreindex]
      _ = _ := by rw [← Finset.sum_add_distrib]; exact hpair
  rw [Real.cosh_eq]
  nlinarith [htotal]

/-- The accumulated signed bias of a list of binary columns for one message
difference. -/
def signedBias {B : ℕ} (z : BinaryMessage B) (columns : List (BinaryMessage B)) : ℝ :=
  (columns.map fun w => binarySign (binaryDot z w)).sum

/-- The finite exponential potential over all nonzero message differences. -/
def exponentialPotential {B : ℕ} (lambda : ℝ) (columns : List (BinaryMessage B)) : ℝ :=
  ∑ z ∈ Finset.univ.erase (0 : BinaryMessage B),
    (Real.exp (lambda * signedBias z columns) +
      Real.exp (-lambda * signedBias z columns))

/-- Averaging the potential after adding one column multiplies it exactly by
`cosh lambda`. The equality is a finite sum identity. -/
theorem exponentialPotential_append_average (B : ℕ) (lambda : ℝ)
    (columns : List (BinaryMessage B)) :
    (∑ w : BinaryMessage B,
      exponentialPotential lambda (columns ++ [w])) =
      (Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda *
        exponentialPotential lambda columns := by
  classical
  let nonzero : Finset (BinaryMessage B) := Finset.univ.erase 0
  have hplus (z : BinaryMessage B) (hz : z ∈ nonzero) :
      (∑ w : BinaryMessage B,
        Real.exp (lambda * signedBias z (columns ++ [w]))) =
      Real.exp (lambda * signedBias z columns) *
        ((Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda) := by
    have hfactor : ∀ w : BinaryMessage B,
        Real.exp (lambda * signedBias z (columns ++ [w])) =
          Real.exp (lambda * signedBias z columns) *
            Real.exp (lambda * binarySign (binaryDot z w)) := by
      intro w
      simp [signedBias, List.map_append, List.sum_append, mul_add, Real.exp_add]
    calc
      _ = ∑ w : BinaryMessage B,
          Real.exp (lambda * signedBias z columns) *
            Real.exp (lambda * binarySign (binaryDot z w)) := by
        apply Fintype.sum_congr
        intro w
        exact hfactor w
      _ = Real.exp (lambda * signedBias z columns) *
          ∑ w : BinaryMessage B, Real.exp (lambda * binarySign (binaryDot z w)) := by
        rw [← Finset.mul_sum]
      _ = _ := by
        rw [sum_exp_binarySign_eq B lambda z (Finset.mem_erase.mp hz).1]
  have hminus (z : BinaryMessage B) (hz : z ∈ nonzero) :
      (∑ w : BinaryMessage B,
        Real.exp (-lambda * signedBias z (columns ++ [w]))) =
      Real.exp (-lambda * signedBias z columns) *
        ((Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda) := by
    have hfactor : ∀ w : BinaryMessage B,
        Real.exp (-lambda * signedBias z (columns ++ [w])) =
          Real.exp (-lambda * signedBias z columns) *
            Real.exp ((-lambda) * binarySign (binaryDot z w)) := by
      intro w
      simp [signedBias, List.map_append, List.sum_append, mul_add, Real.exp_add]
    calc
      _ = ∑ w : BinaryMessage B,
          Real.exp (-lambda * signedBias z columns) *
            Real.exp ((-lambda) * binarySign (binaryDot z w)) := by
        apply Fintype.sum_congr
        intro w
        exact hfactor w
      _ = Real.exp (-lambda * signedBias z columns) *
          ∑ w : BinaryMessage B, Real.exp ((-lambda) * binarySign (binaryDot z w)) := by
        rw [← Finset.mul_sum]
      _ = _ := by
        rw [sum_exp_binarySign_eq B (-lambda) z (Finset.mem_erase.mp hz).1,
          Real.cosh_neg]
  unfold exponentialPotential
  rw [Finset.sum_comm]
  calc
    _ = ∑ z ∈ Finset.univ.erase (0 : BinaryMessage B),
        (Real.exp (lambda * signedBias z columns) +
          Real.exp (-lambda * signedBias z columns)) *
          ((Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda) := by
      apply Finset.sum_congr rfl
      intro z hz
      calc
        _ = (∑ w : BinaryMessage B,
              Real.exp (lambda * signedBias z (columns ++ [w]))) +
            (∑ w : BinaryMessage B,
              Real.exp (-lambda * signedBias z (columns ++ [w]))) :=
          Finset.sum_add_distrib
        _ = Real.exp (lambda * signedBias z columns) *
              ((Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda) +
            Real.exp (-lambda * signedBias z columns) *
              ((Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda) := by
          rw [hplus z hz, hminus z hz]
        _ = _ := by ring
    _ = _ := by
      rw [← Finset.sum_mul]
      ring

/-- Some next column never raises the potential beyond its finite average. -/
theorem exists_column_potential_le (B : ℕ) (lambda : ℝ)
    (columns : List (BinaryMessage B)) :
    ∃ w : BinaryMessage B,
      exponentialPotential lambda (columns ++ [w]) ≤
        Real.cosh lambda * exponentialPotential lambda columns := by
  have haverage := exponentialPotential_append_average B lambda columns
  have hsum :
      (∑ w : BinaryMessage B,
        exponentialPotential lambda (columns ++ [w])) ≤
        ∑ _w : BinaryMessage B,
          Real.cosh lambda * exponentialPotential lambda columns := by
    apply le_of_eq
    calc
      _ = (Fintype.card (BinaryMessage B) : ℝ) * Real.cosh lambda *
          exponentialPotential lambda columns := haverage
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ]
        simp only [nsmul_eq_mul]
        ring
  obtain ⟨w, hw, hbound⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum
  exact ⟨w, hbound⟩

/-- For any number of columns one can choose a sequence whose total
exponential potential grows by at most `cosh lambda` per column. -/
theorem exists_low_potential_columns (B m : ℕ) (lambda : ℝ) :
    ∃ columns : List (BinaryMessage B),
      columns.length = m ∧
      exponentialPotential lambda columns ≤
        (2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1)) *
          (Real.cosh lambda) ^ m := by
  induction m with
  | zero =>
      refine ⟨[], rfl, ?_⟩
      have hcard :
          Fintype.card (BinaryMessage B) = 2 ^ B := by
        simp [BinaryMessage]
      simp [exponentialPotential, signedBias, hcard, Finset.sum_const]
      nlinarith
  | succ m ih =>
      obtain ⟨columns, hlen, hpotential⟩ := ih
      obtain ⟨w, hstep⟩ := exists_column_potential_le B lambda columns
      refine ⟨columns ++ [w], by simp [hlen], ?_⟩
      calc
        exponentialPotential lambda (columns ++ [w]) ≤
            Real.cosh lambda * exponentialPotential lambda columns := hstep
        _ ≤ Real.cosh lambda *
            ((2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1)) *
              (Real.cosh lambda) ^ m) := by
          gcongr
        _ = (2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1)) *
            (Real.cosh lambda) ^ (m + 1) := by
          rw [pow_succ]
          ring

private theorem card_binaryMessage (B : ℕ) :
    Fintype.card (BinaryMessage B) = 2 ^ B := by
  simp [BinaryMessage]

/-- Encode a finite label type into `B` binary coordinates whenever its
cardinality fits in the binary message space. -/
noncomputable def binaryMessageEmbeddingOfCard {Label : Type*} [Fintype Label]
    (B : ℕ) (hcard : Fintype.card Label ≤ 2 ^ B) : Label → BinaryMessage B :=
  fun a => (Fintype.equivFinOfCardEq (card_binaryMessage B)).symm
    ((Fin.castLE hcard) ((Fintype.equivFin Label) a))

theorem binaryMessageEmbeddingOfCard_injective {Label : Type*} [Fintype Label]
    (B : ℕ) (hcard : Fintype.card Label ≤ 2 ^ B) :
    Function.Injective (binaryMessageEmbeddingOfCard B hcard) := by
  intro a b hab
  apply (Fintype.equivFin Label).injective
  apply Fin.castLE_injective hcard
  exact (Fintype.equivFinOfCardEq (card_binaryMessage B)).symm.injective hab

private theorem binary_potential_lt_exp (B m : ℕ) (lambda : ℝ)
    (hbudget : (B + 1 : ℝ) ≤ (m : ℝ) * lambda ^ 2 / 2)
    (columns : List (BinaryMessage B))
    (hpotential : exponentialPotential lambda columns ≤
      (2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1)) *
        (Real.cosh lambda) ^ m) :
    exponentialPotential lambda columns < Real.exp ((m : ℝ) * lambda ^ 2) := by
  have hcard := card_binaryMessage B
  have hbase :
      2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1) ≤ (2 : ℝ) ^ (B + 1) := by
    rw [hcard]
    have hcast : ((2 ^ B : ℕ) : ℝ) = (2 : ℝ) ^ B := by norm_cast
    rw [hcast, pow_succ]
    nlinarith
  have hcosh := Real.cosh_le_exp_half_sq lambda
  have hcosh_nonneg : 0 ≤ Real.cosh lambda := (Real.cosh_pos lambda).le
  have hcoshPow : (Real.cosh lambda) ^ m ≤
      (Real.exp (lambda ^ 2 / 2)) ^ m :=
    pow_le_pow_left₀ hcosh_nonneg hcosh m
  have hpowExp : (Real.exp (lambda ^ 2 / 2)) ^ m =
      Real.exp ((m : ℝ) * (lambda ^ 2 / 2)) := by
    rw [← Real.exp_nat_mul]
  have hcoefficient : (2 : ℝ) ^ (B + 1) < Real.exp (B + 1 : ℝ) := by
    have htwo : (2 : ℝ) < Real.exp 1 := Real.exp_one_gt_two
    have hpow := pow_lt_pow_left₀ htwo (by norm_num : 0 ≤ (2 : ℝ))
      (Nat.succ_ne_zero B)
    simpa [← Real.exp_nat_mul] using hpow
  have hbound : exponentialPotential lambda columns ≤
      (2 : ℝ) ^ (B + 1) * Real.exp ((m : ℝ) * (lambda ^ 2 / 2)) := by
    calc
      _ ≤ (2 * ((Fintype.card (BinaryMessage B) : ℝ) - 1)) *
          (Real.cosh lambda) ^ m := hpotential
      _ ≤ (2 : ℝ) ^ (B + 1) * (Real.exp (lambda ^ 2 / 2)) ^ m := by
        gcongr
      _ = _ := by rw [hpowExp]
  have hstrict :
      (2 : ℝ) ^ (B + 1) * Real.exp ((m : ℝ) * (lambda ^ 2 / 2)) <
        Real.exp ((m : ℝ) * lambda ^ 2) := by
    calc
      _ < Real.exp (B + 1 : ℝ) * Real.exp ((m : ℝ) * (lambda ^ 2 / 2)) :=
        mul_lt_mul_of_pos_right hcoefficient (Real.exp_pos _)
      _ = Real.exp ((B + 1 : ℝ) + (m : ℝ) * (lambda ^ 2 / 2)) := by
        rw [← Real.exp_add]
      _ ≤ Real.exp ((m : ℝ) * lambda ^ 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [hbudget]
  exact hbound.trans_lt hstrict

/-- A finite list of binary columns can make every nonzero message difference
have sign bias strictly below `m * epsilon`, once the quadratic budget holds. -/
theorem exists_small_bias_sign_columns (B m : ℕ) (epsilon : ℝ)
    (hepsilon : 0 < epsilon)
    (hbudget : (B + 1 : ℝ) ≤ (m : ℝ) * epsilon ^ 2 / 2) :
    ∃ columns : List (BinaryMessage B),
      columns.length = m ∧
      ∀ z : BinaryMessage B, z ≠ 0 →
        |signedBias z columns| < (m : ℝ) * epsilon := by
  obtain ⟨columns, hlen, hpotential⟩ := exists_low_potential_columns B m epsilon
  refine ⟨columns, hlen, ?_⟩
  intro z hz
  have hpotentialBound := binary_potential_lt_exp B m epsilon hbudget columns hpotential
  have hzmem : z ∈ Finset.univ.erase (0 : BinaryMessage B) :=
    Finset.mem_erase.mpr ⟨hz, Finset.mem_univ _⟩
  have hterms_nonneg (z' : BinaryMessage B) (hz' :
      z' ∈ Finset.univ.erase (0 : BinaryMessage B)) :
      0 ≤ Real.exp (epsilon * signedBias z' columns) +
        Real.exp (-epsilon * signedBias z' columns) := by positivity
  have hplus : Real.exp (epsilon * signedBias z columns) ≤
      exponentialPotential epsilon columns := by
    have hterm : Real.exp (epsilon * signedBias z columns) ≤
        Real.exp (epsilon * signedBias z columns) +
          Real.exp (-epsilon * signedBias z columns) := by
      exact le_add_of_nonneg_right (Real.exp_pos _).le
    exact hterm.trans (Finset.single_le_sum hterms_nonneg hzmem)
  have hminus : Real.exp (-epsilon * signedBias z columns) ≤
      exponentialPotential epsilon columns := by
    have hterm : Real.exp (-epsilon * signedBias z columns) ≤
        Real.exp (epsilon * signedBias z columns) +
          Real.exp (-epsilon * signedBias z columns) := by
      exact le_add_of_nonneg_left (Real.exp_pos _).le
    exact hterm.trans (Finset.single_le_sum hterms_nonneg hzmem)
  have hexp : Real.exp (epsilon * |signedBias z columns|) <
      Real.exp ((m : ℝ) * epsilon ^ 2) := by
    by_cases hsign : 0 ≤ signedBias z columns
    · rw [abs_of_nonneg hsign]
      exact lt_of_le_of_lt hplus hpotentialBound
    · have hneg : signedBias z columns < 0 := lt_of_not_ge hsign
      rw [abs_of_neg hneg]
      have h := lt_of_le_of_lt hminus hpotentialBound
      simpa [neg_mul] using h
  have hlinear : epsilon * |signedBias z columns| < (m : ℝ) * epsilon ^ 2 :=
    Real.exp_strictMono.lt_iff_lt.mp hexp
  nlinarith

private theorem signedBias_eq_fin_sum {B m : ℕ} (columns : List (BinaryMessage B))
    (hlen : columns.length = m) (z : BinaryMessage B) :
    signedBias z columns =
      ∑ j : Fin m, binarySign (binaryDot z (columns.get (Fin.cast hlen.symm j))) := by
  have hcolumns :
      List.ofFn (fun j : Fin m => columns.get (Fin.cast hlen.symm j)) = columns :=
    (List.ofFn_congr hlen columns.get).symm.trans (List.ofFn_get columns)
  have hmap := congrArg (signedBias z) hcolumns
  convert hmap.symm using 1
  all_goals simp only [signedBias, List.map_ofFn, List.sum_ofFn, Function.comp_def]

/-- The number of binary vectors selected before adding the common coordinate. -/
def columnCount (B : ℕ) (delta : ℝ) : ℕ :=
  Nat.ceil (8 * ((B : ℝ) + 1) / delta ^ 2)

/-- Evaluate a label using one binary matrix and a common coordinate.
The last `m` entries are normalized signs scaled by `sqrt (1 - delta / 2)`. -/
def labelVector {B m : ℕ} (delta : ℝ) (rows : Fin m → BinaryMessage B)
    (x : BinaryMessage B) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 <| Fin.cases (Real.sqrt (delta / 2)) fun j =>
    Real.sqrt ((1 - delta / 2) / (m : ℝ)) * binarySign (binaryDot x (rows j))

theorem labelVector_inner {B m : ℕ} (delta : ℝ) (hdelta : 0 ≤ delta) (hdelta2 : delta ≤ 2)
    (rows : Fin m → BinaryMessage B) (x y : BinaryMessage B) :
    inner ℝ (labelVector delta rows x) (labelVector delta rows y) =
      delta / 2 + ((1 - delta / 2) / (m : ℝ)) *
        (∑ j, binarySign (binaryDot (x + y) (rows j))) := by
  unfold labelVector
  rw [EuclideanSpace.inner_toLp_toLp]
  simp only [dotProduct, star_trivial, Fin.sum_univ_succ, Fin.cases_zero, Fin.cases_succ]
  rw [Real.mul_self_sqrt (by linarith : 0 ≤ delta / 2), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  have hcoef : 0 ≤ (1 - delta / 2) / (m : ℝ) :=
    div_nonneg (by linarith) (Nat.cast_nonneg _)
  rw [binaryDot_add_left, binarySign_add]
  have hsquare : Real.sqrt ((1 - delta / 2) / (m : ℝ)) *
      Real.sqrt ((1 - delta / 2) / (m : ℝ)) =
      (1 - delta / 2) / (m : ℝ) := Real.mul_self_sqrt hcoef
  calc
    _ = (Real.sqrt ((1 - delta / 2) / (m : ℝ)) *
          Real.sqrt ((1 - delta / 2) / (m : ℝ))) *
        (binarySign (binaryDot y (rows j)) * binarySign (binaryDot x (rows j))) := by ring
    _ = _ := by rw [hsquare]; ring

/-- One binary matrix encodes all labels. The same common coordinate moves the
distinct-label correlations into the positive subinterval of `[0, delta]`. -/
theorem exists_near_orthogonal_label_matrix {Label : Type*} (B : ℕ)
    (bits : Label → BinaryMessage B) (hbits : Function.Injective bits)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt : delta < 1) :
    ∃ rows : Fin (columnCount B delta) → BinaryMessage B,
      RankBudgetEmbedding.NearOrthogonalLabelCode (Fin (columnCount B delta + 1))
        (fun a => labelVector delta rows (bits a)) delta ∧
      ∀ a b, a ≠ b →
        delta ^ 2 / 4 ≤ inner ℝ (labelVector delta rows (bits a))
            (labelVector delta rows (bits b)) ∧
        inner ℝ (labelVector delta rows (bits a)) (labelVector delta rows (bits b)) ≤
          delta - delta ^ 2 / 4 := by
  let m := columnCount B delta
  have hm : 0 < m := by
    apply Nat.one_le_ceil_iff.mpr
    positivity
  have hmReal : 0 < (m : ℝ) := by exact_mod_cast hm
  have hepsilon : 0 < delta / 2 := by positivity
  have hbudget : (B + 1 : ℝ) ≤ (m : ℝ) * (delta / 2) ^ 2 / 2 := by
    have hceil : 8 * ((B : ℝ) + 1) / delta ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
    have hmul := (div_le_iff₀ (sq_pos_of_pos hdelta)).mp hceil
    nlinarith only [hmul]
  obtain ⟨columns, hlen, hbias⟩ :=
    exists_small_bias_sign_columns B m (delta / 2) hepsilon hbudget
  let rows : Fin m → BinaryMessage B := fun j => columns.get (Fin.cast hlen.symm j)
  have hdelta2 : delta ≤ 2 := by linarith
  have hcoef : 0 ≤ 1 - delta / 2 := by linarith
  have hoff (a b : Label) (hab : a ≠ b) :
      delta ^ 2 / 4 ≤ inner ℝ (labelVector delta rows (bits a))
          (labelVector delta rows (bits b)) ∧
      inner ℝ (labelVector delta rows (bits a)) (labelVector delta rows (bits b)) ≤
        delta - delta ^ 2 / 4 := by
    have hdiff : bits a + bits b ≠ 0 := by
      rw [← ZModModule.sub_eq_add, sub_ne_zero]
      exact fun h => hab (hbits h)
    let total := ∑ j, binarySign (binaryDot (bits a + bits b) (rows j))
    have hsum : signedBias (bits a + bits b) columns = total :=
      signedBias_eq_fin_sum columns hlen _
    have hsmall := hbias _ hdiff
    rw [hsum] at hsmall
    have habs : |total / (m : ℝ)| ≤ delta / 2 := by
      rw [abs_div, abs_of_pos hmReal, div_le_iff₀ hmReal]
      simpa only [mul_comm] using hsmall.le
    have hlow := mul_le_mul_of_nonneg_left (abs_le.mp habs).1 hcoef
    have hhigh := mul_le_mul_of_nonneg_left (abs_le.mp habs).2 hcoef
    rw [labelVector_inner delta hdelta.le hdelta2]
    change delta ^ 2 / 4 ≤ delta / 2 + ((1 - delta / 2) / (m : ℝ)) * total ∧
      delta / 2 + ((1 - delta / 2) / (m : ℝ)) * total ≤ delta - delta ^ 2 / 4
    have hscale : ((1 - delta / 2) / (m : ℝ)) * total =
        (1 - delta / 2) * (total / (m : ℝ)) := by
      simp only [div_eq_mul_inv]
      ring
    rw [hscale]
    exact ⟨by nlinarith only [hlow], by nlinarith only [hhigh]⟩
  refine ⟨rows, ⟨hdelta.le, hdelta_lt, ?_, ?_, ?_⟩, hoff⟩
  · intro a
    rw [← real_inner_self_eq_norm_sq, labelVector_inner delta hdelta.le hdelta2,
      ZModModule.add_self]
    simp only [binaryDot, Pi.zero_apply, zero_mul, Finset.sum_const_zero, binarySign,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [if_true]
    have hcardReal : (columnCount B delta : ℝ) ≠ 0 := by
      exact_mod_cast hm.ne'
    field_simp [hcardReal]
    ring
  · intro a b hab
    exact (by positivity : 0 ≤ delta ^ 2 / 4).trans (hoff a b hab).1
  · intro a b hab
    exact (hoff a b hab).2.trans (by nlinarith only [sq_nonneg delta])

/-- A label code in dimension `1 + ceil (8 * (B + 1) / delta^2)`. -/
theorem exists_near_orthogonal_label_code {Label : Type*} (B : ℕ)
    (bits : Label → BinaryMessage B) (hbits : Function.Injective bits)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt : delta < 1) :
    ∃ V : Label → EuclideanSpace ℝ (Fin (columnCount B delta + 1)),
      RankBudgetEmbedding.NearOrthogonalLabelCode (Fin (columnCount B delta + 1)) V delta := by
  obtain ⟨rows, hcode, _⟩ := exists_near_orthogonal_label_matrix B bits hbits delta hdelta hdelta_lt
  exact ⟨fun a => labelVector delta rows (bits a), hcode⟩

/-- Construct a near-orthogonal label code from a finite cardinality bound,
without supplying a separate bit encoding. -/
theorem exists_near_orthogonal_label_code_of_card_le {Label : Type*} [Fintype Label]
    (B : ℕ) (hcard : Fintype.card Label ≤ 2 ^ B)
    (delta : ℝ) (hdelta : 0 < delta) (hdelta_lt : delta < 1) :
    ∃ V : Label → EuclideanSpace ℝ (Fin (columnCount B delta + 1)),
      RankBudgetEmbedding.NearOrthogonalLabelCode (Fin (columnCount B delta + 1)) V delta := by
  exact exists_near_orthogonal_label_code B
    (binaryMessageEmbeddingOfCard B hcard)
    (binaryMessageEmbeddingOfCard_injective B hcard) delta hdelta hdelta_lt

/-- The finite potential construction can be fed directly into the conditional
graded-signature realization. The label-code hypothesis is therefore reduced
to an injective finite binary label representation. -/
theorem exists_conditional_embedding_contract
    {State Label Signature Letter : Type*} [Fintype Label]
    [Fintype Signature] [DecidableEq Signature]
    (B : ℕ) (bits : Label → BinaryMessage B) (hbits : Function.Injective bits)
    (separation : ℝ)
    (G : RankBudgetEmbedding.GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter))
    (hsq : separation ^ 2 ≤ 2)
    (hdelta_pos : 0 < (1 - separation ^ 2 / 2) /
      (2 * (G.height : ℝ)))
    (hdelta_lt_one : (1 - separation ^ 2 / 2) /
      (2 * (G.height : ℝ)) < 1) :
    ∃ V : Label → EuclideanSpace ℝ
        (Fin (columnCount B ((1 - separation ^ 2 / 2) /
          (2 * (G.height : ℝ))) + 1)),
      RankBudgetEmbedding.NearOrthogonalLabelCode
          (Fin (columnCount B ((1 - separation ^ 2 / 2) /
            (2 * (G.height : ℝ))) + 1)) V
          ((1 - separation ^ 2 / 2) /
            (2 * (G.height : ℝ))) ∧
      ((∀ x, ‖RankBudgetEmbedding.encode V separation G x‖ ≤ 1) ∧
        (∀ x y, x ≠ y →
          separation ^ 2 ≤
            ‖RankBudgetEmbedding.encode V separation G x -
              RankBudgetEmbedding.encode V separation G y‖ ^ 2) ∧
        (∀ (word : List Letter) x y,
          ‖RankBudgetEmbedding.encode V separation G
              (RankBudgetEmbedding.runWord G x word) -
            RankBudgetEmbedding.encode V separation G
              (RankBudgetEmbedding.runWord G y word)‖ ≤
          ‖RankBudgetEmbedding.encode V separation G x -
            RankBudgetEmbedding.encode V separation G y‖) ∧
        Module.finrank ℝ
            (RankBudgetEmbedding.BlockSpace Signature
              (Fin (columnCount B ((1 - separation ^ 2 / 2) /
                (2 * (G.height : ℝ))) + 1))) =
          Fintype.card Signature *
            Fintype.card (Fin (columnCount B ((1 - separation ^ 2 / 2) /
              (2 * (G.height : ℝ))) + 1))) := by
  obtain ⟨V, hV⟩ := exists_near_orthogonal_label_code B bits hbits
    ((1 - separation ^ 2 / 2) /
      (2 * (G.height : ℝ))) hdelta_pos hdelta_lt_one
  have hcontract := RankBudgetEmbedding.conditional_embedding_contract
    V separation G hsq hV
  exact ⟨V, hV, hcontract⟩

/-- The explicit subcritical dimension for the graded-signature embedding. -/
def gradedEmbeddingDimension (signatures B height : ℕ) (separation : ℝ) : ℕ :=
  signatures *
    (1 + ⌈32 * (height : ℝ) ^ 2 * ((B : ℝ) + 1) / (1 - separation ^ 2 / 2) ^ 2⌉₊)

/-- A binary name for each label suffices for an actual unit-ball code with
the prescribed subcritical gap and nonexpansion under every common word. -/
theorem exists_graded_signature_realization
    {State Label Signature Letter : Type*} [Fintype Signature] [DecidableEq Signature]
    (B : ℕ) (bits : Label → BinaryMessage B) (hbits : Function.Injective bits)
    (separation : ℝ) (hs : 0 < separation) (hsq : separation ^ 2 < 2)
    (G : RankBudgetEmbedding.GradedSystem (State := State) (Label := Label)
      (Signature := Signature) (Letter := Letter)) :
    ∃ E : State → EuclideanSpace ℝ
        (Fin (gradedEmbeddingDimension (Fintype.card Signature) B G.height separation)),
      (∀ x, ‖E x‖ ≤ 1) ∧ (∀ x y, x ≠ y → separation ≤ dist (E x) (E y)) ∧
      ∀ (word : List Letter) x y,
        dist (E (RankBudgetEmbedding.runWord G x word)) (E (RankBudgetEmbedding.runWord G y word)) ≤
          dist (E x) (E y) := by
  let q := 1 - separation ^ 2 / 2
  let delta := q / (2 * (G.height : ℝ))
  have hq : 0 < q := by dsimp [q]; linarith
  have hH : (1 : ℝ) ≤ G.height := by exact_mod_cast G.height_pos
  have hdelta : 0 < delta := div_pos hq (by positivity)
  have hdelta_lt : delta < 1 := by
    apply (div_lt_one (by positivity)).mpr
    dsimp [q]
    nlinarith
  obtain ⟨V, hV⟩ := exists_near_orthogonal_label_code B bits hbits delta hdelta hdelta_lt
  obtain ⟨hball, hgap, hword, _⟩ :=
    RankBudgetEmbedding.conditional_embedding_contract V separation G hsq.le hV
  let β := Signature × Fin (columnCount B delta + 1)
  have hcoords : Fintype.card β =
      gradedEmbeddingDimension (Fintype.card Signature) B G.height separation := by
    rw [Fintype.card_prod, Fintype.card_fin, gradedEmbeddingDimension]
    have hm : 8 * ((B : ℝ) + 1) / delta ^ 2 =
        32 * (G.height : ℝ) ^ 2 * ((B : ℝ) + 1) / q ^ 2 := by
      dsimp [delta]
      field_simp
      ring
    simp [columnCount, hm, q, Nat.add_comm]
  let I := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFinOfCardEq hcoords)
  let E := RankBudgetEmbedding.encode V separation G
  refine ⟨I ∘ E, ?_, ?_, ?_⟩
  · intro x
    simpa only [Function.comp_apply, I.norm_map] using hball x
  · intro x y h
    rw [Function.comp_apply, Function.comp_apply, I.dist_map, dist_eq_norm]
    exact (sq_le_sq₀ hs.le (norm_nonneg _)).mp (hgap x y h)
  · intro word x y
    simpa only [Function.comp_apply, I.dist_map, dist_eq_norm] using hword word x y

end

end WitnessGeometry.NearOrthogonalCode
