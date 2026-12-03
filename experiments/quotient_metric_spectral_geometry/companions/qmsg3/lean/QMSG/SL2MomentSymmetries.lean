import QMSG.JointGeodesicHistogram
import QMSG.SL2AdjointAction

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups
open QMSG.MarkedWalk QMSG.OrbitMoments QMSG.ModThreeSymmetries

private theorem exists_conjugator_of_mem {G : Type*} [Group G] [Fintype G]
    {g h : G} (hg : g ∈ conjugateFinset h) : ∃ x : G, x⁻¹ * h * x = g := by
  classical
  obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hg
  exact ⟨x, hx⟩

private def turnMat {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R := !![A 1 1, -A 1 0; -A 0 1, A 0 0]

private def signMat {R : Type*} [Neg R] (A : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R := !![A 0 0, -A 0 1; -A 1 0, A 1 1]

private theorem signMat_det {R : Type*} [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) :
    (signMat A).det = A.det := by
  simp [Matrix.det_fin_two, signMat]

def turnSL (n : ℕ) : SL(2, ZMod n) ≃* SL(2, ZMod n) where
  toFun g := ⟨turnMat g.val, by
    have hg := g.property
    rw [Matrix.det_fin_two] at hg ⊢
    simp [turnMat]
    linear_combination hg⟩
  invFun g := ⟨turnMat g.val, by
    have hg := g.property
    rw [Matrix.det_fin_two] at hg ⊢
    simp [turnMat]
    linear_combination hg⟩
  left_inv g := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat]
  right_inv g := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [turnMat]
  map_mul' g h := by
    apply Subtype.ext
    change turnMat (g.val * h.val) = turnMat g.val * turnMat h.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [turnMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

def signSL (n : ℕ) : SL(2, ZMod n) ≃* SL(2, ZMod n) where
  toFun g := ⟨signMat g.val, (signMat_det g.val).trans g.property⟩
  invFun g := ⟨signMat g.val, (signMat_det g.val).trans g.property⟩
  left_inv g := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [signMat]
  right_inv g := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp [signMat]
  map_mul' g h := by
    apply Subtype.ext
    change signMat (g.val * h.val) = signMat g.val * signMat h.val
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [signMat, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The four ordered elementary marks U, U⁻¹, V, V⁻¹. -/
def elementaryLabels (n : ℕ) : Fin 4 → SL(2, ZMod n) :=
  ![⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, -1; 0, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩,
    ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩]

def inverseMark : Fin 4 ≃ Fin 4 := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
def turnMark : Fin 4 ≃ Fin 4 := (Equiv.swap 0 3).trans (Equiv.swap 1 2)

theorem elementaryLabels_inverse (n : ℕ) (i : Fin 4) :
    elementaryLabels n (inverseMark i) = (elementaryLabels n i)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Subtype.ext
  change (elementaryLabels n (inverseMark i)).val * (elementaryLabels n i).val = 1
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [inverseMark, Equiv.swap_apply_def, elementaryLabels,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem elementaryLabels_turn (n : ℕ) (i : Fin 4) :
    elementaryLabels n (turnMark i) = turnSL n (elementaryLabels n i) := by
  apply Subtype.ext
  change (elementaryLabels n (turnMark i)).val = turnMat (elementaryLabels n i).val
  fin_cases i <;> simp [turnMark, Equiv.swap_apply_def, elementaryLabels, turnMat]

theorem elementaryLabels_sign (n : ℕ) (i : Fin 4) :
    elementaryLabels n (inverseMark i) = signSL n (elementaryLabels n i) := by
  apply Subtype.ext
  change (elementaryLabels n (inverseMark i)).val = signMat (elementaryLabels n i).val
  fin_cases i <;> simp [inverseMark, Equiv.swap_apply_def, elementaryLabels, signMat]

def tangentMatrix (t : Tangent) : traceZero 3 :=
  ⟨!![t.1, t.2.1; t.2.2, -t.1], by
    change (Matrix.trace (!![t.1, t.2.1; t.2.2, -t.1] : Mat 3)) = 0
    simp [Matrix.trace, Fin.sum_univ_two]⟩

def tangentCoords (A : traceZero 3) : Tangent := (A.val 0 0, A.val 0 1, A.val 1 0)

@[simp] theorem tangentMatrix_coords (A : traceZero 3) : tangentMatrix (tangentCoords A) = A := by
  have ht : A.val.trace = 0 := A.property
  simp [Matrix.trace, Fin.sum_univ_two] at ht
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tangentMatrix, tangentCoords]
  exact (eq_neg_of_add_eq_zero_right ht).symm

theorem tangent_det (t : Tangent) : discriminant t = -(tangentMatrix t).val.det := by
  simp [discriminant, tangentMatrix, Matrix.det_fin_two]
  ring

variable (d : ℕ) [NeZero d]

def tangentChart (hd : 3 ∣ d) (t : Tangent) : SL(2, ZMod (d*3)) :=
  adjacentChart d 3 hd (tangentMatrix t)

private theorem scaleEntry_neg_three (x : ZMod 3) :
    scaleEntry d 3 (-x) = -scaleEntry d 3 x := by
  apply eq_neg_of_add_eq_zero_left
  rw [← scaleEntry_add, neg_add_cancel, scaleEntry_zero]

theorem turn_tangentChart (hd : 3 ∣ d) (t : Tangent) :
    turnSL (d*3) (tangentChart d hd t) = tangentChart d hd (turn t) := by
  apply Subtype.ext
  change turnMat (1 + scaleMatrix d 3 (tangentMatrix t).val) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [turnMat, turn, tangentChart, adjacentChart, tangentMatrix, scaleMatrix,
      scaleEntry_neg_three]

theorem sign_tangentChart (hd : 3 ∣ d) (t : Tangent) :
    signSL (d*3) (tangentChart d hd t) = tangentChart d hd (sign t) := by
  apply Subtype.ext
  change signMat (1 + scaleMatrix d 3 (tangentMatrix t).val) = _
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [signMat, sign, tangentChart, adjacentChart, tangentMatrix, scaleMatrix,
      scaleEntry_neg_three]

theorem inverse_tangentChart (hd : 3 ∣ d) (t : Tangent) :
    (tangentChart d hd t)⁻¹ = tangentChart d hd (neg t) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  have ht : tangentMatrix (neg t) = -tangentMatrix t := by
    apply Subtype.ext
    ext i j
    fin_cases i <;> fin_cases j <;> simp [tangentMatrix, neg]
  simp only [tangentChart, ht, ← adjacentChart_add, neg_add_cancel]
  apply Subtype.ext
  change 1 + scaleMatrix d 3 0 = 1
  simp

theorem count_tangent_symmetries [Fintype (SL(2, ZMod (d*3)))] (hd : 3 ∣ d) (L : ℕ) (t : Tangent) :
    let c := fun x => count (elementaryLabels (d*3)) L 1 (tangentChart d hd x)
    c (neg t) = c t ∧ c (turn t) = c t ∧ c (sign t) = c t := by
  dsimp
  rw [← inverse_tangentChart, ← turn_tangentChart, ← sign_tangentChart]
  refine ⟨count_inverse_of_symmetric_marks _ inverseMark (elementaryLabels_inverse _) _ _, ?_, ?_⟩
  · simpa using count_mulEquiv_of_markPermutation _ (turnSL (d*3)) turnMark
      (elementaryLabels_turn _) L 1 (tangentChart d hd t)
  · simpa using count_mulEquiv_of_markPermutation _ (signSL (d*3)) inverseMark
      (elementaryLabels_sign _) L 1 (tangentChart d hd t)

private theorem adjoint_discriminant (s : SL(2, ZMod 3)) (t : Tangent) :
    discriminant (tangentCoords (adjoint 3 s (tangentMatrix t))) = discriminant t := by
  rw [tangent_det, tangentMatrix_coords, tangent_det]
  change -(s.val * (tangentMatrix t).val * s⁻¹.val).det = _
  simp only [Matrix.det_mul, s.property, (s⁻¹).property, one_mul, mul_one]

/-- Any endpoint statistic of the entire marked count sequence has
at most three distinct values on an adjacent orbit at p = 3.
The bound is independent of the lower modulus d. -/
theorem modThree_orbit_profile_support_le_three [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (h : SL(2, ZMod (d*3))) (hh : adjacentReduction d 3 h = 1)
    (F : (ℕ → ℤ) → ℤ) :
    (histogram (fun g : ↥(conjugateFinset h) =>
      F (fun L => count (elementaryLabels (d*3)) L 1 g.val))).toFinset.card ≤ 3 := by
  classical
  obtain ⟨A, hA⟩ := exists_adjacentChart d 3 hd h hh
  let t := tangentCoords A
  have ht : tangentChart d hd t = h := by simpa [t, tangentChart] using hA
  have hcover (g : ↥(conjugateFinset h)) :
      ∃ y : Tangent, tangentChart d hd y = g.val ∧ discriminant y = discriminant t := by
    obtain ⟨x, hx⟩ := exists_conjugator_of_mem g.property
    let s := baseReduction d 3 x⁻¹
    let B := adjoint 3 s (tangentMatrix t)
    refine ⟨tangentCoords B, ?_, adjoint_discriminant s t⟩
    rw [tangentChart, tangentMatrix_coords, ← adjacentChart_conjugate d 3 hd x⁻¹]
    change x⁻¹ * tangentChart d hd t * (x⁻¹)⁻¹ = g.val
    rwa [ht, inv_inv]
  choose t' he hD using hcover
  let f (y : Tangent) := F (fun L => count (elementaryLabels (d*3)) L 1 (tangentChart d hd y))
  have he' : (fun g : ↥(conjugateFinset h) =>
      F (fun L => count (elementaryLabels (d*3)) L 1 g.val)) = f ∘ t' := by
    funext g
    simp [f, he]
  rw [he']
  exact histogram_support_card_le_three t' _ hD f
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).1))
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).2.1))
    (fun y => congrArg F (funext fun L => (count_tangent_symmetries d hd L y).2.2))

theorem modThree_cumulative_support_le_three [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (h : SL(2, ZMod (d*3))) (hh : adjacentReduction d 3 h = 1) (L : ℕ) :
    (histogram (encodePair (countBase (Fin 4) L) ∘
      cumulativeProfile (elementaryLabels (d*3)) h L)).toFinset.card ≤ 3 :=
  modThree_orbit_profile_support_le_three d hd h hh
    (fun c => encodePair (countBase (Fin 4) L)
      (∑ t ∈ Finset.range (L+1), c t, ∑ t ∈ Finset.range L, c t))

/-- Five positive total degrees suffice for the actual marked system,
among the profiles with at most three distinct encoded values. -/
theorem modThree_histogram_eq_of_five_mixed_traces [Fintype (SL(2, ZMod (d*3)))]
    (hd : 3 ∣ d) (h : SL(2, ZMod (d*3))) (hh : adjacentReduction d 3 h = 1)
    (L : ℕ) (f : Fin 4 → SL(2, ZMod (d*3)))
    (hf : (histogram (encodePair (countBase (Fin 4) L) ∘ cumulativeProfile f h L)).toFinset.card ≤ 3)
    (he : ∀ u v, 0 < u + v → u + v ≤ 5 →
      mixedCumulativeTrace (elementaryLabels (d*3)) L u v h = mixedCumulativeTrace f L u v h) :
    (Finset.univ : Finset ↥(conjugateFinset h)).val.map
        (cumulativeProfile (elementaryLabels (d*3)) h L) =
      (Finset.univ : Finset ↥(conjugateFinset h)).val.map (cumulativeProfile f h L) := by
  apply cumulative_histogram_eq_of_mixed_traces _ _ h L 3 (by decide)
    (modThree_cumulative_support_le_three d hd h hh L) hf
  intro u v hpos hle
  apply he u v hpos
  exact hle.trans (min_le_right _ _)

end QMSG.SL2Tower
