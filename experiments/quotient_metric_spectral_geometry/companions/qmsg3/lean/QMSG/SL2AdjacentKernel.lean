import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Trace

/-! A square-zero chart for SL(2) reduction from d*p to d, when p divides d.
No primality or expansion input is needed for this chart. -/

namespace QMSG.SL2Tower

open scoped Matrix MatrixGroups

abbrev Mat (n : ℕ) := Matrix (Fin 2) (Fin 2) (ZMod n)

def reduceLow (d p : ℕ) : ZMod (d * p) →+* ZMod d :=
  ZMod.castHom (dvd_mul_right d p) _

def reduceBase (d p : ℕ) : ZMod (d * p) →+* ZMod p :=
  ZMod.castHom (dvd_mul_left p d) _

def adjacentReduction (d p : ℕ) : SL(2, ZMod (d * p)) →* SL(2, ZMod d) :=
  Matrix.SpecialLinearGroup.map (reduceLow d p)

def baseReduction (d p : ℕ) : SL(2, ZMod (d * p)) →* SL(2, ZMod p) :=
  Matrix.SpecialLinearGroup.map (reduceBase d p)

section Scale

variable (d p : ℕ) [NeZero d] [NeZero p]

def scaleEntry (a : ZMod p) : ZMod (d * p) := ((d * a.val : ℕ) : ZMod (d * p))

theorem scaleEntry_reduceBase (x : ZMod (d * p)) :
    scaleEntry d p (reduceBase d p x) = (d : ZMod (d * p)) * x := by
  have hx : reduceBase d p x = (x.val : ZMod p) := by
    calc
      _ = reduceBase d p (x.val : ZMod (d * p)) :=
        congrArg _ (ZMod.natCast_zmod_val x).symm
      _ = _ := map_natCast (reduceBase d p) _
  have he : d * x.val = d * (x.val % p) + d * p * (x.val / p) := by
    calc
      _ = d * (x.val % p + p * (x.val / p)) := by rw [Nat.mod_add_div]
      _ = _ := by ring
  unfold scaleEntry
  rw [hx, ZMod.val_natCast]
  have hh := congrArg (fun n : ℕ => (n : ZMod (d * p))) he
  simpa using hh.symm

omit [NeZero d] [NeZero p] in
theorem reduceBase_surjective : Function.Surjective (reduceBase d p) :=
  ZMod.castHom_surjective _

@[simp] theorem scaleEntry_add (a b : ZMod p) :
    scaleEntry d p (a + b) = scaleEntry d p a + scaleEntry d p b := by
  obtain ⟨x, rfl⟩ := reduceBase_surjective d p a
  obtain ⟨y, rfl⟩ := reduceBase_surjective d p b
  rw [← map_add, scaleEntry_reduceBase, scaleEntry_reduceBase, scaleEntry_reduceBase, mul_add]

omit [NeZero d] [NeZero p] in
@[simp] theorem scaleEntry_zero : scaleEntry d p 0 = 0 := by
  simp [scaleEntry]

theorem scaleEntry_injective : Function.Injective (scaleEntry d p) := by
  intro a b h
  have hv (c : ZMod p) : (scaleEntry d p c).val = d * c.val := by
    rw [scaleEntry, ZMod.val_natCast, Nat.mod_eq_of_lt
      (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt c) (NeZero.pos d))]
  apply ZMod.val_injective p
  have he := congrArg ZMod.val h
  rw [hv, hv] at he
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos d) he

omit [NeZero d] in
@[simp] theorem reduceLow_scaleEntry (a : ZMod p) :
    reduceLow d p (scaleEntry d p a) = 0 := by
  simp [scaleEntry]

theorem exists_scaleEntry_iff (x : ZMod (d * p)) :
    (∃ a : ZMod p, scaleEntry d p a = x) ↔ reduceLow d p x = 0 := by
  refine ⟨fun ⟨a, ha⟩ => ha ▸ reduceLow_scaleEntry d p a, fun hx => ?_⟩
  have hv : (x.val : ZMod d) = 0 := by
    calc
      _ = reduceLow d p (x.val : ZMod (d * p)) := (map_natCast (reduceLow d p) _).symm
      _ = 0 := by simpa only [ZMod.natCast_zmod_val] using hx
  obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff _ _).mp hv
  have he := ZMod.val_lt x
  rw [ha] at he
  have hlt : a < p := Nat.lt_of_mul_lt_mul_left he
  refine ⟨(a : ZMod p), ?_⟩
  rw [scaleEntry, ZMod.val_natCast, Nat.mod_eq_of_lt hlt, ← ha, ZMod.natCast_zmod_val]

theorem scaleEntry_mul_left (x : ZMod (d * p)) (a : ZMod p) :
    x * scaleEntry d p a = scaleEntry d p (reduceBase d p x * a) := by
  obtain ⟨y, rfl⟩ := reduceBase_surjective d p a
  rw [← map_mul, scaleEntry_reduceBase, scaleEntry_reduceBase]
  ring

omit [NeZero d] [NeZero p] in
@[simp] theorem scaleEntry_mul_scaleEntry (hpd : p ∣ d) (a b : ZMod p) :
    scaleEntry d p a * scaleEntry d p b = 0 := by
  have hd : ((d : ZMod (d * p)) * d) = 0 := by
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    exact Nat.mul_dvd_mul_left d hpd
  unfold scaleEntry
  push_cast
  calc
    _ = ((d : ZMod (d * p)) * d) * (a.val * b.val) := by ring
    _ = 0 := by rw [hd, zero_mul]

def scaleMatrix (A : Mat p) : Mat (d * p) := fun i j => scaleEntry d p (A i j)

theorem scaleMatrix_injective : Function.Injective (scaleMatrix d p) := by
  intro A B h
  ext i j
  apply scaleEntry_injective d p
  exact congrFun (congrFun h i) j

@[simp] theorem scaleMatrix_add (A B : Mat p) :
    scaleMatrix d p (A + B) = scaleMatrix d p A + scaleMatrix d p B := by
  ext i j
  exact scaleEntry_add d p (A i j) (B i j)

omit [NeZero d] [NeZero p] in
@[simp] theorem scaleMatrix_zero : scaleMatrix d p (0 : Mat p) = 0 := by
  ext i j
  exact scaleEntry_zero d p

omit [NeZero d] [NeZero p] in
theorem scaleMatrix_mul_scaleMatrix (hpd : p ∣ d) (A B : Mat p) :
    scaleMatrix d p A * scaleMatrix d p B = 0 := by
  ext i j
  simp [Matrix.mul_apply, scaleMatrix, scaleEntry_mul_scaleEntry d p hpd]

theorem det_one_add_scaleMatrix (hpd : p ∣ d) (A : Mat p) :
    (1 + scaleMatrix d p A).det = 1 + scaleEntry d p A.trace := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
    Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), zero_add, scaleMatrix,
    Matrix.trace, Fin.sum_univ_two, scaleEntry_add]
  calc
    _ = 1 + scaleEntry d p (A 0 0) + scaleEntry d p (A 1 1) +
        scaleEntry d p (A 0 0) * scaleEntry d p (A 1 1) -
        scaleEntry d p (A 0 1) * scaleEntry d p (A 1 0) := by ring
    _ = _ := by simp [scaleEntry_mul_scaleEntry d p hpd, add_assoc]

end Scale

/-- The additive group of trace-zero matrices. -/
def traceZero (p : ℕ) : AddSubgroup (Mat p) where
  carrier := {A | A.trace = 0}
  zero_mem' := by simp
  add_mem' := by
    intro A B hA hB
    change (A + B).trace = 0
    rw [Matrix.trace_add, hA, hB, add_zero]
  neg_mem' := by
    intro A hA
    change (-A).trace = 0
    rw [Matrix.trace_neg, hA, neg_zero]

variable (d p : ℕ) [NeZero d] [NeZero p]

def adjacentChart (hpd : p ∣ d) (A : traceZero p) : SL(2, ZMod (d * p)) :=
  ⟨1 + scaleMatrix d p A.val, by
    rw [det_one_add_scaleMatrix d p hpd]
    have hA : A.val.trace = 0 := A.property
    simp [hA]⟩

theorem adjacentChart_injective (hpd : p ∣ d) : Function.Injective (adjacentChart d p hpd) := by
  intro A B h
  apply Subtype.ext
  apply scaleMatrix_injective d p
  have he : 1 + scaleMatrix d p A.val = 1 + scaleMatrix d p B.val := congrArg Subtype.val h
  exact add_left_cancel he

@[simp] theorem adjacentReduction_chart (hpd : p ∣ d) (A : traceZero p) :
    adjacentReduction d p (adjacentChart d p hpd A) = 1 := by
  apply Subtype.ext
  change (reduceLow d p).mapMatrix (1 + scaleMatrix d p A.val) = 1
  have hh : (reduceLow d p).mapMatrix (scaleMatrix d p A.val) = 0 := by
    ext i j
    exact reduceLow_scaleEntry d p (A.val i j)
  rw [map_add, map_one, hh, add_zero]

theorem adjacentChart_add (hpd : p ∣ d) (A B : traceZero p) :
    adjacentChart d p hpd (A + B) = adjacentChart d p hpd A * adjacentChart d p hpd B := by
  apply Subtype.ext
  change 1 + scaleMatrix d p (A.val + B.val) =
    (1 + scaleMatrix d p A.val) * (1 + scaleMatrix d p B.val)
  rw [scaleMatrix_add, add_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    scaleMatrix_mul_scaleMatrix d p hpd, add_zero]
  abel

theorem exists_adjacentChart (hpd : p ∣ d) (g : SL(2, ZMod (d * p)))
    (hg : adjacentReduction d p g = 1) : ∃ A : traceZero p, adjacentChart d p hpd A = g := by
  have hr : (reduceLow d p).mapMatrix (g.val - 1) = 0 := by
    have he : (reduceLow d p).mapMatrix g.val = 1 := congrArg Subtype.val hg
    rw [map_sub, he, map_one, sub_self]
  have hex (i j : Fin 2) : ∃ a, scaleEntry d p a = (g.val - 1) i j :=
    (exists_scaleEntry_iff d p _).2 (congrFun (congrFun hr i) j)
  choose A hA using hex
  have he : 1 + scaleMatrix d p A = g.val := by
    have he' : scaleMatrix d p A = g.val - 1 := by
      ext i j
      exact hA i j
    rw [he']
    abel
  have hdet := det_one_add_scaleMatrix d p hpd A
  rw [he, g.property] at hdet
  have hz : scaleEntry d p (Matrix.trace A) = 0 := by
    exact add_left_cancel (hdet.symm.trans (add_zero 1).symm)
  have ht : Matrix.trace A = 0 := scaleEntry_injective d p (hz.trans (scaleEntry_zero d p).symm)
  exact ⟨⟨A, ht⟩, Subtype.ext he⟩

/-- The actual kernel subgroup of entrywise reduction, not just an
abstract isomorphism between groups of the same cardinality. -/
noncomputable def adjacentKernelEquiv (hpd : p ∣ d) :
    Multiplicative (traceZero p) ≃* (adjacentReduction d p).ker := by
  let f : Multiplicative (traceZero p) →* (adjacentReduction d p).ker :=
    { toFun := fun A => ⟨adjacentChart d p hpd A.toAdd, adjacentReduction_chart d p hpd A.toAdd⟩
      map_one' := by apply Subtype.ext; apply Subtype.ext; change 1 + scaleMatrix d p 0 = 1; simp
      map_mul' A B := Subtype.ext (adjacentChart_add d p hpd A.toAdd B.toAdd) }
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro A B h
    exact adjacentChart_injective d p hpd (congrArg Subtype.val h)
  · intro g
    obtain ⟨A, hA⟩ := exists_adjacentChart d p hpd g.val g.property
    exact ⟨Multiplicative.ofAdd A, Subtype.ext hA⟩

/-- Adjacent levels p^(t+2) and p^(t+1), with the higher modulus
written as p^(t+1) * p so the reduction is literal. -/
noncomputable def primePowerAdjacentKernelEquiv (t : ℕ) :
    Multiplicative (traceZero p) ≃* (adjacentReduction (p ^ (t + 1)) p).ker :=
  adjacentKernelEquiv (p ^ (t + 1)) p (dvd_pow_self p (Nat.succ_ne_zero t))

end QMSG.SL2Tower
