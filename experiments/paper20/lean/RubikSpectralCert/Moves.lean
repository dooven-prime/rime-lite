import Mathlib
import RubikSpectralCert.RepoData

/-!
# The 18 face moves, defined geometrically in Lean

A literal transcription of `CubieMove.from_rotation` (`rime/cubie.py`) and
`CubeBase.rotate_coord` / `CORNER_POS_SIGNS` / `EDGE_POS_SIGNS` (`rime/cube.py`):
cubie positions are sign vectors in `ℤ³`, a face turn rotates the affected
cubies about the axis, and orientation deltas follow the repo's twist rule.
`move_eq_repo` checks (by kernel evaluation) that the result coincides with
the data extracted from the repo's own `rho()` matrices.
-/

namespace RubikSpectralCert

abbrev V3 := ℤ × ℤ × ℤ

/-- `CORNER_POS_SIGNS` (URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB). -/
def cornerPos : Fin 8 → V3 :=
  ![(1,1,1), (-1,1,1), (-1,1,-1), (1,1,-1), (1,-1,1), (-1,-1,1), (-1,-1,-1), (1,-1,-1)]

/-- `EDGE_POS_SIGNS` (UR UF UL UB RF LF LB RB DR DF DL DB). -/
def edgePos : Fin 12 → V3 :=
  ![(1,1,0), (0,1,1), (-1,1,0), (0,1,-1), (1,0,1), (-1,0,1), (-1,0,-1), (1,0,-1),
    (1,-1,0), (0,-1,1), (-1,-1,0), (0,-1,-1)]

def coord (v : V3) : Fin 3 → ℤ := ![v.1, v.2.1, v.2.2]

/-- `CubeBase.rotate_coord`: a 90° rotation about `axis`, direction `dirSign = ±1`. -/
def rotateCoord (v : V3) (axis : Fin 3) (dirSign : ℤ) : V3 :=
  match axis with
  | 0 => if dirSign = 1 then (v.1, v.2.2, -v.2.1) else (v.1, -v.2.2, v.2.1)
  | 1 => if dirSign = 1 then (-v.2.2, v.2.1, v.1) else (v.2.2, v.2.1, -v.1)
  | 2 => if dirSign = 1 then (v.2.1, -v.1, v.2.2) else (-v.2.1, v.1, v.2.2)

/-- Corner twist increment of `from_rotation` for a cubie currently at `p`. -/
def twist (axis : Fin 3) (side signDir : ℤ) (turns : ℕ) (p : V3) : ZMod 3 :=
  let sa := Int.sign (coord p (axis + 1))
  let sb := Int.sign (coord p (axis + 2))
  if turns = 1 then
    (if axis = 0 then ((sa * sb * side : ℤ) : ZMod 3) else ((-sa * sb * side : ℤ) : ZMod 3))
  else ((-sa * sb * signDir : ℤ) : ZMod 3)

structure SimState where
  c : Fin 8 → V3
  e : Fin 12 → V3
  co : Fin 8 → ZMod 3
  eo : Fin 12 → ZMod 2

/-- One quarter-step of the `for _ in range(turns)` loop. -/
def simStep (axis : Fin 3) (side signDir : ℤ) (turns : ℕ) (s : SimState) : SimState where
  co := fun i => if axis ≠ 1 ∧ coord (cornerPos i) axis = side
    then s.co i + twist axis side signDir turns (s.c i) else s.co i
  eo := fun i => if axis = 2 ∧ coord (edgePos i) axis = side then s.eo i + 1 else s.eo i
  c := fun i => if coord (cornerPos i) axis = side then rotateCoord (s.c i) axis signDir else s.c i
  e := fun i => if coord (edgePos i) axis = side then rotateCoord (s.e i) axis signDir else s.e i

def findCorner (v : V3) : Fin 8 := ((List.finRange 8).find? (fun j => decide (cornerPos j = v))).getD 0
def findEdge (v : V3) : Fin 12 := ((List.finRange 12).find? (fun j => decide (edgePos j = v))).getD 0

/-- Cubie-level move data: position permutations and orientation deltas. -/
structure Move where
  cp : Fin 8 → Fin 8
  co : Fin 8 → ZMod 3
  ep : Fin 12 → Fin 12
  eo : Fin 12 → ZMod 2

/-- `CubieMove.from_rotation(axis, side, direction)`. -/
def faceMove (axis : Fin 3) (side dir : ℤ) : Move :=
  let turns := dir.natAbs % 4
  let signDir : ℤ := if 0 < dir then 1 else -1
  let s := (simStep axis side signDir turns)^[turns] ⟨cornerPos, edgePos, 0, 0⟩
  { cp := fun i => findCorner (s.c i), co := s.co, ep := fun i => findEdge (s.e i), eo := s.eo }

/-- The repo's generator order (`basic_generators`). -/
def genAxis (g : Fin 18) : Fin 3 := ⟨g.val / 6, by omega⟩
def genSide (g : Fin 18) : ℤ := if g.val % 6 < 3 then -1 else 1
def genDir (g : Fin 18) : ℤ := ![-1, 1, 2] ⟨g.val % 3, by omega⟩

/-- The 18 face-turn generators. -/
def move (g : Fin 18) : Move := faceMove (genAxis g) (genSide g) (genDir g)

/-- Quarter turns (direction ±1); the other six generators are half turns. -/
def IsQuarter (g : Fin 18) : Prop := g.val % 3 ≠ 2
instance : DecidablePred IsQuarter := fun g => inferInstanceAs (Decidable (g.val % 3 ≠ 2))

/-- **Target (1a).** The geometric Lean moves coincide with the generator data
read off the repository's `rho()` matrices. -/
theorem move_eq_repo : ∀ g : Fin 18,
    (move g).cp = Repo.cp g ∧ (move g).co = Repo.co g ∧
    (move g).ep = Repo.ep g ∧ (move g).eo = Repo.eo g := by
  decide

end RubikSpectralCert
