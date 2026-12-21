import Mathlib
import ComposableWitnessGeometry.OrderedPathContraction

/-!
# Coordinates obtained by cutting a cyclic boundary

The surviving boundary is sent to the wrap edge `n - 1 -> 0`. Every other
cyclic boundary becomes an ordinary successor edge in the finite path.
-/

namespace ComposableWitnessGeometry.SurvivorCut

variable {n : ℕ} [NeZero n]

/-- The vertex coordinate after cutting the cycle at the boundary starting at
`survivor`. -/
def coordinate (survivor vertex : ZMod n) : ℕ :=
  (vertex - (survivor + 1)).val

/-- The source vertex at a given coordinate after cutting at `survivor`. -/
def vertexAtCut (survivor : ZMod n) (i : ℕ) : ZMod n :=
  (i : ZMod n) + (survivor + 1)

omit [NeZero n] in
theorem coordinate_vertexAtCut (survivor : ZMod n) {i : ℕ} (hi : i < n) :
    coordinate (n := n) survivor (vertexAtCut survivor i) = i := by
  simp [coordinate, vertexAtCut, ZMod.val_natCast_of_lt hi]

omit [NeZero n] in
theorem vertexAtCut_succ (survivor : ZMod n) (i : ℕ) :
    vertexAtCut survivor (i + 1) = vertexAtCut survivor i + 1 := by
  change ((↑(i + 1) : ZMod n) + (survivor + 1)) =
    ((↑i : ZMod n) + (survivor + 1)) + 1
  push_cast
  ring

/-- The first marked edge at or to the right of a path vertex. If there is no
such edge, the value is a harmless default; applications provide the final
edge `n - 1` as a marker, so this branch is unreachable there. -/
noncomputable def firstMarkedEdge (marks : Finset ℕ) (i : ℕ) : ℕ :=
  if h : (marks.filter fun j => i ≤ j).Nonempty then
    (marks.filter fun j => i ≤ j).min' h
  else 0

theorem firstMarkedEdge_mem {marks : Finset ℕ} {i top : ℕ}
    (htop : top ∈ marks) (hi : i ≤ top) :
    firstMarkedEdge marks i ∈ marks ∧ i ≤ firstMarkedEdge marks i ∧
      ∀ j, j ∈ marks → i ≤ j → firstMarkedEdge marks i ≤ j := by
  have hnonempty : (marks.filter fun j => i ≤ j).Nonempty := by
    exact ⟨top, Finset.mem_filter.mpr ⟨htop, hi⟩⟩
  have hmem : (marks.filter fun j => i ≤ j).min' hnonempty ∈
      marks.filter fun j => i ≤ j := Finset.min'_mem _ _
  have hleast : ∀ j ∈ marks.filter (fun j => i ≤ j),
      (marks.filter fun j => i ≤ j).min' hnonempty ≤ j := by
    intro j hj
    exact Finset.min'_le _ _ hj
  have hresult : firstMarkedEdge marks i =
      (marks.filter fun j => i ≤ j).min' hnonempty := by
    simp [firstMarkedEdge, hnonempty]
  refine ⟨?_, ?_, ?_⟩
  · rw [hresult]
    exact (Finset.mem_filter.mp hmem).1
  · rw [hresult]
    exact (Finset.mem_filter.mp hmem).2
  · intro j hj hji
    rw [hresult]
    exact hleast j (Finset.mem_filter.mpr ⟨hj, hji⟩)

/-- If marked edges are exactly the cuts between equivalence classes, two
vertices lie in the same class precisely when their first marked edge to the
right agrees. -/
theorem sameClass_iff_firstMarkedEdge_eq
    {n : ℕ} (marks : Finset ℕ) (same : ℕ → ℕ → Prop)
    (hrefl : ∀ i, i < n → same i i)
    (hsymm : ∀ i j, i < n → j < n → same i j → same j i)
    (htrans : ∀ i j k, i < n → j < n → k < n → same i j → same j k → same i k)
    (hlocal : ∀ k, k < n - 1 → (same k (k + 1) ↔ k ∉ marks))
    (hseparate : ∀ i j, i < n → j < n → i ∈ marks → j ∈ marks →
      same i j → i = j)
    (htop : n - 1 ∈ marks) {i j : ℕ} (hi : i < n) (hj : j < n) :
    same i j ↔ firstMarkedEdge marks i = firstMarkedEdge marks j := by
  have htop_i : i ≤ n - 1 := by omega
  have htop_j : j ≤ n - 1 := by omega
  obtain ⟨bi_mem, hi_bi, bi_least⟩ := firstMarkedEdge_mem htop htop_i
  obtain ⟨bj_mem, hj_bj, bj_least⟩ := firstMarkedEdge_mem htop htop_j
  have hbi_lt : firstMarkedEdge marks i < n := by
    have := bi_least (n - 1) htop (by omega)
    omega
  have hbj_lt : firstMarkedEdge marks j < n := by
    have := bj_least (n - 1) htop (by omega)
    omega
  have hwalk : ∀ start finish, start < n → finish < n → start ≤ finish →
      finish = firstMarkedEdge marks start → same start finish := by
    intro start finish hstart hfinish hsf hfirst
    obtain ⟨_, _, hstart_least⟩ :=
      firstMarkedEdge_mem (i := start) htop (by omega)
    let distance := finish - start
    have hdecomp : start + distance = finish := by
      dsimp [distance]
      omega
    have hiterate : ∀ d, start + d ≤ finish → same start (start + d) := by
      intro d
      induction d with
      | zero =>
          intro _
          simpa using hrefl start hstart
      | succ d ih =>
          intro hbound
          have hprev : start + d ≤ finish := by omega
          have hprevSame := ih hprev
          have hedge_lt : start + d < n - 1 := by omega
          have hnot : start + d ∉ marks := by
            intro hmem
            have hmin := hstart_least (start + d) hmem (by omega)
            have hfinish_le : finish ≤ start + d := by
              calc
                finish = firstMarkedEdge marks start := hfirst
                _ ≤ start + d := hmin
            omega
          have hedge := (hlocal (start + d) hedge_lt).2 hnot
          exact htrans start (start + d) (start + d + 1)
            hstart (by omega) (by omega) hprevSame hedge
    rw [← hdecomp]
    exact hiterate distance (by omega)
  constructor
  · intro hij
    have hleft := hwalk i (firstMarkedEdge marks i) hi hbi_lt hi_bi rfl
    have hright := hwalk j (firstMarkedEdge marks j) hj hbj_lt hj_bj rfl
    have hbi_j : same (firstMarkedEdge marks i) j :=
      htrans _ i j hbi_lt hi hj (hsymm i _ hi hbi_lt hleft) hij
    have hsame : same (firstMarkedEdge marks i) (firstMarkedEdge marks j) :=
      htrans _ j _ hbi_lt hj hbj_lt hbi_j hright
    exact hseparate _ _ hbi_lt hbj_lt bi_mem bj_mem hsame
  · intro heq
    have hleft := hwalk i (firstMarkedEdge marks i) hi hbi_lt hi_bi rfl
    have hright := hwalk j (firstMarkedEdge marks j) hj hbj_lt hj_bj rfl
    have hright' : same (firstMarkedEdge marks i) j := by
      rw [heq]
      exact hsymm j _ hj hbj_lt hright
    exact htrans i (firstMarkedEdge marks i) j hi hbi_lt hj hleft
      hright'

private theorem connectedByDeleted_iff_firstMarkedEdge_eq_of_le
    {n : ℕ} (marks : Finset ℕ) (htop : n - 1 ∈ marks)
    {i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≤ j) :
    OrderedPathContraction.connectedByDeleted (Finset.range (n - 1) \ marks) i j ↔
      firstMarkedEdge marks i = firstMarkedEdge marks j := by
  obtain ⟨bi_mem, hi_bi, bi_least⟩ := firstMarkedEdge_mem (i := i) htop (by omega)
  obtain ⟨bj_mem, hj_bj, bj_least⟩ := firstMarkedEdge_mem (i := j) htop (by omega)
  constructor
  · intro hconnected
    have hbi_le_bj : firstMarkedEdge marks i ≤ firstMarkedEdge marks j :=
      bi_least _ bj_mem (le_trans hij hj_bj)
    by_contra hne
    have hbi_lt_bj : firstMarkedEdge marks i < firstMarkedEdge marks j :=
      Nat.lt_of_le_of_ne hbi_le_bj hne
    have hbi_lt_j : firstMarkedEdge marks i < j := by
      by_contra hnot
      have hj_le_bi : j ≤ firstMarkedEdge marks i := by omega
      have hbj_le_bi := bj_least _ bi_mem hj_le_bi
      omega
    have hbi_deleted : firstMarkedEdge marks i ∈ Finset.range (n - 1) \ marks := by
      rw [OrderedPathContraction.connectedByDeleted, if_pos hij] at hconnected
      have := hconnected (firstMarkedEdge marks i) hi_bi hbi_lt_j
      exact this
    exact (Finset.mem_sdiff.mp hbi_deleted).2 bi_mem
  · intro heq
    rw [OrderedPathContraction.connectedByDeleted, if_pos hij]
    intro edge hleft hright
    have hnotmark : edge ∉ marks := by
      intro hmark
      have hleast := bi_least edge hmark hleft
      have hj_le_bj : j ≤ firstMarkedEdge marks j := hj_bj
      rw [← heq] at hj_le_bj
      omega
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_range.mpr (by omega), hnotmark⟩

/-- A path with cuts at `marks` has the same components as the equivalence
classes selected by the first marked edge to the right. -/
theorem connectedByDeleted_iff_firstMarkedEdge_eq
    {n : ℕ} (marks : Finset ℕ) (htop : n - 1 ∈ marks)
    {i j : ℕ} (hi : i < n) (hj : j < n) :
    OrderedPathContraction.connectedByDeleted (Finset.range (n - 1) \ marks) i j ↔
      firstMarkedEdge marks i = firstMarkedEdge marks j := by
  by_cases hij : i ≤ j
  · exact connectedByDeleted_iff_firstMarkedEdge_eq_of_le marks htop hi hj hij
  · have hji : j ≤ i := by omega
    have hreverse := connectedByDeleted_iff_firstMarkedEdge_eq_of_le
      marks htop hj hi hji
    constructor
    · intro hconnected
      have hsymm := OrderedPathContraction.connectedByDeleted_symm _ _ _ hconnected
      exact hreverse.mp hsymm |>.symm
    · intro heq
      have hreverseConnected := hreverse.mpr heq.symm
      exact OrderedPathContraction.connectedByDeleted_symm _ _ _ hreverseConnected

theorem coordinate_injective (survivor : ZMod n) :
    Function.Injective (coordinate (n := n) survivor) := by
  intro u v huv
  have hsub : u - (survivor + 1) = v - (survivor + 1) :=
    ZMod.val_injective n huv
  have h := congrArg (fun z : ZMod n => z + (survivor + 1)) hsub
  simpa using h

omit [NeZero n] in
theorem coordinate_survivor_edge (survivor : ZMod n) (hn : 2 ≤ n) :
    coordinate (n := n) survivor survivor = n - 1 := by
  have hsucc : n = (n - 1).succ := by omega
  have hneg : (-1 : ZMod n).val = n - 1 := by
    rw [hsucc, ZMod.val_neg_one]
    omega
  unfold coordinate
  rw [show survivor - (survivor + 1) = (-1 : ZMod n) by ring, hneg]

theorem vertexAtCut_last_eq_survivor (survivor : ZMod n) (hn : 2 ≤ n) :
    vertexAtCut survivor (n - 1) = survivor := by
  apply coordinate_injective survivor
  rw [coordinate_vertexAtCut survivor (by omega), coordinate_survivor_edge survivor hn]

/-- Cutting at the standard boundary `n - 1` leaves the original natural
vertex labels as path coordinates. -/
theorem coordinate_last_cut_eq_val (vertex : ZMod n) :
    coordinate (n := n) ((n - 1 : ℕ) : ZMod n) vertex = vertex.val := by
  have hcut : ((n - 1 : ℕ) : ZMod n) + 1 = 0 := by
    have hnat : (n - 1) + 1 = n := by
      have hnpos := NeZero.ne n
      omega
    calc
      ((n - 1 : ℕ) : ZMod n) + 1 = (((n - 1) + 1 : ℕ) : ZMod n) := by simp
      _ = (n : ZMod n) := by rw [hnat]
      _ = 0 := by simp
  unfold coordinate
  rw [hcut, sub_zero]

theorem coordinate_next_edge (survivor edge : ZMod n) (hn : 2 ≤ n)
    (hne : edge ≠ survivor) :
    coordinate (n := n) survivor (edge + 1) =
      coordinate (n := n) survivor edge + 1 := by
  let shifted := edge - (survivor + 1)
  have hshifted_ne : shifted ≠ (-1 : ZMod n) := by
    intro h
    apply hne
    have h' : edge - (survivor + 1) = (-1 : ZMod n) := by
      simpa [shifted] using h
    calc
      edge = (edge - (survivor + 1)) + (survivor + 1) := by simp
      _ = (-1 : ZMod n) + (survivor + 1) := by rw [h']
      _ = survivor := by ring
  have hval_ne : shifted.val ≠ n - 1 := by
    intro hval
    have hsucc : n = (n - 1).succ := by omega
    have hneg : (-1 : ZMod n).val = n - 1 := by
      rw [hsucc, ZMod.val_neg_one]
      omega
    have hvalues : shifted.val = (-1 : ZMod n).val := hval.trans hneg.symm
    exact hshifted_ne (ZMod.val_injective n hvalues)
  have hsum : shifted.val + 1 < n := by
    have hlt := ZMod.val_lt shifted
    omega
  have hone : (1 : ZMod n).val = 1 := by
    rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hval_add : (shifted + 1).val = shifted.val + 1 := by
    rw [ZMod.val_add_of_lt (by simpa [hone] using hsum), hone]
  have htranslate : (edge + 1) - (survivor + 1) = shifted + 1 := by
    dsimp [shifted]
    ring
  unfold coordinate
  rw [htranslate, hval_add]

theorem coordinate_range (survivor vertex : ZMod n) :
    coordinate (n := n) survivor vertex < n :=
  ZMod.val_lt _

theorem vertexAtCut_coordinate (survivor vertex : ZMod n) :
    vertexAtCut survivor (coordinate (n := n) survivor vertex) = vertex := by
  apply coordinate_injective survivor
  rw [coordinate_vertexAtCut survivor (coordinate_range survivor vertex)]

end ComposableWitnessGeometry.SurvivorCut
