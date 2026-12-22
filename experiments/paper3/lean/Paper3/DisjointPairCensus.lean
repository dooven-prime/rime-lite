import Paper2.Interface

/-!
# Exact graph-distance census for disjoint physical-block supports

This module isolates the finite census from the 228-dimensional composition
proofs.  It reads the exact Paper II projector masks and the exact canonical
support graph, then checks the 13 unordered pairs with disjoint physical-block
support by their shortest graph distance.
-/

namespace Paper3

open Paper2

/-- Occupancy of one of the four physical blocks, computed from Paper II's exact masks. -/
def censusBlockOccupied (b : Fin 4) (s : Fin 9) : Bool :=
  match b.val with
  | 0 => (List.finRange 8).any fun j => decide (Paper2.maskCp s j ≠ 0)
  | 1 => (List.finRange 12).any fun j => decide (Paper2.maskEp s j ≠ 0)
  | 2 => (List.finRange 8).any fun j => decide (Paper2.maskCo s j ≠ 0)
  | _ => (List.finRange 12).any fun j => decide (Paper2.maskEo s j ≠ 0)

/-- Endpoint sectors have disjoint physical-block support. -/
def censusDisjointSupport (s t : Fin 9) : Bool :=
  (List.finRange 4).all fun b =>
    !(censusBlockOccupied b s && censusBlockOccupied b t)

/-- Exact undirected direct-support adjacency from Paper II's certified edge table. -/
def censusAdjacent (s t : Fin 9) : Bool :=
  Paper2.isCanonicalEdge s t || Paper2.isCanonicalEdge t s

theorem censusAdjacent_eq_anyBlockEdge (s t : Fin 9) :
    censusAdjacent s t = Paper2.anyBlockEdge s t := by
  rw [Paper2.anyBlockEdge_symm_canonical]
  rfl

/-- Vertices reachable from `s` by at most `d` direct-support edges. -/
def censusReachWithin : ℕ → Fin 9 → Finset (Fin 9)
  | 0, s => {s}
  | d + 1, s =>
      let previous := censusReachWithin d s
      previous ∪ Finset.univ.filter fun t =>
        decide (∃ u ∈ previous, censusAdjacent u t = true)

/-- All unordered sector pairs, with the smaller index first. -/
def censusUnorderedPairs : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p => decide (p.1 < p.2)

/-- All unordered pairs with disjoint physical-block support. -/
def censusDisjointPairs : Finset (Fin 9 × Fin 9) :=
  censusUnorderedPairs.filter fun p => censusDisjointSupport p.1 p.2

/-- Disjoint-support pairs whose shortest support-graph distance is two. -/
def censusDistanceTwoPairs : Finset (Fin 9 × Fin 9) :=
  censusUnorderedPairs.filter fun p =>
    censusDisjointSupport p.1 p.2 &&
    decide (p.2 ∈ censusReachWithin 2 p.1) &&
    !decide (p.2 ∈ censusReachWithin 1 p.1)

/-- Disjoint-support pairs whose shortest support-graph distance is three. -/
def censusDistanceThreePairs : Finset (Fin 9 × Fin 9) :=
  censusUnorderedPairs.filter fun p =>
    censusDisjointSupport p.1 p.2 &&
    decide (p.2 ∈ censusReachWithin 3 p.1) &&
    !decide (p.2 ∈ censusReachWithin 2 p.1)

/-- Disjoint-support pairs whose shortest support-graph distance is four. -/
def censusDistanceFourPairs : Finset (Fin 9 × Fin 9) :=
  censusUnorderedPairs.filter fun p =>
    censusDisjointSupport p.1 p.2 &&
    decide (p.2 ∈ censusReachWithin 4 p.1) &&
    !decide (p.2 ∈ censusReachWithin 3 p.1)

/-- Disjoint-support pairs not connected by any support-graph path. -/
def censusDisconnectedPairs : Finset (Fin 9 × Fin 9) :=
  censusUnorderedPairs.filter fun p =>
    censusDisjointSupport p.1 p.2 &&
    !decide (p.2 ∈ censusReachWithin 8 p.1)

theorem censusDistanceTwoPairs_exact :
    censusDistanceTwoPairs = {(1, 3), (2, 8), (3, 4), (3, 7), (5, 8)} := by
  decide +kernel

theorem censusDistanceThreePairs_exact :
    censusDistanceThreePairs = {(1, 8), (2, 7), (4, 8), (5, 7)} := by
  decide +kernel

theorem censusDistanceFourPairs_exact :
    censusDistanceFourPairs = {(1, 7), (4, 7)} := by
  decide +kernel

theorem censusDisconnectedPairs_exact :
    censusDisconnectedPairs = {(0, 1), (0, 4)} := by
  decide +kernel

theorem censusDisjointPairs_exact :
    censusDisjointPairs =
      {(0, 1), (0, 4), (1, 3), (1, 7), (1, 8), (2, 7), (2, 8),
        (3, 4), (3, 7), (4, 7), (4, 8), (5, 7), (5, 8)} := by
  decide +kernel

theorem censusDistanceTwoPairs_card : censusDistanceTwoPairs.card = 5 := by
  rw [censusDistanceTwoPairs_exact]
  decide

theorem censusDistanceThreePairs_card : censusDistanceThreePairs.card = 4 := by
  rw [censusDistanceThreePairs_exact]
  decide

theorem censusDistanceFourPairs_card : censusDistanceFourPairs.card = 2 := by
  rw [censusDistanceFourPairs_exact]
  decide

theorem censusDisconnectedPairs_card : censusDisconnectedPairs.card = 2 := by
  rw [censusDisconnectedPairs_exact]
  decide

theorem censusDistanceClasses_exhaust_disjointPairs :
    censusDistanceTwoPairs ∪ censusDistanceThreePairs ∪ censusDistanceFourPairs ∪
        censusDisconnectedPairs = censusDisjointPairs := by
  rw [censusDistanceTwoPairs_exact, censusDistanceThreePairs_exact,
    censusDistanceFourPairs_exact, censusDisconnectedPairs_exact,
    censusDisjointPairs_exact]
  decide

theorem censusReachableDisjointPairs_card :
    (censusDistanceTwoPairs ∪ censusDistanceThreePairs ∪
      censusDistanceFourPairs).card = 11 := by
  rw [censusDistanceTwoPairs_exact, censusDistanceThreePairs_exact,
    censusDistanceFourPairs_exact]
  decide

theorem censusDisjointPairs_card : censusDisjointPairs.card = 13 := by
  rw [censusDisjointPairs_exact]
  decide

end Paper3
