import QMSG.KernelMomentMatching
import QMSG.TowerSystole

namespace QMSG.MarkedWalk

universe u v

variable {A : Type u} {G H : Type v} [Fintype A] [Nonempty A]
  [Group G] [Group H] [Fintype G] [Fintype H]

/-- The first moment mismatch for the composite is the least adjacent
systole, hence the least adjacent mismatch order when the same moment
contract is applied at every level. -/
theorem first_moment_mismatch_isLeast_adjacent_systoles
    {M : GeneratingAlphabet A G} {q : G →* H} {ns : List ℕ}
    (T : GeneratingAlphabet.SystoleTower A M q ns) (inv : A ≃ A)
    (hinv : ∀ a, M.letter (inv a) = (M.letter a)⁻¹) :
    ∃ L : ℕ, IsLeast {n : ℕ | n ∈ ns} L ∧
      IsLeast {n : ℕ | 0 < n ∧ newNormalizedMoment M.letter q n ≠
        quotientNormalizedMoment M.letter q n} L := by
  obtain ⟨hK, hmin⟩ := T.isLeast
  exact ⟨_, hmin, first_normalized_moment_mismatch M q T.surjective inv hinv hK⟩

end QMSG.MarkedWalk
