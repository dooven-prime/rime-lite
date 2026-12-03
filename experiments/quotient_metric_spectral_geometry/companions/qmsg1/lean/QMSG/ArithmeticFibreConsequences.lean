import QMSG.ArithmeticHeightObstruction
import QMSG.FibreCostSeparation
import QMSG.KernelMomentMatching

namespace QMSG.ArithmeticHeight

open GeneratingAlphabet

variable {Q D X : ℕ}

theorem return_count_eq_of_height [NeZero Q] [NeZero D] (hDQ : D ∣ Q)
    (L : ℕ) (hsmall : X ^ L ≤ D) :
    MarkedWalk.count (markValue (Q := Q) (X := X)) L 1 1 =
      MarkedWalk.count (ZMod.unitsMap hDQ ∘ markValue (X := X)) L 1 1 := by
  apply (MarkedWalk.return_count_eq_iff_no_kernel_word markValue (ZMod.unitsMap hDQ) L).mpr
  intro w hw hk
  by_contra hne
  have hh := kernel_word_height hDQ w hk hne
  rw [hw] at hh
  omega

theorem normalized_moments_match_of_height [NeZero Q] [NeZero D] [Nonempty (PrimeMark Q X)]
    (hDQ : D ∣ Q) (hK : HasNontrivialKernel (ZMod.unitsMap hDQ))
    (L : ℕ) (hL : 0 < L) (hsmall : X ^ L ≤ D) :
    MarkedWalk.newNormalizedMoment (markValue (X := X)) (ZMod.unitsMap hDQ) L =
      MarkedWalk.quotientNormalizedMoment (markValue (X := X)) (ZMod.unitsMap hDQ) L := by
  apply sub_eq_zero.mp
  rw [MarkedWalk.normalized_moment_gap (markValue (Q := Q) (X := X)) (ZMod.unitsMap hDQ)
    (ZMod.unitsMap_surjective hDQ) inverseMark markValue_inverse hK L hL,
    return_count_eq_of_height hDQ L hsmall,
    sub_self, Int.cast_zero, mul_zero]

theorem log_div_lt_kernelSystole
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g)
    (hDQ : D ∣ Q) (hD : 0 < D) (hX : 1 < X) (hK : HasNontrivialKernel (ZMod.unitsMap hDQ)) :
    Real.log D / Real.log X <
      ((generatingAlphabet hgen).kernelSystole (ZMod.unitsMap hDQ) hK : ℝ) := by
  obtain ⟨g, hg, hne, hl⟩ := (generatingAlphabet hgen).kernelSystole_attained (ZMod.unitsMap hDQ) hK
  exact hl ▸ log_div_lt_kernel_wordLength hgen hDQ hD hX g hg hne

theorem fibrePremiumCount_eq_one_of_height [NeZero Q]
    (hgen : ∀ g : (ZMod Q)ˣ, ∃ w : List (PrimeMark Q X), wordValue w = g)
    (hDQ : D ∣ Q) (hK : HasNontrivialKernel (ZMod.unitsMap hDQ)) (y : (ZMod D)ˣ) (r : ℕ)
    (hsmall : X ^ (2 * ((generatingAlphabet hgen).map (ZMod.unitsMap hDQ)
      (ZMod.unitsMap_surjective hDQ)).wordLength y + r) ≤ D) :
    (generatingAlphabet hgen).fibrePremiumCount (ZMod.unitsMap hDQ) (ZMod.unitsMap_surjective hDQ)
      y r = 1 := by
  let M := generatingAlphabet hgen
  let q := ZMod.unitsMap hDQ
  obtain ⟨g, hg, hne, hl⟩ := M.kernelSystole_attained q hK
  have hheight := kernel_wordLength_height hgen hDQ g hg hne
  change D + 1 ≤ X ^ M.wordLength g at hheight
  rw [hl] at hheight
  have hX : 0 < X := by
    by_contra! h
    have hz := congrArg (fun b : ℕ => b ^ M.kernelSystole q hK) (show X = 0 by omega)
    rw [zero_pow (M.kernelSystole_pos q hK).ne'] at hz
    omega
  change X ^ (2 * (M.map q (ZMod.unitsMap_surjective hDQ)).wordLength y + r) ≤ D at hsmall
  apply M.fibrePremiumCount_eq_one q (ZMod.unitsMap_surjective hDQ) hK y r
  by_contra! h
  have hmono := Nat.pow_le_pow_right hX h
  omega

end QMSG.ArithmeticHeight
