import RSR2History.PackedLowerAmortization

/-! Scalar comparison for a mixed-layer endpoint. The two terminal routes
use their own rank bounds. In the absence of upper fusions, the lower
preparation cap retains the refill cost of the deleted virtual suffix. -/

namespace RSR2History

private theorem cast_twice_choose_two (m : Nat) :
    (2 : Int) * (m.choose 2 : Int) = (m : Int) * ((m : Int) - 1) := by
  by_cases h : m = 0
  · subst m
    norm_num
  · obtain ⟨q, hq⟩ := Nat.even_mul_pred_self m
    have he : 2*m.choose 2 = m*(m-1) := by
      rw [Nat.choose_two_right, hq]
      omega
    have he' := congrArg (fun x : Nat => (x : Int)) he
    push_cast [Nat.cast_sub (show 1 ≤ m by omega)] at he'
    exact he'

private theorem terminal_sub_le {n r : Nat} (hr : 0 < r) (hrn : r ≤ n) :
    (n-r)^2 ≤ n*(n-1) := by
  simpa only [pow_two] using
    Nat.mul_le_mul (show n-r ≤ n by omega) (show n-r ≤ n-1 by omega)

private theorem consecutive_nonneg (d : Int) : 0 ≤ d*(d+1) := by
  by_cases h : 0 ≤ d
  · exact mul_nonneg h (by omega)
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)

/-- With at least one upper fusion, the mixed-layer budget leaves at least
five letters of slack without any lower suffix credit. -/
theorem lowerSurvivor_fused_budget
    {n l r t lowerCost cursorCost lowerFinish upperFinish lowerMax partitionCost : Nat}
    (hn : 3 ≤ n) (hl : 0 < l) (hr : 0 < r) (hrt : r < t) (hlt : l+t ≤ n)
    (hlower : lowerCost ≤ lowerMax+(2*n-1)*(n-l-t))
    (hcursor : cursorCost ≤ (2*t-r)+(t-r).choose 2+n*(2*t-r-2))
    (hlowerFinish : lowerFinish ≤ layerBudget n l)
    (hupperFinish : upperFinish ≤ n*(n-1)-(n-r)^2)
    (hpartition : 2*(n-l-r)-1 ≤ partitionCost) :
    lowerCost+cursorCost+lowerFinish+upperFinish+5+(2*n-3) ≤
      partitionCost+lowerMax+packedUpperBudget n n+(n-1) := by
  have hterm := terminal_sub_le hr (show r ≤ n by omega)
  rw [layerBudget, if_neg (by omega : l ≠ 0)] at hlowerFinish
  rw [packedUpperBudget_self (by omega)]
  have hchoose := cast_twice_choose_two n
  have hdebt := cast_twice_choose_two (t-r)
  have hu : (1 : Int) ≤ (t : Int)-(r : Int) := by omega
  have hs : (0 : Int) ≤ (n : Int)-(l : Int)-(t : Int) := by omega
  have hlr : (2 : Int) ≤ (l : Int)+(r : Int) := by omega
  have hsq := sq_nonneg ((l : Int)-(r : Int))
  have hmul := mul_nonneg
    (show (0 : Int) ≤ (t : Int)-(r : Int) by omega) hs
  have hpair := consecutive_nonneg ((n : Int)-(l : Int)-(t : Int)-1)
  zify at hlower hcursor hlowerFinish hupperFinish hpartition ⊢
  push_cast [Nat.cast_sub hterm, Nat.cast_sub (show l ≤ n by omega),
    Nat.cast_sub (show r ≤ n by omega), Nat.cast_sub (show t ≤ n-l by omega),
    Nat.cast_sub (show r ≤ n-l by omega), Nat.cast_sub (show r ≤ t by omega),
    Nat.cast_sub (show r ≤ 2*t by omega), Nat.cast_sub (show 2 ≤ 2*t-r by omega),
    Nat.cast_sub (show l ≤ 3*n by omega), Nat.cast_sub (show 1 ≤ l by omega),
    Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_sub (show 1 ≤ 2*n by omega),
    Nat.cast_sub (show 3 ≤ 2*n by omega), Nat.cast_sub (show 1 ≤ 2*(n-l-r) by omega)]
    at hlower hcursor hlowerFinish hupperFinish hpartition hdebt ⊢
  nlinarith only [hlower, hcursor, hlowerFinish, hupperFinish, hpartition, hchoose, hdebt,
    hu, hs, hlr, hsq, hmul, hpair]

/-- In the transfer-only upper schedule, the virtual suffix refill credit
leaves a positive margin for the two physical routes. -/
theorem lowerSurvivor_unfused_budget
    {n l r lowerCost cursorCost lowerFinish upperFinish lowerMax partitionCost : Nat}
    (hn : 3 ≤ n) (hl : 0 < l) (hr : 0 < r) (hlr : l+r ≤ n)
    (hlower : lowerCost+(l-1) ≤ lowerMax+(2*n-1)*(n-l-r))
    (hcursor : cursorCost ≤ r+n*(r-1))
    (hlowerFinish : lowerFinish ≤ layerBudget n l)
    (hupperFinish : upperFinish ≤ n*(n-1)-(n-r)^2)
    (hpartition : 2*(n-l-r)-1 ≤ partitionCost) :
    lowerCost+cursorCost+lowerFinish+upperFinish+1+(2*n-3) ≤
      partitionCost+lowerMax+packedUpperBudget n n+(n-1) := by
  have hterm := terminal_sub_le hr (show r ≤ n by omega)
  rw [layerBudget, if_neg (by omega : l ≠ 0)] at hlowerFinish
  rw [packedUpperBudget_self (by omega)]
  have hchoose := cast_twice_choose_two n
  have hs : (0 : Int) ≤ (n : Int)-(l : Int)-(r : Int) := by omega
  have hdiff := consecutive_nonneg ((l : Int)-(r : Int))
  have hpair := consecutive_nonneg ((n : Int)-(l : Int)-(r : Int)-1)
  have hpartition' : (2 : Int)*((n : Int)-(l : Int)-(r : Int))-1 ≤ (partitionCost : Int) := by
    have hd : ((n-l-r : Nat) : Int) = (n : Int)-(l : Int)-(r : Int) := by
      push_cast [Nat.cast_sub (show l ≤ n by omega), Nat.cast_sub (show r ≤ n-l by omega)]
      rfl
    omega
  zify at hlower hcursor hlowerFinish hupperFinish ⊢
  push_cast [Nat.cast_sub hterm, Nat.cast_sub (show l ≤ n by omega),
    Nat.cast_sub (show r ≤ n by omega), Nat.cast_sub (show r ≤ n-l by omega),
    Nat.cast_sub (show l ≤ 3*n by omega), Nat.cast_sub (show 1 ≤ l by omega),
    Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 1 ≤ 2*n by omega), Nat.cast_sub (show 3 ≤ 2*n by omega)]
    at hlower hcursor hlowerFinish hupperFinish ⊢
  nlinarith only [hlower, hcursor, hlowerFinish, hupperFinish, hpartition', hchoose, hs,
    hdiff, hpair]

/-- A transfer-free replay pays for lower fusions and one lower route.
The triangular lower bound for the extraction maximum suffices here. -/
theorem lowerSurvivor_noTransfer_budget {n l : Nat}
    (hn : 3 ≤ n) (hl : 0 < l) (hln : l ≤ n) :
    (3*n-4)*(n-l)+layerBudget n l + (2*n-3)+(2*n-3) ≤
      n.choose 2+packedUpperBudget n n+(n-1) := by
  rw [layerBudget, if_neg (by omega : l ≠ 0), packedUpperBudget_self (by omega)]
  have hchoose := cast_twice_choose_two n
  have hpair : (0 : Int) ≤ ((l : Int)-3)*((l : Int)-2) := by
    convert consecutive_nonneg ((l : Int)-3) using 1
    ring
  zify
  push_cast [Nat.cast_sub hln, Nat.cast_sub (show l ≤ 3*n by omega),
    Nat.cast_sub (show 1 ≤ l by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_sub (show 4 ≤ 3*n by omega), Nat.cast_sub (show 3 ≤ 2*n by omega)]
  nlinarith only [hchoose, hpair]

end RSR2History
