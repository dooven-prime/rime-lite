import Std

/-!
# Paper XXVII: general-n circular automaton mass and maturity potential

Exact definitions of circular rotation, single-defect actions, image-fiber
mass vectors, rank, collision mass, maturity potential τ, and the general-n
corridor surplus identity (2.1) and telescoping identity (2.2).
-/

namespace Rime.Paper27

/-- Letters of a single-defect circular automaton: `p` is rotation, `d` is the defect. -/
inductive Letter where
  | p : Letter
  | d : Letter
  deriving DecidableEq, Repr

abbrev Word := List Letter

/-- Circular rotation `p(i) = (i + 1) mod n` on `Fin n`. -/
def rot {n : Nat} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

/-- Apply one letter to a coordinate in `Fin n`. -/
def applyLetter {n : Nat} (d : Fin n → Fin n) : Letter → Fin n → Fin n
  | .p, i => rot i
  | .d, i => d i

/-- Left-to-right word action on coordinates. -/
def applyWord {n : Nat} (d : Fin n → Fin n) : Word → Fin n → Fin n
  | [], i => i
  | a :: w, i => applyWord d w (applyLetter d a i)

theorem applyWord_append {n : Nat} (d : Fin n → Fin n) (w₁ w₂ : Word) (i : Fin n) :
    applyWord d (w₁ ++ w₂) i = applyWord d w₂ (applyWord d w₁ i) := by
  induction w₁ generalizing i with
  | nil => rfl
  | cons a w ih => exact ih (applyLetter d a i)

/-- Auxiliary finite sum over `0 .. k - 1` inside `Fin n`. -/
def sumFinAux {n : Nat} (f : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => sumFinAux f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

/-- Sum of `f : Fin n → Nat` over all `i : Fin n`. -/
def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumFinAux f n (Nat.le_refl n)

theorem sumFinAux_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    ∀ (k : Nat) (hk : k ≤ n), sumFinAux f k hk = sumFinAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_congr h k (Nat.le_of_succ_le hk), h]

theorem sumFin_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ i, f i = g i) :
    sumFin f = sumFin g :=
  sumFinAux_congr h n (Nat.le_refl n)

theorem sumFinAux_add {n : Nat} (f g : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinAux (fun i => f i + g i) k hk = sumFinAux f k hk + sumFinAux g k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_add f g k (Nat.le_of_succ_le hk)]
    omega

theorem sumFin_add {n : Nat} (f g : Fin n → Nat) :
    sumFin (fun i => f i + g i) = sumFin f + sumFin g :=
  sumFinAux_add f g n (Nat.le_refl n)

theorem sumFinAux_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinAux (fun i => c * f i) k hk = c * sumFinAux f k hk
  | 0, _ => by simp [sumFinAux]
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_mul_left c f k (Nat.le_of_succ_le hk), Nat.mul_add]

theorem sumFin_mul_left {n : Nat} (c : Nat) (f : Fin n → Nat) :
    sumFin (fun i => c * f i) = c * sumFin f :=
  sumFinAux_mul_left c f n (Nat.le_refl n)

theorem sumFinAux_const {n : Nat} (c : Nat) :
    ∀ (k : Nat) (hk : k ≤ n), sumFinAux (fun _ => c) k hk = k * c
  | 0, _ => by simp [sumFinAux]
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_const c k (Nat.le_of_succ_le hk), Nat.succ_mul]

theorem sumFin_const {n : Nat} (c : Nat) :
    sumFin (fun _ : Fin n => c) = n * c :=
  sumFinAux_const c n (Nat.le_refl n)

theorem sumFinAux_ite_eq {n : Nat} (y : Fin n) (v : Nat) :
    ∀ (k : Nat) (hk : k ≤ n),
      sumFinAux (fun i => if i = y then v else 0) k hk = if y.val < k then v else 0
  | 0, _ => by simp [sumFinAux]
  | k + 1, hk => by
    simp only [sumFinAux, sumFinAux_ite_eq y v k (Nat.le_of_succ_le hk)]
    by_cases hlt : y.val < k
    · have hne : (⟨k, hk⟩ : Fin n) ≠ y := by
        intro heq; have hv := congrArg Fin.val heq; simp at hv; omega
      have hlt' : y.val < k + 1 := by omega
      simp [hlt, hlt', hne]
    · by_cases heq : y.val = k
      · have hfin : (⟨k, hk⟩ : Fin n) = y := Fin.ext heq.symm
        have hlt' : y.val < k + 1 := by omega
        simp [hlt, hlt', hfin]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ y := by
          intro h; have hv := congrArg Fin.val h; simp at hv; omega
        have hlt' : ¬ (y.val < k + 1) := by omega
        simp [hlt, hlt', hne]

theorem sumFin_ite_eq {n : Nat} (y : Fin n) (v : Nat) :
    sumFin (fun i : Fin n => if i = y then v else 0) = v := by
  unfold sumFin
  rw [sumFinAux_ite_eq]
  simp [y.isLt]

/-- A mass vector on `Q = Fin n`. -/
abbrev Mass (n : Nat) := Fin n → Nat

/-- Uniform initial mass `1` on `Fin n`. -/
def uniformMass (n : Nat) : Mass n := fun _ => 1

/-- Point mass of size `n` concentrated at coordinate `y`. -/
def pointMass {n : Nat} (y : Fin n) : Mass n :=
  fun i => if i = y then n else 0

/-- Pushforward `f_* μ` of a mass vector along `f : Fin n → Fin n`. -/
def pushforward {n : Nat} (f : Fin n → Fin n) (μ : Mass n) : Mass n :=
  fun y => sumFin (fun x => if f x = y then μ x else 0)

/-- Image-fiber mass `μ_t(y) = |t⁻¹(y)|` of a transformation `t`. -/
def fiberMass {n : Nat} (t : Fin n → Fin n) : Mass n :=
  pushforward t (uniformMass n)

/-- Left-to-right word action on mass vectors: `μ_{ta} = a_* μ_t`. -/
def runMass {n : Nat} (d : Fin n → Fin n) : Word → Mass n → Mass n
  | [], μ => μ
  | a :: w, μ => runMass d w (pushforward (applyLetter d a) μ)

theorem runMass_append {n : Nat} (d : Fin n → Fin n) (w₁ w₂ : Word) (μ : Mass n) :
    runMass d (w₁ ++ w₂) μ = runMass d w₂ (runMass d w₁ μ) := by
  induction w₁ generalizing μ with
  | nil => rfl
  | cons a w ih => exact ih (pushforward (applyLetter d a) μ)

/-- Total mass `∑_y μ(y)`. -/
def totalMass {n : Nat} (μ : Mass n) : Nat :=
  sumFin μ

/-- Rank `r(μ) = |supp(μ)|`. -/
def rank {n : Nat} (μ : Mass n) : Nat :=
  sumFin (fun y => if μ y > 0 then 1 else 0)

/-- Squared `L²` norm `‖μ‖₂² = ∑_y μ(y)²`. -/
def sumSq {n : Nat} (μ : Mass n) : Nat :=
  sumFin (fun y => μ y * μ y)

/-- Binomial coefficient `m choose 2 = m * (m - 1) / 2`. -/
def choose2 (m : Nat) : Nat :=
  m * (m - 1) / 2

theorem two_mul_choose2 (m : Nat) : 2 * choose2 m + m = m * m := by
  unfold choose2
  cases m with
  | zero => rfl
  | succ k =>
    have hdiv : 2 ∣ (k + 1) * k := by
      refine Nat.dvd_of_mod_eq_zero ?_
      rw [Nat.mul_mod]
      rcases Nat.mod_two_eq_zero_or_one k with hk | hk
      · simp [hk]
      · have hk1 : (k + 1) % 2 = 0 := by omega
        simp [hk, hk1]
    have hmul : 2 * ((k + 1) * k / 2) = (k + 1) * k := Nat.mul_div_cancel' hdiv
    simp only [Nat.add_sub_cancel]
    rw [hmul, Nat.mul_add, Nat.mul_one]

/-- Collision mass `M(μ) = ∑_y (μ(y) choose 2)`. -/
def collisionMass {n : Nat} (μ : Mass n) : Nat :=
  sumFin (fun y => choose2 (μ y))

/-- Fundamental identity `2 M(μ) + totalMass(μ) = ‖μ‖₂²`. -/
theorem two_mul_collisionMass {n : Nat} (μ : Mass n) :
    2 * collisionMass μ + totalMass μ = sumSq μ := by
  unfold collisionMass totalMass sumSq
  rw [← sumFin_mul_left, ← sumFin_add]
  exact sumFin_congr (fun y => two_mul_choose2 (μ y))

/-- Decidable check for whether a mass vector is the uniform mass `1`. -/
def isUniform {n : Nat} (μ : Mass n) : Bool :=
  (List.finRange n).all (fun i => decide (μ i = 1))

theorem isUniform_iff {n : Nat} (μ : Mass n) :
    isUniform μ = true ↔ ∀ i : Fin n, μ i = 1 := by
  unfold isUniform
  rw [List.all_eq_true]
  constructor
  · intro h i
    exact of_decide_eq_true (h i (List.mem_finRange i))
  · intro h i _
    exact decide_eq_true (h i)

/-- Raw maturity formula `‖μ‖₂² + (r - 1)(n - r) - 2n + 1` in `Int`. -/
def rawMaturity {n : Nat} (μ : Mass n) : Int :=
  let r : Int := (rank μ : Int)
  let N : Int := (n : Int)
  (sumSq μ : Int) + (r - 1) * (N - r) - 2 * N + 1

/-- Maturity potential `τ(μ)` with the separate convention `τ(1) = 0`. -/
def maturity (n : Nat) (μ : Mass n) : Int :=
  if isUniform μ then 0 else rawMaturity μ

/-- Remaining maturity credit at a mass state. -/
def massBudget (n : Nat) (μ : Mass n) : Int :=
  ((n : Int) - 1) ^ 2 - maturity n μ

theorem maturity_uniform (n : Nat) : maturity n (uniformMass n) = 0 := by
  unfold maturity
  have h : isUniform (uniformMass n) = true := (isUniform_iff _).2 (fun _ => rfl)
  simp [h]

theorem rank_pointMass {n : Nat} (hn : n > 0) (y : Fin n) :
    rank (pointMass y) = 1 := by
  unfold rank pointMass
  have h : (fun i : Fin n => if (if i = y then n else 0) > 0 then 1 else 0) =
      (fun i : Fin n => if i = y then 1 else 0) := by
    funext i
    by_cases hiy : i = y
    · simp [hiy, hn]
    · simp [hiy]
  rw [h]
  exact sumFin_ite_eq y 1

theorem sumSq_pointMass {n : Nat} (y : Fin n) :
    sumSq (pointMass y) = n * n := by
  unfold sumSq pointMass
  have h : (fun i : Fin n => (if i = y then n else 0) * (if i = y then n else 0)) =
      (fun i : Fin n => if i = y then n * n else 0) := by
    funext i
    by_cases hiy : i = y <;> simp [hiy]
  rw [h]
  exact sumFin_ite_eq y (n * n)

/-- A rank-1 point mass of total mass `n ≥ 2` has maturity `(n - 1)²`. -/
theorem maturity_pointMass {n : Nat} (hn : n ≥ 2) (y : Fin n) :
    maturity n (pointMass y) = ((n : Int) - 1) ^ 2 := by
  unfold maturity
  have hnotu : isUniform (pointMass y) = false := by
    cases h : isUniform (pointMass y) with
    | false => rfl
    | true =>
      have hy := (isUniform_iff _).1 h y
      simp [pointMass] at hy
      omega
  rw [hnotu]
  simp only [Bool.false_eq_true, ↓reduceIte, rawMaturity]
  rw [rank_pointMass (by omega) y, sumSq_pointMass y]
  have hsq : ((n : Int) - 1) ^ 2 = (n : Int) * (n : Int) - 2 * (n : Int) + 1 := by
    rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul, Int.mul_one]
    omega
  rw [hsq]
  push_cast
  omega

/-- Paper XXVII equation (2.1): exact corridor surplus identity for non-uniform
mass states of total mass `n`. -/
theorem corridor_surplus_eq {n : Nat} (μ μ' : Mass n) (ℓ : Nat)
    (hnu : isUniform μ = false) (hnu' : isUniform μ' = false)
    (hm : totalMass μ = n) (hm' : totalMass μ' = n) :
    let q : Int := (rank μ : Int) - (rank μ' : Int)
    let r : Int := (rank μ : Int)
    let dM : Int := (collisionMass μ' : Int) - (collisionMass μ : Int)
    maturity n μ' - maturity n μ - (ℓ : Int) =
      2 * dM + q * (2 * r - q - (n : Int) - 1) - (ℓ : Int) := by
  intro q r dM
  unfold maturity
  rw [hnu, hnu']
  simp only [Bool.false_eq_true, ↓reduceIte, rawMaturity]
  have hsq : (sumSq μ : Int) = 2 * (collisionMass μ : Int) + (n : Int) := by
    have := two_mul_collisionMass μ
    rw [hm] at this
    omega
  have hsq' : (sumSq μ' : Int) = 2 * (collisionMass μ' : Int) + (n : Int) := by
    have := two_mul_collisionMass μ'
    rw [hm'] at this
    omega
  rw [hsq, hsq']
  have hpoly : ∀ (a b N : Int),
      (b - 1) * (N - b) - (a - 1) * (N - a) =
      (a - b) * (2 * a - (a - b) - N - 1) := by
    intro a b N
    have hL : (b - 1) * (N - b) = b * N - b * b - N + b := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    have hR : (a - 1) * (N - a) = a * N - a * a - N + a := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.one_mul]; omega
    have hM : (a - b) * (2 * a - (a - b) - N - 1) = (a - b) * (a + b - N - 1) := by
      congr 1; omega
    have hE : (a - b) * (a + b - N - 1) =
        a * a - b * b - (a * N - b * N) - (a - b) := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add,
          Int.mul_sub, Int.mul_sub, Int.mul_add, Int.mul_one, Int.mul_one,
          Int.mul_comm b a]
      omega
    rw [hL, hR, hM, hE]
    omega
  have hp := hpoly (rank μ : Int) (rank μ' : Int) (n : Int)
  change 2 * (collisionMass μ' : Int) + (n : Int) +
      ((rank μ' : Int) - 1) * ((n : Int) - (rank μ' : Int)) - 2 * (n : Int) + 1 -
      (2 * (collisionMass μ : Int) + (n : Int) +
        ((rank μ : Int) - 1) * ((n : Int) - (rank μ : Int)) - 2 * (n : Int) + 1) - (ℓ : Int) =
    2 * ((collisionMass μ' : Int) - (collisionMass μ : Int)) +
      ((rank μ : Int) - (rank μ' : Int)) *
        (2 * (rank μ : Int) - ((rank μ : Int) - (rank μ' : Int)) - (n : Int) - 1) - (ℓ : Int)
  omega

/-- Paper XXVII equation (2.2): telescoping sum of corridor surpluses along a route. -/
def routeSurplusSum {n : Nat} : Mass n → List (Nat × Mass n) → Int
  | _, [] => 0
  | μ, (ℓ, μ') :: rest =>
    (maturity n μ' - maturity n μ - (ℓ : Int)) + routeSurplusSum μ' rest

def routeLengthSum : List (Nat × Mass n) → Nat
  | [] => 0
  | (ℓ, _) :: rest => ℓ + routeLengthSum rest

def routeEndpoint {n : Nat} : Mass n → List (Nat × Mass n) → Mass n
  | μ, [] => μ
  | _, (_, μ') :: rest => routeEndpoint μ' rest

theorem surplus_telescope {n : Nat} (μ₀ : Mass n) (steps : List (Nat × Mass n)) :
    routeSurplusSum μ₀ steps =
      maturity n (routeEndpoint μ₀ steps) - maturity n μ₀ - (routeLengthSum steps : Int) := by
  induction steps generalizing μ₀ with
  | nil => simp [routeSurplusSum, routeEndpoint, routeLengthSum]
  | cons step rest ih =>
    rcases step with ⟨ℓ, μ₁⟩
    simp only [routeSurplusSum, routeEndpoint, routeLengthSum]
    rw [ih μ₁]
    omega

/-- Specializing (2.2) to a reset route from `1` to a point mass `n · e_y` (`n ≥ 2`). -/
theorem reset_surplus_telescope {n : Nat} (hn : n ≥ 2) (y : Fin n)
    (steps : List (Nat × Mass n))
    (hend : routeEndpoint (uniformMass n) steps = pointMass y) :
    routeSurplusSum (uniformMass n) steps =
      ((n : Int) - 1) ^ 2 - (routeLengthSum steps : Int) := by
  rw [surplus_telescope, hend, maturity_uniform, maturity_pointMass hn y]
  omega

end Rime.Paper27
