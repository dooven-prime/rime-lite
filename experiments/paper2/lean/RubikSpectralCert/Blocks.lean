import RubikSpectralCert.Moves

/-!
# Block matrices of the 228-dimensional representation

`rime/cubie.py` builds `ρ(g) = Cp ⊕ Ep ⊕ Co ⊕ Eo` with
`Cp = P(σ_c) ⊗ I₈`, `Ep = P(σ_e) ⊗ I₁₂`, `Co[σ_c i, i] = ω^{Δ_c i}`, `Eo[σ_e i, i] = (-1)^{Δ_e i}`
and `P(σ)[σ i, i] = 1`. Here we define the block *cores* over an arbitrary ring.
The co block is defined over `ℤ√(-3)` after doubling (`2ω^k ∈ ℤ√(-3)`), so that all
exact computations are kernel-decidable; `Full.lean` transports it to `ℂ`.
-/

namespace RubikSpectralCert
open Matrix

variable {R : Type*}

/-- Permutation matrix in the repo convention `P[π i, i] = 1`. -/
def permMat [Zero R] [One R] {n : ℕ} (π : Fin n → Fin n) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j => if π j = i then 1 else 0

/-- Signed edge-orientation matrix `Eo[σ_e j, j] = (-1)^{Δ_e j}`. -/
def eoMat [Ring R] (m : Move) : Matrix (Fin 12) (Fin 12) R :=
  Matrix.of fun i j => if m.ep j = i then (if m.eo j = 0 then 1 else -1) else 0

/-- `2ω^k` as an element of `ℤ√(-3)`, with `ω = (-1+√-3)/2`. -/
def twoOmegaPow : ZMod 3 → ℤ√(-3) := ![⟨2, 0⟩, ⟨-1, 1⟩, ⟨-1, -1⟩]

/-- Twice the corner-orientation matrix, over `ℤ√(-3)`. -/
def coMat2 (m : Move) : Matrix (Fin 8) (Fin 8) (ℤ√(-3)) :=
  Matrix.of fun i j => if m.cp j = i then twoOmegaPow (m.co j) else 0

/-- Sums of a block over a set of generators. -/
def cpSumOver [Semiring R] (S : Finset (Fin 18)) : Matrix (Fin 8) (Fin 8) R :=
  ∑ g ∈ S, permMat (move g).cp
def epSumOver [Semiring R] (S : Finset (Fin 18)) : Matrix (Fin 12) (Fin 12) R :=
  ∑ g ∈ S, permMat (move g).ep
def eoSumOver [Ring R] (S : Finset (Fin 18)) : Matrix (Fin 12) (Fin 12) R :=
  ∑ g ∈ S, eoMat (move g)
def coSumOver2 (S : Finset (Fin 18)) : Matrix (Fin 8) (Fin 8) (ℤ√(-3)) :=
  ∑ g ∈ S, coMat2 (move g)

/-- Generator subsets: all 18, the 12 quarter turns, the 6 half turns. -/
def allG : Finset (Fin 18) := Finset.univ
def quarterG : Finset (Fin 18) := Finset.univ.filter IsQuarter
def halfG : Finset (Fin 18) := Finset.univ.filter (fun g => ¬ IsQuarter g)

/-- **Target (1b).** The Lean-generated summed block cores equal the ones read off
the repo's `Σ_g rho(g)`. -/
theorem cpSum_eq_repo : (cpSumOver allG : Matrix (Fin 8) (Fin 8) ℤ) = Repo.cpSum := by decide
theorem epSum_eq_repo : (epSumOver allG : Matrix (Fin 12) (Fin 12) ℤ) = Repo.epSum := by decide
theorem eoSum_eq_repo : (eoSumOver allG : Matrix (Fin 12) (Fin 12) ℤ) = Repo.eoSum := by decide
theorem coSum2_eq_repo : coSumOver2 allG = Repo.coSum2 := by decide

end RubikSpectralCert
