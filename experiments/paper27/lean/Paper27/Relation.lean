import Std
import Paper27.Mass

/-!
# Paper XXVII: relation-valued proof interfaces and lossy endpoint quotients

Formalizes Definition 4.2 (proof-interface contract: Bounded, Future-free,
Relation-valued, Descent-certified) and Remark 4.3 (lossy endpoint quotient).
-/

namespace Rime.Paper27

/-- A context-local completion relation `R_r(C)` (Paper XXVII Definition 4.2).
Boundedness is witnessed by a finite menu list `menuOf C`; descent certification
is existential (`∃ B ∈ menuOf C, admissible C B ∧ descends C B`). -/
structure ProofInterface (Context : Type u) (Receipt : Type v) where
  menuOf : Context → List Receipt
  admissible : Context → Receipt → Prop
  descends : Context → Receipt → Prop

/-- Equation (4.2): existential descent certification for a context `C`. -/
def ProofInterface.DescentCertified {Context : Type u} {Receipt : Type v}
    (I : ProofInterface Context Receipt) (C : Context) : Prop :=
  ∃ B, B ∈ I.menuOf C ∧ I.admissible C B ∧ I.descends C B

/-- Paper XXVII Remark 4.3: a quotient `q : Rep → Endpoint` is lossy for a
source-addressed observable `obs : Rep → Obs` if two tied representatives
have the same image under `q` but distinct observable values. -/
structure LossyQuotientWitness {Rep : Type u} {Endpoint : Type v} {Obs : Type w}
    (q : Rep → Endpoint) (obs : Rep → Obs) where
  w₁ : Rep
  w₂ : Rep
  same_endpoint : q w₁ = q w₂
  diff_observable : obs w₁ ≠ obs w₂

/-- Equation (4.3) fails whenever a lossy-quotient witness exists:
`obs` does not descend through the endpoint quotient `q`. -/
theorem not_descends_of_lossy_witness {Rep : Type u} {Endpoint : Type v} {Obs : Type w}
    {q : Rep → Endpoint} {obs : Rep → Obs}
    (W : LossyQuotientWitness q obs) :
    ¬ (∀ x y : Rep, q x = q y → obs x = obs y) := by
  intro h
  exact W.diff_observable (h W.w₁ W.w₂ W.same_endpoint)

/-- Equivalently, no factor map `f : Endpoint → Obs` can satisfy `f ∘ q = obs`. -/
theorem no_factor_of_lossy_witness {Rep : Type u} {Endpoint : Type v} {Obs : Type w}
    {q : Rep → Endpoint} {obs : Rep → Obs}
    (W : LossyQuotientWitness q obs) :
    ¬ (∃ f : Endpoint → Obs, ∀ x : Rep, f (q x) = obs x) := by
  rintro ⟨f, hf⟩
  have h1 := hf W.w₁
  have h2 := hf W.w₂
  rw [W.same_endpoint] at h1
  exact W.diff_observable (h1.symm.trans h2)

end Rime.Paper27
