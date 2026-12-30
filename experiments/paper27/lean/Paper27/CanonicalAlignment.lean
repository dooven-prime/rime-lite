import Std
import Paper28
import Paper27.Mass
import Paper27.Corridor

/-!
# General-n Symbolic Adapter → Canonical Alignment (Paper XXVIII Theorem 6.2)

Formalizes the general-`n` symbolic version of Paper XXVIII Theorem 6.2
(Audit item C2): whenever an adapter macro's constituent corridors belong to
the declared canonical first-exit relations `Lambda4` (segment 1) and `Lambda3`
(segment 2), piecewise corridor-word matching defines an injective
`Rime.Paper28.Alignment` into `CanonicalPath12` preserving all corridor
observables, and transports returns via `Rime.Paper28.alignment_return_transport`.
-/

namespace Rime.Paper27

/-- A canonical 1-segment or 2-segment corridor path `Path_{1,2}(Λ_4, Λ_3)`
(Paper XXVIII Eq. (6.4)). -/
inductive CanonicalPath12 (n : Nat) where
  | one (c₁ : Corridor n) : CanonicalPath12 n
  | two (c₁ c₂ : Corridor n) (hd : c₁.defect = c₂.defect) (hmid : c₁.target = c₂.source) :
      CanonicalPath12 n

/-- Membership of a `CanonicalPath12 n` in `Path_{1,2}(Lambda4, Lambda3)`. -/
def inCanonicalPath12 {n : Nat}
    (Lambda4 Lambda3 : Corridor n → Prop) : CanonicalPath12 n → Prop
  | .one c₁ => Lambda4 c₁
  | .two c₁ c₂ _ _ => Lambda4 c₁ ∧ Lambda3 c₂

/-- Exact corridor observable preserved by adapter → canonical alignment
(matching `paper28_audit_canonical_return_certificate_alignment.py` lines 612–660). -/
structure CorridorObservable (n : Nat) where
  defect : Fin n → Fin n
  source : Mass n
  words : List Word
  totalLength : Nat
  totalSurplus : Int
  target : Mass n

/-- Read the corridor observable from a Paper XXVII `Macro n`. -/
def Macro.observable {n : Nat} : Macro n → CorridorObservable n
  | .typeI c _ =>
      { defect := c.defect
        source := c.source
        words := [c.word]
        totalLength := c.length
        totalSurplus := c.surplus
        target := c.target }
  | .typeII c₁ c₂ _ _ _ _ =>
      { defect := c₁.defect
        source := c₁.source
        words := [c₁.word, c₂.word]
        totalLength := c₁.length + c₂.length
        totalSurplus := c₁.surplus + c₂.surplus
        target := c₂.target }

/-- Read the corridor observable from a `CanonicalPath12 n`. -/
def CanonicalPath12.observable {n : Nat} : CanonicalPath12 n → CorridorObservable n
  | .one c₁ =>
      { defect := c₁.defect
        source := c₁.source
        words := [c₁.word]
        totalLength := c₁.length
        totalSurplus := c₁.surplus
        target := c₁.target }
  | .two c₁ c₂ _ _ =>
      { defect := c₁.defect
        source := c₁.source
        words := [c₁.word, c₂.word]
        totalLength := c₁.length + c₂.length
        totalSurplus := c₁.surplus + c₂.surplus
        target := c₂.target }

/-- Piecewise corridor-word image of a `Macro n` in `CanonicalPath12 n`. -/
def Macro.toCanonicalPath12 {n : Nat} : Macro n → CanonicalPath12 n
  | .typeI c _ => .one c
  | .typeII c₁ c₂ hd hmid _ _ => .two c₁ c₂ hd hmid

/-- Observable preservation holds definitionally for every `Macro n`. -/
theorem Macro.observable_toCanonicalPath12 {n : Nat} (m : Macro n) :
    m.toCanonicalPath12.observable = m.observable := by
  cases m <;> rfl

/-- General-`n` injectivity of `Macro.toCanonicalPath12` (Paper XXVIII Theorem 6.2):
distinct adapter macros never collide on the same canonical path image. -/
theorem Macro.toCanonicalPath12_injective {n : Nat} :
    Function.Injective (@Macro.toCanonicalPath12 n) := by
  intro m₁ m₂ h
  cases m₁ with
  | typeI c₁ hS₁ =>
    cases m₂ with
    | typeI c₂ hS₂ =>
      simp only [Macro.toCanonicalPath12, CanonicalPath12.one.injEq] at h
      subst h
      rfl
    | typeII _ _ _ _ _ _ =>
      simp [Macro.toCanonicalPath12] at h
  | typeII c₁ c₂ hd₁ hmid₁ hS₁ hT₁ =>
    cases m₂ with
    | typeI _ _ =>
      simp [Macro.toCanonicalPath12] at h
    | typeII c₁' c₂' hd₂ hmid₂ hS₂ hT₂ =>
      simp only [Macro.toCanonicalPath12, CanonicalPath12.two.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl

/-- General-`n` symbolic adapter → canonical `Rime.Paper28.Alignment`:
for ALL `n`, whenever every admitted adapter macro's first corridor lies in
`Lambda4` and (for Type-II) second corridor lies in `Lambda3`, `Macro.toCanonicalPath12`
forms a certified `Rime.Paper28.Alignment`. -/
def symbolicAdapterAlignment {n : Nat}
    (Lambda4 Lambda3 : Corridor n → Prop)
    (AdapterOk : Macro n → Prop)
    (h1 : ∀ c hS, AdapterOk (.typeI c hS) → Lambda4 c)
    (h2 : ∀ c₁ c₂ hd hmid hS₁ hT,
      AdapterOk (.typeII c₁ c₂ hd hmid hS₁ hT) → Lambda4 c₁ ∧ Lambda3 c₂) :
    Rime.Paper28.Alignment (Macro n) (CanonicalPath12 n) (CorridorObservable n) where
  adapterPath := AdapterOk
  canonicalPath := inCanonicalPath12 Lambda4 Lambda3
  image := Macro.toCanonicalPath12
  image_mem := by
    intro m hm
    cases m with
    | typeI c hS => exact h1 c hS hm
    | typeII c₁ c₂ hd hmid hS₁ hT => exact h2 c₁ c₂ hd hmid hS₁ hT hm
  readAdapter := Macro.observable
  readCanonical := CanonicalPath12.observable
  preserves := fun {_} _ => Macro.observable_toCanonicalPath12 _

/-- General-`n` return transport along `symbolicAdapterAlignment`. -/
theorem symbolicAdapterAlignment_return_transport {n : Nat} {Target : Type u}
    (Lambda4 Lambda3 : Corridor n → Prop)
    (AdapterOk : Macro n → Prop)
    (h1 : ∀ c hS, AdapterOk (.typeI c hS) → Lambda4 c)
    (h2 : ∀ c₁ c₂ hd hmid hS₁ hT,
      AdapterOk (.typeII c₁ c₂ hd hmid hS₁ hT) → Lambda4 c₁ ∧ Lambda3 c₂)
    (criterion : CorridorObservable n → Target → Prop)
    (m : Macro n) (target : Target)
    (hret : Rime.Paper28.AdapterReturn
      (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2) criterion m target) :
    Rime.Paper28.CanonicalReturn
      (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2)
      criterion m.toCanonicalPath12 target :=
  Rime.Paper28.alignment_return_transport
    (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2)
    criterion m target hret

/-- General-`n` existential return transport along `symbolicAdapterAlignment`. -/
theorem symbolicAdapterAlignment_existential_transport {n : Nat} {Target : Type u}
    (Lambda4 Lambda3 : Corridor n → Prop)
    (AdapterOk : Macro n → Prop)
    (h1 : ∀ c hS, AdapterOk (.typeI c hS) → Lambda4 c)
    (h2 : ∀ c₁ c₂ hd hmid hS₁ hT,
      AdapterOk (.typeII c₁ c₂ hd hmid hS₁ hT) → Lambda4 c₁ ∧ Lambda3 c₂)
    (criterion : CorridorObservable n → Target → Prop)
    (target : Target)
    (hret : ∃ m, Rime.Paper28.AdapterReturn
      (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2) criterion m target) :
    ∃ p, Rime.Paper28.CanonicalReturn
      (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2) criterion p target :=
  Rime.Paper28.existential_alignment_return_transport
    (symbolicAdapterAlignment Lambda4 Lambda3 AdapterOk h1 h2)
    criterion target hret

/-- Generalized word-indexed piecewise alignment for arbitrary observable types
(e.g., carrying fusion-packet identity and typed boundary provenance alongside
the corridor word sequence): if `image` matches each admitted adapter record to
a canonical record with identical `Obs`, `Rime.Paper28.Alignment` holds and
transports returns. -/
def symbolicWordIndexedAlignment
    {Adapter : Type u} {Canonical : Type v} {Obs : Type w}
    (adapterOk : Adapter → Prop)
    (canonicalOk : Canonical → Prop)
    (readAdapter : Adapter → Obs)
    (readCanonical : Canonical → Obs)
    (matchByWord : Adapter → Canonical)
    (hmem : ∀ a, adapterOk a → canonicalOk (matchByWord a))
    (hobs : ∀ a, adapterOk a → readCanonical (matchByWord a) = readAdapter a) :
    Rime.Paper28.Alignment Adapter Canonical Obs where
  adapterPath := adapterOk
  canonicalPath := canonicalOk
  image := matchByWord
  image_mem := fun h => hmem _ h
  readAdapter := readAdapter
  readCanonical := readCanonical
  preserves := fun h => hobs _ h

end Rime.Paper27
