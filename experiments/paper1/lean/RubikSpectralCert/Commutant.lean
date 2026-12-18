import RubikSpectralCert.CommutantData

/-!
# The commutant of the 228-dimensional representation has dimension 610

`ρ(g)` is monomial: `ρ(g) e_j = ζ^{ε_g j} e_{π_g j}` with `ζ = e^{iπ/3}`. Hence
`ρ(g) M = M ρ(g)` for all `g` iff `M (π_g k) (π_g b) = ζ^{ε_g k - ε_g b} M k b`,
i.e. `M` is an invariant function on `ι × ι` (51 984 pairs). An orbit certificate on
`ι × ι` is assembled from the 16 block-pair certificates of `CommutantData.lean`
(the multiplicity indices of `P ⊗ I` are carried along unchanged), and the number of
good orbits is counted: 610.
-/

namespace RubikSpectralCert
open Matrix Module
open scoped Kronecker

/-! ### The action on `ι` and on pairs -/

def piι (g : Fin 18) : ι → ι :=
  Sum.map (Prod.map (Repo.cp g) id) (Sum.map (Prod.map (Repo.ep g) id) (Sum.map (Repo.cp g) (Repo.ep g)))

def epsι (g : Fin 18) : ι → ZMod 6 :=
  Sum.elim (fun p => zeroPh8 g p.1) (Sum.elim (fun p => zeroPh12 g p.1) (Sum.elim (coPh g) (eoPh g)))

def TX (g : Fin 18) (p : ι × ι) : ι × ι := (piι g p.1, piι g p.2)
def eX (g : Fin 18) (p : ι × ι) : ZMod 6 := epsι g p.1 - epsι g p.2

/-! ### Lifting block-pair certificates -/

section Lift
variable {Z : Type*} {m n : ℕ} (c : BaseCert m n) {πx : Fin 18 → Fin m → Fin m}
  {εx : Fin 18 → Fin m → ZMod 6} {πy : Fin 18 → Fin n → Fin n} {εy : Fin 18 → Fin n → ZMod 6}
  (T : Fin 18 → Z × Z → Z × Z) (e : Fin 18 → Z × Z → ZMod 6)
  (root : Z × Z → Z × Z) (pot : Z × Z → ZMod 6) (hop : Z × Z → Fin 18) (depth : Z × Z → ℕ)
  (good : Z × Z → Bool) (bad : Z × Z → Fin 18 × (Z × Z))
  (ex : Fin m → Z) (ey : Fin n → Z)
  (hT : ∀ g i j, T g (ex i, ey j) = (ex (πx g i), ey (πy g j)))
  (he : ∀ g i j, e g (ex i, ey j) = εx g i - εy g j)
  (hroot : ∀ i j, root (ex i, ey j) = (ex (c.root i j).1, ey (c.root i j).2))
  (hpot : ∀ i j, pot (ex i, ey j) = c.pot i j)
  (hhop : ∀ i j, hop (ex i, ey j) = c.hop i j)
  (hdepth : ∀ i j, depth (ex i, ey j) = c.depth i j)
  (hgood : ∀ i j, good (ex i, ey j) = c.good i j)
  (hbad : ∀ i j, bad (ex i, ey j) = ((c.bad i j).1, (ex (c.bad i j).2.1, ey (c.bad i j).2.2)))
include hroot hpot

theorem lift_root (h1 : c.V1) (i : Fin m) (j : Fin n) :
    root (root (ex i, ey j)) = root (ex i, ey j) ∧ pot (root (ex i, ey j)) = 0 := by
  rw [hroot, hroot, hpot, (h1 i j).1, (h1 i j).2]; exact ⟨rfl, rfl⟩

include hT he hhop hdepth in
theorem lift_hop (h2 : c.V2 πx εx πy εy)
    (i : Fin m) (j : Fin n) (hne : root (ex i, ey j) ≠ (ex i, ey j)) :
    depth (T (hop (ex i, ey j)) (ex i, ey j)) < depth (ex i, ey j) ∧
    root (T (hop (ex i, ey j)) (ex i, ey j)) = root (ex i, ey j) ∧
    pot (T (hop (ex i, ey j)) (ex i, ey j)) = pot (ex i, ey j) + e (hop (ex i, ey j)) (ex i, ey j) := by
  have hb : c.root i j ≠ (i, j) := by
    intro h; apply hne; rw [hroot, h]
  obtain ⟨d1, d2, d3⟩ := h2 i j hb
  rw [hhop, hT, hdepth, hdepth, hroot, hroot, hpot, hpot, he, d2, d3]
  exact ⟨d1, rfl, rfl⟩

include hT he hgood in
theorem lift_good (h3 : c.V3 πx εx πy εy) (g : Fin 18) (i : Fin m) (j : Fin n)
    (h : good (root (ex i, ey j)) = true ∨ good (root (T g (ex i, ey j))) = true) :
    root (T g (ex i, ey j)) = root (ex i, ey j) ∧
    pot (T g (ex i, ey j)) = pot (ex i, ey j) + e g (ex i, ey j) := by
  rw [hT, hroot, hroot, hgood, hgood] at h
  rw [hT]
  obtain ⟨d1, d2⟩ := h3 g i j h
  rw [hroot, hroot, hpot, hpot, he, d1, d2]
  exact ⟨rfl, rfl⟩

include hT he hgood hbad in
theorem lift_bad (hx : Function.Injective ex) (hy : Function.Injective ey) (h4 : c.V4 πx εx πy εy)
    (i : Fin m) (j : Fin n) (hr : root (ex i, ey j) = (ex i, ey j))
    (hg : good (ex i, ey j) = false) :
    root (bad (ex i, ey j)).2 = (ex i, ey j) ∧
    root (T (bad (ex i, ey j)).1 (bad (ex i, ey j)).2) = (ex i, ey j) ∧
    pot (T (bad (ex i, ey j)).1 (bad (ex i, ey j)).2) ≠
      pot (bad (ex i, ey j)).2 + e (bad (ex i, ey j)).1 (bad (ex i, ey j)).2 := by
  have hb : c.root i j = (i, j) := by
    rw [hroot] at hr
    simp only [Prod.mk.injEq] at hr
    exact Prod.ext (hx hr.1) (hy hr.2)
  rw [hgood] at hg
  obtain ⟨d1, d2, d3⟩ := h4 i j hb hg
  rw [hbad, hT, hroot, hroot, hpot, hpot, he, d1, d2]
  exact ⟨rfl, rfl, d3⟩

end Lift

/-! ### The assembled certificate on `ι × ι` -/

set_option linter.unusedVariables false

def rootX : ι × ι → ι × ι
  | (Sum.inl (i, a), Sum.inl (j, b)) => (Sum.inl ((cp_cpCert.root i j).1, a), Sum.inl ((cp_cpCert.root i j).2, b))
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => (Sum.inl ((cp_epCert.root i j).1, a), Sum.inr (Sum.inl ((cp_epCert.root i j).2, b)))
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => (Sum.inl ((cp_coCert.root i j).1, a), Sum.inr (Sum.inr (Sum.inl (cp_coCert.root i j).2)))
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => (Sum.inl ((cp_eoCert.root i j).1, a), Sum.inr (Sum.inr (Sum.inr (cp_eoCert.root i j).2)))
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => (Sum.inr (Sum.inl ((ep_cpCert.root i j).1, a)), Sum.inl ((ep_cpCert.root i j).2, b))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => (Sum.inr (Sum.inl ((ep_epCert.root i j).1, a)), Sum.inr (Sum.inl ((ep_epCert.root i j).2, b)))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => (Sum.inr (Sum.inl ((ep_coCert.root i j).1, a)), Sum.inr (Sum.inr (Sum.inl (ep_coCert.root i j).2)))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => (Sum.inr (Sum.inl ((ep_eoCert.root i j).1, a)), Sum.inr (Sum.inr (Sum.inr (ep_eoCert.root i j).2)))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => (Sum.inr (Sum.inr (Sum.inl (co_cpCert.root i j).1)), Sum.inl ((co_cpCert.root i j).2, b))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => (Sum.inr (Sum.inr (Sum.inl (co_epCert.root i j).1)), Sum.inr (Sum.inl ((co_epCert.root i j).2, b)))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => (Sum.inr (Sum.inr (Sum.inl (co_coCert.root i j).1)), Sum.inr (Sum.inr (Sum.inl (co_coCert.root i j).2)))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => (Sum.inr (Sum.inr (Sum.inl (co_eoCert.root i j).1)), Sum.inr (Sum.inr (Sum.inr (co_eoCert.root i j).2)))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => (Sum.inr (Sum.inr (Sum.inr (eo_cpCert.root i j).1)), Sum.inl ((eo_cpCert.root i j).2, b))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => (Sum.inr (Sum.inr (Sum.inr (eo_epCert.root i j).1)), Sum.inr (Sum.inl ((eo_epCert.root i j).2, b)))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => (Sum.inr (Sum.inr (Sum.inr (eo_coCert.root i j).1)), Sum.inr (Sum.inr (Sum.inl (eo_coCert.root i j).2)))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => (Sum.inr (Sum.inr (Sum.inr (eo_eoCert.root i j).1)), Sum.inr (Sum.inr (Sum.inr (eo_eoCert.root i j).2)))
def potX : ι × ι → ZMod 6
  | (Sum.inl (i, a), Sum.inl (j, b)) => cp_cpCert.pot i j
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => cp_epCert.pot i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => cp_coCert.pot i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => cp_eoCert.pot i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => ep_cpCert.pot i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => ep_epCert.pot i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => ep_coCert.pot i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => ep_eoCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => co_cpCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => co_epCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => co_coCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => co_eoCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => eo_cpCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => eo_epCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => eo_coCert.pot i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => eo_eoCert.pot i j
def hopX : ι × ι → Fin 18
  | (Sum.inl (i, a), Sum.inl (j, b)) => cp_cpCert.hop i j
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => cp_epCert.hop i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => cp_coCert.hop i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => cp_eoCert.hop i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => ep_cpCert.hop i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => ep_epCert.hop i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => ep_coCert.hop i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => ep_eoCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => co_cpCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => co_epCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => co_coCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => co_eoCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => eo_cpCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => eo_epCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => eo_coCert.hop i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => eo_eoCert.hop i j
def depthX : ι × ι → ℕ
  | (Sum.inl (i, a), Sum.inl (j, b)) => cp_cpCert.depth i j
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => cp_epCert.depth i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => cp_coCert.depth i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => cp_eoCert.depth i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => ep_cpCert.depth i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => ep_epCert.depth i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => ep_coCert.depth i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => ep_eoCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => co_cpCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => co_epCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => co_coCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => co_eoCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => eo_cpCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => eo_epCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => eo_coCert.depth i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => eo_eoCert.depth i j
def goodX : ι × ι → Bool
  | (Sum.inl (i, a), Sum.inl (j, b)) => cp_cpCert.good i j
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => cp_epCert.good i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => cp_coCert.good i j
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => cp_eoCert.good i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => ep_cpCert.good i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => ep_epCert.good i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => ep_coCert.good i j
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => ep_eoCert.good i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => co_cpCert.good i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => co_epCert.good i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => co_coCert.good i j
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => co_eoCert.good i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => eo_cpCert.good i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => eo_epCert.good i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => eo_coCert.good i j
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => eo_eoCert.good i j
def badX : ι × ι → Fin 18 × (ι × ι)
  | (Sum.inl (i, a), Sum.inl (j, b)) => ((cp_cpCert.bad i j).1, (Sum.inl ((cp_cpCert.bad i j).2.1, a), Sum.inl ((cp_cpCert.bad i j).2.2, b)))
  | (Sum.inl (i, a), Sum.inr (Sum.inl (j, b))) => ((cp_epCert.bad i j).1, (Sum.inl ((cp_epCert.bad i j).2.1, a), Sum.inr (Sum.inl ((cp_epCert.bad i j).2.2, b))))
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inl j))) => ((cp_coCert.bad i j).1, (Sum.inl ((cp_coCert.bad i j).2.1, a), Sum.inr (Sum.inr (Sum.inl (cp_coCert.bad i j).2.2))))
  | (Sum.inl (i, a), Sum.inr (Sum.inr (Sum.inr j))) => ((cp_eoCert.bad i j).1, (Sum.inl ((cp_eoCert.bad i j).2.1, a), Sum.inr (Sum.inr (Sum.inr (cp_eoCert.bad i j).2.2))))
  | (Sum.inr (Sum.inl (i, a)), Sum.inl (j, b)) => ((ep_cpCert.bad i j).1, (Sum.inr (Sum.inl ((ep_cpCert.bad i j).2.1, a)), Sum.inl ((ep_cpCert.bad i j).2.2, b)))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inl (j, b))) => ((ep_epCert.bad i j).1, (Sum.inr (Sum.inl ((ep_epCert.bad i j).2.1, a)), Sum.inr (Sum.inl ((ep_epCert.bad i j).2.2, b))))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inl j))) => ((ep_coCert.bad i j).1, (Sum.inr (Sum.inl ((ep_coCert.bad i j).2.1, a)), Sum.inr (Sum.inr (Sum.inl (ep_coCert.bad i j).2.2))))
  | (Sum.inr (Sum.inl (i, a)), Sum.inr (Sum.inr (Sum.inr j))) => ((ep_eoCert.bad i j).1, (Sum.inr (Sum.inl ((ep_eoCert.bad i j).2.1, a)), Sum.inr (Sum.inr (Sum.inr (ep_eoCert.bad i j).2.2))))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inl (j, b)) => ((co_cpCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inl (co_cpCert.bad i j).2.1)), Sum.inl ((co_cpCert.bad i j).2.2, b)))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inl (j, b))) => ((co_epCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inl (co_epCert.bad i j).2.1)), Sum.inr (Sum.inl ((co_epCert.bad i j).2.2, b))))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inl j))) => ((co_coCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inl (co_coCert.bad i j).2.1)), Sum.inr (Sum.inr (Sum.inl (co_coCert.bad i j).2.2))))
  | (Sum.inr (Sum.inr (Sum.inl i)), Sum.inr (Sum.inr (Sum.inr j))) => ((co_eoCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inl (co_eoCert.bad i j).2.1)), Sum.inr (Sum.inr (Sum.inr (co_eoCert.bad i j).2.2))))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inl (j, b)) => ((eo_cpCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inr (eo_cpCert.bad i j).2.1)), Sum.inl ((eo_cpCert.bad i j).2.2, b)))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inl (j, b))) => ((eo_epCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inr (eo_epCert.bad i j).2.1)), Sum.inr (Sum.inl ((eo_epCert.bad i j).2.2, b))))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inl j))) => ((eo_coCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inr (eo_coCert.bad i j).2.1)), Sum.inr (Sum.inr (Sum.inl (eo_coCert.bad i j).2.2))))
  | (Sum.inr (Sum.inr (Sum.inr i)), Sum.inr (Sum.inr (Sum.inr j))) => ((eo_eoCert.bad i j).1, (Sum.inr (Sum.inr (Sum.inr (eo_eoCert.bad i j).2.1)), Sum.inr (Sum.inr (Sum.inr (eo_eoCert.bad i j).2.2))))

theorem rootX_spec : ∀ p, rootX (rootX p) = rootX p ∧ potX (rootX p) = 0 := by
  rintro ⟨k, b'⟩
  rcases k with ⟨i, a⟩ | ⟨i, a⟩ | i | i <;> rcases b' with ⟨j, b⟩ | ⟨j, b⟩ | j | j
  · exact lift_root cp_cpCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) cp_cp_V1 i j
  · exact lift_root cp_epCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) cp_ep_V1 i j
  · exact lift_root cp_coCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) cp_co_V1 i j
  · exact lift_root cp_eoCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) cp_eo_V1 i j
  · exact lift_root ep_cpCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) ep_cp_V1 i j
  · exact lift_root ep_epCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) ep_ep_V1 i j
  · exact lift_root ep_coCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) ep_co_V1 i j
  · exact lift_root ep_eoCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) ep_eo_V1 i j
  · exact lift_root co_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) co_cp_V1 i j
  · exact lift_root co_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) co_ep_V1 i j
  · exact lift_root co_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) co_co_V1 i j
  · exact lift_root co_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) co_eo_V1 i j
  · exact lift_root eo_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) eo_cp_V1 i j
  · exact lift_root eo_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) eo_ep_V1 i j
  · exact lift_root eo_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) eo_co_V1 i j
  · exact lift_root eo_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (fun _ _ => rfl) (fun _ _ => rfl) eo_eo_V1 i j

theorem hopX_spec : ∀ p, rootX p ≠ p → depthX (TX (hopX p) p) < depthX p ∧
    rootX (TX (hopX p) p) = rootX p ∧ potX (TX (hopX p) p) = potX p + eX (hopX p) p := by
  rintro ⟨k, b'⟩
  rcases k with ⟨i, a⟩ | ⟨i, a⟩ | i | i <;> rcases b' with ⟨j, b⟩ | ⟨j, b⟩ | j | j
  · exact lift_hop cp_cpCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) cp_cp_V2 i j
  · exact lift_hop cp_epCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) cp_ep_V2 i j
  · exact lift_hop cp_coCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) cp_co_V2 i j
  · exact lift_hop cp_eoCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) cp_eo_V2 i j
  · exact lift_hop ep_cpCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) ep_cp_V2 i j
  · exact lift_hop ep_epCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) ep_ep_V2 i j
  · exact lift_hop ep_coCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) ep_co_V2 i j
  · exact lift_hop ep_eoCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) ep_eo_V2 i j
  · exact lift_hop co_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) co_cp_V2 i j
  · exact lift_hop co_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) co_ep_V2 i j
  · exact lift_hop co_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) co_co_V2 i j
  · exact lift_hop co_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) co_eo_V2 i j
  · exact lift_hop eo_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) eo_cp_V2 i j
  · exact lift_hop eo_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) eo_ep_V2 i j
  · exact lift_hop eo_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) eo_co_V2 i j
  · exact lift_hop eo_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (hop := hopX) (depth := depthX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) eo_eo_V2 i j

theorem goodX_spec : ∀ g p, (goodX (rootX p) = true ∨ goodX (rootX (TX g p)) = true) →
    rootX (TX g p) = rootX p ∧ potX (TX g p) = potX p + eX g p := by
  intro g
  rintro ⟨k, b'⟩
  rcases k with ⟨i, a⟩ | ⟨i, a⟩ | i | i <;> rcases b' with ⟨j, b⟩ | ⟨j, b⟩ | j | j
  · exact lift_good cp_cpCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      cp_cp_V3 g i j
  · exact lift_good cp_epCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      cp_ep_V3 g i j
  · exact lift_good cp_coCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      cp_co_V3 g i j
  · exact lift_good cp_eoCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      cp_eo_V3 g i j
  · exact lift_good ep_cpCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ep_cp_V3 g i j
  · exact lift_good ep_epCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ep_ep_V3 g i j
  · exact lift_good ep_coCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ep_co_V3 g i j
  · exact lift_good ep_eoCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      ep_eo_V3 g i j
  · exact lift_good co_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      co_cp_V3 g i j
  · exact lift_good co_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      co_ep_V3 g i j
  · exact lift_good co_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      co_co_V3 g i j
  · exact lift_good co_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      co_eo_V3 g i j
  · exact lift_good eo_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      eo_cp_V3 g i j
  · exact lift_good eo_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      eo_ep_V3 g i j
  · exact lift_good eo_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      eo_co_V3 g i j
  · exact lift_good eo_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      eo_eo_V3 g i j

theorem badX_spec : ∀ p, rootX p = p → goodX p = false →
    rootX (badX p).2 = p ∧ rootX (TX (badX p).1 (badX p).2) = p ∧
    potX (TX (badX p).1 (badX p).2) ≠ potX (badX p).2 + eX (badX p).1 (badX p).2 := by
  rintro ⟨k, b'⟩
  rcases k with ⟨i, a⟩ | ⟨i, a⟩ | i | i <;> rcases b' with ⟨j, b⟩ | ⟨j, b⟩ | j | j
  · exact lift_bad cp_cpCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) cp_cp_V4 i j
  · exact lift_bad cp_epCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) cp_ep_V4 i j
  · exact lift_bad cp_coCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) cp_co_V4 i j
  · exact lift_bad cp_eoCert (ex := (fun i => (Sum.inl (i, a) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) cp_eo_V4 i j
  · exact lift_bad ep_cpCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) ep_cp_V4 i j
  · exact lift_bad ep_epCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) ep_ep_V4 i j
  · exact lift_bad ep_coCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) ep_co_V4 i j
  · exact lift_bad ep_eoCert (ex := (fun i => (Sum.inr (Sum.inl (i, a)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) ep_eo_V4 i j
  · exact lift_bad co_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) co_cp_V4 i j
  · exact lift_bad co_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) co_ep_V4 i j
  · exact lift_bad co_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) co_co_V4 i j
  · exact lift_bad co_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) co_eo_V4 i j
  · exact lift_bad eo_cpCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inl (i, b) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) eo_cp_V4 i j
  · exact lift_bad eo_epCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inl (i, b)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) eo_ep_V4 i j
  · exact lift_bad eo_coCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inl i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) eo_co_V4 i j
  · exact lift_bad eo_eoCert (ex := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (ey := (fun i => (Sum.inr (Sum.inr (Sum.inr i)) : ι))) (root := rootX) (pot := potX) (T := TX) (e := eX) (good := goodX) (bad := badX)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ h => by simpa using h) (fun _ _ h => by simpa using h) eo_eo_V4 i j

/-- The orbit certificate for the action of the 18 generators on `ι × ι`. -/
def certX : OrbitCert TX eX :=
  ⟨rootX, potX, hopX, depthX, goodX, badX, rootX_spec, hopX_spec, goodX_spec, badX_spec⟩

instance goodRootFintype : Fintype {p : ι × ι // rootX p = p ∧ goodX p = true} :=
  Subtype.fintype _

/-- **Orbit count.** Exactly 610 good orbits (checked by kernel evaluation over the
51 984 pairs). -/
theorem goodRoot_count : Fintype.card {p : ι × ι // rootX p = p ∧ goodX p = true} = 610 := by
  set_option maxRecDepth 100000 in decide +kernel

/-! ### `ρ(g)` is monomial -/

theorem zp_coPh (g : Fin 18) (j : Fin 8) : zp (coPh g j) = ω ^ (Repo.co g j).val := by
  have h : ∀ g j, (coPh g j = 0 ∧ Repo.co g j = 0) ∨ (coPh g j = 2 ∧ Repo.co g j = 1) ∨
      (coPh g j = 4 ∧ Repo.co g j = 2) := by decide
  rcases h g j with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · exact (zp_zero).trans (pow_zero ω).symm
  · show ζ ^ 2 = ω ^ 1
    rw [ζ_sq_eq_ω, pow_one]
  · show ζ ^ 4 = ω ^ 2
    rw [← ζ_sq_eq_ω]; ring

theorem zp_eoPh (g : Fin 18) (j : Fin 12) :
    zp (eoPh g j) = if Repo.eo g j = 0 then 1 else -1 := by
  have h : ∀ g j, (eoPh g j = 0 ∧ Repo.eo g j = 0) ∨ (eoPh g j = 3 ∧ Repo.eo g j = 1) := by
    decide
  rcases h g j with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  · simp [zp_zero]
  · show ζ ^ 3 = if (1 : ZMod 2) = 0 then 1 else -1
    rw [ζ_pow_three]; simp

theorem rho_eq_mono (g : Fin 18) : rho g = monoMat (piι g) (epsι g) := by
  obtain ⟨hcp, hco, hep, heo⟩ := move_eq_repo g
  ext x y
  rcases x with ⟨i, a⟩ | ⟨i, a⟩ | i | i <;> rcases y with ⟨j, b⟩ | ⟨j, b⟩ | j | j <;>
    simp [rho, blockDiag4, monoMat, piι, epsι, permMat, coMat, eoMat, kroneckerMap_apply,
      one_apply, hcp, hco, hep, heo, zeroPh8, zeroPh12, zp_zero, zp_coPh, zp_eoPh, eq_comm,
      ite_and] <;>
    split_ifs <;> simp_all

theorem piι_injective (g : Fin 18) : Function.Injective (piι g) := by
  have h1 : ∀ g, Function.Injective (Repo.cp g) := by decide
  have h2 : ∀ g, Function.Injective (Repo.ep g) := by decide
  exact ((h1 g).prodMap Function.injective_id).sumMap
    (((h2 g).prodMap Function.injective_id).sumMap ((h1 g).sumMap (h2 g)))

/-! ### The commutant -/

/-- The commutant `End_G(V) = {M | ρ(g) M = M ρ(g) for all 18 generators}`. -/
def commutant : Submodule ℂ (Matrix ι ι ℂ) where
  carrier := {M | ∀ g, rho g * M = M * rho g}
  add_mem' := by
    intro M N hM hN g
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mul_add, Matrix.add_mul, hM g, hN g]
  zero_mem' := by intro g; simp
  smul_mem' := by
    intro c M hM g
    simp only [Set.mem_ofPred_eq] at *
    rw [Matrix.mul_smul, Matrix.smul_mul, hM g]

theorem mem_commutant_iff (M : Matrix ι ι ℂ) :
    M ∈ commutant ↔ (fun p : ι × ι => M p.1 p.2) ∈ invSpace TX eX := by
  show (∀ g, rho g * M = M * rho g) ↔ ∀ g p, M (TX g p).1 (TX g p).2 = zp (eX g p) * M p.1 p.2
  refine forall_congr' fun g => ?_
  rw [rho_eq_mono, monoMat_comm_iff _ (piι_injective g)]
  exact ⟨fun h p => h p.1 p.2, fun h k b => h (k, b)⟩

/-- `End_G(V)` is linearly isomorphic to the space of invariant functions on `ι × ι`. -/
noncomputable def commutantEquiv : commutant ≃ₗ[ℂ] invSpace TX eX where
  toFun M := ⟨fun p => M.1 p.1 p.2, (mem_commutant_iff M.1).mp M.2⟩
  invFun f := ⟨Matrix.of fun k b => f.1 (k, b), (mem_commutant_iff _).mpr f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype certX.GoodRoot := goodRootFintype

/-- **`dim End_G(V) = 610`** for the 228-dimensional representation
`V = (P₈ ⊗ ℂ⁸) ⊕ (P₁₂ ⊗ ℂ¹²) ⊕ Co ⊕ Eo` of the group generated by the 18 face moves. -/
theorem commutant_finrank : finrank ℂ commutant = 610 := by
  rw [commutantEquiv.finrank_eq, certX.finrank_eq]
  exact (@Fintype.card_congr _ _ _ _ (Equiv.refl _)).trans goodRoot_count

end RubikSpectralCert
