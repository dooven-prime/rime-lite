import Paper2.DirectGraph
import Paper3.RubikObstructions

/-!
# Paper XX v2.0 companion: exact `S1` isolation, depth-two factor-zero, and all-depth vanishing

Upgrades Paper XX's bounded `complex128` Rubik depth-two image--kernel audit
(`rubik_depth2_shared_carrier_v1.json`) to exact kernel-checked theorems on the exact QH
projector family `Paper2.Q` and the 18 face-turn matrices `RubikSpectralCert.rho`.

Sectors are 0-indexed (`0 = S1, …, 8 = S9`). Physical blocks are `cp, ep, co, eo`.

Main results:
1. Exact off-diagonal vanishing leaving and entering `S1` (`S1_outgoing_zero`, `S1_incoming_zero`).
2. Depth-two factor-zero obstruction for every route leaving or entering `S1`, and in particular
   for all 12 audited ordered pairs (`auditedTwelvePairs_depth2_factor_zero`,
   `auditedTwelvePairs_no_nontrivial_image_kernel`).
3. All-finite-depth vanishing (depth 0 and every finite depth `d ≥ 1`) and an explicit
   all-depth zero-factor witness (`S1_all_depth_zero_from`, `S1_all_depth_zero_to`,
   `S1_all_depth_factor_zero_witness`, `auditedTwelvePairs_all_depth_zero`).
4. Exact characterization of the 12 audited ordered pairs purely from `Paper3.exact_blockSupp_table`
   and `Paper2.exact_10_edge_direct_graph` (`auditedTwelvePairs_exact_S1_characterization`,
   `auditedTwelvePairs_exact_graph_characterization`), together with the exact `81 = 26 + 12 + 43`
   partition of ordered sector pairs (`orderedPairs_partition_counts`,
   `all_38_null_pairs_all_depth_zero`).
-/

namespace Paper20

open Matrix RubikSpectralCert Paper2 Paper3

/-! ### 1. Exact `S1` isolation in both directions -/

/-- Every outgoing off-diagonal projected block from `S1` (`0`) vanishes identically. -/
theorem S1_outgoing_zero (t : Fin 9) (ht : t ≠ 0) (g : Fin 18) :
    Paper2.Q t * rho g * Paper2.Q 0 = 0 :=
  Paper2.S1_offdiag_zero t ht g

/-- Every incoming off-diagonal projected block into `S1` (`0`) vanishes identically. -/
theorem S1_incoming_zero (s : Fin 9) (hs : s ≠ 0) (g : Fin 18) :
    Paper2.Q 0 * rho g * Paper2.Q s = 0 := by
  calc Paper2.Q 0 * rho g * Paper2.Q s
      = (rho g * Paper2.Q 0) * Paper2.Q s := by rw [Paper2.S1_exact_G_invariance g]
    _ = rho g * (Paper2.Q 0 * Paper2.Q s) := by rw [Matrix.mul_assoc]
    _ = rho g * 0 := by rw [Paper2.Q_mul_ne hs.symm]
    _ = 0 := Matrix.mul_zero _

/-- `Q 0` commutes with every sector projector `Q s`. -/
theorem S1_comm_Q (s : Fin 9) : Paper2.Q 0 * Paper2.Q s = Paper2.Q s * Paper2.Q 0 := by
  by_cases hs : s = 0
  · subst hs; rfl
  · rw [Paper2.Q_mul_ne (Ne.symm hs), Paper2.Q_mul_ne hs]

/-- `Q 0` commutes with every finite product of routed step factors `ρ(g_r) Q_{k_r}`. -/
theorem S1_comm_steps (steps : List (Fin 18 × Fin 9)) :
    Paper2.Q 0 * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod =
      (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * Paper2.Q 0 := by
  induction steps with
  | nil => simp
  | cons p rest ih =>
    simp only [List.map_cons, List.prod_cons]
    calc Paper2.Q 0 * ((rho p.1 * Paper2.Q p.2) * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod)
        = (Paper2.Q 0 * rho p.1) * Paper2.Q p.2 * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod := by
            simp only [Matrix.mul_assoc]
      _ = (rho p.1 * Paper2.Q 0) * Paper2.Q p.2 * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod := by
            rw [Paper2.S1_exact_G_invariance p.1]
      _ = rho p.1 * (Paper2.Q 0 * Paper2.Q p.2) * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod := by
            simp only [Matrix.mul_assoc]
      _ = rho p.1 * (Paper2.Q p.2 * Paper2.Q 0) * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod := by
            rw [S1_comm_Q p.2]
      _ = (rho p.1 * Paper2.Q p.2) * (Paper2.Q 0 * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod) := by
            simp only [Matrix.mul_assoc]
      _ = (rho p.1 * Paper2.Q p.2) * ((rest.map fun q => rho q.1 * Paper2.Q q.2).prod * Paper2.Q 0) := by
            rw [ih]
      _ = ((rho p.1 * Paper2.Q p.2) * (rest.map fun q => rho q.1 * Paper2.Q q.2).prod) * Paper2.Q 0 := by
            simp only [Matrix.mul_assoc]

/-! ### 2. Depth-two factor-zero obstruction -/

/-- **Depth-two factor-zero (outgoing from `S1`).** For every `t ≠ 0`, every intermediate
sector `k`, and every generator pair `(g₁, g₂)`, at least one of the two projected factors
`Q_k ρ(g₁) Q_0` or `Q_t ρ(g₂) Q_k` is identically zero. -/
theorem S1_depth2_factor_zero_from (t : Fin 9) (ht : t ≠ 0) (k : Fin 9) (g1 g2 : Fin 18) :
    Paper2.Q k * rho g1 * Paper2.Q 0 = 0 ∨ Paper2.Q t * rho g2 * Paper2.Q k = 0 := by
  by_cases hk : k = 0
  · right; subst hk; exact S1_outgoing_zero t ht g2
  · left; exact S1_outgoing_zero k hk g1

/-- **Depth-two factor-zero (incoming into `S1`).** For every `s ≠ 0`, every intermediate
sector `k`, and every generator pair `(g₁, g₂)`, at least one of the two projected factors
`Q_k ρ(g₁) Q_s` or `Q_0 ρ(g₂) Q_k` is identically zero. -/
theorem S1_depth2_factor_zero_to (s : Fin 9) (hs : s ≠ 0) (k : Fin 9) (g1 g2 : Fin 18) :
    Paper2.Q k * rho g1 * Paper2.Q s = 0 ∨ Paper2.Q 0 * rho g2 * Paper2.Q k = 0 := by
  by_cases hk : k = 0
  · left; subst hk; exact S1_incoming_zero s hs g1
  · right; exact S1_incoming_zero k hk g2

/-- Exact depth-two product vanishing leaving `S1`. -/
theorem S1_depth2_product_zero_from (t : Fin 9) (ht : t ≠ 0) (k : Fin 9) (g1 g2 : Fin 18) :
    Paper2.Q t * rho g2 * Paper2.Q k * rho g1 * Paper2.Q 0 = 0 := by
  have hfact : Paper2.Q t * rho g2 * Paper2.Q k * rho g1 * Paper2.Q 0 =
      (Paper2.Q t * rho g2 * Paper2.Q k) * (Paper2.Q k * rho g1 * Paper2.Q 0) := by
    calc Paper2.Q t * rho g2 * Paper2.Q k * rho g1 * Paper2.Q 0
        = Paper2.Q t * rho g2 * (Paper2.Q k * Paper2.Q k) * rho g1 * Paper2.Q 0 := by
            rw [Paper2.Q_mul_self k]
      _ = (Paper2.Q t * rho g2 * Paper2.Q k) * (Paper2.Q k * rho g1 * Paper2.Q 0) := by
            simp only [Matrix.mul_assoc]
  rw [hfact]
  rcases S1_depth2_factor_zero_from t ht k g1 g2 with h1 | h2
  · rw [h1, Matrix.mul_zero]
  · rw [h2, Matrix.zero_mul]

/-- Exact depth-two product vanishing entering `S1`. -/
theorem S1_depth2_product_zero_to (s : Fin 9) (hs : s ≠ 0) (k : Fin 9) (g1 g2 : Fin 18) :
    Paper2.Q 0 * rho g2 * Paper2.Q k * rho g1 * Paper2.Q s = 0 := by
  have hfact : Paper2.Q 0 * rho g2 * Paper2.Q k * rho g1 * Paper2.Q s =
      (Paper2.Q 0 * rho g2 * Paper2.Q k) * (Paper2.Q k * rho g1 * Paper2.Q s) := by
    calc Paper2.Q 0 * rho g2 * Paper2.Q k * rho g1 * Paper2.Q s
        = Paper2.Q 0 * rho g2 * (Paper2.Q k * Paper2.Q k) * rho g1 * Paper2.Q s := by
            rw [Paper2.Q_mul_self k]
      _ = (Paper2.Q 0 * rho g2 * Paper2.Q k) * (Paper2.Q k * rho g1 * Paper2.Q s) := by
            simp only [Matrix.mul_assoc]
  rw [hfact]
  rcases S1_depth2_factor_zero_to s hs k g1 g2 with h1 | h2
  · rw [h1, Matrix.mul_zero]
  · rw [h2, Matrix.zero_mul]

/-! ### 3. All-finite-depth vanishing and zero-factor witness -/

/-- Depth-zero vanishing leaving `S1`. -/
theorem S1_depth0_zero_from (t : Fin 9) (ht : t ≠ 0) :
    Paper2.Q t * Paper2.Q 0 = 0 :=
  Paper2.Q_mul_ne ht

/-- Depth-zero vanishing entering `S1`. -/
theorem S1_depth0_zero_to (s : Fin 9) (hs : s ≠ 0) :
    Paper2.Q 0 * Paper2.Q s = 0 :=
  Paper2.Q_mul_ne hs.symm

/-- **All-finite-depth vanishing (outgoing from `S1`).** Every routed projected composition
of any finite length `d = steps.length + 1 ≥ 1` from `S1` (`0`) to any `t ≠ 0` vanishes
identically, for every choice of intermediate sectors and face-turn generators. -/
theorem S1_all_depth_zero_from (t : Fin 9) (ht : t ≠ 0)
    (g0 : Fin 18) (steps : List (Fin 18 × Fin 9)) :
    Paper3.routedComposition (Paper2.Q t) (Paper2.Q 0) (rho g0)
      (steps.map fun p => (rho p.1, Paper2.Q p.2)) = 0 := by
  unfold Paper3.routedComposition
  have hmap : ((steps.map fun p => (rho p.1, Paper2.Q p.2)).map fun s => s.1 * s.2) =
      (steps.map fun p => rho p.1 * Paper2.Q p.2) := by
    simp [List.map_map, Function.comp]
  rw [hmap]
  calc Paper2.Q t * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * rho g0 * Paper2.Q 0
      = Paper2.Q t * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * (Paper2.Q 0 * rho g0) := by
          rw [Matrix.mul_assoc, ← Paper2.S1_exact_G_invariance g0, ← Matrix.mul_assoc]
    _ = Paper2.Q t * ((steps.map fun p => rho p.1 * Paper2.Q p.2).prod * Paper2.Q 0) * rho g0 := by
          simp only [Matrix.mul_assoc]
    _ = Paper2.Q t * (Paper2.Q 0 * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod) * rho g0 := by
          rw [← S1_comm_steps steps]
    _ = (Paper2.Q t * Paper2.Q 0) * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * rho g0 := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Paper2.Q_mul_ne ht, Matrix.zero_mul, Matrix.zero_mul]

/-- **All-finite-depth vanishing (incoming into `S1`).** Every routed projected composition
of any finite length `d = steps.length + 1 ≥ 1` from any `s ≠ 0` to `S1` (`0`) vanishes
identically, for every choice of intermediate sectors and face-turn generators. -/
theorem S1_all_depth_zero_to (s : Fin 9) (hs : s ≠ 0)
    (g0 : Fin 18) (steps : List (Fin 18 × Fin 9)) :
    Paper3.routedComposition (Paper2.Q 0) (Paper2.Q s) (rho g0)
      (steps.map fun p => (rho p.1, Paper2.Q p.2)) = 0 := by
  unfold Paper3.routedComposition
  have hmap : ((steps.map fun p => (rho p.1, Paper2.Q p.2)).map fun s => s.1 * s.2) =
      (steps.map fun p => rho p.1 * Paper2.Q p.2) := by
    simp [List.map_map, Function.comp]
  rw [hmap]
  calc Paper2.Q 0 * (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * rho g0 * Paper2.Q s
      = (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * Paper2.Q 0 * rho g0 * Paper2.Q s := by
          rw [S1_comm_steps steps]
    _ = (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * (Paper2.Q 0 * rho g0) * Paper2.Q s := by
          simp only [Matrix.mul_assoc]
    _ = (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * (rho g0 * Paper2.Q 0) * Paper2.Q s := by
          rw [Paper2.S1_exact_G_invariance g0]
    _ = (steps.map fun p => rho p.1 * Paper2.Q p.2).prod * rho g0 * (Paper2.Q 0 * Paper2.Q s) := by
          simp only [Matrix.mul_assoc]
    _ = 0 := by rw [Paper2.Q_mul_ne hs.symm, Matrix.mul_zero]

/-- **All-depth zero-factor witness.** Along any finite-depth route of depth `d ≥ 1` whose
endpoints lie on opposite sides of `{S1}` and `{S2, …, S9}`, at least one individual
adjacent projected factor `Q_{s_{r+1}} ρ(g_r) Q_{s_r}` vanishes identically. -/
theorem S1_all_depth_factor_zero_witness :
    ∀ (d : ℕ) (s : Fin (d + 1) → Fin 9) (g : Fin d → Fin 18),
      ((s 0 = 0 ∧ s ⟨d, Nat.lt_succ_self d⟩ ≠ 0) ∨
       (s 0 ≠ 0 ∧ s ⟨d, Nat.lt_succ_self d⟩ = 0)) →
      ∃ r : Fin d, Paper2.Q (s r.succ) * rho (g r) * Paper2.Q (s r.castSucc) = 0 := by
  intro d
  induction d with
  | zero =>
    intro s g h
    rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · exact absurd h0 h1
    · exact absurd h1 h0
  | succ d ih =>
    intro s g h
    by_cases hstep : (s 0 = 0 ∧ s ⟨1, by omega⟩ ≠ 0) ∨ (s 0 ≠ 0 ∧ s ⟨1, by omega⟩ = 0)
    · refine ⟨⟨0, Nat.zero_lt_succ d⟩, ?_⟩
      rcases hstep with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · change Paper2.Q (s ⟨1, by omega⟩) * rho (g ⟨0, Nat.zero_lt_succ d⟩) * Paper2.Q (s 0) = 0
        rw [h0]
        exact S1_outgoing_zero (s ⟨1, by omega⟩) h1 (g ⟨0, Nat.zero_lt_succ d⟩)
      · change Paper2.Q (s ⟨1, by omega⟩) * rho (g ⟨0, Nat.zero_lt_succ d⟩) * Paper2.Q (s 0) = 0
        rw [h1]
        exact S1_incoming_zero (s 0) h0 (g ⟨0, Nat.zero_lt_succ d⟩)
    · have htail :
          ((s (Fin.succ 0) = 0 ∧ s (Fin.succ ⟨d, Nat.lt_succ_self d⟩) ≠ 0) ∨
           (s (Fin.succ 0) ≠ 0 ∧ s (Fin.succ ⟨d, Nat.lt_succ_self d⟩) = 0)) := by
        have hsucc0 : s (Fin.succ 0) = s ⟨1, by omega⟩ := rfl
        have hsuccd : s (Fin.succ ⟨d, Nat.lt_succ_self d⟩) = s ⟨d + 1, Nat.lt_succ_self (d + 1)⟩ := rfl
        rw [hsucc0, hsuccd]
        rcases h with ⟨h0, hd⟩ | ⟨h0, hd⟩
        · by_cases h1 : s ⟨1, by omega⟩ = 0
          · exact Or.inl ⟨h1, hd⟩
          · exact absurd (Or.inl ⟨h0, h1⟩) hstep
        · by_cases h1 : s ⟨1, by omega⟩ = 0
          · exact absurd (Or.inr ⟨h0, h1⟩) hstep
          · exact Or.inr ⟨h1, hd⟩
      obtain ⟨r, hr⟩ := ih (fun i => s i.succ) (fun i => g i.succ) htail
      exact ⟨r.succ, hr⟩

/-! ### 4. Exact characterization of the 12 audited ordered pairs -/

/-- The 12 ordered endpoint pairs audited in `rubik_depth2_shared_carrier_v1.json`
(source-first, 0-indexed: `0 = S1, …, 8 = S9`). -/
def auditedTwelvePairs : List (Fin 9 × Fin 9) :=
  [(0, 2), (0, 3), (0, 5), (0, 6), (0, 7), (0, 8),
   (2, 0), (3, 0), (5, 0), (6, 0), (7, 0), (8, 0)]

theorem auditedTwelvePairs_length : auditedTwelvePairs.length = 12 := by decide

theorem auditedTwelvePairs_nodup : auditedTwelvePairs.Nodup := by decide

/-- Two sectors have overlapping physical-block support. -/
def OverlappingBlockSupport (s t : Fin 9) : Prop :=
  ¬ Paper3.DisjointBlockSupport Paper3.PiB (Paper2.Q s) (Paper2.Q t)

/-- Boolean predicate for overlapping physical-block support. -/
def overlapsB (s t : Fin 9) : Bool := !Paper3.disjointB s t

theorem overlapsB_iff (s t : Fin 9) :
    overlapsB s t = true ↔ OverlappingBlockSupport s t := by
  unfold overlapsB OverlappingBlockSupport
  rw [Bool.not_eq_true', ← Paper3.disjointB_iff s t]
  cases Paper3.disjointB s t <;> simp

theorem overlappingBlockSupport_iff_exists_block (s t : Fin 9) :
    OverlappingBlockSupport s t ↔ ∃ b : Paper3.Block, b ∈ Paper3.blockSupp s ∧ b ∈ Paper3.blockSupp t := by
  unfold OverlappingBlockSupport Paper3.DisjointBlockSupport
  simp only [not_forall, not_or, Paper3.mem_blockSupp_iff]

/-- **Exact `S1`-endpoint characterization of the 12 audited pairs.**
Purely from `Paper3.exact_blockSupp_table`, the 12 audited ordered pairs are exactly the
distinct ordered pairs with an `S1` endpoint and overlapping physical-block support. -/
theorem auditedTwelvePairs_exact_S1_characterization (j i : Fin 9) :
    (j, i) ∈ auditedTwelvePairs ↔ j ≠ i ∧ (j = 0 ∨ i = 0) ∧ OverlappingBlockSupport j i := by
  rw [← overlapsB_iff]
  have hdec : ∀ a b : Fin 9,
      decide ((a, b) ∈ auditedTwelvePairs) =
        (decide (a ≠ b) && (decide (a = 0) || decide (b = 0)) && overlapsB a b) := by
    decide +kernel
  have h := hdec j i
  constructor
  · intro hm
    have htrue : decide ((j, i) ∈ auditedTwelvePairs) = true := decide_eq_true hm
    rw [h] at htrue
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at htrue
    exact ⟨htrue.1.1, htrue.1.2, htrue.2⟩
  · rintro ⟨hne, h0, hov⟩
    have htrue : (decide (j ≠ i) && (decide (j = 0) || decide (i = 0)) && overlapsB j i) = true := by
      simp [hne, h0, hov]
    rw [← h] at htrue
    exact of_decide_eq_true htrue

/-- Reachability (in zero or more steps) in the exact 10-edge direct-support graph. -/
inductive SupportReachable : Fin 9 → Fin 9 → Prop
  | refl (s : Fin 9) : SupportReachable s s
  | step {s k t : Fin 9} : Paper3.SupportEdge s k → SupportReachable k t → SupportReachable s t

theorem supportReachable_trans {a b c : Fin 9}
    (h1 : SupportReachable a b) (h2 : SupportReachable b c) : SupportReachable a c := by
  induction h1 with
  | refl => exact h2
  | step hedge _ ih => exact SupportReachable.step hedge (ih h2)

theorem supportReachable_symm {a b : Fin 9} (h : SupportReachable a b) : SupportReachable b a := by
  induction h with
  | refl => exact SupportReachable.refl _
  | step hedge _ ih =>
    exact supportReachable_trans ih
      (SupportReachable.step ((Paper3.supportEdge_symm _ _).mp hedge) (SupportReachable.refl _))

theorem S1_no_supportEdge_from (t : Fin 9) : ¬ Paper3.SupportEdge 0 t := by
  rintro ⟨hne, g, hne0⟩
  exact hne0 (S1_outgoing_zero t hne.symm g)

theorem S1_no_supportEdge_to (s : Fin 9) : ¬ Paper3.SupportEdge s 0 := by
  intro h
  exact S1_no_supportEdge_from s ((Paper3.supportEdge_symm s 0).mp h)

theorem S1_not_supportReachable_from (t : Fin 9) (ht : t ≠ 0) : ¬ SupportReachable 0 t := by
  intro h
  cases h with
  | refl => exact ht rfl
  | step hedge _ => exact S1_no_supportEdge_from _ hedge

theorem S1_not_supportReachable_to (s : Fin 9) (hs : s ≠ 0) : ¬ SupportReachable s 0 := by
  intro h
  exact S1_not_supportReachable_from s hs (supportReachable_symm h)

private theorem supportEdge_of_adjCanon {s t : Fin 9} (h : Paper3.adjCanon s t = true) :
    Paper3.SupportEdge s t :=
  (Paper3.adjB_iff s t).mp (by rwa [Paper3.adjB_eq_adjCanon])

/-- Every sector in `{S2, …, S9}` reaches the hub `S6` (`5`) in the exact 10-edge graph. -/
theorem nonzero_reaches_S6 (s : Fin 9) (hs : s ≠ 0) : SupportReachable s 5 := by
  fin_cases s
  · exact absurd rfl hs
  · exact SupportReachable.step (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)
  · exact SupportReachable.step (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)
  · exact SupportReachable.step (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)
  · exact SupportReachable.step (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)
  · exact SupportReachable.refl 5
  · exact SupportReachable.step (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)
  · exact SupportReachable.step (k := 8) (supportEdge_of_adjCanon (by decide))
      (SupportReachable.step (k := 6) (supportEdge_of_adjCanon (by decide))
        (SupportReachable.step (k := 5) (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5)))
  · exact SupportReachable.step (k := 6) (supportEdge_of_adjCanon (by decide))
      (SupportReachable.step (k := 5) (supportEdge_of_adjCanon (by decide)) (SupportReachable.refl 5))

/-- Exact connected components of the 10-edge direct-support graph: `{S1}` and `{S2, …, S9}`. -/
theorem supportReachable_iff (s t : Fin 9) :
    SupportReachable s t ↔ s = t ∨ (s ≠ 0 ∧ t ≠ 0) := by
  constructor
  · intro h
    by_cases hst : s = t
    · exact Or.inl hst
    · right
      constructor
      · intro hs0; subst hs0; exact S1_not_supportReachable_from t (Ne.symm hst) h
      · intro ht0; subst ht0; exact S1_not_supportReachable_to s hst h
  · rintro (rfl | ⟨hs, ht⟩)
    · exact SupportReachable.refl _
    · exact supportReachable_trans (nonzero_reaches_S6 s hs)
        (supportReachable_symm (nonzero_reaches_S6 t ht))

/-- **Exact graph-theoretic characterization of the 12 audited pairs.**
Purely from `Paper3.exact_blockSupp_table` and `Paper2.exact_10_edge_direct_graph` (with no
numerical threshold), the 12 audited ordered pairs are precisely the ordered pairs with
overlapping physical-block support that are unreachable in the exact 10-edge support graph. -/
theorem auditedTwelvePairs_exact_graph_characterization (j i : Fin 9) :
    (j, i) ∈ auditedTwelvePairs ↔ OverlappingBlockSupport j i ∧ ¬ SupportReachable j i := by
  rw [auditedTwelvePairs_exact_S1_characterization, supportReachable_iff]
  constructor
  · rintro ⟨hne, h0, hov⟩
    refine ⟨hov, ?_⟩
    rintro (rfl | ⟨hj, hi⟩)
    · exact hne rfl
    · rcases h0 with rfl | rfl
      · exact hj rfl
      · exact hi rfl
  · rintro ⟨hov, hnr⟩
    have hne : j ≠ i := fun h => hnr (Or.inl h)
    have h0 : j = 0 ∨ i = 0 := by
      by_contra h
      push Not at h
      exact hnr (Or.inr h)
    exact ⟨hne, h0, hov⟩

/-! ### 5. Specializations to the 12 audited pairs -/

/-- **Depth-two factor-zero on the 12 audited pairs.** For every pair `(j, i)` in
`auditedTwelvePairs`, every intermediate sector `k`, and every generator pair `(g₁, g₂)`,
at least one projected factor vanishes identically. -/
theorem auditedTwelvePairs_depth2_factor_zero :
    ∀ p ∈ auditedTwelvePairs, ∀ (k : Fin 9) (g1 g2 : Fin 18),
      Paper2.Q k * rho g1 * Paper2.Q p.1 = 0 ∨ Paper2.Q p.2 * rho g2 * Paper2.Q k = 0 := by
  intro p hp k g1 g2
  have ⟨hne, h0, _⟩ := (auditedTwelvePairs_exact_S1_characterization p.1 p.2).mp hp
  rcases h0 with h1 | h2
  · rw [h1]
    exact S1_depth2_factor_zero_from p.2 (by rw [← h1]; exact hne.symm) k g1 g2
  · rw [h2]
    exact S1_depth2_factor_zero_to p.1 (by rw [← h2]; exact hne) k g1 g2

/-- **Depth-two product vanishing on the 12 audited pairs.** -/
theorem auditedTwelvePairs_depth2_product_zero :
    ∀ p ∈ auditedTwelvePairs, ∀ (k : Fin 9) (g1 g2 : Fin 18),
      Paper2.Q p.2 * rho g2 * Paper2.Q k * rho g1 * Paper2.Q p.1 = 0 := by
  intro p hp k g1 g2
  have ⟨hne, h0, _⟩ := (auditedTwelvePairs_exact_S1_characterization p.1 p.2).mp hp
  rcases h0 with h1 | h2
  · rw [h1]
    exact S1_depth2_product_zero_from p.2 (by rw [← h1]; exact hne.symm) k g1 g2
  · rw [h2]
    exact S1_depth2_product_zero_to p.1 (by rw [← h2]; exact hne) k g1 g2

/-- **Exact absence of nontrivial depth-two image--kernel annihilation on the 12 audited pairs.**
No depth-two route for any of the 12 pairs has both projected factors nonzero. -/
theorem auditedTwelvePairs_no_nontrivial_image_kernel :
    ¬ ∃ p ∈ auditedTwelvePairs, ∃ (k : Fin 9) (g1 g2 : Fin 18),
      Paper2.Q k * rho g1 * Paper2.Q p.1 ≠ 0 ∧ Paper2.Q p.2 * rho g2 * Paper2.Q k ≠ 0 := by
  rintro ⟨p, hp, k, g1, g2, h1, h2⟩
  rcases auditedTwelvePairs_depth2_factor_zero p hp k g1 g2 with hz | hz
  · exact h1 hz
  · exact h2 hz

/-- **All-finite-depth vanishing on the 12 audited pairs** (both depth 0 and every depth `d ≥ 1`). -/
theorem auditedTwelvePairs_all_depth_zero :
    ∀ p ∈ auditedTwelvePairs,
      Paper2.Q p.2 * Paper2.Q p.1 = 0 ∧
      ∀ (g0 : Fin 18) (steps : List (Fin 18 × Fin 9)),
        Paper3.routedComposition (Paper2.Q p.2) (Paper2.Q p.1) (rho g0)
          (steps.map fun q => (rho q.1, Paper2.Q q.2)) = 0 := by
  intro p hp
  have ⟨hne, h0, _⟩ := (auditedTwelvePairs_exact_S1_characterization p.1 p.2).mp hp
  refine ⟨Paper2.Q_mul_ne hne.symm, fun g0 steps => ?_⟩
  rcases h0 with h1 | h2
  · rw [h1]
    exact S1_all_depth_zero_from p.2 (by rw [← h1]; exact hne.symm) g0 steps
  · rw [h2]
    exact S1_all_depth_zero_to p.1 (by rw [← h2]; exact hne) g0 steps

/-! ### 6. Exact `81 = 26 + 12 + 43` partition of all ordered Rubik sector pairs -/

/-- Exact counts of the three disjoint classes of ordered Rubik sector pairs:
26 with disjoint physical-block support, 12 in `auditedTwelvePairs` (overlapping support,
`S1`-isolated), and 43 with overlapping support and graph distance `≤ 2` in the exact
10-edge direct-support graph. -/
theorem orderedPairs_partition_counts :
    let allPairs := (Finset.univ : Finset (Fin 9 × Fin 9))
    (allPairs.filter fun p => Paper3.disjointB p.1 p.2 = true).card = 26 ∧
    (allPairs.filter fun p => p ∈ auditedTwelvePairs).card = 12 ∧
    (allPairs.filter fun p =>
      overlapsB p.1 p.2 = true ∧
      (p.1 = p.2 ∨ Paper3.adjCanon p.1 p.2 = true ∨
        (List.finRange 9).any (fun k => Paper3.adjCanon p.1 k && Paper3.adjCanon k p.2) = true)).card = 43 := by
  decide +kernel

/-- **All 38 depth-2-null ordered Rubik pairs vanish identically at every finite depth**:
26 by disjoint physical-block support (Paper III Theorem 4.2 / Corollary 4.4) and 12 by exact
`S1` isolation (Paper XX v2.0). -/
theorem all_38_null_pairs_all_depth_zero (j i : Fin 9)
    (h : Paper3.DisjointBlockSupport Paper3.PiB (Paper2.Q j) (Paper2.Q i) ∨
         (j, i) ∈ auditedTwelvePairs) :
    Paper2.Q i * Paper2.Q j = 0 ∧
    ∀ (g0 : Fin 18) (steps : List (Fin 18 × Fin 9)),
      Paper3.routedComposition (Paper2.Q i) (Paper2.Q j) (rho g0)
        (steps.map fun q => (rho q.1, Paper2.Q q.2)) = 0 := by
  rcases h with hdisj | h12
  · have hne : i ≠ j := by
      intro heq; subst heq
      have hne0 : ∀ k : Fin 9, Paper3.disjointB k k = false := by decide +kernel
      have htrue : Paper3.disjointB i i = true := (Paper3.disjointB_iff i i).mpr hdisj
      rw [hne0 i] at htrue; cases htrue
    refine ⟨Paper2.Q_mul_ne hne, fun g0 steps => ?_⟩
    have hdisj_symm : Paper3.DisjointBlockSupport Paper3.PiB (Paper2.Q i) (Paper2.Q j) :=
      fun b => (hdisj b).symm
    exact Paper3.all_length_block_obstruction Paper3.PiB_blockDecomposition
      (Paper3.Q_blockPreserving i) (Paper3.Q_blockPreserving j)
      (Paper3.rho_blockPreserving g0)
      (fun s hs => by
        rcases List.mem_map.mp hs with ⟨p, _, rfl⟩
        exact ⟨Paper3.rho_blockPreserving p.1, Paper3.Q_blockPreserving p.2⟩)
      hdisj_symm
  · exact auditedTwelvePairs_all_depth_zero (j, i) h12

end Paper20
