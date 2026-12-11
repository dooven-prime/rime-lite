import FusionLogEn.NearExtremalEncoding
import FusionLogEn.FullRankDistance
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List

/-! # Uniform counts of near-extremal joint objects -/

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR FusionLogReplay
open Finset RadiusArith

private instance : Finite Letter :=
  Finite.of_injective
    (fun letter : Letter => match letter with
      | .p => (0 : Fin 2)
      | .d => 1)
    (by
      intro left right h
      cases left <;> cases right <;> simp_all)

private abbrev DeficitCodes (D h : ℕ) := {c : List ℕ // c.length = D ∧ c.sum ≤ h}

/-- An extra coordinate absorbs the unspent deficit, producing a weak composition of `h`. -/
private noncomputable def padDeficitCode {D h : ℕ} (code : DeficitCodes D h) :
    (univ : Finset (Fin (D + 1))).finsuppAntidiag h := by
  let digits : Fin D → ℕ := fun i => code.val[i.val]'(by rw [code.property.1]; exact i.isLt)
  let padded : Fin (D + 1) → ℕ := Fin.snoc digits (h - code.val.sum)
  refine ⟨Finsupp.equivFunOnFinite.symm padded, mem_finsuppAntidiag.mpr ⟨?_, by simp⟩⟩
  have read_digits : List.ofFn digits = code.val := by
    apply List.ext_getElem
    · simp [code.property.1]
    · intro i hi hi'
      simp [digits]
  change (∑ i, (Finsupp.equivFunOnFinite.symm padded) i) = h
  simp only [Finsupp.equivFunOnFinite_symm_apply_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [padded, Fin.snoc_castSucc, Fin.snoc_last]
  rw [← List.sum_ofFn, read_digits]
  exact Nat.add_sub_of_le code.property.2

private theorem padDeficitCode_injective (D h : ℕ) :
    Function.Injective (@padDeficitCode D h) := by
  intro x y eq
  apply Subtype.ext
  apply List.ext_getElem (x.property.1.trans y.property.1.symm)
  intro i hi hi'
  let index : Fin D := ⟨i, x.property.1 ▸ hi⟩
  have digit := congrArg (fun code : (univ : Finset (Fin (D + 1))).finsuppAntidiag h =>
    code.val index.castSucc) eq
  simpa only [padDeficitCode, Finsupp.equivFunOnFinite_symm_apply_apply, Fin.snoc_castSucc]
    using digit

variable {n : ℕ} [NeZero n]

/-- The complete ordered fusion log and literal endpoint of an actual word. -/
def jointObjectOf (F : Finset (ZMod n)) (word : List Letter) :
    List (FusionRecord (ZMod n)) × Placement n (Finset (ZMod n)) :=
  (completeFusionLog F (singletonExecution n) word, (run F (singletonExecution n) word).placed)

private theorem jointObjectOf_eq_iff (F : Finset (ZMod n)) (u v : List Letter) :
    jointObjectOf F u = jointObjectOf F v ↔ SameJointObject F u v :=
  ⟨fun eq => ⟨congrArg Prod.fst eq, congrArg Prod.snd eq⟩, fun same => Prod.ext same.1 same.2⟩

/-- Reachable joint objects whose minimum length is at least `R n - k`. -/
def nearExtremalJointObjects (F : Finset (ZMod n)) (k : ℕ) :
    Set (List (FusionRecord (ZMod n)) × Placement n (Finset (ZMod n))) :=
  jointObjectOf F '' {w | ∀ v, SameJointObject F v w → R n - k ≤ v.length}

/-- The near-extremal joint objects at a single terminal rank. -/
def nearExtremalRankObjects (F : Finset (ZMod n)) (k s : ℕ) :
    Set (List (FusionRecord (ZMod n)) × Placement n (Finset (ZMod n))) :=
  {x ∈ nearExtremalJointObjects F k | packetRank x.2 = s}

/-- Near-extremal objects at full rank. -/
def nearExtremalFullRankObjects (F : Finset (ZMod n)) (k : ℕ) :
    Set (List (FusionRecord (ZMod n)) × Placement n (Finset (ZMod n))) :=
  {x ∈ nearExtremalJointObjects F k | packetRank x.2 = n}

/-- Near-extremal objects at a non-full rank. -/
def nearExtremalNonFullRankObjects (F : Finset (ZMod n)) (k s : ℕ) :
    Set (List (FusionRecord (ZMod n)) × Placement n (Finset (ZMod n))) :=
  {x ∈ nearExtremalRankObjects F k s | packetRank x.2 < n}

theorem nearExtremalJointObjects_finite (hn : 3 ≤ n) (F : Finset (ZMod n)) (k : ℕ) :
    (nearExtremalJointObjects F k).Finite := by
  apply ((List.finite_length_le Letter (R n)).image (jointObjectOf F)).subset
  rintro x ⟨word, _, rfl⟩
  obtain ⟨representative, log, placed, length⟩ := joint_representative_le_R hn F word
  exact ⟨representative, length, (jointObjectOf_eq_iff F _ _).mpr ⟨log, placed⟩⟩

/-- At a fixed non-full rank, deficit codes bound the number of joint objects.
The representative and its code come from the same chronological witness. -/
theorem near_extremal_rank_ncard_bound (hn : 3 ≤ n) (F : Finset (ZMod n)) (k s : ℕ)
    (hs : 1 ≤ s) (hsn : s < n) :
    let h := k + 1 - s * (s + 1) / 2
    let L := nearExtremalPrefixLength (n - s) h
    (nearExtremalRankObjects F k s).ncard ≤ (h + L + 2 * s - 1).choose h := by
  classical
  let h := k + 1 - s * (s + 1) / 2
  let L := nearExtremalPrefixLength (n - s) h
  let D := L + (2 * (s - 1) + 1)
  change (nearExtremalRankObjects F k s).ncard ≤ (h + L + 2 * s - 1).choose h
  have hL : 0 < L := by
    dsimp [L, nearExtremalPrefixLength]
    omega
  have witnesses (x : nearExtremalRankObjects F k s) :
      ∃ (ms : List (IntervalMerge n)) (σ : FlowFinishSchedule n),
        LayoutChain F (singletonExecution n) 0 ms ∧
        ms.length = n - s ∧ FlowFinishBudget n s σ ∧
        (∀ i (hi : i < ms.length), ms[i].kU + ms[i].kV ≤ i + 2) ∧
        jointObjectOf F (layoutChainWord 0 ms ++ σ.word) = x.val ∧
        (∀ ride ∈ σ.rides, ride.f ≤ n - s) ∧
        (∀ i (hi : i < ms.length), L ≤ i → ms[i].kU = i + 1) ∧
        (canonicalDeficitCode ms σ s L).sum ≤ h := by
    obtain ⟨⟨word, lower, endpoint⟩, rank⟩ := x.property
    have hrank : packetRank (run F (singletonExecution n) word).placed = s :=
      (congrArg (fun obj => packetRank obj.2) endpoint).trans rank
    obtain ⟨ms, σ, chain, size, budget, mergeBound, same, cap, sat, sum⟩ :=
      near_extremal_canonical_encoding_witness hn F word k s hs hsn hrank lower
    exact ⟨ms, σ, chain, size, budget, mergeBound,
      ((jointObjectOf_eq_iff F _ _).mpr same).trans endpoint, cap, sat, sum⟩
  choose merges schedules chain size budget mergeBound object cap saturated sum using witnesses
  let encode (x : nearExtremalRankObjects F k s) : DeficitCodes D h :=
    ⟨canonicalDeficitCode (merges x) (schedules x) s L,
      canonicalDeficitCode_length _ _ (budget x), sum x⟩
  have injective : Function.Injective encode := by
    intro x y codes
    apply Subtype.ext
    have sameWord := canonical_word_eq_of_deficitCode_eq hn F (chain x) (chain y)
      ((size x).trans (size y).symm) hL (mergeBound x) (mergeBound y)
      (saturated x) (saturated y) (budget x) (budget y) (cap x) (cap y)
      (congrArg Subtype.val codes)
    exact (object x).symm.trans ((congrArg (jointObjectOf F) sameWord).trans (object y))
  calc
    (nearExtremalRankObjects F k s).ncard = Nat.card (nearExtremalRankObjects F k s) := rfl
    _ ≤ Nat.card ((univ : Finset (Fin (D + 1))).finsuppAntidiag h) :=
      Nat.card_le_card_of_injective (padDeficitCode ∘ encode)
        ((padDeficitCode_injective D h).comp injective)
    _ = (h + L + 2 * s - 1).choose h := by
      rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_finsuppAntidiag_nat_eq_choose,
        card_univ, Fintype.card_fin]
      rw [show D + 1 + h - 1 = h + L + 2 * s - 1 by dsimp [D]; omega]

/-- The rank-wise code bound retains the quadratic decay in the rank. -/
theorem near_extremal_rank_ncard_weighted_pow_bound (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (k s : ℕ) (hs : 1 ≤ s) (hsn : s < n) :
    (nearExtremalRankObjects F k s).ncard * 2 ^ (s * (s - 1)) ≤ 4 ^ (k + 1) := by
  by_cases hempty : nearExtremalRankObjects F k s = ∅
  · simp [hempty]
  · have hnonempty : (nearExtremalRankObjects F k s).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    let h := k + 1 - s * (s + 1) / 2
    let L := nearExtremalPrefixLength (n - s) h
    have exactBound := near_extremal_rank_ncard_bound hn F k s hs hsn
    have htri : s * (s + 1) / 2 ≤ k + 1 := by
      obtain ⟨x, hx⟩ := hnonempty
      rcases hx with ⟨hxnear, hxs⟩
      rcases hxnear with ⟨word, lower, endpoint⟩
      have hrank : packetRank (run F (singletonExecution n) word).placed = s := by
        exact (congrArg (fun obj => packetRank obj.2) endpoint).trans hxs
      simpa [hrank] using rank_triangular_bound_of_joint_deficit hn F word k lower
    have hsum : h + s ≤ k + 1 := by
      have hsle : s ≤ s * (s + 1) / 2 := by
        rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
        nlinarith
      dsimp [h]
      omega
    have hL : L ≤ h + 1 := by
      dsimp [L, nearExtremalPrefixLength]
      omega
    have htriExact : 2 * (s * (s + 1) / 2) = s * (s + 1) := by
      have hdvd : 2 ∣ s * (s + 1) := (Nat.even_mul_succ_self s).two_dvd
      rcases hdvd with ⟨t, ht⟩
      rw [ht, Nat.mul_div_cancel_left t (by decide : 0 < 2)]
    have hadd : h + s * (s + 1) / 2 = k + 1 := by
      dsimp [h]
      exact Nat.sub_add_cancel htri
    have hpred : s * (s - 1) + s = s * s := by
      calc
        s * (s - 1) + s = s * (s - 1) + s * 1 := by simp
        _ = s * ((s - 1) + 1) := by rw [Nat.mul_add]
        _ = s * s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    have hquadratic : 2 * s + s * (s - 1) = s * (s + 1) := by
      nlinarith [hpred]
    have hexponent : h + L + 2 * s - 1 + s * (s - 1) ≤ 2 * (k + 1) := by
      calc
        h + L + 2 * s - 1 + s * (s - 1) ≤ 2 * h + 2 * s + s * (s - 1) := by omega
        _ = 2 * (h + s * (s + 1) / 2) := by
          rw [Nat.mul_add, htriExact]
          nlinarith [hquadratic]
        _ = 2 * (k + 1) := by rw [hadd]
    calc
      (nearExtremalRankObjects F k s).ncard * 2 ^ (s * (s - 1)) ≤
          (h + L + 2 * s - 1).choose h * 2 ^ (s * (s - 1)) :=
        Nat.mul_le_mul_right _ exactBound
      _ ≤ 2 ^ (h + L + 2 * s - 1) * 2 ^ (s * (s - 1)) :=
        Nat.mul_le_mul_right _ (Nat.choose_le_two_pow _ _)
      _ = 2 ^ (h + L + 2 * s - 1 + s * (s - 1)) := by rw [pow_add]
      _ ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by omega) hexponent
      _ = 4 ^ (k + 1) := by rw [pow_mul]; norm_num

/-- The weighted estimate also gives the uniform per-rank bound `4^(k+1)`. -/
theorem near_extremal_rank_ncard_pow_bound (hn : 3 ≤ n) (F : Finset (ZMod n))
    (k s : ℕ) (hs : 1 ≤ s) (hsn : s < n) :
    (nearExtremalRankObjects F k s).ncard ≤ 4 ^ (k + 1) :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans
    (near_extremal_rank_ncard_weighted_pow_bound hn F k s hs hsn)

private def fullRankPhaseObject (F : Finset (ZMod n)) (phase : Fin n) :=
  jointObjectOf F (pWord phase.val)

private theorem nearExtremalFullRankObjects_subset_phaseRange (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (k : ℕ) :
    nearExtremalFullRankObjects F k ⊆ Set.range (fullRankPhaseObject F) := by
  intro x hx
  rcases hx.1 with ⟨word, lower, rfl⟩
  have rank : packetRank (run F (singletonExecution n) word).placed = n := hx.2
  obtain ⟨representative, same, length⟩ :=
    (fullRank_joint_distance_exact hn F word rank).1
  have representativeRank :
      packetRank (run F (singletonExecution n) representative).placed = n :=
    (congrArg packetRank same.2).trans rank
  have representativeForm := fullRank_word_eq_pWord hn F representative representativeRank
  have representativeEq : representative = pWord (word.length % n) := by
    rw [representativeForm, length]
  have same' : SameJointObject F (pWord (word.length % n)) word := by
    rw [← representativeEq]
    exact same
  refine ⟨⟨word.length % n, Nat.mod_lt _ (by omega)⟩, ?_⟩
  exact (jointObjectOf_eq_iff F _ _).mpr same'

theorem near_extremal_full_rank_ncard_bound (hn : 3 ≤ n) (F : Finset (ZMod n))
    (k : ℕ) :
    (nearExtremalFullRankObjects F k).ncard ≤ k + 1 := by
  classical
  by_cases hempty : nearExtremalFullRankObjects F k = ∅
  · simp [hempty]
  · have hnonempty : (nearExtremalFullRankObjects F k).Nonempty :=
      Set.nonempty_iff_ne_empty.mpr hempty
    have hsubset := nearExtremalFullRankObjects_subset_phaseRange hn F k
    have hrange : (Set.range (fullRankPhaseObject F)).ncard ≤ n := by
      have rangeEq : Set.range (fullRankPhaseObject F) =
          fullRankPhaseObject F '' (Set.univ : Set (Fin n)) := by
        ext y
        constructor
        · rintro ⟨phase, rfl⟩
          exact ⟨phase, Set.mem_univ _, rfl⟩
        · rintro ⟨phase, _, rfl⟩
          exact ⟨phase, rfl⟩
      rw [rangeEq]
      calc
        (fullRankPhaseObject F '' (Set.univ : Set (Fin n))).ncard ≤
            (Set.univ : Set (Fin n)).ncard := Set.ncard_image_le
        _ = n := by simp
    have hcard : (nearExtremalFullRankObjects F k).ncard ≤ n :=
      (Set.ncard_le_ncard hsubset (Set.finite_range _)).trans hrange
    have hnk : n ≤ k + 1 := by
      obtain ⟨x, hx⟩ := hnonempty
      rcases hx.1 with ⟨word, lower, rfl⟩
      obtain ⟨representative, same, length⟩ :=
        (fullRank_joint_distance_exact hn F word hx.2).1
      have hlower := lower representative same
      have hR : 2 * n - 2 ≤ R n := by
        unfold R
        apply (Nat.le_div_iff_mul_le (by omega : 0 < 2)).2
        have hn4 : 4 ≤ 3 * n := by omega
        have hleft : 2 * n - 2 + 2 = 2 * n := Nat.sub_add_cancel (by omega)
        have hright : 3 * n - 4 + 4 = 3 * n := Nat.sub_add_cancel hn4
        nlinarith
      have hphase : representative.length ≤ n - 1 := by
        rw [length]
        have := Nat.mod_lt word.length (by omega : 0 < n)
        omega
      omega
    omega

private theorem nearExtremalNonFullRankObjects_finite (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (k s : ℕ) :
    (nearExtremalNonFullRankObjects F k s).Finite := by
  exact (nearExtremalJointObjects_finite hn F k).subset (by
    intro x hx
    exact hx.1.1)

private theorem near_extremal_nonfull_rank_ncard_geometric (hn : 3 ≤ n)
    (F : Finset (ZMod n)) (k i : ℕ) (hi : i ≤ k) :
    (nearExtremalNonFullRankObjects F k (i + 1)).ncard ≤ 4 ^ (k + 1 - i) := by
  by_cases hsn : i + 1 < n
  · have hfinite : (nearExtremalRankObjects F k (i + 1)).Finite :=
      (nearExtremalJointObjects_finite hn F k).subset (fun _ hx => hx.1)
    have hsub : (nearExtremalNonFullRankObjects F k (i + 1)).ncard ≤
        (nearExtremalRankObjects F k (i + 1)).ncard :=
      Set.ncard_le_ncard (fun _ hx => hx.1) hfinite
    have hexp : 2 * i ≤ (i + 1) * (i + 1 - 1) := by
      cases i <;> simp
    refine hsub.trans (Nat.le_of_mul_le_mul_right ?_ (by positivity : 0 < 4 ^ i))
    calc
      (nearExtremalRankObjects F k (i + 1)).ncard * 4 ^ i ≤
          (nearExtremalRankObjects F k (i + 1)).ncard * 2 ^ ((i + 1) * (i + 1 - 1)) := by
        apply Nat.mul_le_mul_left
        have h := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hexp
        simpa [pow_mul] using h
      _ ≤ 4 ^ (k + 1) := near_extremal_rank_ncard_weighted_pow_bound hn F k _ (by omega) hsn
      _ = 4 ^ (k + 1 - i) * 4 ^ i := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  · have hempty : nearExtremalNonFullRankObjects F k (i + 1) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨_, hrank⟩, hlt⟩
      exact hsn (hrank ▸ hlt)
    simp [hempty]

private theorem near_extremal_joint_ncard_le_rank_sum (hn : 3 ≤ n) (F : Finset (ZMod n))
    (k : ℕ) :
    (nearExtremalJointObjects F k).ncard ≤
      (k + 1) + ∑ i ∈ range (k + 1), (nearExtremalNonFullRankObjects F k (i + 1)).ncard := by
  classical
  let ranks := range (k + 1)
  let nonfull := {x ∈ nearExtremalJointObjects F k | packetRank x.2 < n}
  let layer := fun i => nearExtremalNonFullRankObjects F k (i + 1)
  have hfull : (nearExtremalFullRankObjects F k).ncard ≤ k + 1 :=
    near_extremal_full_rank_ncard_bound hn F k
  have hnonfull_cover : nonfull ⊆ ⋃ s ∈ ranks, layer s := by
    intro x hx
    rcases hx with ⟨hxnear, hxnonfull⟩
    have hxnear' := hxnear
    rcases hxnear with ⟨word, lower, endpoint⟩
    let s := packetRank x.2
    have ordered := run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered
    have hrankPos : 1 ≤ packetRank (run F (singletonExecution n) word).placed := by
      change 1 ≤ (packetSet (run F (singletonExecution n) word).placed).card
      rw [packetSet_eq_placedBlocks _ ordered]
      exact sourceOrdered_blocks_card_pos _ ordered
    have htri := rank_triangular_bound_of_joint_deficit hn F word k lower
    have hrank : packetRank (run F (singletonExecution n) word).placed = s := by
      exact (congrArg (fun obj => packetRank obj.2) endpoint).trans rfl
    have hsPos : 1 ≤ s := by simpa [hrank] using hrankPos
    have hsTri : s ≤ s * (s + 1) / 2 := by
      rw [Nat.le_div_iff_mul_le (by omega : 0 < 2)]
      nlinarith
    have hsUpper : s ≤ k + 1 := by
      have htri' : s * (s + 1) / 2 ≤ k + 1 := by simpa [hrank] using htri
      exact le_trans hsTri htri'
    have hsRanks : s - 1 ∈ ranks := mem_range.mpr (by omega)
    have hxlayer : x ∈ layer (s - 1) := by
      change x ∈ nearExtremalNonFullRankObjects F k (s - 1 + 1)
      rw [Nat.sub_add_cancel hsPos]
      exact ⟨⟨hxnear', rfl⟩, hxnonfull⟩
    exact Set.mem_iUnion.mpr ⟨s - 1, Set.mem_iUnion.mpr ⟨hsRanks, hxlayer⟩⟩
  have hunionFinite : (⋃ s ∈ ranks, layer s).Finite := by
    apply ranks.finite_toSet.biUnion
    intro i _
    exact nearExtremalNonFullRankObjects_finite hn F k (i + 1)
  have hnonfull : nonfull.ncard ≤ ∑ i ∈ ranks, (layer i).ncard :=
    (Set.ncard_le_ncard hnonfull_cover hunionFinite).trans (ranks.set_ncard_biUnion_le layer)
  have split : nearExtremalJointObjects F k =
      nearExtremalFullRankObjects F k ∪ nonfull := by
    ext x
    constructor
    · intro hx
      have hxle : packetRank x.2 ≤ n := by
        rcases hx with ⟨word, _, endpoint⟩
        rw [← (congrArg (fun obj => packetRank obj.2) endpoint)]
        exact packetRank_le_sites _ (sourceOrdered_uniquePackets _
          (run_ordered F (singletonExecution n) word (by omega) singletonExecution_ordered))
      by_cases heq : packetRank x.2 = n
      · exact Or.inl ⟨hx, heq⟩
      · exact Or.inr ⟨hx, lt_of_le_of_ne hxle heq⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩)
      · exact hx
      · exact hx
  rw [split]
  calc
    (nearExtremalFullRankObjects F k ∪ nonfull).ncard ≤
        (nearExtremalFullRankObjects F k).ncard + nonfull.ncard := Set.ncard_union_le _ _
    _ ≤ (k + 1) + ∑ i ∈ ranks, (layer i).ncard := Nat.add_le_add hfull hnonfull

/-- A uniform code-space bound using a constant allowance per rank. -/
theorem near_extremal_joint_ncard_uniform_bound (hn : 3 ≤ n) (F : Finset (ZMod n))
    (k : ℕ) :
    (nearExtremalJointObjects F k).ncard ≤ (k + 1) + (k + 1) * 4 ^ (k + 1) := by
  refine (near_extremal_joint_ncard_le_rank_sum hn F k).trans (Nat.add_le_add_left ?_ _)
  calc
    (∑ i ∈ range (k + 1), (nearExtremalNonFullRankObjects F k (i + 1)).ncard) ≤
        ∑ _i ∈ range (k + 1), 4 ^ (k + 1) := by
      apply sum_le_sum
      intro i hi
      exact (near_extremal_nonfull_rank_ncard_geometric hn F k i
        (Nat.le_of_lt_succ (mem_range.mp hi))).trans
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
    _ = (k + 1) * 4 ^ (k + 1) := by simp

private theorem geometric_rank_sum (m : ℕ) :
    3 * (∑ i ∈ range m, (4 : ℕ) ^ (i + 1)) + 4 = 4 ^ (m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [sum_range_succ, Nat.mul_add, Nat.add_right_comm, ih, pow_succ 4 (m + 1)]
      omega

/-- The rank-weighted estimate summed over all possible ranks (without division). -/
theorem near_extremal_joint_ncard_geometric_bound (hn : 3 ≤ n) (F : Finset (ZMod n))
    (k : ℕ) :
    3 * (nearExtremalJointObjects F k).ncard + 4 ≤ 3 * (k + 1) + 4 ^ (k + 2) := by
  have h := near_extremal_joint_ncard_le_rank_sum hn F k
  have hsum : (∑ i ∈ range (k + 1), (nearExtremalNonFullRankObjects F k (i + 1)).ncard) ≤
      ∑ i ∈ range (k + 1), (4 : ℕ) ^ (i + 1) := by
    rw [← sum_range_reflect (fun i => (4 : ℕ) ^ (i + 1)) (k + 1)]
    apply sum_le_sum
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
    simpa only [show k + 1 - 1 - i + 1 = k + 1 - i by omega] using
      near_extremal_nonfull_rank_ncard_geometric hn F k i hi'
  have hgeom : 3 * (∑ i ∈ range (k + 1), (4 : ℕ) ^ (i + 1)) + 4 = 4 ^ (k + 2) :=
    geometric_rank_sum (k + 1)
  calc
    3 * (nearExtremalJointObjects F k).ncard + 4 ≤
        3 * ((k + 1) + ∑ i ∈ range (k + 1), (4 : ℕ) ^ (i + 1)) + 4 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left 3 (h.trans (Nat.add_le_add_left hsum _))) 4
    _ = 3 * (k + 1) + 4 ^ (k + 2) := by rw [Nat.mul_add, Nat.add_assoc, hgeom]

end FusionLogEn
