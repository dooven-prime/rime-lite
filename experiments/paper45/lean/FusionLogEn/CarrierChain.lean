import FusionLogEn.AllRAt

/-! # Exact distance of every carrier-chain joint object

A **carrier chain** with first atom `a` and endpoint `e` is the joint object whose
complete ordered log is the all-R log with every atom shifted by `a`
(`({a},{a+1}), ({a,a+1},{a+2}), …`), and whose literal endpoint is the full packet
at site `e`. There are `n²` such objects; X* is the case `a = 1`, `e = n-1`.

We prove that its shortest-word distance is exactly
`(-a).val + (allRBody n).length + e.val`, attained by
`pWord ((-a).val) ++ allRAtWord n e`.
-/

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

namespace FusionLogEn

open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

variable {n : ℕ} [NeZero n]

/-- Atom relabelling `x ↦ x + a`. -/
def shiftBy (a : ZMod n) : ZMod n ↪ ZMod n := (Equiv.addRight a).toEmbedding

def carrierChainLog (a : ZMod n) : List (FusionRecord (ZMod n)) :=
  (allRLog n).map (mapRec (shiftBy a))

structure RealizesCarrierChain (a e : ZMod n) (word : List Letter) : Prop where
  log_eq : completeFusionLog (allRSelectedPair n) (singletonExecution n) word =
    carrierChainLog a
  endpoint_eq : (run (allRSelectedPair n) (singletonExecution n) word).placed =
    endpointAt e

theorem rotated_seed_eq_map_shift (F : Finset (ZMod n)) (k : ℕ) (a : ZMod n)
    (hk : (k : ZMod n) = -a) :
    (run F (singletonExecution n) (List.replicate k .p)).placed =
      mapPlaced (shiftBy a) (singletonExecution n).placed := by
  funext q
  rw [run_replicate_placed, hk]
  simp [mapPlaced, singletonExecution, shiftBy]

def carrierChainWord (a e : ZMod n) : List Letter :=
  pWord (-a).val ++ allRAtWord n e

theorem carrierChainWord_realizes (hn : 3 ≤ n) (a e : ZMod n) :
    RealizesCarrierChain (n := n) a e (carrierChainWord a e) := by
  have hk : (((-a).val : ℕ) : ZMod n) = -a := ZMod.natCast_zmod_val _
  have hrot := rotated_seed_eq_map_shift (allRSelectedPair n) (-a).val a hk
  have hW := allRAtWord_realizes (n := n) hn e
  constructor
  · rw [carrierChainWord, completeFusionLog_append, pWord_eq_replicate,
      completeFusionLog_pWord, List.nil_append]
    rw [completeFusionLog_map (shiftBy a) (allRSelectedPair n) (allRSelectedPair n) _ _ hrot,
      hW.log_eq]
    rfl
  · rw [carrierChainWord, run_append, pWord_eq_replicate,
      run_placed_map (shiftBy a) (allRSelectedPair n) (allRSelectedPair n) _ _ hrot,
      hW.endpoint_eq]
    funext q
    simp [mapPlaced, endpointAt, shiftBy]

theorem carrierChainWord_length (_hn : 3 ≤ n) (a e : ZMod n) :
    (carrierChainWord a e).length = (-a).val + (allRBody n).length + e.val := by
  simp [carrierChainWord, allRAtWord, pWord_length, List.length_append]
  omega

/-- Helper: `pWord` is additive. -/
theorem pWord_add (i j : ℕ) : pWord (i + j) = pWord i ++ pWord j := by
  induction j with
  | zero => simp [pWord]
  | succ j ih =>
      rw [Nat.add_succ, pWord, ih, pWord, List.append_assoc]

/-- Core reduction: a realizing word is `p^m ++ u` with `m ≡ -a` and `u` realizing
the all-R log at endpoint `e`. -/
theorem RealizesCarrierChain.decompose (hn : 3 ≤ n) {a e : ZMod n} {w : List Letter}
    (h : RealizesCarrierChain (n := n) a e w) :
    ∃ m u, w = List.replicate m .p ++ u ∧ ((m : ZMod n) = -a) ∧
      RealizesAllRAt (n := n) e u := by
  obtain ⟨m, rest, hw, hrest⟩ := leading_p_decomp w
  let F := allRSelectedPair n
  have hlog := h.log_eq
  rw [hw, completeFusionLog_append, completeFusionLog_pWord, List.nil_append] at hlog
  have hlen : (carrierChainLog a).length = n - 1 := by
    simp [carrierChainLog, allRLog, allRPostLog_length]; omega
  rcases hrest with rfl | ⟨r, rfl⟩
  · simp [completeFusionLog] at hlog
    rw [hlog] at hlen; simp at hlen; omega
  · have h0 := run_replicate_placed F m 0
    have h1 := run_replicate_placed F m 1
    have hhead := hlog
    simp only [completeFusionLog] at hhead
    rw [h0, h1] at hhead
    simp only [carrierChainLog, allRLog, List.map_cons, List.cons.injEq] at hhead
    obtain ⟨hrec, -⟩ := hhead
    simp only [mapRec, allRRegistration, FusionRecord.mk.injEq] at hrec
    obtain ⟨hl, -, -⟩ := hrec
    have hm : (m : ZMod n) = -a := by
      simp [shiftBy] at hl
      linear_combination -hl
    refine ⟨m, .d :: r, hw, hm, ?_⟩
    have hrot : (run F (singletonExecution n) (List.replicate m .p)).placed =
        mapPlaced (shiftBy a) (singletonExecution n).placed :=
      rotated_seed_eq_map_shift F m a hm
    constructor
    · rw [completeFusionLog_map (shiftBy a) F F _ _ hrot] at hlog
      exact List.map_injective_iff.mpr (mapRec_injective (shiftBy a)) hlog
    · have he := h.endpoint_eq
      rw [hw, run_append, run_placed_map (shiftBy a) F F _ _ hrot] at he
      apply mapPlaced_injective (shiftBy a)
      rw [he]
      funext q
      simp [mapPlaced, endpointAt, shiftBy]

theorem RealizesCarrierChain.length_lower_bound (hn : 3 ≤ n) {a e : ZMod n}
    {w : List Letter} (h : RealizesCarrierChain (n := n) a e w) :
    (-a).val + (allRBody n).length + e.val ≤ w.length := by
  obtain ⟨m, u, rfl, hm, hu⟩ := h.decompose hn
  have hu' := hu.length_lower_bound hn
  have hmge : (-a).val ≤ m := by
    rw [← hm, ZMod.val_natCast]; exact Nat.mod_le m n
  rw [List.length_append, List.length_replicate]
  omega

/-- Exact distance of every carrier-chain object: matching lower and upper bounds. -/
theorem carrier_chain_exact_distance (hn : 3 ≤ n) (a e : ZMod n) :
    (∀ w, RealizesCarrierChain (n := n) a e w →
      (-a).val + (allRBody n).length + e.val ≤ w.length) ∧
    ∃ w, RealizesCarrierChain (n := n) a e w ∧
      w.length = (-a).val + (allRBody n).length + e.val :=
  ⟨fun _ => RealizesCarrierChain.length_lower_bound hn,
    ⟨carrierChainWord a e, carrierChainWord_realizes hn a e, carrierChainWord_length hn a e⟩⟩

/-- Specialization: X* is the carrier chain with `a = 1`, `e = n-1`. -/
theorem far_as_carrier_chain (_hn : 3 ≤ n) :
    carrierChainLog (1 : ZMod n) = farLog n ∧
    endpointAt ((n - 1 : ℕ) : ZMod n) = allREndpoint := by
  constructor
  · simp [carrierChainLog, farLog, shiftBy, shift]
  · rfl

end FusionLogEn
