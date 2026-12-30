import Paper27.Lossy.Defs
import Paper27.Lossy.SmallCerts
import Paper27.Lossy.GeneralBound

namespace Rime.Paper27.Lossy

/-! ### Bridge between Mass n and List Nat for finite certificate checking (n = 7, 8, 9) -/

theorem foldl_rankL_append (l₁ l₂ : List Nat) (acc : Nat) :
    (l₁ ++ l₂).foldl (fun a v => if v > 0 then a + 1 else a) acc =
      l₂.foldl (fun a v => if v > 0 then a + 1 else a)
        (l₁.foldl (fun a v => if v > 0 then a + 1 else a) acc) :=
  List.foldl_append

theorem foldl_rankL_shift (l : List Nat) (a b : Nat) :
    l.foldl (fun acc v => if v > 0 then acc + 1 else acc) (a + b) =
      a + l.foldl (fun acc v => if v > 0 then acc + 1 else acc) b := by
  induction l generalizing b with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    split
    · have : a + b + 1 = a + (b + 1) := by omega
      rw [this, ih]
    · exact ih b

theorem rankL_ofFn (n : Nat) (m : Mass n) : rankL (List.ofFn m) = rank n m := by
  have haux : ∀ k (hk : k ≤ n),
      ((List.range k).map fun i => if h : i < n then m ⟨i, h⟩ else 0).foldl
        (fun acc v => if v > 0 then acc + 1 else acc) 0 =
      finSumAux n (fun x => if m x > 0 then 1 else 0) k hk := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.map_append, List.foldl_append]
      rw [ih (Nat.le_of_succ_le hk)]
      simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, finSumAux]
      have hlt : k < n := hk
      simp only [hlt, ↓reduceDIte]
      by_cases hm : m ⟨k, hk⟩ > 0 <;> simp [hm]
  have hofFn : List.ofFn m = (List.range n).map (fun i => if h : i < n then m ⟨i, h⟩ else 0) := by
    apply List.ext_getElem
    · simp
    · intro i h1 h2
      simp only [List.getElem_ofFn, List.getElem_map, List.getElem_range]
      have hi : i < n := by simp at h1; exact h1
      simp [hi]
  unfold rankL rank finSum
  rw [hofFn, haux n (Nat.le_refl n)]

theorem stepPL_ofFn (n : Nat) (hn : n ≥ 1) (m : Mass n) :
    stepPL (List.ofFn m) = List.ofFn (stepMass n .p m) := by
  have hlen : (List.ofFn m).length = n := List.length_ofFn
  have hne : (List.ofFn m).reverse ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hlen] at this; omega
  unfold stepPL
  cases hrev : (List.ofFn m).reverse with
  | nil => exact absurd hrev hne
  | cons last revInit =>
    have hrev_eq : List.ofFn m = revInit.reverse ++ [last] := by
      have := congrArg List.reverse hrev
      simp at this; exact this
    have hlen_init : revInit.length = n - 1 := by
      have := congrArg List.length hrev
      simp [hlen] at this; omega
    apply List.ext_getElem
    · simp [hlen_init]; omega
    · intro i h1 h2
      simp only [List.getElem_ofFn]
      rw [stepMass_p]
      cases i with
      | zero =>
        simp only [List.getElem_cons_zero]
        have hlast : (List.ofFn m)[n - 1]'(by simp; omega) = last := by
          have : (revInit.reverse ++ [last])[n - 1]'(by simp [hlen_init]) = last := by
            rw [List.getElem_append_right (by simp [hlen_init])]
            simp [hlen_init]
          rw [← this]; simp [hrev_eq]
        rw [← hlast, List.getElem_ofFn]
        congr 1
      | succ j =>
        simp only [List.getElem_cons_succ]
        have hj : j < n := by simp at h2; omega
        have hj1 : j < n - 1 := by simp at h2; omega
        have hget : (List.ofFn m)[j]'(by simp; omega) = revInit.reverse[j]'(by simp [hlen_init]; omega) := by
          have : (revInit.reverse ++ [last])[j]'(by simp [hlen_init]; omega) =
              revInit.reverse[j]'(by simp [hlen_init]; omega) := by
            rw [List.getElem_append_left (by simp [hlen_init]; omega)]
          rw [← this]; simp [hrev_eq]
        rw [← hget, List.getElem_ofFn]
        congr 1

theorem stepDL_ofFn (n : Nat) (hn : n ≥ 4) (m : Mass n) :
    stepDL n (List.ofFn m) = List.ofFn (stepMass n .d m) := by
  have hgetD : ∀ k (hk : k < n), (List.ofFn m).getD k 0 = m ⟨k, hk⟩ := by
    intro k hk
    simp [List.getD, hk]
  apply List.ext_getElem
  · simp [stepDL]
  · intro i h1 h2
    simp only [stepDL, List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hi : i < n := by simp at h2; exact h2
    rw [stepMass_d n hn m ⟨i, hi⟩]
    rw [hgetD 0 (by omega), hgetD (n - 1) (by omega),
        hgetD (n - 2) (by omega), hgetD (n - 3) (by omega), hgetD i hi]
    by_cases h0 : i = 0
    · simp [h0]
    · by_cases h1' : i = n - 1
      · simp [h1']
      · by_cases h3 : i = n - 3
        · simp [h3]
        · by_cases h2' : i = n - 2
          · simp [h2']
          · simp [h0, h1', h3, h2']

/-- Generic soundness of a CertBST distance-potential certificate. -/
theorem cert_lower_bound (n L : Nat) (hn : n ≥ 4) (hL : L ≥ 2)
    (m₀ mt : Mass n) (cert : CertBST)
    (hm0 : cert.lookup (List.ofFn m₀) (L - 1) = 0)
    (hall : cert.All (certCheckNode n L (rank n m₀) (List.ofFn mt) cert) = true) :
    ∀ w : List Letter, IsStrictExit n m₀ mt w → L ≤ w.length := by
  have hstep_le : ∀ (m : Mass n) (ℓ : Letter),
      rank n m = rank n m₀ →
      rank n (stepMass n ℓ m) = rank n m₀ →
      cert.lookup (List.ofFn (stepMass n ℓ m)) (L - 1) ≤
        cert.lookup (List.ofFn m) (L - 1) + 1 := by
    intro m ℓ hrm hrstep
    by_cases hlt : cert.lookup (List.ofFn m) (L - 1) < L - 1
    · have hnode := CertBST.lookup_prop cert _ (List.ofFn m) (L - 1) hall hlt
      simp only [certCheckNode, Bool.and_eq_true] at hnode
      cases ℓ with
      | p =>
        have hp := hnode.1.2
        rw [stepPL_ofFn n (by omega) m, rankL_ofFn, hrstep] at hp
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hp
        exact hp
      | d =>
        have hd := hnode.2
        rw [stepDL_ofFn n hn m, rankL_ofFn, hrstep] at hd
        simp only [beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hd
        exact hd
    · -- lookup m ≥ L - 1, while lookup of any state is ≤ L - 1?
      -- Actually, if lookup (stepMass) < L - 1, then < L - 1 ≤ lookup m + 1;
      -- if lookup (stepMass) ≥ L - 1, wait: lookup can only return values < L - 1 or L - 1!
      have hbound : ∀ k, cert.lookup k (L - 1) ≤ L - 1 := by
        intro k
        by_cases hk : cert.lookup k (L - 1) < L - 1
        · omega
        · have hmax : ∀ (t : CertBST) (k : List Nat),
              t.All (certCheckNode n L (rank n m₀) (List.ofFn mt) cert) = true →
              t.lookup k (L - 1) ≤ L - 1 := by
            intro t
            induction t with
            | leaf => intro _ _; simp [CertBST.lookup]
            | node key val l r ihl ihr =>
              intro k' ht
              simp only [CertBST.All, Bool.and_eq_true] at ht
              simp only [CertBST.lookup]
              split
              · have hv := ht.1.1
                simp only [certCheckNode, Bool.and_eq_true, decide_eq_true_eq] at hv
                omega
              · split
                · exact ihl k' ht.1.2
                · exact ihr k' ht.2
          exact hmax cert k hall
      have h1 := hbound (List.ofFn (stepMass n ℓ m))
      omega
  have hrun_le : ∀ (w : List Letter) (m : Mass n),
      rank n m = rank n m₀ →
      RankPreserving n m w →
      cert.lookup (List.ofFn (runMass n w m)) (L - 1) ≤
        cert.lookup (List.ofFn m) (L - 1) + w.length := by
    intro w
    induction w with
    | nil => intro m _ _; simp [runMass]
    | cons ℓ w ih =>
      intro m hrm hrp
      rw [runMass_cons, List.length_cons]
      have hrm' : rank n (stepMass n ℓ m) = rank n m₀ := hrp.1.trans hrm
      have h1 := ih (stepMass n ℓ m) hrm' hrp.2
      have h2 := hstep_le m ℓ hrm hrm'
      omega
  intro w hw
  rcases strictExit_last_d hn hw with ⟨w_pre, hweq, hrp, hstep, h0, h1⟩
  by_cases hlen : L ≤ w.length
  · exact hlen
  · exfalso
    have hpre_lt : w_pre.length < L - 1 := by
      rw [hweq] at hlen; simp at hlen; omega
    have hlookup : cert.lookup (List.ofFn (runMass n w_pre m₀)) (L - 1) < L - 1 := by
      have h := hrun_le w_pre m₀ rfl hrp
      rw [hm0] at h; omega
    have hnode := CertBST.lookup_prop cert _ (List.ofFn (runMass n w_pre m₀)) (L - 1) hall hlookup
    simp only [certCheckNode, Bool.and_eq_true] at hnode
    have hd := hnode.2
    rw [stepDL_ofFn n hn, rankL_ofFn, hstep] at hd
    have hrank_mt : rank n mt ≠ rank n m₀ := by
      rcases hw with ⟨_, _, _, _, _, hrank⟩
      omega
    have hbeq : (rank n mt == rank n m₀) = false := beq_false_of_ne hrank_mt
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, bne_iff_ne, ne_eq] at hd
    exact hd trivial

/-! ### Concrete cases n = 7, n = 8, and n = 9 -/

def w1_7 : List Letter := [.p, .p, .p, .p, .p, .d, .p, .p, .p, .d]
def w2_7 : List Letter := [.d, .p, .d, .p, .p, .d, .p, .p, .p, .d]
def mt_7 : Mass 7 := runMass 7 w1_7 (carrierMass 7)

def w1_8 : List Letter := [.p, .p, .p, .p, .p, .p, .d, .p, .d, .p, .p, .p, .d]
def w2_8 : List Letter := [.p, .p, .p, .p, .p, .d, .p, .p, .p, .p, .p, .p, .d]
def mt_8 : Mass 8 := runMass 8 w1_8 (carrierMass 8)

/-- Helper to check RankPreserving decidably for concrete n. -/
def rankPreservingB (n : Nat) (m : Mass n) : List Letter → Bool
  | [] => true
  | ℓ :: w => (rank n (stepMass n ℓ m) == rank n m) && rankPreservingB n (stepMass n ℓ m) w

theorem rankPreserving_of_bool (n : Nat) (m : Mass n) (w : List Letter)
    (h : rankPreservingB n m w = true) : RankPreserving n m w := by
  induction w generalizing m with
  | nil => trivial
  | cons ℓ w ih =>
    simp only [rankPreservingB, Bool.and_eq_true, beq_iff_eq] at h
    exact ⟨h.1, ih (stepMass n ℓ m) h.2⟩

theorem mass_eq_of_ofFn_eq {n : Nat} {m₁ m₂ : Mass n}
    (h : List.ofFn m₁ = List.ofFn m₂) : m₁ = m₂ := by
  funext i
  have hget : (List.ofFn m₁)[i.val]'(by simp) = (List.ofFn m₂)[i.val]'(by simp) := by
    simp [h]
  simpa using hget

theorem case_n7 :
    IsShortestStrictExit 7 (carrierMass 7) mt_7 w1_7 ∧
    IsShortestStrictExit 7 (carrierMass 7) mt_7 w2_7 ∧
    w1_7.length = w2_7.length ∧
    (∃ s : Fin 7, packetAt 7 w1_7 ⟨0, by omega⟩ s ∧ ¬ packetAt 7 w2_7 ⟨0, by omega⟩ s) := by
  have hm0_eq : List.ofFn (carrierMass 7) = [2, 0, 2, 0, 1, 2, 0] := by decide
  have hmt_eq : List.ofFn mt_7 = [4, 0, 0, 2, 1, 0, 0] := by decide
  have hrank0 : rank 7 (carrierMass 7) = 4 := by decide
  have hlb : ∀ w', IsStrictExit 7 (carrierMass 7) mt_7 w' → 10 ≤ w'.length := by
    apply cert_lower_bound 7 10 (by omega) (by omega) (carrierMass 7) mt_7 cert7
    · rw [hm0_eq]; exact cert7_m0
    · rw [hrank0, hmt_eq]; exact cert7_all
  have hw1 : IsStrictExit 7 (carrierMass 7) mt_7 w1_7 := by
    refine ⟨[.p, .p, .p, .p, .p, .d, .p, .p, .p], .d, rfl, ?_, rfl, ?_⟩
    · exact rankPreserving_of_bool 7 _ _ (by decide)
    · decide
  have hw2 : IsStrictExit 7 (carrierMass 7) mt_7 w2_7 := by
    refine ⟨[.d, .p, .d, .p, .p, .d, .p, .p, .p], .d, rfl, ?_, ?_, ?_⟩
    · exact rankPreserving_of_bool 7 _ _ (by decide)
    · exact mass_eq_of_ofFn_eq (by decide)
    · decide
  refine ⟨⟨hw1, hlb⟩, ⟨hw2, hlb⟩, rfl, ⟨⟨0, by omega⟩, ?_, ?_⟩⟩
  · unfold packetAt; decide
  · unfold packetAt; decide

theorem case_n8 :
    IsShortestStrictExit 8 (carrierMass 8) mt_8 w1_8 ∧
    IsShortestStrictExit 8 (carrierMass 8) mt_8 w2_8 ∧
    w1_8.length = w2_8.length ∧
    (∃ s : Fin 8, packetAt 8 w2_8 ⟨0, by omega⟩ s ∧ ¬ packetAt 8 w1_8 ⟨0, by omega⟩ s) := by
  have hm0_eq : List.ofFn (carrierMass 8) = [2, 0, 2, 0, 2, 1, 1, 0] := by decide
  have hmt_eq : List.ofFn mt_8 = [3, 1, 0, 0, 2, 2, 0, 0] := by decide
  have hrank0 : rank 8 (carrierMass 8) = 5 := by decide
  have hlb : ∀ w', IsStrictExit 8 (carrierMass 8) mt_8 w' → 13 ≤ w'.length := by
    apply cert_lower_bound 8 13 (by omega) (by omega) (carrierMass 8) mt_8 cert8
    · rw [hm0_eq]; exact cert8_m0
    · rw [hrank0, hmt_eq]; exact cert8_all
  have hw1 : IsStrictExit 8 (carrierMass 8) mt_8 w1_8 := by
    refine ⟨[.p, .p, .p, .p, .p, .p, .d, .p, .d, .p, .p, .p], .d, rfl, ?_, rfl, ?_⟩
    · exact rankPreserving_of_bool 8 _ _ (by decide)
    · decide
  have hw2 : IsStrictExit 8 (carrierMass 8) mt_8 w2_8 := by
    refine ⟨[.p, .p, .p, .p, .p, .d, .p, .p, .p, .p, .p, .p], .d, rfl, ?_, ?_, ?_⟩
    · exact rankPreserving_of_bool 8 _ _ (by decide)
    · exact mass_eq_of_ofFn_eq (by decide)
    · decide
  refine ⟨⟨hw1, hlb⟩, ⟨hw2, hlb⟩, rfl, ⟨⟨0, by omega⟩, ?_, ?_⟩⟩
  · unfold packetAt; decide
  · unfold packetAt; decide

theorem case_n9 :
    IsShortestStrictExit 9 (carrierMass 9) (mtSpec 9) (w1Gen 9) ∧
    IsShortestStrictExit 9 (carrierMass 9) (mtSpec 9) (w2Gen 9) ∧
    (w1Gen 9).length = (w2Gen 9).length ∧
    (∃ s : Fin 9, packetAt 9 (w2Gen 9) ⟨0, by omega⟩ s ∧ ¬ packetAt 9 (w1Gen 9) ⟨0, by omega⟩ s) := by
  have hm0_eq : List.ofFn (carrierMass 9) = [2, 0, 2, 0, 2, 1, 1, 1, 0] := by decide
  have hmt_eq : List.ofFn (mtSpec 9) = [2, 0, 0, 2, 2, 0, 1, 2, 0] := by decide
  have hrank0 : rank 9 (carrierMass 9) = 6 := by decide
  have hlb : ∀ w', IsStrictExit 9 (carrierMass 9) (mtSpec 9) w' → 14 ≤ w'.length := by
    apply cert_lower_bound 9 14 (by omega) (by omega) (carrierMass 9) (mtSpec 9) cert9
    · rw [hm0_eq]; exact cert9_m0
    · rw [hrank0, hmt_eq]; exact cert9_all
  refine ⟨⟨w1Gen_isStrictExit 9 (by omega), by rw [w1Gen_length 9 (by omega)]; exact hlb⟩,
          ⟨w2Gen_isStrictExit 9 (by omega), by rw [w2Gen_length 9 (by omega)]; exact hlb⟩,
          by rw [w1Gen_length 9 (by omega), w2Gen_length 9 (by omega)],
          ⟨⟨1, by omega⟩, packet_separation_ge9 9 (by omega)⟩⟩

/-! ### Main Theorem: All-n ≥ 7 Lossy Endpoint Quotient Theorem -/

/-- For every n ≥ 7, in the single-defect circular automaton with defect d_n,
    there exist a mass endpoint mt and two tied endpoint-shortest strict exits w₁, w₂
    from the carrier mass state to mt that produce different fused packets at coordinate 0
    (and hence fuse different source-addressed parent packet pairs). -/
theorem lossy_endpoint_quotient_all_n (n : Nat) (hn : n ≥ 7) :
    ∃ (mt : Mass n) (w₁ w₂ : List Letter),
      IsShortestStrictExit n (carrierMass n) mt w₁ ∧
      IsShortestStrictExit n (carrierMass n) mt w₂ ∧
      w₁.length = w₂.length ∧
      (∃ s : Fin n, packetAt n w₁ ⟨0, by omega⟩ s ∧ ¬ packetAt n w₂ ⟨0, by omega⟩ s) := by
  by_cases h7 : n = 7
  · subst h7
    rcases case_n7 with ⟨h1, h2, hlen, hsep⟩
    exact ⟨mt_7, w1_7, w2_7, h1, h2, hlen, hsep⟩
  · by_cases h8 : n = 8
    · subst h8
      rcases case_n8 with ⟨h1, h2, hlen, hsep⟩
      exact ⟨mt_8, w2_8, w1_8, h2, h1, hlen.symm, hsep⟩
    · by_cases h9 : n = 9
      · subst h9
        rcases case_n9 with ⟨h1, h2, hlen, hsep⟩
        exact ⟨mtSpec 9, w2Gen 9, w1Gen 9, h2, h1, hlen.symm, hsep⟩
      · have h10 : n ≥ 10 := by omega
        exact ⟨mtSpec n, w2Gen n, w1Gen n,
          w2Gen_isShortestStrictExit n h10,
          w1Gen_isShortestStrictExit n h10,
          by rw [w2Gen_length n (by omega), w1Gen_length n (by omega)],
          ⟨⟨n - 8, by omega⟩, packet_separation_ge9 n (by omega)⟩⟩

/-- Corollary (Remark 4.3 non-factorization): For every n ≥ 7, the fused packet observable
    at coordinate 0 does not factor through the mass endpoint quotient on endpoint-shortest
    strict exits from the carrier state. -/
theorem lossy_endpoint_quotient_no_factorization (n : Nat) (hn : n ≥ 7) :
    ¬ ∃ F : Mass n → (Fin n → Prop),
      ∀ (mt : Mass n) (w : List Letter),
        IsShortestStrictExit n (carrierMass n) mt w →
        F mt = packetAt n w ⟨0, by omega⟩ := by
  intro ⟨F, hF⟩
  rcases lossy_endpoint_quotient_all_n n hn with ⟨mt, w₁, w₂, h1, h2, _, ⟨s, hs1, hs2⟩⟩
  have heq : packetAt n w₁ ⟨0, by omega⟩ = packetAt n w₂ ⟨0, by omega⟩ := by
    rw [← hF mt w₁ h1, ← hF mt w₂ h2]
  exact hs2 (heq ▸ hs1)
