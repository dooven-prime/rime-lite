import Paper27.N6.Checker

/-!
# Paper27.N6.Neg — Negative certificates and full soundness proofs (Soundness Gap #1)

Proves:
- `checkTable_exit_edge`: every binary strict exit from `tb.src` hits an edge in `exitEdges d tb tb.tree`
  with label `lb ≤ w.length`.
- `checkTableExact_exit_realizable`: every edge `(e, lb) ∈ exitEdges d tb tb.tree` is realized by an
  actual binary strict exit of length `lb`, so `minExitLen` equals the exact endpoint-shortest length.
- `checkBase_neg_sound`: `isNegCert c = true ∧ checkBase fuel d m c = true → ¬ InBase d m`.
- `checkNoTypeI_sound`: `checkNoTypeI fuel d cp tb subs = true → ∀ mc, TypeI d cp mc → ¬ InBase d (endOf d cp mc)`.
-/

namespace Rime.Paper27.N6.Cert

inductive BST where
  | leaf
  | node (key : Nat) (val : Nat) (l r : BST)

def encM (m : M) : Nat :=
  m.getD 0 0 + 8 * (m.getD 1 0 + 8 * (m.getD 2 0 + 8 * (m.getD 3 0 + 8 * (m.getD 4 0 + 8 * m.getD 5 0))))

def BST.lookup (t : BST) (k : Nat) : Option Nat :=
  match t with
  | .leaf => none
  | .node key val l r =>
    if k == key then some val else if k < key then l.lookup k else r.lookup k

def BST.all (P : Nat → Nat → Bool) : BST → Bool
  | .leaf => true
  | .node k v l r => P k v && l.all P && r.all P

def BST.size : BST → Nat
  | .leaf => 0
  | .node _ _ l r => 1 + l.size + r.size

def BST.toList : BST → List (Nat × Nat)
  | .leaf => []
  | .node k v l r => l.toList ++ [(k, v)] ++ r.toList

/-- Decode base-8 key to a 6-element mass list. -/
def decM (k : Nat) : M :=
  [k % 8, k / 8 % 8, k / 64 % 8, k / 512 % 8, k / 4096 % 8, k / 32768 % 8]

theorem decM_encM (m : M) (h : m.length = 6) (hb : ∀ x ∈ m, x < 8) : decM (encM m) = m := by
  match m, h with
  | [a, b, c, d, e, f], _ =>
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hb
    obtain ⟨ha, hb', hc, hd, he, hf⟩ := hb
    simp only [decM, encM]
    simp
    omega

/-- A plateau distance table for source `src`. -/
structure PTable where
  src : M
  tree : BST

def succList (d : M) (u : M) : List M := [push d 0 u, push d 1 u]

/-- Local check at a listed state `u` with label `v`. -/
def tableNodeOK (d : M) (r0 : Nat) (t : BST) (u : M) (v : Nat) : Bool :=
  (succList d u).all fun w =>
    if rank w == r0 then
      match t.lookup (encM w) with
      | some vw => vw ≤ v + 1
      | none => false
    else true

def checkTable (d : M) (tb : PTable) : Bool :=
  tb.tree.lookup (encM tb.src) == some 0 &&
  tb.tree.all (fun k v => tableNodeOK d (rank tb.src) tb.tree (decM k) v)

/-- Exactness check: every listed node has rank `r0`; label 0 occurs only at `src`;
every positive-label node has a listed predecessor with label `v - 1`. -/
def realizedB (d : M) (src : M) (r0 : Nat) (t : BST) : Bool :=
  t.all fun k v =>
    rank (decM k) == r0 &&
    ((v == 0 && decM k == src) ||
     (t.toList.any fun (k', v') =>
       v' + 1 == v && (succList d (decM k')).any fun w => w == decM k))

def checkTableExact (d : M) (tb : PTable) : Bool :=
  checkTable d tb && realizedB d tb.src (rank tb.src) tb.tree

def exitEdges (d : M) (tb : PTable) : BST → List (M × Nat)
  | .leaf => []
  | .node k v l r =>
    let u := decM k
    let here := (succList d u).filterMap fun w => if rank w < rank tb.src then some (w, v + 1) else none
    here ++ exitEdges d tb l ++ exitEdges d tb r

/-- Minimum strict-exit length from `tb.src` to endpoint `e` among listed exit edges. -/
def minExitLen (d : M) (tb : PTable) (e : M) : Option Nat :=
  (exitEdges d tb tb.tree).foldl (fun acc (e', lb) =>
    if e' == e then some (match acc with | some a => min a lb | none => lb) else acc) none

/-! ### Base-membership certificates -/

inductive BaseCert where
  | pos (tail : List Macro)
  /-- rank 2 not in `P_2`. -/
  | neg2 (tb : PTable)
  /-- rank 3 not in `P_3`; `subs` certifies the rank-2 endpoints, `mids` holds tables of the
  rank-2 intermediates for the Type-II exclusion. -/
  | neg3 (tb : PTable) (subs : List (M × BaseCert)) (mids : List PTable)

def lookupCert : List (M × BaseCert) → M → Option BaseCert
  | [], _ => none
  | (k, c) :: rest, m => if k == m then some c else lookupCert rest m

def lookupTable : List PTable → M → Option PTable
  | [], _ => none
  | tb :: rest, m => if tb.src == m then some tb else lookupTable rest m

def surplusUB (src e : M) (lb : Nat) : Int := tau e - tau src - (lb : Int)

def isNegCert : BaseCert → Bool
  | .pos _ => false
  | _ => true

def checkBase : Nat → M → M → BaseCert → Bool
  | 0, _, _, _ => false
  | _ + 1, d, m, .pos tail => checkTail d m tail
  | _ + 1, d, m, .neg2 tb =>
    rank m == 2 && tb.src == m && checkTable d tb &&
    (exitEdges d tb tb.tree).all fun (e, lb) => decide (surplusUB m e lb < 0)
  | fuel + 1, d, m, .neg3 tb subs mids =>
    rank m == 3 && tb.src == m && checkTable d tb && checkTableExact d tb &&
    (exitEdges d tb tb.tree).all (fun (e, lb) =>
      decide (surplusUB m e lb < 0) ||
      (rank e == 2 && match lookupCert subs e with
        | some c => isNegCert c && checkBase fuel d e c
        | none => false)) &&
    (exitEdges d tb tb.tree).all (fun (i, _) =>
      match minExitLen d tb i with
      | none => false
      | some L1 =>
        decide (surplus m i L1 ≥ 0) ||
        match lookupTable mids i with
        | none => false
        | some ti =>
          ti.src == i && checkTable d ti &&
          (exitEdges d ti ti.tree).all fun (e, lb2) =>
            rank e != 1 || decide (surplusUB i e lb2 < - surplus m i L1))

/-- No legal Type-I descent from `cp` into `P_≤3`: `subs` supplies negative base certificates
for endpoints whose surplus upper bound is nonnegative. -/
def checkNoTypeI (fuel : Nat) (d cp : M) (tb : PTable) (subs : List (M × BaseCert)) : Bool :=
  rank cp == 4 && tb.src == cp && checkTable d tb &&
  (exitEdges d tb tb.tree).all fun (e, lb) =>
    decide (surplusUB cp e lb < 0) ||
    match lookupCert subs e with
    | some c => isNegCert c && checkBase fuel d e c
    | none => false

/-! ### Soundness proofs for BSTs, plateau tables, `checkBase`, and `checkNoTypeI` -/

theorem BST.lookup_mem_toList : ∀ (t : BST) (k v : Nat), t.lookup k = some v → (k, v) ∈ t.toList
  | .leaf, _, _, h => by simp [BST.lookup] at h
  | .node key val l r, k, v, h => by
    simp only [BST.lookup] at h
    by_cases heq : (k == key) = true
    · simp only [heq, ↓reduceIte, Option.some.injEq] at h
      have hk : k = key := beq_iff_eq.mp heq
      subst hk; subst h
      simp [BST.toList]
    · simp only [heq, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hlt : k < key
      · simp only [hlt, ↓reduceIte] at h
        have ih := BST.lookup_mem_toList l k v h
        simp [BST.toList, ih]
      · simp only [hlt, ↓reduceIte] at h
        have ih := BST.lookup_mem_toList r k v h
        simp [BST.toList, ih]

theorem BST.all_iff_toList (P : Nat → Nat → Bool) :
    ∀ t : BST, t.all P = true ↔ ∀ kv ∈ t.toList, P kv.1 kv.2 = true
  | .leaf => by simp [BST.all, BST.toList]
  | .node k v l r => by
    simp only [BST.all, BST.toList, Bool.and_eq_true, List.mem_append, List.mem_singleton]
    rw [BST.all_iff_toList P l, BST.all_iff_toList P r]
    constructor
    · rintro ⟨⟨hkv, hl⟩, hr⟩ kv (hmem | hmem)
      · rcases hmem with hl' | rfl
        · exact hl kv hl'
        · exact hkv
      · exact hr kv hmem
    · intro h
      refine ⟨⟨h (k, v) (Or.inl (Or.inr rfl)), fun kv hkv => h kv (Or.inl (Or.inl hkv))⟩,
        fun kv hkv => h kv (Or.inr hkv)⟩

theorem BST.all_of_lookup (P : Nat → Nat → Bool) (t : BST) (k v : Nat)
    (hall : t.all P = true) (hlook : t.lookup k = some v) : P k v = true :=
  (BST.all_iff_toList P t).mp hall (k, v) (BST.lookup_mem_toList t k v hlook)

theorem exitEdges_mem_iff (d : M) (tb : PTable) :
    ∀ (t : BST) (e : M) (lb : Nat),
      (e, lb) ∈ exitEdges d tb t ↔
      ∃ k v, (k, v) ∈ t.toList ∧ e ∈ succList d (decM k) ∧ rank e < rank tb.src ∧ lb = v + 1
  | .leaf, _, _ => by simp [exitEdges, BST.toList]
  | .node k v l r, e, lb => by
    simp only [exitEdges, BST.toList, List.mem_append, List.mem_singleton, List.mem_filterMap]
    rw [exitEdges_mem_iff d tb l, exitEdges_mem_iff d tb r]
    constructor
    · rintro ((⟨w, hw, hif⟩ | ⟨k', v', hmem, hsucc, hr, hlb⟩) | ⟨k', v', hmem, hsucc, hr, hlb⟩)
      · split at hif
        · rename_i hr
          simp only [Option.some.injEq, Prod.mk.injEq] at hif
          obtain ⟨rfl, rfl⟩ := hif
          exact ⟨k, v, Or.inl (Or.inr rfl), hw, hr, rfl⟩
        · simp at hif
      · exact ⟨k', v', Or.inl (Or.inl hmem), hsucc, hr, hlb⟩
      · exact ⟨k', v', Or.inr hmem, hsucc, hr, hlb⟩
    · rintro ⟨k', v', (hmem | hmem), hsucc, hr, hlb⟩
      · rcases hmem with hl | heq
        · exact Or.inl (Or.inr ⟨k', v', hl, hsucc, hr, hlb⟩)
        · simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          left; left
          exact ⟨e, hsucc, by simp [hr, hlb]⟩
      · exact Or.inr ⟨k', v', hmem, hsucc, hr, hlb⟩

theorem succList_mem_iff (d u w : M) :
    w ∈ succList d u ↔ ∃ a, (a = 0 ∨ a = 1) ∧ push d a u = w := by
  simp only [succList, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨1, Or.inr rfl, rfl⟩
  · rintro ⟨a, (rfl | rfl), rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl

theorem list_exists_append_singleton {α : Type} :
    ∀ (w : List α), w ≠ [] → ∃ u a, w = u ++ [a]
  | [], h => absurd rfl h
  | [a], _ => ⟨[], a, rfl⟩
  | a :: b :: rest, _ => by
    obtain ⟨u, x, h⟩ := list_exists_append_singleton (b :: rest) (by simp)
    exact ⟨a :: u, x, by simp [h]⟩

/-- Plateau distance lower bound: every binary word staying at `rank tb.src` reaches a listed
node whose label `v` satisfies `v ≤ w.length`. -/
theorem checkTable_plateau_lb (d : M) (tb : PTable)
    (hlen : tb.src.length = 6) (htot : total tb.src ≤ 6)
    (hchk : checkTable d tb = true) :
    ∀ (w : Word), Binary w →
      (∀ k, k ≤ w.length → rank (run d (w.take k) tb.src) = rank tb.src) →
      ∃ v, tb.tree.lookup (encM (run d w tb.src)) = some v ∧ v ≤ w.length := by
  unfold checkTable at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨hsrc0, hall⟩ := hchk
  intro w
  induction hlenw : w.length generalizing w with
  | zero =>
    intro _ _
    have hw : w = [] := List.length_eq_zero_iff.mp hlenw
    subst hw
    exact ⟨0, hsrc0, Nat.le_refl 0⟩
  | succ n ih =>
    intro hbin hstay
    have hne : w ≠ [] := by intro h; subst h; simp at hlenw
    obtain ⟨u, a, rfl⟩ := list_exists_append_singleton w hne
    have hulen : u.length = n := by simp at hlenw; omega
    have hubin : Binary u := fun x hx => hbin x (List.mem_append_left [a] hx)
    have habin : a = 0 ∨ a = 1 := hbin a (List.mem_append_right u (by simp))
    have hustay : ∀ k, k ≤ u.length → rank (run d (u.take k) tb.src) = rank tb.src := by
      intro k hk
      have htake : (u ++ [a]).take k = u.take k := by
        rw [List.take_append_of_le_length hk]
      rw [← htake]
      exact hstay k (by rw [← hlenw]; simp; omega)
    obtain ⟨vu, hlu, hvule⟩ := ih u hulen hubin (fun k hk => hustay k (by omega))
    let mu := run d u tb.src
    have hmulen : mu.length = 6 := run_length d u tb.src hlen
    have hmutot : total mu ≤ 6 := Nat.le_trans (total_run_le d u tb.src hlen) htot
    have hdec : decM (encM mu) = mu := decM_encM mu hmulen (mem_lt_eight_of_total_le mu hmutot)
    have hnode : tableNodeOK d (rank tb.src) tb.tree mu vu = true := by
      have h := BST.all_of_lookup _ tb.tree (encM mu) vu hall hlu
      rwa [hdec] at h
    unfold tableNodeOK at hnode
    have hmem : push d a mu ∈ succList d mu := (succList_mem_iff d mu _).mpr ⟨a, habin, rfl⟩
    have hstep := List.all_eq_true.mp hnode (push d a mu) hmem
    have hrw : run d (u ++ [a]) tb.src = push d a mu := by
      rw [run_append]; rfl
    have hrank : rank (push d a mu) = rank tb.src := by
      have := hstay (u ++ [a]).length (by omega)
      rw [List.take_length, hrw] at this
      exact this
    simp only [hrank, beq_self_eq_true, ↓reduceIte] at hstep
    rw [hrw]
    cases hlu' : tb.tree.lookup (encM (push d a mu)) with
    | none => simp [hlu'] at hstep
    | some vw =>
      simp only [hlu', decide_eq_true_eq] at hstep
      refine ⟨vw, rfl, ?_⟩
      omega

/-- Every binary strict exit from `tb.src` is covered by an edge in `exitEdges d tb tb.tree`
with label `lb ≤ w.length`. -/
theorem checkTable_exit_edge (d : M) (tb : PTable)
    (hlen : tb.src.length = 6) (htot : total tb.src ≤ 6)
    (hchk : checkTable d tb = true)
    (w : Word) (hbin : Binary w) (hstrict : StrictExit d tb.src w) :
    ∃ lb, (run d w tb.src, lb) ∈ exitEdges d tb tb.tree ∧ lb ≤ w.length := by
  obtain ⟨hne, hpre, hdrop⟩ := hstrict
  obtain ⟨u, a, rfl⟩ := list_exists_append_singleton w hne
  have hubin : Binary u := fun x hx => hbin x (List.mem_append_left [a] hx)
  have habin : a = 0 ∨ a = 1 := hbin a (List.mem_append_right u (by simp))
  have hustay : ∀ k, k ≤ u.length → rank (run d (u.take k) tb.src) = rank tb.src := by
    intro k hk
    have htake : (u ++ [a]).take k = u.take k := List.take_append_of_le_length hk
    rw [← htake]
    exact hpre k (by simp; omega)
  obtain ⟨vu, hlu, hvule⟩ := checkTable_plateau_lb d tb hlen htot hchk u hubin hustay
  let mu := run d u tb.src
  have hmulen : mu.length = 6 := run_length d u tb.src hlen
  have hmutot : total mu ≤ 6 := Nat.le_trans (total_run_le d u tb.src hlen) htot
  have hdec : decM (encM mu) = mu := decM_encM mu hmulen (mem_lt_eight_of_total_le mu hmutot)
  have hrw : run d (u ++ [a]) tb.src = push d a mu := by rw [run_append]; rfl
  refine ⟨vu + 1, ?_, by simp; omega⟩
  rw [exitEdges_mem_iff]
  refine ⟨encM mu, vu, BST.lookup_mem_toList tb.tree (encM mu) vu hlu, ?_, hdrop, rfl⟩
  rw [hdec, hrw]
  exact (succList_mem_iff d mu _).mpr ⟨a, habin, rfl⟩

/-- Surplus upper bound monotonicity: `lb ≤ len → surplus src e len ≤ surplusUB src e lb`. -/
theorem surplus_le_surplusUB (src e : M) (lb len : Nat) (h : lb ≤ len) :
    surplus src e len ≤ surplusUB src e lb := by
  unfold surplus surplusUB
  omega

/-! ### Exactness of `minExitLen` and `realizedB` -/

theorem foldl_minExitLen_spec (e : M) :
    ∀ (es : List (M × Nat)) (acc : Option Nat),
      let res := es.foldl (fun acc (e', lb) =>
        if e' == e then some (match acc with | some a => min a lb | none => lb) else acc) acc
      (∀ a, acc = some a → ∃ L, res = some L ∧ L ≤ a) ∧
      (∀ lb, (e, lb) ∈ es → ∃ L, res = some L ∧ L ≤ lb) ∧
      (∀ L, res = some L → acc = some L ∨ (e, L) ∈ es) := by
  intro es
  induction es with
  | nil =>
    intro acc
    refine ⟨fun a ha => ⟨a, ha, Nat.le_refl a⟩, fun _ h => by simp at h, fun L hL => Or.inl hL⟩
  | cons hd tl ih =>
    intro acc
    rcases hd with ⟨e', lb'⟩
    simp only [List.foldl_cons]
    by_cases he : (e' == e) = true
    · have hee : e' = e := beq_iff_eq.mp he
      subst hee
      simp only [beq_self_eq_true, ↓reduceIte]
      let acc' := some (match acc with | some a => min a lb' | none => lb')
      obtain ⟨h1, h2, h3⟩ := ih acc'
      refine ⟨?_, ?_, ?_⟩
      · intro a ha
        obtain ⟨L, hL, hLle⟩ := h1 (min a lb') (by simp [acc', ha])
        exact ⟨L, hL, Nat.le_trans hLle (Nat.min_le_left a lb')⟩
      · intro lb hmem
        simp only [List.mem_cons, Prod.mk.injEq, true_and] at hmem
        rcases hmem with rfl | htl
        · cases acc with
          | none => exact h1 lb rfl
          | some a =>
            obtain ⟨L, hL, hLle⟩ := h1 (min a lb) rfl
            exact ⟨L, hL, Nat.le_trans hLle (Nat.min_le_right a lb)⟩
        · exact h2 lb htl
      · intro L hL
        rcases h3 L hL with hacc' | htl
        · cases acc with
          | none =>
            simp only [acc', Option.some.injEq] at hacc'
            subst hacc'
            exact Or.inr (by simp)
          | some a =>
            simp only [acc', Option.some.injEq] at hacc'
            by_cases hle : a ≤ lb'
            · rw [Nat.min_eq_left hle] at hacc'
              subst hacc'
              exact Or.inl rfl
            · rw [Nat.min_eq_right (by omega)] at hacc'
              subst hacc'
              exact Or.inr (by simp)
        · exact Or.inr (List.mem_cons_of_mem _ htl)
    · simp only [he, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3⟩ := ih acc
      refine ⟨h1, ?_, ?_⟩
      · intro lb hmem
        simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, _⟩ | htl
        · simp at he
        · exact h2 lb htl
      · intro L hL
        rcases h3 L hL with hacc | htl
        · exact Or.inl hacc
        · exact Or.inr (List.mem_cons_of_mem _ htl)

theorem minExitLen_le_of_mem (d : M) (tb : PTable) (e : M) (lb : Nat)
    (hmem : (e, lb) ∈ exitEdges d tb tb.tree) :
    ∃ L, minExitLen d tb e = some L ∧ L ≤ lb :=
  (foldl_minExitLen_spec e (exitEdges d tb tb.tree) none).2.1 lb hmem

theorem minExitLen_mem_of_some (d : M) (tb : PTable) (e : M) (L : Nat)
    (hs : minExitLen d tb e = some L) :
    (e, L) ∈ exitEdges d tb tb.tree := by
  rcases (foldl_minExitLen_spec e (exitEdges d tb tb.tree) none).2.2 L hs with h | h
  · simp at h
  · exact h

/-- Every listed node `(k, v)` in a `realizedB` table is reached from `tb.src` by a binary
plateau word of length `v`. -/
theorem realizedB_spec (d : M) (tb : PTable)
    (hreal : realizedB d tb.src (rank tb.src) tb.tree = true) :
    ∀ (v : Nat) (k : Nat), (k, v) ∈ tb.tree.toList →
      ∃ u : Word, Binary u ∧ u.length = v ∧ run d u tb.src = decM k ∧
        (∀ j, j ≤ u.length → rank (run d (u.take j) tb.src) = rank tb.src) := by
  have hall := (BST.all_iff_toList _ tb.tree).mp hreal
  intro v
  induction v with
  | zero =>
    intro k hmem
    have hk := hall (k, 0) hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hk
    obtain ⟨hrk, h0 | ⟨⟨k', v'⟩, _, hv', _⟩⟩ := hk
    · obtain ⟨_, hdec⟩ := h0
      refine ⟨[], fun _ h => by simp at h, rfl, hdec.symm, ?_⟩
      intro j hj
      have hj0 : j = 0 := by simp at hj; omega
      subst hj0; rfl
    · omega
  | succ v ih =>
    intro k hmem
    have hk := hall (k, v + 1) hmem
    simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at hk
    obtain ⟨hrk, h0 | ⟨⟨k', v'⟩, hmem', hv', ⟨w, hw, hweq⟩⟩⟩ := hk
    · omega
    · have hv'eq : v' = v := by omega
      subst hv'eq
      subst hweq
      obtain ⟨a, habin, hpush⟩ := (succList_mem_iff d (decM k') (decM k)).mp hw
      obtain ⟨u', hu'bin, hu'len, hu'run, hu'stay⟩ := ih k' hmem'
      refine ⟨u' ++ [a], ?_, by simp [hu'len], ?_, ?_⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx' | rfl
        · exact hu'bin x hx'
        · exact habin
      · rw [run_append, hu'run]; exact hpush
      · intro j hj
        by_cases hjle : j ≤ u'.length
        · rw [List.take_append_of_le_length hjle]
          exact hu'stay j hjle
        · have hjeq : j = (u' ++ [a]).length := by simp at hj ⊢; omega
          rw [hjeq, List.take_length, run_append, hu'run]
          change rank (push d a (decM k')) = rank tb.src
          rw [hpush]; exact hrk

/-- Every exit edge in an exact table is realized by an actual binary strict exit of length `lb`. -/
theorem checkTableExact_exit_realizable (d : M) (tb : PTable)
    (hex : checkTableExact d tb = true) (e : M) (lb : Nat)
    (hmem : (e, lb) ∈ exitEdges d tb tb.tree) :
    ∃ w : Word, Binary w ∧ w.length = lb ∧ StrictExit d tb.src w ∧ run d w tb.src = e := by
  unfold checkTableExact at hex
  simp only [Bool.and_eq_true] at hex
  obtain ⟨_, hreal⟩ := hex
  rw [exitEdges_mem_iff] at hmem
  obtain ⟨k, v, hkt, hsucc, hdrop, rfl⟩ := hmem
  obtain ⟨a, habin, hpush⟩ := (succList_mem_iff d (decM k) e).mp hsucc
  obtain ⟨u, hubin, hulen, hurun, hustay⟩ := realizedB_spec d tb hreal v k hkt
  refine ⟨u ++ [a], ?_, by simp [hulen], ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx' | rfl
    · exact hubin x hx'
    · exact habin
  · refine ⟨by simp, ?_, ?_⟩
    · intro j hj
      have hjle : j ≤ u.length := by simp at hj; omega
      rw [List.take_append_of_le_length hjle]
      exact hustay j hjle
    · rw [run_append, hurun]; change rank (push d a (decM k)) < rank tb.src; rw [hpush]; exact hdrop
  · rw [run_append, hurun]; exact hpush

/-! ### Soundness of `checkBase` (negative branch) and `checkNoTypeI` -/

theorem checkBase_neg_sound :
    ∀ (fuel : Nat) (d m : M) (c : BaseCert),
      m.length = 6 → total m ≤ 6 →
      isNegCert c = true → checkBase fuel d m c = true → ¬ InBase d m
  | 0, _, _, _, _, _, _, hchk => by simp [checkBase] at hchk
  | _ + 1, _, _, .pos _, _, _, hneg, _ => by simp [isNegCert] at hneg
  | _ + 1, d, m, .neg2 tb, hlen, htot, _, hchk => by
    unfold checkBase at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨hr2, hsrc⟩, htb⟩, hall⟩ := hchk
    subst hsrc
    intro hin
    rcases hin with h1 | h2 | h3
    · unfold InP1 at h1; omega
    · obtain ⟨_, mc, hI, _⟩ := h2
      obtain ⟨_, hw2, hbin, hstrict, hsur⟩ := hI
      rw [endOf_of_w2_nil d tb.src mc hw2] at hsur
      obtain ⟨lb, hmem, hlble⟩ := checkTable_exit_edge d tb hlen htot htb mc.w1 hbin hstrict
      have hlt : surplusUB tb.src (run d mc.w1 tb.src) lb < 0 :=
        of_decide_eq_true (List.all_eq_true.mp hall (run d mc.w1 tb.src, lb) hmem)
      have hle := surplus_le_surplusUB tb.src (run d mc.w1 tb.src) lb mc.w1.length hlble
      unfold midOf at hsur
      omega
    · unfold InP3 at h3; omega
  | fuel + 1, d, m, .neg3 tb subs mids, hlen, htot, _, hchk => by
    unfold checkBase at hchk
    simp only [Bool.and_eq_true, beq_iff_eq] at hchk
    obtain ⟨⟨⟨⟨⟨hr3, hsrc⟩, htb⟩, hex⟩, hall1⟩, hall2⟩ := hchk
    subst hsrc
    intro hin
    rcases hin with h1 | h2 | h3
    · unfold InP1 at h1; omega
    · unfold InP2 at h2; omega
    · obtain ⟨_, hI_or_II⟩ := h3
      rcases hI_or_II with ⟨mc, hI, hbase⟩ | ⟨mc, hII, hmid2, hend1⟩
      · -- Case 1: Type-I corridor into P_1 ∪ P_2
        obtain ⟨_, hw2, hbin, hstrict, hsur⟩ := hI
        rw [endOf_of_w2_nil d tb.src mc hw2] at hsur hbase
        obtain ⟨lb, hmem, hlble⟩ := checkTable_exit_edge d tb hlen htot htb mc.w1 hbin hstrict
        have hedge := List.all_eq_true.mp hall1 (run d mc.w1 tb.src, lb) hmem
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hedge
        rcases hedge with hneg_ub | hsub
        · have hle := surplus_le_surplusUB tb.src (run d mc.w1 tb.src) lb mc.w1.length hlble
          unfold midOf at hsur
          omega
        · simp only [Bool.and_eq_true, beq_iff_eq] at hsub
          obtain ⟨_, hmatch⟩ := hsub
          cases hlook : lookupCert subs (run d mc.w1 tb.src) with
          | none => simp [hlook] at hmatch
          | some c' =>
            simp only [hlook, Bool.and_eq_true] at hmatch
            obtain ⟨hcneg, hcchk⟩ := hmatch
            have hnotbase := checkBase_neg_sound fuel d (run d mc.w1 tb.src) c'
              (run_length d mc.w1 tb.src hlen)
              (Nat.le_trans (total_run_le d mc.w1 tb.src hlen) htot)
              hcneg hcchk
            rcases hbase with hp1 | hp2
            · exact hnotbase (Or.inl hp1)
            · exact hnotbase (Or.inr (Or.inl hp2))
      · -- Case 2: Type-II macro 3 → 2 → 1
        obtain ⟨_, hbin1, hbin2, hstrict1, hstrict2, hneg1, hshort1, hsum⟩ := hII
        let i := midOf d tb.src mc
        let e := endOf d tb.src mc
        obtain ⟨lb1, hmem1, hlb1le⟩ := checkTable_exit_edge d tb hlen htot htb mc.w1 hbin1 hstrict1
        obtain ⟨L1, hmin, hL1le⟩ := minExitLen_le_of_mem d tb i lb1 hmem1
        have hL1mem : (i, L1) ∈ exitEdges d tb tb.tree := minExitLen_mem_of_some d tb i L1 hmin
        obtain ⟨w', hw'bin, hw'len, hw'strict, hw'run⟩ :=
          checkTableExact_exit_realizable d tb hex i L1 hL1mem
        have hlen_le_L1 : mc.w1.length ≤ L1 := by
          rw [← hw'len]
          exact hshort1 w' hw'bin hw'strict hw'run
        have hL1eq : L1 = mc.w1.length := by omega
        have hedge2 := List.all_eq_true.mp hall2 (i, lb1) hmem1
        simp only [hmin] at hedge2
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hedge2
        rcases hedge2 with hge0 | hmidcheck
        · rw [hL1eq] at hge0
          change 0 ≤ surplus tb.src (midOf d tb.src mc) mc.w1.length at hge0
          omega
        · cases hlook : lookupTable mids i with
          | none => simp [hlook] at hmidcheck
          | some ti =>
            simp only [hlook, Bool.and_eq_true, beq_iff_eq] at hmidcheck
            obtain ⟨⟨htisrc, htichk⟩, htiall⟩ := hmidcheck
            have hilen : ti.src.length = 6 := by rw [htisrc]; exact run_length d mc.w1 tb.src hlen
            have hitot : total ti.src ≤ 6 := by
              rw [htisrc]; exact Nat.le_trans (total_run_le d mc.w1 tb.src hlen) htot
            have hstrict2' : StrictExit d ti.src mc.w2 := by rw [htisrc]; exact hstrict2
            obtain ⟨lb2, hmem2, hlb2le⟩ :=
              checkTable_exit_edge d ti hilen hitot htichk mc.w2 hbin2 hstrict2'
            have hedge_e := List.all_eq_true.mp htiall (run d mc.w2 ti.src, lb2) hmem2
            have he_eq : run d mc.w2 ti.src = e := by rw [htisrc]; rfl
            rw [he_eq] at hedge_e
            simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hedge_e
            rcases hedge_e with hne1 | hlt_neg
            · exact absurd hend1 hne1
            · have hle2 := surplus_le_surplusUB i e lb2 mc.w2.length hlb2le
              rw [hL1eq] at hlt_neg
              change surplus (midOf d tb.src mc) (endOf d tb.src mc) mc.w2.length ≤ surplusUB (midOf d tb.src mc) (endOf d tb.src mc) lb2 at hle2
              change surplusUB (midOf d tb.src mc) (endOf d tb.src mc) lb2 < -surplus tb.src (midOf d tb.src mc) mc.w1.length at hlt_neg
              omega

/-- Soundness Gap #1 closed: `checkNoTypeI fuel d cp tb subs = true` implies no legal Type-I
macro from `cp` lands in `P_≤3`. -/
theorem checkNoTypeI_sound (fuel : Nat) (d cp : M) (tb : PTable) (subs : List (M × BaseCert))
    (hlen : cp.length = 6) (htot : total cp ≤ 6)
    (hchk : checkNoTypeI fuel d cp tb subs = true) :
    ∀ mc : Macro, TypeI d cp mc → ¬ InBase d (endOf d cp mc) := by
  unfold checkNoTypeI at hchk
  simp only [Bool.and_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨_, hsrc⟩, htb⟩, hall⟩ := hchk
  subst hsrc
  intro mc hI hin
  obtain ⟨_, hw2, hbin, hstrict, hsur⟩ := hI
  rw [endOf_of_w2_nil d tb.src mc hw2] at hsur hin
  obtain ⟨lb, hmem, hlble⟩ := checkTable_exit_edge d tb hlen htot htb mc.w1 hbin hstrict
  have hedge := List.all_eq_true.mp hall (run d mc.w1 tb.src, lb) hmem
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hedge
  rcases hedge with hneg_ub | hsub
  · have hle := surplus_le_surplusUB tb.src (run d mc.w1 tb.src) lb mc.w1.length hlble
    unfold midOf at hsur
    omega
  · cases hlook : lookupCert subs (run d mc.w1 tb.src) with
    | none => simp [hlook] at hsub
    | some c' =>
      simp only [hlook, Bool.and_eq_true] at hsub
      obtain ⟨hcneg, hcchk⟩ := hsub
      exact checkBase_neg_sound fuel d (run d mc.w1 tb.src) c'
        (run_length d mc.w1 tb.src hlen)
        (Nat.le_trans (total_run_le d mc.w1 tb.src hlen) htot)
        hcneg hcchk hin

end Rime.Paper27.N6.Cert
