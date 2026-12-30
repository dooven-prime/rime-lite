import Paper27.N6.Scope

namespace Rime.Paper27.N6.Cert

/-- Lexicographic strict order on lists of naturals. -/
def lexLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a < b then true else if b < a then false else lexLt as bs

def sortedLT : List M → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => lexLt a b && sortedLT (b :: rest)

theorem lexLt_irrefl : ∀ a : List Nat, lexLt a a = false
  | [] => rfl
  | a :: as => by simp [lexLt, lexLt_irrefl as]

theorem lexLt_cons_iff (a b : Nat) (as bs : List Nat) :
    lexLt (a :: as) (b :: bs) = true ↔ a < b ∨ (a = b ∧ lexLt as bs = true) := by
  simp only [lexLt]
  by_cases h1 : a < b
  · simp [h1]
  · by_cases h2 : b < a
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

theorem lexLt_trans : ∀ a b c : List Nat, lexLt a b = true → lexLt b c = true → lexLt a c = true
  | [], [], _ => by simp [lexLt]
  | [], b :: bs, [] => by simp [lexLt]
  | [], b :: bs, c :: cs => by simp [lexLt]
  | a :: as, [], _ => by simp [lexLt]
  | a :: as, b :: bs, [] => by simp [lexLt]
  | a :: as, b :: bs, c :: cs => by
    intro h1 h2
    rw [lexLt_cons_iff] at h1 h2 ⊢
    rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
    · left; omega
    · left; omega
    · left; omega
    · right
      exact ⟨by omega, lexLt_trans as bs cs h1' h2'⟩

theorem sortedLT_nodup : ∀ l : List M, sortedLT l = true → l.Nodup
  | [], _ => List.nodup_nil
  | [a], _ => by simp
  | a :: b :: rest, h => by
    simp only [sortedLT, Bool.and_eq_true] at h
    have htail : sortedLT (b :: rest) = true := h.2
    have hnd := sortedLT_nodup (b :: rest) htail
    rw [List.nodup_cons]
    refine ⟨?_, hnd⟩
    intro hmem
    -- a ∈ b :: rest, and every element is ≥ b > a in lex order
    have key : ∀ (l : List M) (x : M), sortedLT (x :: l) = true → ∀ y ∈ l, lexLt x y = true := by
      intro l
      induction l with
      | nil => intro x _ y hy; simp at hy
      | cons z zs ih =>
        intro x hs y hy
        simp only [sortedLT, Bool.and_eq_true] at hs
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact hs.1
        · exact lexLt_trans x z y hs.1 (ih z hs.2 y hy)
    have := key (b :: rest) a (by simp [sortedLT, h.1, htail]) a hmem
    rw [lexLt_irrefl] at this
    exact Bool.false_ne_true this

/-- merge of two lexicographically sorted lists. -/
def mergeAux : Nat → List M → List M → List M
  | 0, xs, ys => xs ++ ys
  | _ + 1, [], ys => ys
  | _ + 1, xs, [] => xs
  | f + 1, x :: xs, y :: ys =>
    if lexLt y x then y :: mergeAux f (x :: xs) ys else x :: mergeAux f xs (y :: ys)

def mergeLex (xs ys : List M) : List M := mergeAux (xs.length + ys.length) xs ys

set_option maxRecDepth 100000
set_option maxHeartbeats 40000000

theorem scope_counts : nonsync96.length = 96 ∧ sync1704.length = 1704 ∧ rooted1800.length = 1800 := by
  decide

theorem rooted1800_sorted : sortedLT rooted1800 = true := by decide
theorem nonsync96_sorted : sortedLT nonsync96 = true := by decide
theorem sync1704_sorted : sortedLT sync1704 = true := by decide

theorem rooted1800_nodup : rooted1800.Nodup := sortedLT_nodup _ rooted1800_sorted
theorem nonsync96_nodup : nonsync96.Nodup := sortedLT_nodup _ nonsync96_sorted
theorem sync1704_nodup : sync1704.Nodup := sortedLT_nodup _ sync1704_sorted

/-- The 96 + 1704 lists merge exactly to the 1800 rooted defects. -/
theorem scope_partition : mergeLex nonsync96 sync1704 = rooted1800 := by decide

theorem rooted1800_all_rooted : rooted1800.all rootedB = true := by decide

/-- Every one of the 96 preserves the block system `A` or `E`, hence is non-synchronizing. -/
theorem nonsync96_witness : nonsync96.all nonSyncWitnessB = true := by decide

/-- None of the 1704 preserves `A` or `E`. -/
theorem sync1704_no_block_witness : sync1704.all (fun d => !nonSyncWitnessB d) = true := by decide

theorem nonsync96_A_E_split :
    (nonsync96.filter (preservesB labelA)).length = 24 ∧
    (nonsync96.filter (preservesB labelE)).length = 72 := by decide


theorem mem_mergeAux : ∀ (f : Nat) (xs ys : List M) (x : M),
    x ∈ mergeAux f xs ys ↔ x ∈ xs ∨ x ∈ ys
  | 0, xs, ys, x => by simp [mergeAux]
  | _ + 1, [], ys, x => by simp [mergeAux]
  | _ + 1, _ :: _, [], x => by simp [mergeAux]
  | f + 1, a :: as, b :: bs, x => by
    simp only [mergeAux]
    split
    · simp only [List.mem_cons, mem_mergeAux f (a :: as) bs x]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inr (Or.inl h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inr h)
    · simp only [List.mem_cons, mem_mergeAux f as (b :: bs) x]
      constructor
      · rintro (rfl | h | h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)

theorem mem_mergeLex (xs ys : List M) (x : M) :
    x ∈ mergeLex xs ys ↔ x ∈ xs ∨ x ∈ ys :=
  mem_mergeAux (xs.length + ys.length) xs ys x

theorem scope_mem_iff (d : M) : d ∈ rooted1800 ↔ d ∈ nonsync96 ∨ d ∈ sync1704 := by
  rw [← scope_partition, mem_mergeLex]

theorem scope_disjoint (d : M) (h1 : d ∈ nonsync96) (h2 : d ∈ sync1704) : False := by
  have hw := List.all_eq_true.mp nonsync96_witness d h1
  have hnw := List.all_eq_true.mp sync1704_no_block_witness d h2
  simp [hw] at hnw

theorem nonsync96_all_rooted (d : M) (hd : d ∈ nonsync96) : rootedB d = true :=
  List.all_eq_true.mp rooted1800_all_rooted d ((scope_mem_iff d).mpr (Or.inl hd))

theorem sync1704_all_rooted (d : M) (hd : d ∈ sync1704) : rootedB d = true :=
  List.all_eq_true.mp rooted1800_all_rooted d ((scope_mem_iff d).mpr (Or.inr hd))

end Rime.Paper27.N6.Cert
