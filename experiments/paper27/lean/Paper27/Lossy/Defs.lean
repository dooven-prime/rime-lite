namespace Rime.Paper27.Lossy

inductive Letter where
  | p
  | d
  deriving DecidableEq, Repr

/-- Cyclic shift p(i) = i + 1 (mod n) on Z/nZ. -/
def actP (n : Nat) (x : Fin n) : Fin n :=
  ⟨(x.val + 1) % n, Nat.mod_lt _ (by have := x.isLt; omega)⟩

/-- Defect family d_n = (0, 1, ..., n-4, n-2, n-3, 0) on Z/nZ (for n ≥ 4). -/
def actD (n : Nat) (x : Fin n) : Fin n :=
  if x.val = n - 1 then ⟨0, by have := x.isLt; omega⟩
  else if x.val = n - 3 then ⟨n - 2, by have := x.isLt; omega⟩
  else if x.val = n - 2 then ⟨n - 3, by have := x.isLt; omega⟩
  else x

def act (n : Nat) : Letter → Fin n → Fin n
  | .p => actP n
  | .d => actD n

def runAct (n : Nat) (w : List Letter) (x : Fin n) : Fin n :=
  w.foldl (fun cur ℓ => act n ℓ cur) x

theorem runAct_nil (n : Nat) (x : Fin n) : runAct n [] x = x := rfl

theorem runAct_cons (n : Nat) (ℓ : Letter) (w : List Letter) (x : Fin n) :
    runAct n (ℓ :: w) x = runAct n w (act n ℓ x) := rfl

theorem runAct_append (n : Nat) (w₁ w₂ : List Letter) (x : Fin n) :
    runAct n (w₁ ++ w₂) x = runAct n w₂ (runAct n w₁ x) := by
  simp [runAct, List.foldl_append]

/-- Mass state on Z/nZ. -/
abbrev Mass (n : Nat) := Fin n → Nat

/-- Finite sum over i ∈ {0, ..., k - 1} for a function g : Fin n → Nat. -/
def finSumAux (n : Nat) (g : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => finSumAux n g k (Nat.le_of_succ_le hk) + g ⟨k, hk⟩

def finSum (n : Nat) (g : Fin n → Nat) : Nat :=
  finSumAux n g n (Nat.le_refl n)

theorem finSumAux_congr {n : Nat} {g₁ g₂ : Fin n → Nat} (h : ∀ i, g₁ i = g₂ i) :
    ∀ k (hk : k ≤ n), finSumAux n g₁ k hk = finSumAux n g₂ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux, finSumAux_congr h k (Nat.le_of_succ_le hk), h]

theorem finSum_congr {n : Nat} {g₁ g₂ : Fin n → Nat} (h : ∀ i, g₁ i = g₂ i) :
    finSum n g₁ = finSum n g₂ :=
  finSumAux_congr h n (Nat.le_refl n)

theorem finSumAux_zero {n : Nat} :
    ∀ k (hk : k ≤ n), finSumAux n (fun _ => 0) k hk = 0
  | 0, _ => rfl
  | k + 1, hk => by simp [finSumAux, finSumAux_zero k (Nat.le_of_succ_le hk)]

theorem finSumAux_single {n : Nat} (j : Fin n) (v : Nat) :
    ∀ k (hk : k ≤ n),
      finSumAux n (fun i => if i = j then v else 0) k hk = if j.val < k then v else 0
  | 0, _ => by simp [finSumAux]
  | k + 1, hk => by
    simp only [finSumAux, finSumAux_single j v k (Nat.le_of_succ_le hk)]
    by_cases hjk : j.val < k
    · have hne : (⟨k, hk⟩ : Fin n) ≠ j := by
        intro heq; have hval : k = j.val := congrArg Fin.val heq; omega
      have hlt : j.val < k + 1 := by omega
      simp [hjk, hne, hlt]
    · by_cases heq : j.val = k
      · have hfin : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq.symm
        have hlt : j.val < k + 1 := by omega
        simp [hjk, hfin, hlt]
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := by
          intro h; have hval : k = j.val := congrArg Fin.val h; exact heq hval.symm
        have hlt : ¬ j.val < k + 1 := by omega
        simp [hjk, hne, hlt]

theorem finSum_single {n : Nat} (j : Fin n) (v : Nat) :
    finSum n (fun i => if i = j then v else 0) = v := by
  unfold finSum
  rw [finSumAux_single]
  simp [j.isLt]

theorem finSumAux_add {n : Nat} (g₁ g₂ : Fin n → Nat) :
    ∀ k (hk : k ≤ n),
      finSumAux n (fun i => g₁ i + g₂ i) k hk = finSumAux n g₁ k hk + finSumAux n g₂ k hk
  | 0, _ => rfl
  | k + 1, hk => by
    simp only [finSumAux, finSumAux_add g₁ g₂ k (Nat.le_of_succ_le hk)]
    omega

theorem finSum_add {n : Nat} (g₁ g₂ : Fin n → Nat) :
    finSum n (fun i => g₁ i + g₂ i) = finSum n g₁ + finSum n g₂ :=
  finSumAux_add g₁ g₂ n (Nat.le_refl n)

theorem finSum_pair {n : Nat} (j₁ j₂ : Fin n) (hne : j₁ ≠ j₂) (v₁ v₂ : Nat) :
    finSum n (fun i => if i = j₁ then v₁ else if i = j₂ then v₂ else 0) = v₁ + v₂ := by
  have h : (fun i => if i = j₁ then v₁ else if i = j₂ then v₂ else 0) =
      (fun i => (if i = j₁ then v₁ else 0) + (if i = j₂ then v₂ else 0)) := by
    funext i
    by_cases h1 : i = j₁
    · subst h1; simp [hne]
    · simp [h1]
  rw [h, finSum_add, finSum_single, finSum_single]

/-- Pushforward of a mass state along a map f : Fin n → Fin n. -/
def pushMass (n : Nat) (f : Fin n → Fin n) (m : Mass n) (y : Fin n) : Nat :=
  finSum n (fun x => if f x = y then m x else 0)

def stepMass (n : Nat) (ℓ : Letter) (m : Mass n) : Mass n :=
  pushMass n (act n ℓ) m

def runMass (n : Nat) (w : List Letter) (m : Mass n) : Mass n :=
  w.foldl (fun cur ℓ => stepMass n ℓ cur) m

theorem runMass_nil (n : Nat) (m : Mass n) : runMass n [] m = m := rfl

theorem runMass_cons (n : Nat) (ℓ : Letter) (w : List Letter) (m : Mass n) :
    runMass n (ℓ :: w) m = runMass n w (stepMass n ℓ m) := rfl

theorem runMass_append (n : Nat) (w₁ w₂ : List Letter) (m : Mass n) :
    runMass n (w₁ ++ w₂) m = runMass n w₂ (runMass n w₁ m) := by
  simp [runMass, List.foldl_append]

/-- Rank = support cardinality of a mass state. -/
def rank (n : Nat) (m : Mass n) : Nat :=
  finSum n (fun x => if m x > 0 then 1 else 0)

/-- Inverse of actP: predecessor mod n. -/
def prevFin (n : Nat) (y : Fin n) : Fin n :=
  ⟨if y.val = 0 then n - 1 else y.val - 1, by
    have hy := y.isLt
    split <;> omega⟩

theorem actP_eq_iff (n : Nat) (x y : Fin n) : actP n x = y ↔ x = prevFin n y := by
  constructor
  · intro h
    have hv : (x.val + 1) % n = y.val := congrArg Fin.val h
    apply Fin.ext
    simp only [prevFin]
    have hx := x.isLt; have hy := y.isLt
    by_cases hxn : x.val + 1 = n
    · rw [hxn, Nat.mod_self] at hv
      rw [← hv]; simp; omega
    · have hlt : x.val + 1 < n := by omega
      rw [Nat.mod_eq_of_lt hlt] at hv
      have hy0 : y.val ≠ 0 := by omega
      simp [hy0]; omega
  · intro h
    subst h
    apply Fin.ext
    simp only [actP, prevFin]
    have hy := y.isLt
    by_cases hy0 : y.val = 0
    · simp [hy0]
      have : n - 1 + 1 = n := by omega
      rw [this, Nat.mod_self]
    · simp [hy0]
      have : y.val - 1 + 1 = y.val := by omega
      rw [this, Nat.mod_eq_of_lt hy]

theorem stepMass_p (n : Nat) (m : Mass n) (y : Fin n) :
    stepMass n .p m y = m (prevFin n y) := by
  unfold stepMass pushMass act
  have hcongr : ∀ x : Fin n,
      (if actP n x = y then m x else 0) =
      (if x = prevFin n y then m (prevFin n y) else 0) := by
    intro x
    by_cases h : x = prevFin n y
    · subst h
      have hp : actP n (prevFin n y) = y := (actP_eq_iff n _ y).mpr rfl
      simp [hp]
    · have hp : actP n x ≠ y := fun heq => h ((actP_eq_iff n x y).mp heq)
      simp [h, hp]
  rw [finSum_congr hcongr]
  exact finSum_single (prevFin n y) (m (prevFin n y))

theorem actD_val (n : Nat) (x : Fin n) :
    (actD n x).val =
      if x.val = n - 1 then 0
      else if x.val = n - 3 then n - 2
      else if x.val = n - 2 then n - 3
      else x.val := by
  unfold actD
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · rfl

theorem stepMass_d (n : Nat) (hn : n ≥ 4) (m : Mass n) (y : Fin n) :
    stepMass n .d m y =
      if y.val = 0 then m ⟨0, by omega⟩ + m ⟨n - 1, by omega⟩
      else if y.val = n - 1 then 0
      else if y.val = n - 3 then m ⟨n - 2, by omega⟩
      else if y.val = n - 2 then m ⟨n - 3, by omega⟩
      else m y := by
  unfold stepMass pushMass act
  have hy := y.isLt
  by_cases hy0 : y.val = 0
  · rw [if_pos hy0]
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨n - 1, by omega⟩
    have hcongr : ∀ x : Fin n, (if actD n x = y then m x else 0) =
        (if x = i0 then m i0 else if x = i1 then m i1 else 0) := by
      intro x; have hx := x.isLt
      have hactv := actD_val n x
      by_cases hx0 : x = i0
      · subst hx0
        have hact : actD n i0 = y := by
          apply Fin.ext; rw [hactv]
          rw [if_neg (by show (0 : Nat) ≠ n - 1; omega),
              if_neg (by show (0 : Nat) ≠ n - 3; omega),
              if_neg (by show (0 : Nat) ≠ n - 2; omega)]
          exact hy0.symm
        simp [hact]
      · by_cases hx1 : x = i1
        · subst hx1
          have hact : actD n i1 = y := by
            apply Fin.ext; rw [hactv, if_pos rfl]; exact hy0.symm
          simp [hx0, hact]
        · have hx0v : x.val ≠ 0 := fun h => hx0 (Fin.ext h)
          have hx1v : x.val ≠ n - 1 := fun h => hx1 (Fin.ext h)
          have hact : actD n x ≠ y := by
            intro heq
            have hv : (actD n x).val = 0 := by rw [heq, hy0]
            rw [hactv, if_neg hx1v] at hv
            split at hv
            · omega
            · split at hv <;> omega
          simp [hx0, hx1, hact]
    rw [finSum_congr hcongr]
    exact finSum_pair i0 i1 (by intro h; have hv : (0 : Nat) = n - 1 := congrArg Fin.val h; omega) _ _
  · rw [if_neg hy0]
    by_cases hy1 : y.val = n - 1
    · rw [if_pos hy1]
      have hcongr : ∀ x : Fin n, (if actD n x = y then m x else 0) = 0 := by
        intro x; have hx := x.isLt
        have hact : actD n x ≠ y := by
          intro heq
          have hv : (actD n x).val = n - 1 := by rw [heq, hy1]
          rw [actD_val] at hv
          split at hv
          · omega
          · split at hv
            · omega
            · split at hv <;> omega
        simp [hact]
      rw [finSum_congr hcongr]
      exact finSumAux_zero n (Nat.le_refl n)
    · rw [if_neg hy1]
      by_cases hy3 : y.val = n - 3
      · rw [if_pos hy3]
        let i2 : Fin n := ⟨n - 2, by omega⟩
        have hcongr : ∀ x : Fin n, (if actD n x = y then m x else 0) =
            (if x = i2 then m i2 else 0) := by
          intro x; have hx := x.isLt
          have hactv := actD_val n x
          by_cases hx2 : x = i2
          · subst hx2
            have hact : actD n i2 = y := by
              apply Fin.ext; rw [hactv]
              rw [if_neg (by show n - 2 ≠ n - 1; omega),
                  if_neg (by show n - 2 ≠ n - 3; omega),
                  if_pos rfl]
              exact hy3.symm
            simp [hact]
          · have hx2v : x.val ≠ n - 2 := fun h => hx2 (Fin.ext h)
            have hact : actD n x ≠ y := by
              intro heq
              have hv : (actD n x).val = n - 3 := by rw [heq, hy3]
              rw [hactv] at hv
              split at hv
              · omega
              · split at hv
                · omega
                · omega
            simp [hx2, hact]
        rw [finSum_congr hcongr]
        exact finSum_single i2 (m i2)
      · rw [if_neg hy3]
        by_cases hy2 : y.val = n - 2
        · rw [if_pos hy2]
          let i3 : Fin n := ⟨n - 3, by omega⟩
          have hcongr : ∀ x : Fin n, (if actD n x = y then m x else 0) =
              (if x = i3 then m i3 else 0) := by
            intro x; have hx := x.isLt
            have hactv := actD_val n x
            by_cases hx3 : x = i3
            · subst hx3
              have hact : actD n i3 = y := by
                apply Fin.ext; rw [hactv]
                rw [if_neg (by show n - 3 ≠ n - 1; omega), if_pos rfl]
                exact hy2.symm
              simp [hact]
            · have hx3v : x.val ≠ n - 3 := fun h => hx3 (Fin.ext h)
              have hact : actD n x ≠ y := by
                intro heq
                have hv : (actD n x).val = n - 2 := by rw [heq, hy2]
                rw [hactv] at hv
                split at hv
                · omega
                · split at hv <;> omega
              simp [hx3, hact]
          rw [finSum_congr hcongr]
          exact finSum_single i3 (m i3)
        · rw [if_neg hy2]
          have hcongr : ∀ x : Fin n, (if actD n x = y then m x else 0) =
              (if x = y then m y else 0) := by
            intro x; have hx := x.isLt
            have hactv := actD_val n x
            by_cases hxy : x = y
            · subst hxy
              have hact : actD n x = x := by
                apply Fin.ext; rw [hactv, if_neg hy1, if_neg hy3, if_neg hy2]
              simp [hact]
            · have hact : actD n x ≠ y := by
                intro heq
                have hv : (actD n x).val = y.val := congrArg Fin.val heq
                rw [hactv] at hv
                split at hv
                · omega
                · split at hv
                  · omega
                  · split at hv
                    · omega
                    · exact hxy (Fin.ext hv)
              simp [hxy, hact]
          rw [finSum_congr hcongr]
          exact finSum_single y (m y)

/-- Helper: finSum shifted by 1 via prevFin. -/
theorem finSum_prevFin (n : Nat) (hn : n ≥ 1) (g : Fin n → Nat) :
    finSum n (fun y => g (prevFin n y)) = finSum n g := by
  have h1 : ∀ k (hk : k ≤ n), k ≥ 1 →
      finSumAux n (fun y => g (prevFin n y)) k hk =
        g ⟨n - 1, by omega⟩ + finSumAux n g (k - 1) (by omega) := by
    intro k
    induction k with
    | zero => intro _ h0; omega
    | succ k ih =>
      intro hk _
      cases k with
      | zero =>
        simp only [finSumAux, prevFin, Nat.sub_self, Nat.zero_add, Nat.add_zero]
        rfl
      | succ k' =>
        have hstep : finSumAux n (fun y => g (prevFin n y)) (k' + 2) hk =
            finSumAux n (fun y => g (prevFin n y)) (k' + 1) (Nat.le_of_succ_le hk) +
            g (prevFin n ⟨k' + 1, hk⟩) := rfl
        rw [hstep, ih (Nat.le_of_succ_le hk) (by omega)]
        have hprev : prevFin n ⟨k' + 1, hk⟩ = ⟨k', by omega⟩ := by
          apply Fin.ext; simp [prevFin]
        rw [hprev]
        have hrhs : finSumAux n g (k' + 2 - 1) (by omega) =
            finSumAux n g (k' + 1 - 1) (by omega) + g ⟨k', by omega⟩ := rfl
        rw [hrhs]
        omega
  unfold finSum
  rw [h1 n (Nat.le_refl n) hn]
  have hsplit : finSumAux n g n (Nat.le_refl n) =
      finSumAux n g (n - 1) (by omega) + g ⟨n - 1, by omega⟩ := by
    cases n with
    | zero => omega
    | succ m => rfl
  omega

theorem rank_stepMass_p (n : Nat) (hn : n ≥ 1) (m : Mass n) :
    rank n (stepMass n .p m) = rank n m := by
  unfold rank
  rw [finSum_congr (fun y => by rw [stepMass_p])]
  exact finSum_prevFin n hn (fun x => if m x > 0 then 1 else 0)

theorem finSum_update_eq {n : Nat} (g₁ g₂ : Fin n → Nat) (j : Fin n)
    (hother : ∀ i, i ≠ j → g₁ i = g₂ i) :
    finSum n g₁ + g₂ j = finSum n g₂ + g₁ j := by
  have haux : ∀ k (hk : k ≤ n),
      finSumAux n g₁ k hk + (if j.val < k then g₂ j else 0) =
      finSumAux n g₂ k hk + (if j.val < k then g₁ j else 0) := by
    intro k
    induction k with
    | zero => intro _; simp [finSumAux]
    | succ k ih =>
      intro hk
      simp only [finSumAux]
      have hprev := ih (Nat.le_of_succ_le hk)
      by_cases hjk : j.val < k
      · have hne : (⟨k, hk⟩ : Fin n) ≠ j := by
          intro h; have hv : k = j.val := congrArg Fin.val h; omega
        have hlt : j.val < k + 1 := by omega
        have heq := hother ⟨k, hk⟩ hne
        simp only [hjk, hlt, ↓reduceIte] at hprev ⊢
        omega
      · by_cases heq : j.val = k
        · have hfin : (⟨k, hk⟩ : Fin n) = j := Fin.ext heq.symm
          have hlt : j.val < k + 1 := by omega
          simp only [hjk, hlt, ↓reduceIte, hfin] at hprev ⊢
          omega
        · have hne : (⟨k, hk⟩ : Fin n) ≠ j := by
            intro h; have hv : k = j.val := congrArg Fin.val h; exact heq hv.symm
          have hlt : ¬ j.val < k + 1 := by omega
          have heq' := hother ⟨k, hk⟩ hne
          simp only [hjk, hlt, ↓reduceIte] at hprev ⊢
          omega
  have h := haux n (Nat.le_refl n)
  simp only [j.isLt, ↓reduceIte] at h
  exact h

theorem finSum_swap {n : Nat} (g : Fin n → Nat) (a b : Fin n) (hab : a ≠ b) :
    finSum n (fun i => if i = a then g b else if i = b then g a else g i) = finSum n g := by
  let g1 : Fin n → Nat := fun i => if i = a then g b else g i
  let g2 : Fin n → Nat := fun i => if i = a then g b else if i = b then g a else g i
  have h1 : finSum n g1 + g a = finSum n g + g b := by
    have := finSum_update_eq g1 g a (fun i hi => by simp [g1, hi])
    simp only [g1, ↓reduceIte] at this
    exact this
  have h2 : finSum n g2 + g b = finSum n g1 + g a := by
    have := finSum_update_eq g2 g1 b (fun i hi => by simp [g1, g2, hi])
    simp only [g1, g2, hab.symm, ↓reduceIte] at this
    exact this
  change finSum n g2 = finSum n g
  omega

/-- Exact rank change formula for stepMass d (for n ≥ 4). -/
theorem rank_stepMass_d (n : Nat) (hn : n ≥ 4) (m : Mass n) :
    (m ⟨0, by omega⟩ = 0 ∨ m ⟨n - 1, by omega⟩ = 0 →
      rank n (stepMass n .d m) = rank n m) ∧
    (m ⟨0, by omega⟩ > 0 ∧ m ⟨n - 1, by omega⟩ > 0 →
      rank n (stepMass n .d m) + 1 = rank n m) := by
  let g : Fin n → Nat := fun x => if m x > 0 then 1 else 0
  let i0 : Fin n := ⟨0, by omega⟩
  let i3 : Fin n := ⟨n - 3, by omega⟩
  let i2 : Fin n := ⟨n - 2, by omega⟩
  let i1 : Fin n := ⟨n - 1, by omega⟩
  let gSwap : Fin n → Nat := fun x => if x = i3 then g i2 else if x = i2 then g i3 else g x
  have hSwap : finSum n gSwap = finSum n g :=
    finSum_swap g i3 i2 (by intro h; have hv : n - 3 = n - 2 := congrArg Fin.val h; omega)
  let gD : Fin n → Nat := fun x => if stepMass n .d m x > 0 then 1 else 0
  let gMid : Fin n → Nat := fun x => if x = i0 then gD i0 else gSwap x
  have hMid1 : finSum n gD + gMid i1 = finSum n gMid + gD i1 := by
    apply finSum_update_eq
    intro x hx1
    by_cases hx0 : x = i0
    · simp [gMid, hx0]
    · simp only [gMid, hx0, ↓reduceIte]
      have hx0v : x.val ≠ 0 := fun hv => hx0 (Fin.ext hv)
      have hx1v : x.val ≠ n - 1 := fun hv => hx1 (Fin.ext hv)
      simp only [gD, gSwap, g]
      rw [stepMass_d n hn m x, if_neg hx0v, if_neg hx1v]
      by_cases hx3 : x.val = n - 3
      · have hxf : x = i3 := Fin.ext hx3
        rw [if_pos hx3, if_pos hxf]
      · rw [if_neg hx3]
        have hne3 : x ≠ i3 := fun h => hx3 (congrArg Fin.val h)
        rw [if_neg hne3]
        by_cases hx2 : x.val = n - 2
        · have hxf : x = i2 := Fin.ext hx2
          rw [if_pos hx2, if_pos hxf]
        · have hne2 : x ≠ i2 := fun h => hx2 (congrArg Fin.val h)
          rw [if_neg hx2, if_neg hne2]
  have hMid2 : finSum n gMid + gSwap i0 = finSum n gSwap + gD i0 := by
    have := finSum_update_eq gMid gSwap i0 (fun x hx => by simp [gMid, hx])
    simp only [gMid, ↓reduceIte] at this
    exact this
  have hgDi0 : gD i0 = if m i0 + m i1 > 0 then 1 else 0 := by
    simp only [gD]; rw [stepMass_d n hn m i0]; simp [i0, i1]
  have hgDi1 : gD i1 = 0 := by
    simp only [gD]; rw [stepMass_d n hn m i1]
    have h10 : (n - 1 : Nat) ≠ 0 := by omega
    simp [i1, h10]
  have hgMidi1 : gMid i1 = g i1 := by
    have h10 : i1 ≠ i0 := by intro h; have hv : n - 1 = 0 := congrArg Fin.val h; omega
    have h13 : i1 ≠ i3 := by intro h; have hv : n - 1 = n - 3 := congrArg Fin.val h; omega
    have h12 : i1 ≠ i2 := by intro h; have hv : n - 1 = n - 2 := congrArg Fin.val h; omega
    simp [gMid, gSwap, h10, h13, h12]
  have hgSwapi0 : gSwap i0 = g i0 := by
    have h03 : i0 ≠ i3 := by intro h; have hv : 0 = n - 3 := congrArg Fin.val h; omega
    have h02 : i0 ≠ i2 := by intro h; have hv : 0 = n - 2 := congrArg Fin.val h; omega
    simp [gSwap, h03, h02]
  change (m i0 = 0 ∨ m i1 = 0 → finSum n gD = finSum n g) ∧
         (m i0 > 0 ∧ m i1 > 0 → finSum n gD + 1 = finSum n g)
  rw [hgDi1, hgMidi1] at hMid1
  rw [hgSwapi0, hSwap, hgDi0] at hMid2
  have hgi0 : g i0 = if m i0 > 0 then 1 else 0 := rfl
  have hgi1 : g i1 = if m i1 > 0 then 1 else 0 := rfl
  rw [hgi1] at hMid1
  rw [hgi0] at hMid2
  constructor
  · intro h01
    rcases h01 with h0 | h1
    · rw [h0] at hMid2
      by_cases hm1 : m i1 > 0 <;> simp [hm1] at hMid1 hMid2 <;> omega
    · rw [h1] at hMid1 hMid2
      by_cases hm0 : m i0 > 0 <;> simp [hm0] at hMid1 hMid2 <;> omega
  · intro ⟨h0, h1⟩
    have hsum : m i0 + m i1 > 0 := by omega
    simp [h0, h1, hsum] at hMid1 hMid2
    omega

/-- Uniform initial mass and carrier construction word d p^2 d p^2 d. -/
def uniformMass (n : Nat) : Mass n := fun _ => 1

def carrierWord : List Letter := [.d, .p, .p, .d, .p, .p, .d]

def carrierMass (n : Nat) : Mass n := runMass n carrierWord (uniformMass n)

/-- A word is rank-preserving from m if every prefix keeps the same rank. -/
def RankPreserving (n : Nat) (m : Mass n) : List Letter → Prop
  | [] => True
  | ℓ :: w => rank n (stepMass n ℓ m) = rank n m ∧ RankPreserving n (stepMass n ℓ m) w

theorem rankPreserving_append {n : Nat} {m : Mass n} {w₁ w₂ : List Letter} :
    RankPreserving n m (w₁ ++ w₂) ↔
      RankPreserving n m w₁ ∧ RankPreserving n (runMass n w₁ m) w₂ := by
  induction w₁ generalizing m with
  | nil => simp [RankPreserving, runMass]
  | cons ℓ w₁ ih =>
    simp only [List.cons_append, RankPreserving, runMass_cons, ih]
    exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, c⟩⟩

theorem rank_of_rankPreserving {n : Nat} {m : Mass n} {w : List Letter}
    (h : RankPreserving n m w) : rank n (runMass n w m) = rank n m := by
  induction w generalizing m with
  | nil => rfl
  | cons ℓ w ih =>
    rw [runMass_cons, ih h.2, h.1]

/-- Unit strict exit: rank-preserving proper prefix, final letter drops rank by 1. -/
def IsStrictExit (n : Nat) (m₀ mt : Mass n) (w : List Letter) : Prop :=
  ∃ w_pre ℓ, w = w_pre ++ [ℓ] ∧
    RankPreserving n m₀ w_pre ∧
    runMass n w m₀ = mt ∧
    rank n mt + 1 = rank n m₀

/-- Endpoint-shortest strict exit (Paper XXVII Remark 4.3). -/
def IsShortestStrictExit (n : Nat) (m₀ mt : Mass n) (w : List Letter) : Prop :=
  IsStrictExit n m₀ mt w ∧ ∀ w', IsStrictExit n m₀ mt w' → w.length ≤ w'.length

/-- Source-addressed packet at coordinate c after executing word w from the carrier state. -/
def packetAt (n : Nat) (w : List Letter) (c : Fin n) (s : Fin n) : Prop :=
  runAct n (carrierWord ++ w) s = c

/-- For any strict exit w = w_pre ++ [ℓ] (for n ≥ 4), the final letter must be d,
    and both 0 and n-1 have positive mass right before it. -/
theorem strictExit_last_d {n : Nat} (hn : n ≥ 4) {m₀ mt : Mass n} {w : List Letter}
    (h : IsStrictExit n m₀ mt w) :
    ∃ w_pre, w = w_pre ++ [.d] ∧
      RankPreserving n m₀ w_pre ∧
      stepMass n .d (runMass n w_pre m₀) = mt ∧
      (runMass n w_pre m₀) ⟨0, by omega⟩ > 0 ∧
      (runMass n w_pre m₀) ⟨n - 1, by omega⟩ > 0 := by
  rcases h with ⟨w_pre, ℓ, hw, hrp, hrun, hrank⟩
  have hpre_rank := rank_of_rankPreserving hrp
  rw [hw, runMass_append] at hrun
  simp only [runMass_cons, runMass_nil] at hrun
  cases ℓ with
  | p =>
    rw [← hrun, rank_stepMass_p n (by omega), hpre_rank] at hrank
    omega
  | d =>
    refine ⟨w_pre, hw, hrp, hrun, ?_, ?_⟩
    · by_cases h0 : runMass n w_pre m₀ ⟨0, by omega⟩ > 0
      · exact h0
      · have h0' : runMass n w_pre m₀ ⟨0, by omega⟩ = 0 := by omega
        have heq := (rank_stepMass_d n hn (runMass n w_pre m₀)).1 (Or.inl h0')
        rw [hrun, hpre_rank] at heq; omega
    · by_cases h1 : runMass n w_pre m₀ ⟨n - 1, by omega⟩ > 0
      · exact h1
      · have h1' : runMass n w_pre m₀ ⟨n - 1, by omega⟩ = 0 := by omega
        have heq := (rank_stepMass_d n hn (runMass n w_pre m₀)).1 (Or.inr h1')
        rw [hrun, hpre_rank] at heq; omega

end Rime.Paper27.Lossy
