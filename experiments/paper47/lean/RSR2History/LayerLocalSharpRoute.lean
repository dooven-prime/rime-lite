import RSR2History.ForestGapTerminalReplay

/-! Transport the sharp all-upper route without moving the lower layer.
Auxiliary names duplicate one upper atom; no occupied site is added. -/
namespace RSR2History
open RSR2.Parametric

private structure UpperCover (P : Placement n) (f : Fin n → Fin n) : Prop where
  upper : ∀ a, (P (f a)).1 = true
  fixed : ∀ a, (P a).1 = true → f a = a

private theorem UpperCover.occupied {P : Placement n} {f : Fin n → Fin n}
    (h : UpperCover P f) (q : Fin n) :
    occupiedAt (P ∘ f) true q ↔ occupiedAt P true q := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨f a, ha⟩
  · rintro ⟨a, ha⟩
    have hu := congrArg Prod.fst ha
    exact ⟨a, by simpa [packet, Function.comp_def, h.fixed a hu] using ha⟩

private theorem UpperCover.signature {P : Placement n} {f : Fin n → Fin n}
    (h : UpperCover P f) :
    cyclicSignature (P ∘ f) true =
      (cyclicSignature P true).map (fun B => Finset.univ.filter fun a => f a ∈ B) := by
  have hs : occupiedSites (P ∘ f) true = occupiedSites P true := by
    unfold occupiedSites
    apply List.filter_congr
    intro q _
    have he := (packetAt_nonempty (P ∘ f) true q).trans
      ((h.occupied q).trans (packetAt_nonempty P true q).symm)
    rw [Finset.nonempty_iff_ne_empty, Finset.nonempty_iff_ne_empty] at he
    by_cases hp : packetAt P true q = ∅
    · have hh : packetAt (P ∘ f) true q = ∅ := by
        by_contra hn
        exact (he.mp hn) hp
      simp [hp, hh]
    · exact ((bne_iff_ne).mpr (he.mpr hp)).trans ((bne_iff_ne).mpr hp).symm
  simp only [signature_eq_occupied_map, hs, List.map_map]
  congr 1
  funext q
  ext a
  simp [Function.comp_def]

private theorem UpperCover.rotate {P : Placement n} {f : Fin n → Fin n}
    (h : UpperCover P f) (hn : 0 < n) : UpperCover (rotate n hn P true) f := by
  refine ⟨fun a => by simp [RSR2.Parametric.rotate, h.upper a], ?_⟩
  intro a ha
  apply h.fixed
  by_contra hb
  simp [RSR2.Parametric.rotate, hb] at ha

private theorem UpperCover.collapse {P : Placement n} {f : Fin n → Fin n}
    (h : UpperCover P f) (hn : 1 < n) : UpperCover (collapse n hn P true) f := by
  constructor
  · intro a
    unfold RSR2.Parametric.collapse
    split
    · rfl
    · exact h.upper a
  · intro a ha
    apply h.fixed
    unfold RSR2.Parametric.collapse at ha
    split at ha
    · exact congrArg Prod.fst (by assumption : P a = (true, site1 n hn))
    · exact ha

private theorem upperCover_silent {n : Nat} (hn : 1 < n)
    {P U : Placement n} {f : Fin n → Fin n} (cover : UpperCover P f)
    {w : List Letter} (h : runLogged n hn (P ∘ f) w = some (U, [])) :
    ∃ R v, runLogged n hn P v = some (R, []) ∧ v.length ≤ w.length ∧
      R ∘ f = U ∧ ∀ a, (R a).1 = (P a).1 ∧ ((P a).1 = false → R a = P a) := by
  classical
  induction w generalizing P with
  | nil =>
      have he : P ∘ f = U := by simpa [runLogged] using h
      exact ⟨P, [], rfl, le_rfl, he, fun _ => ⟨rfl, fun _ => rfl⟩⟩
  | cons letter rest ih =>
      have noneLower (q : Fin n) : ¬ occupiedAt (P ∘ f) false q :=
        fun ⟨a, ha⟩ => by
          have he : (P (f a)).1 = false := congrArg Prod.fst ha
          simp [cover.upper a] at he
      cases letter with
      | v => simp [runLogged, step, liftGuard, noneLower] at h
      | p layer =>
          cases layer with
          | false =>
              have idle : rotate n (by omega) (P ∘ f) false = P ∘ f := by
                funext a
                simp [rotate, Function.comp_def, cover.upper a]
              rw [runLogged, step_p, idle] at h
              have ht : runLogged n hn (P ∘ f) rest = some (U, []) := by
                cases hr : runLogged n hn (P ∘ f) rest <;>
                  simpa [hr, emittedEvents] using h
              obtain ⟨R, v, hr, hl, he, hkeep⟩ := ih cover ht
              exact ⟨R, v, hr, by simp; omega, he, hkeep⟩
          | true =>
              let S := rotate n (by omega) P true
              have ht : runLogged n hn (S ∘ f) rest = some (U, []) := by
                rw [runLogged, step_p] at h
                change (some (S ∘ f)).bind _ = _ at h
                cases hr : runLogged n hn (S ∘ f) rest <;>
                  simpa [hr, emittedEvents] using h
              obtain ⟨R, v, hr, hl, he, hkeep⟩ := ih (cover.rotate _) ht
              refine ⟨R, .p true :: v, by simp [runLogged, step_p, S, hr, emittedEvents],
                by simpa using hl, he, fun a => ?_⟩
              by_cases ha : (P a).1 = true
              · simpa [S, rotate, ha] using hkeep a
              · simpa [S, rotate, ha] using hkeep a
      | d layer =>
          cases layer with
          | false =>
              have idle : collapse n hn (P ∘ f) false = P ∘ f := by
                funext a
                have he : P (f a) ≠ (false, site1 n hn) := fun ha =>
                  Bool.noConfusion ((cover.upper a).symm.trans (congrArg Prod.fst ha))
                simp [collapse, he]
              rw [runLogged, step_d, idle] at h
              have ht : runLogged n hn (P ∘ f) rest = some (U, []) := by
                cases hr : runLogged n hn (P ∘ f) rest <;>
                  simpa [hr, emittedEvents, noneLower] using h
              obtain ⟨R, v, hr, hl, he, hkeep⟩ := ih cover ht
              exact ⟨R, v, hr, by simp; omega, he, hkeep⟩
          | true =>
              let S := collapse n hn P true
              rw [runLogged, step_d] at h
              change (some (S ∘ f)).bind _ = _ at h
              cases ht : runLogged n hn (S ∘ f) rest with
              | none => simp [ht] at h
              | some output =>
                  obtain ⟨U', H⟩ := output
                  simp only [Option.bind_some, ht, Option.map_some, Option.some.injEq,
                    Prod.mk.injEq, List.append_eq_nil_iff] at h
                  obtain ⟨rfl, hs, rfl⟩ := h
                  obtain ⟨R, v, hr, hl, he, hkeep⟩ := ih (cover.collapse hn) ht
                  have hem : emittedEvents n hn P (.d true) = [] := by
                    simpa [emittedEvents, cover.occupied] using hs
                  refine ⟨R, .d true :: v, by simp [runLogged, step_d, S, hr, hem],
                    by simpa using hl, he, fun a => ?_⟩
                  by_cases ha : P a = (true, site1 n hn)
                  · simpa [S, collapse, ha] using hkeep a
                  · simpa [S, collapse, ha] using hkeep a

/-- An occupied upper port zero suffices for sharp terminal routing, with
the literal lower coordinates fixed. The returned word is a genuine silent
execution in the mixed placement, not an action on a quotient. -/
theorem layerLocal_upper_terminal_route {n : Nat} [NeZero n] (hn : 1 < n)
    {P Q : Placement n}
    (lower : ∀ a, (P a).1 = false ↔ (Q a).1 = false)
    (fixed : ∀ a, (P a).1 = false → P a = Q a)
    (port : (packetAt P true 0).Nonempty)
    (same : (cyclicSignature P true).IsRotated (cyclicSignature Q true))
    (hr : 2 ≤ layerRank P true) :
    ∃ w, runLogged n hn P w = some (Q, []) ∧
      w.length ≤ n*(n-1)-(n-layerRank P true)^2 := by
  obtain ⟨anchor, ha⟩ := port
  have hu : (P anchor).1 = true := congrArg Prod.fst (mem_packetAt _ _ _ _ |>.mp ha)
  have layers (a : Fin n) : (P a).1 = (Q a).1 := by
    have he := lower a
    cases hp : (P a).1 <;> cases hq : (Q a).1 <;> simp [hp, hq] at he ⊢
  let f : Fin n → Fin n := fun a => if (P a).1 = true then a else anchor
  have hP : UpperCover P f := by
    refine ⟨fun a => ?_, fun a ha => by simp [f, ha]⟩
    by_cases ha : (P a).1 = true <;> simp [f, ha, hu]
  have hQ : UpperCover Q f :=
    ⟨fun a => (layers (f a)).symm.trans (hP.upper a),
      fun a ha => hP.fixed a ((layers a).trans ha)⟩
  have same' : (cyclicSignature (P ∘ f) true).IsRotated (cyclicSignature (Q ∘ f) true) := by
    rw [hP.signature, hQ.signature]
    obtain ⟨k, hk⟩ := same
    exact ⟨k, by rw [← List.map_rotate, hk]⟩
  have rank : (occupiedSites (P ∘ f) true).length = layerRank P true := by
    rw [← layerRank_eq_occupied_length]
    change (cyclicSignature (P ∘ f) true).length = (cyclicSignature P true).length
    rw [hP.signature, List.length_map]
  letI : NeZero (layerRank P true) := ⟨by omega⟩
  obtain ⟨src⟩ := forestTerminalSource_of_occupied (P ∘ f) hP.upper
    ((packetAt_nonempty _ _ _).mpr ((hP.occupied _).mpr
      ((packetAt_nonempty _ _ _).mp ⟨anchor, ha⟩))) rank
  obtain ⟨w, hw, hl⟩ := src.terminal_route hn hr same'
  obtain ⟨R, v, hv, hlen, he, hkeep⟩ := upperCover_silent hn hP hw
  have hRQ : R = Q := by
    funext a
    cases h : (P a).1 with
    | false => exact ((hkeep a).2 h).trans (fixed a h)
    | true => simpa [Function.comp_def, hP.fixed a h] using congrFun he a
  exact ⟨v, hRQ ▸ hv, hlen.trans hl⟩

end RSR2History
