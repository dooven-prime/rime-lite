import Paper27.Relation
import Paper27.LossyFamily

/-!
# Loss of packet identity in the endpoint quotient

For every `n ≥ 7`, the concrete unit-strict-exit family of `Paper27.Lossy`
(`lossy_endpoint_quotient_all_n`) is packaged as representatives of the
single-shortest-word endpoint quotient.  The quotient map sends a representative
(an endpoint-shortest strict exit from the carrier state) to its mass endpoint,
and the source-addressed observable is the fused packet at coordinate `0`.
The two tied shortest exits supplied by `lossy_endpoint_quotient_all_n` then
form a `Rime.Paper27.LossyQuotientWitness`, and
`Rime.Paper27.no_factor_of_lossy_witness` yields that the packet observable does
not factor through the endpoint quotient (Paper XXVII, Theorem 4.3).
-/

namespace Rime.Paper27.Lossy

/-- A representative of the single-shortest-word endpoint quotient: a word that is an
endpoint-shortest unit strict exit from the carrier state `carrierMass n` to some
mass endpoint `endpoint`. -/
structure ShortestStrictExitRep (n : Nat) where
  endpoint : Mass n
  word : List Letter
  shortest : IsShortestStrictExit n (carrierMass n) endpoint word

/-- The endpoint quotient `q`: forget the word and keep only the mass endpoint. -/
def endpointQuotient {n : Nat} (r : ShortestStrictExitRep n) : Mass n := r.endpoint

/-- The source-addressed observable `obs`: the fused packet at coordinate `0`. -/
def packetObservable {n : Nat} (hn : n ≥ 1) (r : ShortestStrictExitRep n) : Fin n → Prop :=
  packetAt n r.word ⟨0, hn⟩

/-! The explicit tied representatives, chosen by the same case split
(`n = 7`, `n = 8`, `n = 9`, `n ≥ 10`) as in the proof of
`lossy_endpoint_quotient_all_n`.  For `n < 7` the value is irrelevant. -/

def lossyRep₁ : (n : Nat) → n ≥ 7 → ShortestStrictExitRep n
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, hn => absurd hn (by omega)
  | 3, hn => absurd hn (by omega)
  | 4, hn => absurd hn (by omega)
  | 5, hn => absurd hn (by omega)
  | 6, hn => absurd hn (by omega)
  | 7, _ => ⟨mt_7, w1_7, case_n7.1⟩
  | 8, _ => ⟨mt_8, w2_8, case_n8.2.1⟩
  | 9, _ => ⟨mtSpec 9, w2Gen 9, case_n9.2.1⟩
  | k + 10, _ => ⟨mtSpec (k + 10), w2Gen (k + 10), w2Gen_isShortestStrictExit (k + 10) (by omega)⟩

def lossyRep₂ : (n : Nat) → n ≥ 7 → ShortestStrictExitRep n
  | 0, hn => absurd hn (by omega)
  | 1, hn => absurd hn (by omega)
  | 2, hn => absurd hn (by omega)
  | 3, hn => absurd hn (by omega)
  | 4, hn => absurd hn (by omega)
  | 5, hn => absurd hn (by omega)
  | 6, hn => absurd hn (by omega)
  | 7, _ => ⟨mt_7, w2_7, case_n7.2.1⟩
  | 8, _ => ⟨mt_8, w1_8, case_n8.1⟩
  | 9, _ => ⟨mtSpec 9, w1Gen 9, case_n9.1⟩
  | k + 10, _ => ⟨mtSpec (k + 10), w1Gen (k + 10), w1Gen_isShortestStrictExit (k + 10) (by omega)⟩

/-- The explicit representatives are tied (same mass endpoint) and carry distinct
coordinate-`0` packets, for every `n ≥ 7`. -/
theorem lossyRep_tied_and_separated (n : Nat) (hn : n ≥ 7) :
    (lossyRep₁ n hn).endpoint = (lossyRep₂ n hn).endpoint ∧
    ∃ s : Fin n, packetAt n (lossyRep₁ n hn).word ⟨0, by omega⟩ s ∧
      ¬ packetAt n (lossyRep₂ n hn).word ⟨0, by omega⟩ s := by
  match n, hn with
  | 7, _ => exact ⟨rfl, case_n7.2.2.2⟩
  | 8, _ => exact ⟨rfl, case_n8.2.2.2⟩
  | 9, _ => exact ⟨rfl, case_n9.2.2.2⟩
  | k + 10, _ =>
    exact ⟨rfl, ⟨⟨k + 2, by omega⟩, packet_separation_ge9 (k + 10) (by omega)⟩⟩

/-- The tied strict exits witness loss of the coordinate-`0` packet under the
endpoint quotient. -/
def endpoint_quotient_witness (n : Nat) (hn : n ≥ 7) :
    LossyQuotientWitness (endpointQuotient (n := n)) (packetObservable (n := n) (by omega)) where
  w₁ := lossyRep₁ n hn
  w₂ := lossyRep₂ n hn
  same_endpoint := (lossyRep_tied_and_separated n hn).1
  diff_observable := by
    intro h
    rcases (lossyRep_tied_and_separated n hn).2 with ⟨s, hs1, hs2⟩
    have hs : packetAt n (lossyRep₁ n hn).word ⟨0, by omega⟩ s =
        packetAt n (lossyRep₂ n hn).word ⟨0, by omega⟩ s := congrFun h s
    exact hs2 (hs ▸ hs1)

/-- For every `n ≥ 7`, no map from mass endpoints to coordinate-`0` packets
recovers the packet observable on all endpoint-shortest strict exits. -/
theorem endpoint_quotient_no_factor_all_n (n : Nat) (hn : n ≥ 7) :
    ¬ (∃ f : Mass n → (Fin n → Prop),
        ∀ r : ShortestStrictExitRep n,
          f (endpointQuotient r) = packetObservable (n := n) (by omega) r) :=
  no_factor_of_lossy_witness (endpoint_quotient_witness n hn)

/-- The same conclusion in unfolded form: no `F` satisfies
`F mt = packetAt n w 0` for every endpoint-shortest strict exit `w` to `mt`. -/
theorem endpoint_quotient_no_factor_all_n_unfolded (n : Nat) (hn : n ≥ 7) :
    ¬ ∃ F : Mass n → (Fin n → Prop),
      ∀ (mt : Mass n) (w : List Letter),
        IsShortestStrictExit n (carrierMass n) mt w →
        F mt = packetAt n w ⟨0, by omega⟩ := by
  rintro ⟨F, hF⟩
  apply endpoint_quotient_no_factor_all_n n hn
  exact ⟨F, fun r => hF r.endpoint r.word r.shortest⟩

end Rime.Paper27.Lossy
