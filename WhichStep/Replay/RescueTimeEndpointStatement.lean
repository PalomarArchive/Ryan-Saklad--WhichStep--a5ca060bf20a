module

public import WhichStep.Replay.RescueFewTokensSearchStatement
public import WhichStep.Replay.RescueProgramStatement
public import WhichStep.Replay.RescueTimeCertificateStatement

/-! # Certifying the exact rescue interval after two bounded supports -/

@[expose] public section

namespace WhichStep.Replay.RescueTime

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open scoped Finset

/-- One enumerated program gives the proposed value. Every enumerated
program has a bounded witness proving that its optimum is no better in
the chosen direction. The sign is -1 for minimization and 1 for maximization. -/
def SearchWitness {V : Type*} [Fintype V] [DecidableEq V] (K : TokenKernel V)
    (h h' : List V) (G : TwoStepLaws V → HistoryGroups V)
    (w : List V → List V → ℝ) (C : ℕ) (s v : ℝ) : Prop :=
  let program := fun P => thirdStepProgram K w h h' P (G P)
  (∃ P ∈ twoStepSearch K h h', EndpointWitness (program P) C s v) ∧
    ∀ P ∈ twoStepSearch K h h', ∃ z, EndpointWitness (program P) C s z ∧ s * z ≤ s * v

/-- A signed numerator and a positive denominator, both of magnitude
representable in the stated number of bits. -/
def ShortRatio (bits : ℕ) (v : ℝ) : Prop :=
  ∃ a b : ℤ, 0 < b ∧ (a : ℝ) = b * v ∧ a.natAbs.size ≤ bits ∧ b.natAbs.size ≤ bits

/-- For rational rows and two bounded initial supports, bounded primal and dual
witnesses certify the two endpoints of the rescue interval. The continuation
has three to five steps, or both reachable trees satisfy `OrderedChances` from
four steps beyond the starting histories. Both endpoints are rational with
polynomial bit length in the input trees for fixed support bounds and horizon. -/
def RescueSearchCertificates : Prop :=
  ∀ {n : ℕ} {k : List (Fin n) → Fin n → ℚ},
    let K : TokenKernel (Fin n) := fun h b => (k h b : ℝ)
    IsRowStochastic K → ∀ (g : List (Fin n) → Bool),
    let f := fun h => if g h then (1 : ℝ) else 0
    ∀ {h h' : List (Fin n)}, h.length = h'.length → h ≠ h' →
    ∀ {j : ℕ}, (j ≤ 2 ∨
      OrderedChances K f (h.length + (3 + j)) {s | Reaches K h s} (h.length + 4) ∧
      OrderedChances K f (h.length + (3 + j)) {s | Reaches K h' s} (h.length + 4)) →
    ∀ {n₁ n₂ : ℕ}, #{b | 0 < K h b} ≤ n₁ → #{b | 0 < K h' b} ≤ n₁ →
    (∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂) →
    (∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) →
    let G := HistoryGroups.search ((2 * n₁ - 1) * n₂) (n₂ + 1) (V := Fin n)
    let Q := fun a => ({K a} : Set _)
    let L := HistoryTree.length (j + 3) (historyTree k g (j + 3) h) +
      HistoryTree.length (j + 3) (historyTree k g (j + 3) h') + 1
    let R := (2 * n₁ - 1) * n₂
    let W := n₂ + 1
    let N := 2 * (R * (1 + W * n + n ^ W)) + 2 * (R * n ^ W) + 2
    let bits := (N.size + ((W ^ 2 + 1).size + L * (j + 3))) * N + 1
    ∃ (D : ℕ) (low high : ℝ), 0 < D ∧ D.size ≤ L ∧
      low ≤ high ∧ pairValues K (rescues f) (3 + j) h h' = Set.Icc low high ∧
      ShortRatio bits low ∧ ShortRatio bits high ∧
      let C := ((n₂ + 1) ^ 2 + 1) * (D * D ^ (j + 2))
      (∀ v, SearchWitness K h h' G (pairLow Q Q (rescues f) j) C (-1) v ↔ v = low) ∧
      (∀ v, SearchWitness K h h' G (pairHigh Q Q (rescues f) j) C 1 v ↔ v = high)

end WhichStep.Replay.RescueTime
