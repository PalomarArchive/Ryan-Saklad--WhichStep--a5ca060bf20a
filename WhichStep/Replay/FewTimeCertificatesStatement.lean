module

public import WhichStep.Replay.FewTimeStatement
public import WhichStep.Replay.RescueTimeEndpointStatement

/-! # Certificates for the complete interval -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (cofactorLimit)
open RescueTime (EndpointWitness CommonScale ShortRatio)
open scoped Finset

open Classical in
/-- A pair of integer certificates for the two ends in one candidate program. -/
def Attested {V : Type} (F : PairFlow V) (D : ℕ) (c : List V → List V → ℝ)
    (lo hi : ℝ) : Prop :=
  let C := (1 + Fintype.card F.Labels) * D ^ 2
  EndpointWitness (F.program c) C (-1) lo ∧ EndpointWitness (F.program c) C 1 hi

/-- For rational rows, a proposed interval equals the rescue range exactly when
bounded integer witnesses certify both endpoints of each candidate program and
the overall minimum and maximum agree with the proposed endpoints. The
continuation has three to five steps, or both reachable trees satisfy
`OrderedChances` from four steps beyond the starting histories. -/
def FlowCertificates : Prop :=
  ∀ {n : ℕ} {k : List (Fin n) → Fin n → ℚ},
    let K : TokenKernel (Fin n) := fun h b => (k h b : ℝ)
    IsRowStochastic K → ∀ (g : List (Fin n) → Bool),
    let G := fun h => if g h then (1 : ℝ) else 0
    ∀ {h h' : List (Fin n)}, h.length = h'.length → h ≠ h' →
    ∀ {j : ℕ}, (j ≤ 2 ∨
      OrderedChances K G (h.length + (3 + j)) {w | Reaches K h w} (h.length + 4) ∧
      OrderedChances K G (h.length + (3 + j)) {w | Reaches K h' w} (h.length + 4)) →
    let S := twoStepSearch K h h'
    let F := fun P => (initial K h h' P).unroll K j
    ∃ D : ℕ, 0 < D ∧
      D.size ≤ HistoryTree.length (j + 3) (historyTree k g (j + 3) h) +
        HistoryTree.length (j + 3) (historyTree k g (j + 3) h') + 1 ∧
      (∀ P ∈ S, CommonScale ((F P).program (rescues G)) (D ^ 2)
        ((1 + Fintype.card (F P).Labels) * D ^ 2)) ∧
      ∀ low high : ℝ, pairValues K (rescues G) (3 + j) h h' = Set.Icc low high ↔
        ∃ a b : TwoStepLaws (Fin n) → ℝ, (∀ P ∈ S, Attested (F P) D (rescues G) (a P) (b P)) ∧
          IsLeast (a '' (S : Set _)) low ∧ IsGreatest (b '' (S : Set _)) high

/-- Under the same horizon or ordering hypothesis as `FlowCertificates`, the
expanded programs, coefficients, witnesses and rational endpoints have
polynomial size in the combined length of the two explicit trees at fixed
support bounds. The exponent is independent of the horizon. -/
def FlowRatio : Prop :=
  ∀ {n : ℕ} {k : List (Fin n) → Fin n → ℚ},
    let K : TokenKernel (Fin n) := fun h b => (k h b : ℝ)
    IsRowStochastic K → ∀ (g : List (Fin n) → Bool),
    let G := fun h => if g h then (1 : ℝ) else 0
    ∀ {h h' : List (Fin n)}, h.length = h'.length → h ≠ h' →
    ∀ {j : ℕ}, (j ≤ 2 ∨
      OrderedChances K G (h.length + (3 + j)) {w | Reaches K h w} (h.length + 4) ∧
      OrderedChances K G (h.length + (3 + j)) {w | Reaches K h' w} (h.length + 4)) →
    ∀ {n₁ n₂ : ℕ}, #{b | 0 < K h b} ≤ n₁ → #{b | 0 < K h' b} ≤ n₁ →
    (∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂) →
    (∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) →
    let L := HistoryTree.length (j + 3) (historyTree k g (j + 3) h) +
      HistoryTree.length (j + 3) (historyTree k g (j + 3) h') + 1
    let B := 2 * n₁ * n₂
    let A := (1 + B * L + L ^ B + L ^ B + L ^ B * B ^ 2) * L ^ 4
    let N := 2 * A + 2
    let H := (2 + B ^ 2).size + L * 2
    let bits := (N.size + H) * N + 1
    ∃ (D : ℕ) (low high : ℝ), 0 < D ∧ D.size ≤ L ∧
      low ≤ high ∧ pairValues K (rescues G) (3 + j) h h' = Set.Icc low high ∧
      ShortRatio bits low ∧ ShortRatio bits high ∧
      ∀ P ∈ twoStepSearch K h h',
        let F := (initial K h h' P).unroll K j
        let C := (1 + Fintype.card F.Labels) * D ^ 2
        let m := Fintype.card (F.Eqn ⊕ F.Eqn ⊕ Empty ⊕ F.Col) + Fintype.card F.Col + 1
        F.size ≤ A ∧ C.size ≤ H ∧ (cofactorLimit m C).size ≤ bits ∧
          CommonScale (F.program (rescues G)) (D ^ 2) C ∧
          ∃ a b, Attested F D (rescues G) a b ∧ low ≤ a ∧ b ≤ high

end WhichStep.Replay.FewTime
