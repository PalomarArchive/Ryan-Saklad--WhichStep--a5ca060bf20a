module

public import WhichStep.Replay.RescueFewTokensStatement
public import WhichStep.Replay.RescueProgramStatement

/-! # Rational data for the linear programs of the third step

The input tables can have a different denominator in each entry. One common denominator
suffices for the right sides of all programs, and its power suffices for all costs.
The bit bound counts the input entries as binary fractions in lowest terms.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)
open scoped Finset

namespace RescueTime

/-- Every row in the next `m` steps is on the grid with denominator `D`. -/
def OnGrid {V : Type*} (K : TokenKernel V) (D : ℕ) : ℕ → List V → Prop
  | 0, _ => True
  | m + 1, h => (∀ b, K h b * D ∈ (⊥ : Subring ℝ)) ∧
      ∀ b, OnGrid K D m (h ++ [b])

/-- The equality matrix has entries in `{-1, 0, 1}`, the right sides have denominator
`D`, and the costs have denominator `D ^ r`. Both numerator bounds are in absolute value. -/
def ProgramData {J E : Type*} (D r B : ℕ) (P : LinearProgram J E Empty ℝ) : Prop :=
  (∀ e j, P.eqRow e j = -1 ∨ P.eqRow e j = 0 ∨ P.eqRow e j = 1) ∧
  (∀ e, ∃ a : ℤ, (a : ℝ) = P.eqRhs e * D ∧ a.natAbs ≤ D) ∧
  (∀ j, ∃ a : ℤ, (a : ℝ) = P.cost j * (D : ℝ) ^ r ∧ a.natAbs ≤ B ^ 2 * D ^ r)

/-- For every choice of the first two joint laws at vertices and every grouping into
bags of at most `B` histories, the two third-step programs have rational data. The
common denominator of all right sides has at most the input bit length plus one bit.
For the costs, its `(j + 2)`-nd power suffices with `j` steps after the third. -/
def ThirdStepProgramBits : Prop :=
  ∀ {n : ℕ} {k : List (Fin n) → Fin n → ℚ},
    IsRowStochastic (fun h b => (k h b : ℝ)) → ∀ (g : List (Fin n) → Bool)
    (j : ℕ) (h h' : List (Fin n)),
    let K : TokenKernel (Fin n) := fun h b => (k h b : ℝ)
    let c := rescues (fun h => if g h then 1 else 0)
    let Q := fun h => ({K h} : Set _)
    ∃ D : ℕ, 0 < D ∧
      D.size ≤ HistoryTree.length (j + 3) (historyTree k g (j + 3) h) +
        HistoryTree.length (j + 3) (historyTree k g (j + 3) h') + 1 ∧
      ∀ P ∈ extremeLaws K h h', ∀ (G : HistoryGroups (Fin n)) (B : ℕ),
        (∀ i < G.count, #(G.group i) ≤ B) →
        ProgramData D (j + 2) B (thirdStepProgram K (pairLow Q Q c j) h h' P G) ∧
        ProgramData D (j + 2) B (thirdStepProgram K (pairHigh Q Q c j) h h' P G)

end RescueTime

end WhichStep.Replay
