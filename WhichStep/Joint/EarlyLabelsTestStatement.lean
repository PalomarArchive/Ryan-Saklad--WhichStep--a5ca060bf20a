module

public import WhichStep.Joint.EarlyLabelsProgramStatement
public import WhichStep.Replay.StateEliminationStatement

/-! # Integer feasibility tests for tuple distributions -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open Basic.Feasibility Replay
open EarlySlots EarlyComponents PassGrid
open scoped Classical

set_option synthInstance.maxSize 512

/-- Apply division-free elimination to a program with denominator `D`. The floors read
integer entries when `D` clears the data. The count measures the elimination on the
supplied integer matrix and right side. -/
noncomputable def integerTest {J E I : Type} [Fintype J] [Fintype E] [Fintype I]
    [DecidableEq J] (D : ℕ) (P : LinearProgram J E I ℝ) : Counted Bool :=
  StateElimination.solve
    (Matrix.of fun i j => ⌊(D : ℝ) * P.inequalityRows i j⌋)
    (fun i => ⌊(D : ℝ) * P.inequalityRhs i⌋)

/-- **Bounded integer elimination for the guessed schedules.** With kernel denominator
`F`, mass precision `Q` and split cutoff `a/R`, each depth uses a denominator at most
`F*Q*R`. The dimensions and arithmetic counts depend only on tuple, label and site
counts. The intermediate bit bound also includes the input denominators and the size
of the answer alphabet. This counts feasibility after the integer data are supplied. -/
def GuessTests : Prop :=
  ∀ {V : Type} [Fintype V] {T m M N Q F R : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ (P : CutTree V T), Observed K P.s →
    (∀ h x, ∃ k : ℕ, K h x = k / F) → 0 < Q → 0 < R →
    ∀ (a : ℕ) (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
      (g : Guess m M N Q ((a : ℝ) / R) P),
      let d := Fintype.card (↥P.sites → Label m M N ↥P.special)
      let rows := 2 + 3 * d + P.sites.card * 2 ^ Fintype.card (Label m M N ↥P.special)
      let C := (Fintype.card V + 2) * (F * Q * R)
      ∃ D : ↥P.depths → ℕ,
        let result := fun j => integerTest (D j) (guessProgram K P pen g j)
        (feasible K P pen g ↔ ∀ j, (result j).value = true) ∧
        ∀ j, 0 < D j ∧ D j ≤ F * Q * R ∧
          (result j).steps ≤ StateElimination.work d rows ∧
          (result j).largest.size ≤ (C.size + 1) * 2 ^ d

end WhichStep.Joint.EarlyLabels
