module

public import WhichStep.Replay.StateEliminationStatement

/-! # Integer feasibility tests for a projected envelope program

Every envelope contributes one nonnegative variable. One equation fixes the total mass.
One inequality bounds the cost and one per subset expresses the available answer mass.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Feasibility Replay
open Basic.Probability

variable {E : Type}

/-- Data for an upper threshold on the mean integer area. The additional inequality
labelled by `none` is the threshold test. -/
def hallProgram [DecidableEq E] (α : ℕ) (cap : Finset E → ℕ) (area : E → ℕ)
    (t : ℕ) (R : Type) [CommRing R] : LinearProgram E Unit (Option (Finset E)) R where
  eqRow _ _ := 1
  eqRhs _ := 1
  leRow i e := i.elim' (area e : R) fun S => if e ∈ S then (α : R) else 0
  leRhs i := i.elim' (t : R) fun S => (cap S : R)
  cost e := area e

/-- The division-free feasibility test on these integer rows. -/
noncomputable def hallSolve [Fintype E] [DecidableEq E] (α : ℕ) (cap : Finset E → ℕ)
    (area : E → ℕ) (t : ℕ) : Counted Bool :=
  let P := hallProgram α cap area t ℤ
  StateElimination.solve P.inequalityRows P.inequalityRhs

/-- Exact feasibility, arithmetic work and intermediate bit bound for one threshold.
The expanded matrix has two rows for the equation, one cost row, the subset rows and
one sign row per unknown. Work counts the elimination after supplying the integer data. -/
def HallProgramTest : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] (α : ℕ) (cap : Finset E → ℕ)
    (area : E → ℕ) (t : ℕ) {C : ℕ}, 0 < C → α ≤ C → (∀ S, cap S ≤ C) →
    (∀ e, area e ≤ C) → t ≤ C →
    let d := Fintype.card E
    let result := hallSolve α cap area t
    (result.value = true ↔ ∃ w : E → ℝ, IsProbVec w ∧
      (∀ S : Finset E, (α : ℝ) * ∑ e ∈ S, w e ≤ cap S) ∧ ∑ e, w e * area e ≤ t) ∧
    result.steps ≤ StateElimination.work d (3 + 2 ^ d + d) ∧
    result.largest.size ≤ (C.size + 1) * 2 ^ d

end WhichStep.Joint
