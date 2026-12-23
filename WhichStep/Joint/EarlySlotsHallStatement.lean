module

public import WhichStep.Joint.PassHallProgramStatement

/-! # Integer Hall tests for total variation charges on finite schedules

Each subset of envelopes has two upper bounds on its required mass. One comes
from the admissible answers, the other from the empirical schedule plus the
allowed variation. Taking the smaller leaves the ordinary Hall matrix.
-/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Replay Basic.Probability

variable {E : Type} [DecidableEq E] {M : ℕ}

/-- Number of slots occupied by a member of `S`. -/
def slotCount (σ : Fin M → E) (S : Finset E) : ℕ :=
  ∑ i, if σ i ∈ S then 1 else 0

/-- The combined bound after clearing the denominators `α`, `M` and `N`. -/
def chargeCap (α : ℕ) (cap : Finset E → ℕ) (σ : Fin M → E) (N j : ℕ)
    (S : Finset E) : ℕ :=
  min (cap S * M * N) (α * (slotCount σ S * N + j * M))

/-- Use the ordinary Hall feasibility test with zero cost. -/
noncomputable def chargeTest [Fintype E] (α : ℕ) (cap : Finset E → ℕ) (σ : Fin M → E)
    (N j : ℕ) : Counted Bool :=
  hallSolve (α * M * N) (chargeCap α cap σ N j) (fun _ => 0) 0

/-- **Fixed size feasibility test for schedule charges.** A positive recorded weight
and an integer table of Hall supplies describe the admissible marginal laws. Testing
the distance from a given schedule adds no variables or inequalities. The arithmetic
and bit bounds cover integer elimination on the combined coefficients. -/
def HallChargeTest : Prop :=
  ∀ {E : Type} [Fintype E] [DecidableEq E] {M N α B : ℕ} {cap : Finset E → ℕ},
    0 < M → 0 < N → 0 < α → α ≤ B → (∀ S, cap S ≤ B) →
    ∀ (σ : Fin M → E) (j : ℕ),
      let result := chargeTest α cap σ N j
      let d := Fintype.card E
      (result.value = true ↔
        ∃ w : E → ℝ, (IsProbVec w ∧ ∀ S : Finset E, (α : ℝ) * ∑ g ∈ S, w g ≤ cap S) ∧
          totalVariation w (pushMass σ (uniformVec (Fin M))) ≤ (j : ℝ) / N) ∧
      result.steps ≤ StateElimination.work d (3 + 2 ^ d + d) ∧
      result.largest.size ≤ ((B * M * N).size + 1) * 2 ^ d

end WhichStep.Joint.EarlySlots
