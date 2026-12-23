module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Feasibility

/-! # Short certificates for the endpoints of the rescue programs -/

@[expose] public section

namespace WhichStep.Replay.RescueTime

open Matrix
open Basic.Feasibility (LinearProgram LinearObjectiveCertificate cofactorLimit)

universe u v

variable {J : Type u} {E : Type v}

/-- Every entry of a program with equalities and nonnegative variables is
an integer of magnitude at most C divided by the same positive D. -/
def CommonScale (P : LinearProgram J E Empty ℝ) (D C : ℕ) : Prop :=
  0 < D ∧ D ≤ C ∧
  (∀ i j, ∃ z : ℤ, P.eqRow i j * (D : ℝ) = z ∧ z.natAbs ≤ C) ∧
  (∀ i, ∃ z : ℤ, P.eqRhs i * (D : ℝ) = z ∧ z.natAbs ≤ C) ∧
  ∀ j, ∃ z : ℤ, P.cost j * (D : ℝ) = z ∧ z.natAbs ≤ C

variable [Fintype J] [Fintype E] [DecidableEq J]

/-- A feasible rational table and matching dual weights, represented by
bounded integers with one shared denominator. Use sign 1 for the upper
endpoint and -1 for the lower endpoint. -/
def EndpointWitness (P : LinearProgram J E Empty ℝ) (C : ℕ) (s v : ℝ) : Prop :=
  let m := Fintype.card (E ⊕ E ⊕ Empty ⊕ J)
  let M := cofactorLimit (m + Fintype.card J + 1) C
  ∃ (d : ℤ) (p : J → ℤ) (q : E ⊕ E ⊕ Empty ⊕ J → ℤ),
    0 < d ∧ d.natAbs ≤ M ∧
    (∀ j, 0 ≤ p j ∧ (p j).natAbs ≤ M) ∧ (∀ i, 0 ≤ q i ∧ (q i).natAbs ≤ M) ∧
    let x := fun j => (p j : ℝ) / d
    let y := fun i => (q i : ℝ) / d
    P.IsFeasible x ∧ P.cost ⬝ᵥ x = v ∧
      LinearObjectiveCertificate P.inequalityRows P.inequalityRhs (s • P.cost) (s * v) y

/-- For either sign, the short primal and dual witnesses certify exactly the
corresponding endpoint. Nonempty bounded programs attain both endpoints. -/
def RescueOptimalityCertificates : Prop :=
  ∀ {J : Type u} {E : Type v} [Fintype J] [Fintype E] [DecidableEq J]
    (P : LinearProgram J E Empty ℝ) {D C : ℕ}, CommonScale P D C →
    (∀ v, (IsLeast P.values v ↔ EndpointWitness P C (-1) v) ∧
      (IsGreatest P.values v ↔ EndpointWitness P C 1 v)) ∧
    (P.IsSolvable → BddBelow P.values → BddAbove P.values →
      ∃ low high, IsLeast P.values low ∧ IsGreatest P.values high ∧
        EndpointWitness P C (-1) low ∧ EndpointWitness P C 1 high)

end WhichStep.Replay.RescueTime
