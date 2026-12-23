module

public import WhichStep.Replay.RescueFewStatesStatement
public import WhichStep.Replay.StateEliminationStatement

/-! # Integer data and the cost of a test in the grid pass -/

@[expose] public section

namespace WhichStep.Replay.StateAgent

open Basic.Probability (IsProbVec)
open Counted

/-- Rows for both signs of each marginal, the two grid constraints per state
pair, and one sign constraint per simultaneous choice of successors. -/
abbrev TransitionRow (X : Type) := (X × X) ⊕ (X × X) ⊕ (X × X × Bool) ⊕ (X → X)

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq X] {N : ℕ}

/-- One integer coefficient after multiplying the whole inequality by D. -/
def transitionCoeff (D : ℕ) (i' : GridTable X N) (e : TransitionRow X) (ψ : X → X) : ℤ :=
  match e with
  | .inl (x,y) => if ψ x = y then D else 0
  | .inr (.inl (x,y)) => if ψ x = y then -(D : ℤ) else 0
  | .inr (.inr (.inl (x,y,s))) =>
    (D : ℤ) * ((if s then 2 else -2) * (i' (ψ x) (ψ y) : ℕ))
  | .inr (.inr (.inr φ)) => if φ = ψ then -(D : ℤ) else 0

/-- The numerator for the entire set of tokens sending x to y. -/
def transitionSum (M : X → V → ℕ) (next : X → V → X) (x y : X) : ℕ :=
  ∑ b, if next x b = y then M x b else 0

/-- The corresponding integer right side. -/
def transitionRhs (D : ℕ) (M : X → V → ℕ) (next : X → V → X)
    (i : GridTable X N) (e : TransitionRow X) : ℤ :=
  match e with
  | .inl (x,y) => transitionSum M next x y
  | .inr (.inl (x,y)) => -(transitionSum M next x y : ℤ)
  | .inr (.inr (.inl (x,y,s))) => (D : ℤ) * ((if s then 2 else -2) * (i x y : ℕ) + 1)
  | .inr (.inr (.inr _)) => 0

/-- Fill the integer system and solve it. A coefficient reserves three operations
per state for comparing maps, plus eight for lookup, branching and arithmetic.
A right side reserves four operations per token for two reads, a comparison and
an addition, plus eight for the grid and sign arithmetic. Table writes and
address sizes are counted by the table constructor. Partial sums in a marginal
are nonnegative and bounded by its full sum. -/
noncomputable def testTransitions (D : ℕ) (M : X → V → ℕ) (next : X → V → X)
    (i' i : GridTable X N) : Counted Bool := do
  let a ← table fun e => table fun ψ =>
    let v := transitionCoeff D i' e ψ
    (⟨v, 3 * Fintype.card X + 8, max (2 * N + 1) v.natAbs⟩ : Counted ℤ)
  let b ← table fun e =>
    let v := transitionRhs D M next i e
    (⟨v, 4 * Fintype.card V + 8, max (Fintype.card V) (max D (max (2 * N + 1) v.natAbs))⟩ :
      Counted ℤ)
  StateElimination.solve (Matrix.of a) b

/-- Arithmetic cost for a grid test with k states and q tokens. -/
def transitionWork (k q : ℕ) : ℕ :=
  let d := k ^ k
  let rows := 4 * k ^ 2 + d
  rows * (d * (3 * k + 8 + 1) + 1) + (rows * (4 * q + 8 + 1) +
    StateElimination.work d rows)

/-- Bit bound for writing the input and solving a grid test. -/
def transitionBits (k q N D : ℕ) : ℕ :=
  max (4 * k ^ 2 + k ^ k).size (max q.size ((D.size + N.size + 2) * 2 ^ (k ^ k)))

/-- The integer test on a single step of a rational state agent decides exactly
the real feasibility question. The operation bound is affine in the token
count for fixed k, and the bit bound is linear in the input and grid bit sizes. -/
def TransitionTest : Prop :=
  ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X) (r D : ℕ) (M : X → V → ℕ) {N : ℕ}, 0 < D → 0 < N →
    (∀ x, IsProbVec (A.law r x)) → (∀ x b, (D : ℝ) * A.law r x b = M x b) →
    ∀ i' i : GridTable X N,
      let t := testTransitions D M (A.next r) i' i
      (t.value = true ↔ (A.gridProgram N r i' i).IsSolvable) ∧
      t.steps ≤ transitionWork (Fintype.card X) (Fintype.card V) ∧
      t.largest.size ≤ transitionBits (Fintype.card X) (Fintype.card V) N D

end WhichStep.Replay.StateAgent
