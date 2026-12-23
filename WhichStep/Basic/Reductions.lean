module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.List.GetD

/-! # Three-literal clauses

Each literal gives the sign and index of a variable. A clause holds when at least one
of its literals holds.
-/

@[expose] public section

namespace WhichStep.Basic.Reductions.ThreeColouring

/-- A literal: its sign and the number of its variable. -/
abbrev Literal := Bool × ℕ

/-- A clause with three literals. -/
abbrev Clause := (Literal × Literal) × Literal

/-- The truth values `τ` make one of the three literals of the clause true. -/
def Holds (τ : ℕ → Bool) (c : Clause) : Prop :=
  τ c.1.1.2 = c.1.1.1 ∨ τ c.1.2.2 = c.1.2.1 ∨ τ c.2.2 = c.2.1

/-- The three variables of the clause have numbers below `n`. -/
def Below (n : ℕ) (c : Clause) : Prop :=
  c.1.1.2 < n ∧ c.1.2.2 < n ∧ c.2.2 < n

/-! ### Looking up a clause by index -/

theorem getD_mem {cs : List Clause} {j : ℕ} (hj : j < cs.length) : cs.getD j default ∈ cs := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

end WhichStep.Basic.Reductions.ThreeColouring
