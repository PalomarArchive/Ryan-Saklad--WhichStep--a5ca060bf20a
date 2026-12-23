module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card

/-! # Disagreements between the marks of two histories

Each of the possible tests gives a Boolean mark for each history. A test counts against a pair
when it marks the first history false and the second true.
-/

@[expose] public section

namespace WhichStep.Replay

open scoped Finset

/-- The number of tests that mark only the second history, as a cost on a pair of histories. -/
noncomputable def markClash {V : Type*} {N : ℕ} (mark : List V → Fin N → Bool)
    (h h' : List V) : ℝ :=
  (#{r | mark h r = false ∧ mark h' r = true} : ℕ)

end WhichStep.Replay
