module

public import Mathlib
public import WhichStep.Joint.GroupWordStatement

/-! # Positivity of the denominator for a nonempty failed run -/

@[expose] public section

namespace WhichStep.Joint

open Replay
open scoped Finset

/-! ### The first recorded answer has positive probability -/

/-- The denominator of an agent with a possible run and at least one step is positive. -/
theorem IsFailedRun.denominator_pos {A : AgentTable} {s : Fin A.steps → Fin A.tokens}
    (run : IsFailedRun A s) (pos : 0 < A.steps) : 0 < A.denominator := by
  refine Nat.pos_of_ne_zero fun zero => ?_
  have some := run.observed ⟨0, pos⟩
  rw [AgentTable.kernel, zero, Nat.cast_zero, div_zero] at some
  exact lt_irrefl _ some

end WhichStep.Joint
