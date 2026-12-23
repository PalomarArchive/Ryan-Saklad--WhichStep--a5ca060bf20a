module

public import Mathlib.Data.List.Sections
public import WhichStep.Replay.AgentWordStatement

/-! # Tables given by formulas and the number of histories of a fixed length

`ofNumbers` builds an agent table from a formula for each entry. For an alphabet of size `q`,
`length_histories` counts the `q ^ n` histories of length `n` listed by the table.
-/

@[expose] public section

namespace WhichStep.Replay

namespace AgentTable

/-- The agent with `q` tokens and `T` steps whose tables are given by formulas in numbers, for the
common denominator `N`. -/
abbrev ofNumbers (q T N : ℕ) (p : List ℕ → ℕ → ℕ) (g : List ℕ → Bool) : AgentTable where
  tokens := q
  steps := T
  denominator := N
  parts h a := p (h.map Fin.val) a
  success h := g (h.map Fin.val)

/-! ### Counting histories -/

variable (A : AgentTable)

/-- There are `q ^ n` histories with `n` tokens. -/
theorem length_histories (n : ℕ) : (A.histories n).length = A.tokens ^ n := by
  unfold histories
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.sections, List.length_flatMap]
    simp only [List.length_map, List.length_finRange, List.map_const', List.sum_replicate_nat, ih,
      pow_succ]

end AgentTable

end WhichStep.Replay
