module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Sections
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import WhichStep.Replay.AgentWordStatement

/-! # The tables of an agent as lists of numbers -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Coding (writeUnary)

/-- The tables of an agent as lists of numbers. First come the number of tokens and the common
denominator. Then come the rows of the kernel. The list for the step `r` has a row for every history
of `r` tokens, and a row has an entry for every next token. The last list has the outcomes of all
transcripts. -/
abbrev TableLists := (ℕ × ℕ) × List (List (List ℕ)) × List ℕ

namespace TableLists

/-- The number of tokens. -/
abbrev tokens (y : TableLists) : ℕ := y.1.1

/-- The common denominator of all probabilities. -/
abbrev denominator (y : TableLists) : ℕ := y.1.2

/-- The number of steps. -/
abbrev steps (y : TableLists) : ℕ := y.2.1.length

/-- The word that lists the numbers of the tables and then the numbers in `question`. -/
def word (y : TableLists) (question : List ℕ) : List Bool :=
  ([y.tokens, y.steps, y.denominator] ++ y.2.1.flatten.flatten ++ y.2.2 ++ question).foldr
    writeUnary []

end TableLists

namespace AgentTable

variable (A : AgentTable)

/-! ### The lists of an agent -/

/-- The tables of the agent as lists of numbers. -/
def lists : TableLists :=
  ((A.tokens, A.denominator),
    (List.range A.steps).map fun r => (A.histories r).map fun h =>
      (List.finRange A.tokens).map (A.parts h),
    (A.histories A.steps).map fun h => (A.success h).toNat)

theorem steps_lists : A.lists.steps = A.steps := (List.length_map _).trans List.length_range

/-- The word of the agent with a question, from its lists. -/
theorem word_eq_lists (question : List ℕ) : A.word question = A.lists.word question := by
  have table (H : List (List (Fin A.tokens))) :
      (H ×ˢ List.finRange A.tokens).map (fun x => A.parts x.1 x.2) =
        (H.map fun h => (List.finRange A.tokens).map (A.parts h)).flatten := by
    induction H with
    | nil => rfl
    | cons h H ih =>
      rw [List.product_cons, List.map_append, ih, List.map_cons, List.flatten_cons, List.map_map]
      rfl
  have rows : A.lists.2.1.flatten = ((List.range A.steps).flatMap A.histories).map fun h =>
      (List.finRange A.tokens).map (A.parts h) := by
    rw [List.flatMap_def, List.map_flatten, List.map_map]
    rfl
  rw [TableLists.word, rows, ← table, A.steps_lists]
  rfl

end AgentTable

end WhichStep.Replay
