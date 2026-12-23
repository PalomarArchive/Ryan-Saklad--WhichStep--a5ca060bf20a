module

public import Mathlib
public import WhichStep.Replay.AgentWordSize
public import WhichStep.Replay.RangeInNPLists

/-! # The input of a question about an agent, as a typed value -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Coding (writeUnary writeUnary_eq)

/-! ### Lengths -/

/-- A list of numbers in unary has one bit for every unit and one more for every number. -/
theorem length_foldr_writeUnary (l : List ℕ) :
    (l.foldr writeUnary []).length = l.sum + l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldr_cons, writeUnary_eq, List.length_append, List.length_replicate,
      List.length_cons, ih, List.sum_cons, List.length_cons]
    omega

private theorem le_length_of_mem {l : List ℕ} {k : ℕ} (hk : k ∈ l) :
    k ≤ (l.foldr writeUnary []).length := by
  rw [length_foldr_writeUnary]
  exact (List.single_le_sum (fun _ _ => Nat.zero_le _) k hk).trans (Nat.le_add_right _ _)

namespace AgentTable

variable (A : AgentTable) (question : List ℕ)

/-- The common denominator is at most as large as the word is long. -/
theorem denominator_le_length_word : A.denominator ≤ (A.word question).length := by
  rw [A.word_eq_lists, TableLists.word]
  exact le_length_of_mem (k := A.lists.denominator) (by simp)

/-- There are at most as many transcripts as the word has bits. -/
theorem pow_le_length_word : A.tokens ^ A.steps ≤ (A.word question).length := by
  have length : A.lists.2.2.length = A.tokens ^ A.steps := by
    rw [← A.length_histories A.steps]
    exact List.length_map _
  rw [A.word_eq_lists, TableLists.word, length_foldr_writeUnary]
  simp only [List.length_append, length]
  omega

end AgentTable

end WhichStep.Replay
