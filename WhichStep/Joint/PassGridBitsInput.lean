module

public import WhichStep.Joint.FrequencyCertificateLaws
public import WhichStep.Joint.FrequencyCertificateRare
public import WhichStep.Joint.GroupNumbers
public import WhichStep.Replay.AgentWordSize
public import WhichStep.Replay.ReplayKernel

/-! # Size bounds for binary agent tables

The binary word length bounds the number of terminal grades, the bit length of
the denominator and the number of row variables per envelope. At histories
shorter than the horizon, each row numerator is at most the denominator.
-/

@[expose] public section

namespace WhichStep.Joint.PassGridBits

open Replay
open Basic.Coding (length_foldr_writeBinary writeBinary)

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens} {E : Type} [Fintype E]

/-- The terminal grades and the binary denominator are both included in the input. -/
theorem binary_input (A : AgentTable) (question : List ℕ) :
    let n := ((A.numbers ++ question).foldr writeBinary []).length
    A.tokens ^ A.steps ≤ n ∧ A.denominator.size ≤ n := by
  have mem : A.denominator ∈ A.numbers ++ question := by simp [AgentTable.numbers]
  have small := List.le_sum_of_mem (List.mem_map_of_mem (f := Nat.size) mem)
  dsimp only
  rw [length_foldr_writeBinary]
  have grades : A.tokens ^ A.steps ≤ (A.numbers ++ question).length := by
    simp only [AgentTable.numbers, List.length_append, List.length_map, A.length_histories]
    omega
  omega

/-- A transcript bound also controls the number of variables per envelope. -/
theorem variables_le (A : AgentTable) (tokens : 0 < A.tokens) (E : Type) [Fintype E]
    (r : Fin A.steps) {n : ℕ} (size : A.tokens ^ A.steps ≤ n) :
    Fintype.card (E ⊕ E × (Fin r → Fin A.tokens) × Fin A.tokens) ≤
      Fintype.card E * (1 + n) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin, ← pow_succ, Nat.left_distrib, Nat.mul_one]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    ((Nat.pow_le_pow_right tokens r.isLt).trans size)) _

/-- There are at most one plus the binary word length many unknowns per envelope. -/
theorem variables_binary (A : AgentTable) (question : List ℕ) (tokens : 0 < A.tokens)
    (E : Type) [Fintype E] (r : Fin A.steps) :
    Fintype.card (E ⊕ E × (Fin r → Fin A.tokens) × Fin A.tokens) ≤
      Fintype.card E * (1 + ((A.numbers ++ question).foldr writeBinary []).length) :=
  variables_le A tokens E r (binary_input A question).1

/-- The completed kernel agrees with the input at every history queried by the LP. -/
theorem parts_eq (c : Fin A.tokens) (pos : 0 < A.denominator) {h : List (Fin A.tokens)}
    (len : h.length < A.steps) (b : Fin A.tokens) :
    completed A.kernel A.steps c h b * (A.denominator : ℝ) = A.parts h b := by
  rw [completed_of_lt c len, AgentTable.kernel, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr pos.ne')]

theorem observed (run : IsFailedRun A s) (c : Fin A.tokens) :
    Observed (completed A.kernel A.steps c) s := by
  intro r
  rw [completed_of_lt c (by rw [length_before_nil]; exact r.isLt)]
  exact run.observed r

/-- Every partial row sum, including a single cap, fits the denominator. -/
theorem sum_le (run : IsFailedRun A s) {h : List (Fin A.tokens)} (len : h.length < A.steps)
    (B : Finset (Fin A.tokens)) : ∑ b ∈ B, A.parts h b ≤ A.denominator := by
  have pos := run.denominator_pos (Nat.zero_lt_of_lt len)
  have total : ∑ b, A.parts h b = A.denominator :=
    (isProbVec_fractions_iff pos).mp (run.rows h len)
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ B)).trans_eq total

theorem parts_le (run : IsFailedRun A s) {h : List (Fin A.tokens)} (len : h.length < A.steps)
    (b : Fin A.tokens) : A.parts h b ≤ A.denominator := by
  simpa using sum_le run len {b}

end WhichStep.Joint.PassGridBits
