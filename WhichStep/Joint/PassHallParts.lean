module

public import WhichStep.Joint.PassGridBitsInput
public import WhichStep.Joint.PassHall

/-! # Integer data for the projected envelope program

A common denominator cancels from both sides of each subset constraint. Each right-hand
side is a minimum of partial sums of rows of the input table.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay
open Finset

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens} {E : Type}

open Classical in
/-- The smallest number of available parts across the histories. -/
noncomputable def hallParts (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (r : Fin A.steps)
    (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop) (S : Finset E) : ℕ :=
  univ.inf' ⟨past s r, mem_univ _⟩ fun h =>
    ∑ b with ∃ e ∈ S, hallAllowed s r fits h e b, A.parts (List.ofFn h) b

/-- Every cut capacity is an integer multiple of the reciprocal input denominator. -/
theorem hallCap_parts (run : IsFailedRun A s) (c : Fin A.tokens) (r : Fin A.steps)
    (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop) (S : Finset E) :
    hallCap (completed A.kernel A.steps c) s r fits S * (A.denominator : ℝ) =
      hallParts A s r fits S := by
  classical
  let K := completed A.kernel A.steps c
  let B (h : Fin r → Fin A.tokens) := univ.filter fun b => ∃ e ∈ S, hallAllowed s r fits h e b
  let mass (h) := ∑ b ∈ B h, K (List.ofFn h) b
  let count (h) := ∑ b ∈ B h, A.parts (List.ofFn h) b
  have pos := run.denominator_pos (Nat.zero_lt_of_lt r.isLt)
  have eq (h) : mass h * (A.denominator : ℝ) = count h := by
    unfold mass count
    rw [sum_mul, Nat.cast_sum]
    exact sum_congr rfl fun b _ => PassGridBits.parts_eq c pos
      (by rw [List.length_ofFn]; exact r.isLt) b
  have ne : (univ : Finset (Fin r → Fin A.tokens)).Nonempty := ⟨past s r, mem_univ _⟩
  change univ.inf' ne mass * (A.denominator : ℝ) = ↑(univ.inf' ne count)
  obtain ⟨i, hi, ei⟩ := exists_mem_eq_inf' ne mass
  obtain ⟨j, hj, ej⟩ := exists_mem_eq_inf' ne count
  apply le_antisymm
  · rw [ej, ← eq j]
    exact mul_le_mul_of_nonneg_right (inf'_le mass hj) (Nat.cast_nonneg _)
  · rw [ei, eq i]
    exact Nat.cast_le.mpr (inf'_le count hi)

/-- The projected problem on an actual input table has just integer coefficients, including
the coefficient common to all nonzero entries on the left side of a cut. -/
theorem passHall_parts [Fintype E] (run : IsFailedRun A s) (c : Fin A.tokens) (r : Fin A.steps)
    (fits : (Fin r → Fin A.tokens) → Fin A.tokens → E → Prop) (w : E → ℝ) :
    (∃ x, EnvelopeLP (completed A.kernel A.steps c) s r fits w x) ↔
      IsProbVec w ∧ ∀ S : Finset E,
        (A.parts (before [] s r) (s r) : ℝ) * ∑ e ∈ S, w e ≤ hallParts A s r fits S := by
  have pos := run.denominator_pos (Nat.zero_lt_of_lt r.isLt)
  rw [passHall (isRowStochastic_completed c run.rows) (PassGridBits.observed run c), EnvelopeHall]
  refine and_congr_right fun _ => forall_congr' fun S => ?_
  rw [← hallCap_parts run c r fits S, ← PassGridBits.parts_eq c pos
    (h := before [] s r) (by rw [length_before_nil]; exact r.isLt),
    mul_right_comm _ (A.denominator : ℝ), mul_le_mul_iff_left₀ (Nat.cast_pos.mpr pos)]

end WhichStep.Joint
