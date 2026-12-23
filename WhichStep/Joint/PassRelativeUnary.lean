module

public import WhichStep.Joint.PassGridBitsInput
public import WhichStep.Joint.PassRelative
public import WhichStep.Replay.RangeInNPInput

/-! # Size of the relative approximation program on unary agent tables

The input lists every terminal grade and the common denominator. This bounds both
the number of variables per envelope and the number of geometric envelopes.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability Replay
open PassGrid (Grid)

/-- The LP has one mass per envelope and one joint mass per envelope, history and answer.
The latter two indices combine to give a prefix of length `r + 1`. -/
theorem envelopeLP_variable_count (A : AgentTable) (question : List ℕ)
    (tokens : 0 < A.tokens) (E : Type) [Fintype E] (r : Fin A.steps) :
    Fintype.card (E ⊕ E × (Fin r → Fin A.tokens) × Fin A.tokens) ≤
      Fintype.card E * (1 + (A.word question).length) :=
  PassGridBits.variables_le A tokens E r (A.pow_le_length_word question)

open Classical in
/-- For a failed record, completing the unspecified rows leaves all attainable probabilities
unchanged. For fixed relative accuracy the full number of geometric LP variables is bounded
by a polynomial in the unary word length, at any horizon with at most three variable depths. -/
theorem passRelative_unary {A : AgentTable} {s : Fin A.steps → Fin A.tokens}
    (steps : 0 < A.steps) (run : IsFailedRun A s) (D : Finset (Fin A.steps))
    (limit : (Finset.univ.filter (Varies A.kernel s D)).card ≤ 3)
    (question : List ℕ) {ε : ℝ} (pos : 0 < ε) (small : ε ≤ 1) :
    letI : Inhabited (Fin A.tokens) := ⟨s ⟨0, steps⟩⟩
    let K := completed A.kernel A.steps (s ⟨0, steps⟩)
    let n := (A.word question).length
    let ρ := 1 + ε / 3
    attainable K s (Pass A.success D) = attainable A.kernel s (Pass A.success D) ∧
    ∃ m : ℕ, IsLeast {j : ℕ | (A.denominator : ℝ) ≤ ρ ^ j} m ∧
      RelativeDepthEstimate K s A.success D ρ ε m ∧
      ∀ r : Fin A.steps, let E := Grid (m + 1)
        Fintype.card (E ⊕ E × (Fin r → Fin A.tokens) × Fin A.tokens) ≤
          4 * (2 * n) ^ (2 * ⌈3 / ε⌉₊) * (1 + n) := by
  classical
  let c := s ⟨0, steps⟩
  let : Inhabited (Fin A.tokens) := ⟨c⟩
  let K := completed A.kernel A.steps c
  have hK : IsRowStochastic K := isRowStochastic_completed c run.rows
  have hs : Observed K s := PassGridBits.observed run c
  have size : (Finset.univ.filter (Varies K s D)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card ?_) limit
    intro i hi
    obtain ⟨mem, out, h, len, diff, a, b, ne, ha, hb⟩ := Finset.mem_filter.mp hi
    have eq : K h = A.kernel h := completed_of_lt c (len.trans_lt i.isLt)
    rw [eq] at ha hb
    exact Finset.mem_filter.mpr ⟨mem, out, h, len, diff, a, b, ne, ha, hb⟩
  have hd := run.denominator_pos steps
  have lat (h b) : ∃ k : ℕ, K h b * (A.denominator : ℝ) = k := by
    by_cases lt : h.length < A.steps
    · rw [show K h = A.kernel h from completed_of_lt c lt]
      exact agentTable_lattice A hd h b
    · rw [show K h = (fun a => if a = c then 1 else 0) from completed_of_not_lt c lt]
      by_cases eq : b = c
      · exact ⟨A.denominator, by simp [eq]⟩
      · exact ⟨0, by simp [eq]⟩
  obtain ⟨m, least, _, card, est⟩ := passRelative hK hs run.failed D size hd lat pos small
  refine ⟨attainable_completed c s _, m, least, est, fun r => ?_⟩
  have den := Nat.mul_le_mul_left 2 (A.denominator_le_length_word question)
  exact (envelopeLP_variable_count A question (Nat.zero_lt_of_lt c.isLt) (Grid (m + 1)) r).trans
    (Nat.mul_le_mul_right _ (card.trans (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left den _))))

end WhichStep.Joint
