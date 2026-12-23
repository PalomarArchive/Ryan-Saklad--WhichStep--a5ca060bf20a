module

public import WhichStep.Replay.Examples.OppositeBlame
public import WhichStep.Replay.FairSplit

/-! # The credits of a run whose blame depends on the order of the tokens

The failed run `1, 1, 0` of `oppositeBlame` loses its chance of success in the first two steps.

| step | expected outcome before | expected outcome after | credit |
|---|---|---|---|
| first | `3/8` | `1/4` | `-1/8` |
| second | `1/4` | `0` | `-1/4` |
| third | `0` | `0` | `0` |

The second step has most of the loss (`credits_orderRun`), and these numbers are the same for every
sampler. The blame is not. With the inverse CDF that lists the tokens in the order `1, 0, 2`, the
change of the first token saves the run and the change of the second one does not
(`oppositeBlame`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open Basic.Sensitivity.Luck (proposerChronologicalCredit)

/-- The expected outcome along the run `1, 1, 0` is `3/8`, `1/4`, `0` and `0`. -/
theorem value_along_orderRun :
    value orderKernel orderOutcome 3 [] = 3 / 8 ∧ value orderKernel orderOutcome 2 [1] = 1 / 4 ∧
      value orderKernel orderOutcome 1 [1, 1] = 0 ∧
      value orderKernel orderOutcome 0 [1, 1, 0] = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [value_one_step, value_at_end, Fin.sum_univ_three] <;>
    norm_num [orderKernel, orderOutcome]

/-- **The credits of the run.** The three steps of the run `1, 1, 0` have the credits `-1/8`, `-1/4`
and `0`. -/
theorem credits_orderRun :
    proposerChronologicalCredit orderKernel orderOutcome orderRun 0 = -1 / 8 ∧
      proposerChronologicalCredit orderKernel orderOutcome orderRun 1 = -1 / 4 ∧
      proposerChronologicalCredit orderKernel orderOutcome orderRun 2 = 0 := by
  obtain ⟨start, first, second, third⟩ := value_along_orderRun
  refine ⟨(credit_eq_value_sub _ _ _ (0 : Fin 3)).trans ?_,
    (credit_eq_value_sub _ _ _ (1 : Fin 3)).trans ?_,
    (credit_eq_value_sub _ _ _ (2 : Fin 3)).trans ?_⟩
  · change value orderKernel orderOutcome 2 [1] - value orderKernel orderOutcome 3 [] = _
    rw [first, start]
    norm_num
  · change value orderKernel orderOutcome 1 [1, 1] - value orderKernel orderOutcome 2 [1] = _
    rw [second, first]
    norm_num
  · change value orderKernel orderOutcome 0 [1, 1, 0] - value orderKernel orderOutcome 1 [1, 1] = _
    rw [third, second, sub_self]

end WhichStep.Replay.Examples
