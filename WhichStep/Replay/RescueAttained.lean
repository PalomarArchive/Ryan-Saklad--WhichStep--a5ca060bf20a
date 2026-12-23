module

public import WhichStep.Replay.OrderedChances

/-! # A change rescues the run: the bounds occur for at most four later steps

Two runs continue two different histories of equal length on one noise per step. The question is
that the first run fails and the second succeeds. For at most four more steps the two ends of the
recursion and all values between them occur for samplers with the given kernel
(`rescueRangeAttained`).

This is the case of `rescueRangeOfOrderedChances` in which its condition is empty. The condition
concerns the histories with at least three later tokens and at least one token left. With at most
four later steps such a history has one token left, and there the chance of success always orders
the histories (`orderedChances_last`). With five steps the claim fails, by
`WhichStep.Replay.Examples.rescueRange_needs_four_steps`.
-/

@[expose] public section

namespace WhichStep.Replay

universe u

/-- **A change rescues the run, at most four later steps.** Fix a row-stochastic kernel, an outcome
with values `0` and `1`, and two different histories of equal length. The question is that the run
from the first history fails and the run from the second succeeds on the same noise. For at most
four more steps every number between `pairLow` and `pairHigh` is the chance of this under some
sampler with this kernel. -/
theorem rescueRangeAttained : RescueRangeAttained.{u} := by
  intro V _ _ K hK g hg m hm h h' len ne
  exact rescueRangeOfOrderedChances hK hg len ne (orderedChances_last hK hg (by omega) _)
    (orderedChances_last hK hg (by omega) _)

end WhichStep.Replay
