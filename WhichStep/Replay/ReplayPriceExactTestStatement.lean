module

public import WhichStep.Replay.ReplayPriceExactStatement

/-! # A backward test for redrawing a step -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

variable {V : Type u} [Fintype V]

/-- Traverse possible children to the chosen step. At a fork there, either the recorded
token was certain or every possible child must have the very same singleton score interval.
At a history with only one child the test always passes. -/
def RedrawTest (K : TokenKernel V) (α : ℕ → ℝ) (g : List V → ℝ) (n : ℕ) :
    ℕ → List V → Prop
  | 0, h => α h.length = 1 ∨ ∀ b c, b ≠ c → 0 < K h b → 0 < K h c →
      best K α g n (h ++ [b]) ≤ worst K α g n (h ++ [c])
  | d + 1, h => ∀ b, 0 < K h b → RedrawTest K α g n d (h ++ [b])

/-- The backward test is necessary and sufficient for replacing all the replay rows at
one later step by their nominal laws while leaving the expected score unchanged. -/
def ReplayPriceIntervalTest : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {T : ℕ} {s : Fin T → V}, (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (g : List V → ℝ) (t : Fin T) (a : V) (r : Fin T), t < r →
      (CanRedraw K g s t a r ↔ RedrawTest K (taken K s) g (T - (r + 1))
        (r - (t + 1)) (before [] s t ++ [a]))

end WhichStep.Replay
