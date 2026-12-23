module

public import WhichStep.Replay.ReplayPriceStatement

/-! # Which steps of a replay need fresh trials? -/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Bounds (rowEnvelope)
open Basic.Sequence (TokenKernel)

universe u v w z

variable {V : Type u} {T : ℕ}

/-- At the chosen depth draw afresh from the nominal row. Keep every other replay row. -/
def rerunAt (K J : TokenKernel V) (r : Fin T) : TokenKernel V :=
  fun h => if h.length = r then K h else J h

variable [Fintype V]

/-- The expected outcome is unchanged by redrawing just step `r`, whatever the conditional
rows are at all steps. The test uses only the agent, the run and the proposed change. -/
def CanRedraw (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V) (t : Fin T)
    (a : V) (r : Fin T) : Prop :=
  ∀ J : TokenKernel V, (∀ h, J h ∈ rowEnvelope (K h) (taken K s h.length)) →
    rerunBlame J g s t a = rerunBlame (rerunAt K J r) g s t a

/-- **The test for omitting steps.** If each omitted step passes, we can replace them all by
fresh draws at once for every sampler. If a step fails, there is a sampler
with a strictly positive demand at this very step. The price bound for that sampler holds
even given the off-record answers in advance. -/
def ReplayPriceExact [DecidableEq V] (K : TokenKernel V) (g : List V → ℝ) (s : Fin T → V)
    (t : Fin T) (a : V) : Prop :=
  (∀ M : Finset ℕ, (∀ r : Fin T, t < r → r.val ∉ M → CanRedraw K g s t a r) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
      blame μ f g s t a = rerunBlame (measuredKernel K μ f s M) g s t a) ∧
  (∀ r : Fin T, t < r → ¬ CanRedraw K g s t a r →
    ∃ J β, 0 < meanMove J g s t a r ∧ taken K s r < 1 ∧
      0 < replayNeed J β g s t a r ∧ ReplayPrice.{u, w, z} K J β g s t a)

end WhichStep.Replay
