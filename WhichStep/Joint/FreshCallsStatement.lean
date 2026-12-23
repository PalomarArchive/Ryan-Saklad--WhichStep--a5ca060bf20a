module

public import WhichStep.Replay.StepBlameStatement

/-! # Calls with fresh noise cannot tell compatible samplers apart

An auditor calls the agent again and again. Every call uses fresh noise. The history shown in a
call can be any history, also one chosen after seeing all earlier answers. The law of all the
answers depends only on the probabilities of the next answer, so it is the same for all samplers
with these probabilities.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay

/-- The answers of `n` calls. The rule `ask` gives the history shown in a call after the earlier
answers, and each call has its own noise. -/
def answers {V Ω : Type} (f : List V → Ω → V) (ask : List V → List V) (n : ℕ) :
    (Fin n → Ω) → Fin n → V :=
  rollout (fun past z => f (ask past) z) [] n

/-- The probability of a sequence of answers is the product of the stated probabilities at the
histories that were shown. So two samplers with the same next-answer probabilities give the same
probability to every set of answer sequences. -/
def FreshCalls : Prop :=
  ∀ {V : Type} {K : TokenKernel V} {T : ℕ} (ask : List V → List V),
  (∀ past, (ask past).length < T) → ∀ n : ℕ,
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : List V → Ω → V}, IsSampler K T μ f → ∀ y : Fin n → V,
        (tapeLaw μ n).real {w | answers f ask n w = y} =
          ∏ i, K (ask (before [] y i)) (y i)) ∧
    ∀ [Countable V] {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω}
      {μ' : Measure Ω'} [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
      {f : List V → Ω → V} {f' : List V → Ω' → V}, IsSampler K T μ f → IsSampler K T μ' f' →
      ∀ A : Set (Fin n → V), (tapeLaw μ n).real {w | answers f ask n w ∈ A} =
        (tapeLaw μ' n).real {w | answers f' ask n w ∈ A}

end WhichStep.Joint
