module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: what experiments show

An experiment asks the agent for one token after another. For each token it shows the agent a
history of its choice. The choice may depend on all histories that were shown before and on the
answers to them. Every query reads fresh noise. So an experiment can let the agent run, overwrite
tokens, or start again from an earlier point, and an experiment that is repeated is a longer one.

* `TranscriptLaw`: the probability of everything that is seen, in terms of the kernel.
* `ExperimentsShowKernel`: two samplers with the same kernel look alike in every experiment. So
  what experiments reveal about a sampler depends on its kernel only.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Sequence (TokenKernel Transcript before rollout tapeLaw)

universe u v w

section Definitions

variable {V : Type u} {U : Type v}

/-- One query of an experiment. The plan looks at the histories and answers so far and chooses the
next history. The sampler `f` answers with the noise `z`. The new entry of the transcript is this
history with the answer. -/
def experimentStep (plan : Transcript (List V) V → List V) (f : List V → U → V) :
    Transcript (List V) V → U → List V × V :=
  fun seen z => (plan seen, f (plan seen) z)

end Definitions

/-- **The law of a transcript.** An experiment makes `n` queries. Each of them shows a history of
fewer than `T` tokens to a sampler of the kernel `K` and reads fresh noise. The entry `r` of a
transcript `x` is the history of query `r` and the answer to it. If every history in `x` is the one
that the plan chooses after the entries before it, then the probability of `x` is the product of
the probabilities that `K` gives to the answers. Otherwise it is zero. -/
def TranscriptLaw : Prop :=
  ∀ {V : Type u} {K : TokenKernel V} {T : ℕ} {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}, IsSampler K T μ f →
    ∀ plan : Transcript (List V) V → List V, (∀ seen, (plan seen).length < T) →
    ∀ (n : ℕ) (x : Fin n → List V × V),
      ((∀ r, (x r).1 = plan (before [] x r)) →
        (tapeLaw μ n).real {z | rollout (experimentStep plan f) [] n z = x} =
          ∏ r, K (x r).1 (x r).2) ∧
      ((∃ r, (x r).1 ≠ plan (before [] x r)) →
        (tapeLaw μ n).real {z | rollout (experimentStep plan f) [] n z = x} = 0)

/-- **Experiments show the kernel and nothing else.** Two samplers have the same kernel. Their
noises and their answers to one noise can be completely different. In every experiment, every set of
transcripts has the same probability for both. -/
def ExperimentsShowKernel : Prop :=
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ}
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List V → U → V}, IsSampler K T μ f →
    ∀ {U' : Type w} [MeasurableSpace U'] {μ' : Measure U'} [IsProbabilityMeasure μ']
      {f' : List V → U' → V}, IsSampler K T μ' f' →
    ∀ plan : Transcript (List V) V → List V, (∀ seen, (plan seen).length < T) →
    ∀ (n : ℕ) (A : Set (Fin n → List V × V)),
      (tapeLaw μ n).real {z | rollout (experimentStep plan f) [] n z ∈ A} =
        (tapeLaw μ' n).real {z | rollout (experimentStep plan f') [] n z ∈ A}

end WhichStep.Replay
