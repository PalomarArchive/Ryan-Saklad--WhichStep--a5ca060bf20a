module

public import WhichStep.Basic.Coding
public import WhichStep.Replay.TwoWorldsStatement

/-! # Encoding an agent table and a question as a binary word

`AgentTable` gives the probability of every next token at every history shorter than the run,
and a success bit for every complete transcript. `AgentTable.word` lists the sizes, the common
denominator, the numerators, the success bits and the numbers supplied for the question. It
writes each number `k` as `k` ones followed by a zero.

For two changes of one run, `pairBlameValues` collects the conditional means of a score of the
two replays over all compatible samplers.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Coding (writeUnary)
open Basic.Sequence (TokenKernel)

universe u

/-- The values that the question `c` about two replays of the run `s` can have when only the kernel
`K` is known. The first replay has the token `a` at step `t`, and the second has the token `a'` at
step `t'`. Each sampler for `K` gives one value, the mean of `c` given the run. -/
def pairBlameValues {V : Type u} (K : TokenKernel V) (c : List V → List V → ℝ) {T : ℕ}
    (s : Fin T → V) (t : Fin T) (a : V) (t' : Fin T) (a' : V) : Set ℝ :=
  {r | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ pairBlame μ f c s t a t' a' = r}

/-- The tables of an agent that writes `steps` tokens, each of them one of the numbers
`0, …, tokens - 1`. After the history `h` the next token is `a` with the probability
`parts h a / denominator`. The transcript `h` is a success if `success h` is true. The values of
`parts` at histories with `steps` or more tokens have no meaning, and neither have the values of
`success` at lists of another length. -/
structure AgentTable where
  /-- The number of tokens. -/
  tokens : ℕ
  /-- The number of steps. -/
  steps : ℕ
  /-- The common denominator of all probabilities. -/
  denominator : ℕ
  /-- The numerators of the probabilities of the next token. -/
  parts : List (Fin tokens) → Fin tokens → ℕ
  /-- The transcripts that count as a success. -/
  success : List (Fin tokens) → Bool

namespace AgentTable

variable (A : AgentTable)

/-- The probability of the next token `a` after the history `h`. -/
noncomputable def kernel : TokenKernel (Fin A.tokens) := fun h a => A.parts h a / A.denominator

/-- All histories with `n` tokens, in one fixed order. -/
def histories (n : ℕ) : List (List (Fin A.tokens)) :=
  (List.replicate n (List.finRange A.tokens)).sections

/-- The numbers that describe the agent. The first three are the number of tokens, the number of
steps and the common denominator. Then comes the table of the kernel, with one numerator for every
history of fewer than `steps` tokens and every next token. Then comes the table of the outcome, with
a one or a zero for every transcript of `steps` tokens. -/
def numbers : List ℕ :=
  [A.tokens, A.steps, A.denominator] ++
    ((List.range A.steps).flatMap A.histories ×ˢ List.finRange A.tokens).map
      (fun x => A.parts x.1 x.2) ++
    (A.histories A.steps).map fun h => (A.success h).toNat

/-- The word of the agent and of a question about it. It lists the numbers that describe the agent
and then the numbers in `question`, each as a block of ones that ends with a zero. -/
def word (question : List ℕ) : List Bool := (A.numbers ++ question).foldr writeUnary []

end AgentTable

end WhichStep.Replay
