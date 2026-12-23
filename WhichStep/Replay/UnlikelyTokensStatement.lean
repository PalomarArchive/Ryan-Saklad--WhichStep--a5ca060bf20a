module

public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: unlikely tokens in a few classes

An agent that writes text can send very many messages at each step, and every single message is
unlikely. What matters for the outcome is which of a few classes the message belongs to, for
instance which tool it calls. Here one message is one token.

The recursion over pairs of histories (`pairLow`, `pairHigh`) bounds the answer to every question
about two worlds on one noise. For some kernels and questions no sampler attains its ends once three
tokens follow the change. These statements say that the recursion is right up to a small error when
every single token is unlikely, for every number of steps. The recursion only needs the kernel of
the classes.

* `IsClassKernel`: the class of the next token depends only on the classes of the earlier tokens.
* `HasUnlikelyTokens`: no single token of the next steps has a probability above `η`.
* `pairValues`: the values that a question about two runs has under the samplers for one kernel.
* `UnlikelyTokensRangeAttained`: with `m` later steps and `q` classes every value occurs that is at
  least `(m - 1) * (q - 1) * η / 2` away from the two ends of the recursion.
* `UnlikelyTokensRange`: the values that occur form a closed interval, and its ends differ from the
  two ends of the recursion by at most this error.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic pushMass)
open Basic.Sequence (TokenKernel)

universe u v

section Definitions

variable {V : Type u} {C : Type v}

/-- The token `a` has the class `cls a`, and `k` is the kernel of the classes: after every history
the class of the next token has the law that `k` gives to the classes of the history. So the class
of the next token depends on the earlier tokens only through their classes. For Markov chains this
condition is called strong lumpability. -/
def IsClassKernel [Fintype V] [DecidableEq C] (cls : V → C) (K : TokenKernel V)
    (k : TokenKernel C) : Prop :=
  ∀ g, pushMass cls (K g) = k (g.map cls)

/-- In each of the `n` steps after the history `h` no single token has a probability above `η`. -/
def HasUnlikelyTokens (K : TokenKernel V) (η : ℝ) (h : List V) (n : ℕ) : Prop :=
  ∀ g, h <+: g → g.length < h.length + n → ∀ a, K g a ≤ η

/-- The values that the question `c` about two runs can have when only the kernel `K` is known. The
runs continue the histories `h` and `h'` for `m` steps on the same noise, and each sampler for `K`
gives one value, the mean of `c`. -/
def pairValues (K : TokenKernel V) (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) : Set ℝ :=
  {r | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
    IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧ pairMean μ f c m h h' = r}

end Definitions

/-- **Unlikely tokens: every value occurs, except close to the ends.** Two runs start from different
histories of equal length, and `m` tokens follow. The question `c` asks only for the classes of the
tokens and has values between `0` and `1`. In one of the two runs no single token has a probability
above `η`, except perhaps at the last step. Then every number that is at least
`(m - 1) * (q - 1) * η / 2` away from the two ends of the recursion on the `q` classes is the mean
of the question under some sampler for the kernel of the tokens. -/
def UnlikelyTokensRangeAttained : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {cls : V → C} {K : TokenKernel V} {k : TokenKernel C},
    IsRowStochastic K → IsClassKernel cls K k →
    ∀ {c : List C → List C → ℝ}, (∀ g g', c g g' ∈ Icc 0 1) →
    ∀ {m : ℕ} {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ {η ε : ℝ}, HasUnlikelyTokens K η h (m - 1) ∨ HasUnlikelyTokens K η h' (m - 1) →
    (m - 1 : ℕ) * (Fintype.card C - 1) * η / 2 ≤ ε →
    ∀ r ∈ Icc (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) + ε)
        (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) - ε),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧
          pairMean μ f (fun g g' => c (g.map cls) (g'.map cls)) m h h' = r

/-- **Unlikely tokens: the recursion on the classes is right up to a small error.** Two runs start
from different histories of equal length, and `m` tokens follow. The question `c` asks only for the
classes of the tokens and has values between `0` and `1`. In one of the two runs no single token has
a probability above `η`, except perhaps at the last step. Then the values that the question has
under the samplers for the kernel of the tokens form a closed interval. This interval lies between
the two ends of the recursion on the `q` classes, and each of its ends is within
`(m - 1) * (q - 1) * η / 2` of the end of the recursion. -/
def UnlikelyTokensRange : Prop :=
  ∀ {V : Type u} {C : Type v} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
    {cls : V → C} {K : TokenKernel V} {k : TokenKernel C},
    IsRowStochastic K → IsClassKernel cls K k →
    ∀ {c : List C → List C → ℝ}, (∀ g g', c g g' ∈ Icc 0 1) →
    ∀ {m : ℕ} {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ {η ε : ℝ}, HasUnlikelyTokens K η h (m - 1) ∨ HasUnlikelyTokens K η h' (m - 1) →
    (m - 1 : ℕ) * (Fintype.card C - 1) * η / 2 ≤ ε →
    ∃ low high,
      pairValues K (fun g g' => c (g.map cls) (g'.map cls)) m h h' = Icc low high ∧
      low ∈ Icc (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls))
        (pairLow (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) + ε) ∧
      high ∈ Icc (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls) - ε)
        (pairHigh (fun g => {k g}) (fun g => {k g}) c m (h.map cls) (h'.map cls))

end WhichStep.Replay
