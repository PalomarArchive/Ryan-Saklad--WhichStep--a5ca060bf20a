module

public import WhichStep.Replay.OrderedChancesStatement

/-! # Statements: runs that differ at the changed step, and two changes in longer runs

`TwoWorldsStatement` asks two questions about an agent with a known kernel. How often does a change
save a failed run? And how likely is it, given one run, that one change of it fails and another one
succeeds? A recursion over pairs of histories bounds the answers for every sampler, and for few
later steps the bounds occur. The statements here say more about the two questions.

*Runs that differ at the changed step.* In `TwoWorldsStatement` all runs have the same token at the
changed step. Here each run draws this token too, and the change replaces it by `a`.

* `rescueRate`, `rescueRateLow`, `rescueRateHigh`: the chance that the change saves a failed run,
  and its two bounds.
* `RescueRateRange`: with at most three later steps exactly the numbers between the bounds occur.
  Without the first difference this is so for four later steps.
* `RescueRateRangeOfOrderedChances`: the same for every number of later steps, if a better chance of
  success stays a better chance.
* `RescueRateNeedsThreeSteps`: with four later steps the claim can fail, already if the runs draw
  one of two tokens at the changed step.

*Two changes in one run.*

* `TwoChangesEncodeBlocks`: from four later steps on, the question whether some sampler gives the
  chance zero can encode the question whether a square matrix vanishes on some half of its rows and
  some half of its columns.
* `TwoChangesWithUnlikelyTokens`: with four later steps the recursion can return zero although every
  sampler has at least `1/8`, also if every single token off the run is as unlikely as one likes.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe u v

section Definitions

variable {V : Type u} {U : Type v}

/-- **How often a change saves a failed run.** The agent has written `w` and draws `m + 1` more
tokens with the sampler `f`. The replay reads the same noise, but its first new token is `a`,
whatever the run drew there. This is the chance that the run fails and the replay succeeds. -/
noncomputable def rescueRate [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (g : List V → ℝ) (a : V) (m : ℕ) (w : List V) : ℝ :=
  ∫ u, rescues g (w ++ List.ofFn (rollout f w (m + 1) u))
    (w ++ List.ofFn (rollout (changed f w.length a) w (m + 1) u)) ∂tapeLaw μ (m + 1)

variable [Fintype V] [DecidableEq V]

/-- The lower bound for `rescueRate`. A run that draws `a` itself is its own replay, and the change
saves nothing. If the run draws another token `b`, it goes on from `w ++ [b]` and the replay goes on
from `w ++ [a]`. For this pair the recursion over pairs of histories has a lower end, and this is
the mean of the lower ends over `b`. -/
noncomputable def rescueRateLow (K : TokenKernel V) (g : List V → ℝ) (a : V) (m : ℕ)
    (w : List V) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, K w b *
    pairLow (fun h => {K h}) (fun h => {K h}) (rescues g) m (w ++ [b]) (w ++ [a])

/-- The upper bound for `rescueRate`: the mean of the upper ends of the recursion over the token `b`
that the run draws. -/
noncomputable def rescueRateHigh (K : TokenKernel V) (g : List V → ℝ) (a : V) (m : ℕ)
    (w : List V) : ℝ :=
  ∑ b ∈ Finset.univ.erase a, K w b *
    pairHigh (fun h => {K h}) (fun h => {K h}) (rescues g) m (w ++ [b]) (w ++ [a])

end Definitions

/-- **How often a change saves a failed run, at most three later steps.** Fix a row-stochastic
kernel, an outcome with the values `0` and `1`, a history `w` and a token `a`. The runs draw the
next token and then `m ≤ 3` more, and the replays have `a` in place of the next token. Then the
chances that occur under samplers with this kernel are exactly the numbers between the two
bounds. -/
def RescueRateRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ (a : V) {m : ℕ}, m ≤ 3 → ∀ (w : List V) (r : ℝ),
      (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (w.length + (m + 1)) μ f ∧
          rescueRate μ f g a m w = r) ↔
      r ∈ Icc (rescueRateLow K g a m w) (rescueRateHigh K g a m w)

/-- **How often a change saves a failed run, any number of later steps.** The setting is that of
`RescueRateRange`, with any number `m` of later steps. Take the histories that can be reached after
`w` and one more token `b`, where `b` is `a` or a token that the runs can draw. Suppose that for
each such `b` a better chance of success stays a better chance among these histories, from the
second later step on. Then the chances that occur are exactly the numbers between the two bounds.
For `m ≤ 3` the condition always holds. -/
def RescueRateRangeOfOrderedChances : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ (a : V) (m : ℕ) (w : List V),
    (∀ b, b = a ∨ 0 < K w b → OrderedChances K g (w.length + (m + 1)) {h | Reaches K (w ++ [b]) h}
      (w.length + 3)) →
    ∀ r : ℝ,
      (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (w.length + (m + 1)) μ f ∧
          rescueRate μ f g a m w = r) ↔
      r ∈ Icc (rescueRateLow K g a m w) (rescueRateHigh K g a m w)

/-- **Three cannot be replaced by four.** There are a kernel on three tokens and an outcome with the
values `0` and `1` for which the following holds. At the changed step the runs draw one of the two
tokens `some i`, with probability one half each, and the change puts the third token `none` there.
Four more tokens follow. Then the lower bound is `0`, and every sampler with this kernel saves a
failed run with probability at least `1/32`. -/
def RescueRateNeedsThreeSteps : Prop :=
  ∃ (K : TokenKernel (Option Bool)) (g : List (Option Bool) → ℝ),
    IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ i, K [] (some i) = 1 / 2) ∧
    rescueRateLow K g none 4 [] = 0 ∧
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List (Option Bool) → U → Option Bool}, IsSampler K 5 μ f →
      1 / 32 ≤ rescueRate μ f g none 4 []

/-- **Two changes in one run, from four later steps on.** Let `n` be positive and even, and let `k`
be any number. There are `2 n + 3` tokens, a failed run of `k + 5` tokens, a token `a` and an
outcome with the values `0` and `1`. And for every matrix `M` of zeros and ones with `n` rows and
`n` columns there is a kernel `K M`. The first change puts `a` at step `0`, so `k + 4` steps follow
it, and the second puts `a` at step `1`. They have these properties.

* The run has positive probability, and it does not have the token `a` at steps `0` and `1`.
* All probabilities of `K M` are multiples of `1 / (2 n)`, and each row of `K M` depends on one
  entry of `M` only. So for fixed `k` the size of the tables of the kernel and of the outcome is
  bounded by a polynomial in `n`. The statement says nothing about running times.
* Some sampler with the kernel `K M` has the chance zero that, given the run, the first replay fails
  and the second succeeds, if and only if `M` vanishes on some `n / 2` rows and some `n / 2`
  columns. -/
def TwoChangesEncodeBlocks : Prop :=
  ∀ (k : ℕ) {n : ℕ}, 0 < n → Even n →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : (Fin n → Fin n → Fin 2) → TokenKernel V) (g : List V → ℝ) (s : Fin (k + 5) → V) (a : V),
      Fintype.card V = 2 * n + 3 ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ g (List.ofFn s) = 0 ∧
      a ≠ s 0 ∧ a ≠ s 1 ∧
      (∀ M, IsRowStochastic (K M) ∧ (∀ r, 0 < K M (before [] s r) (s r)) ∧
        ∀ h b, ∃ j : ℕ, j ≤ 2 * n ∧ K M h b = j / (2 * n)) ∧
      (∀ h, ∃ i j, ∀ M M' : Fin n → Fin n → Fin 2, M i j = M' i j → K M h = K M' h) ∧
      ∀ M, (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler (K M) (k + 5) μ f ∧
            pairBlame μ f (rescues g) s 0 a 1 a = 0) ↔
        ∃ A B : Finset (Fin n), #A = n / 2 ∧ #B = n / 2 ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = 0

/-- **Two changes in one run: unlikely tokens off the run do not help.** For every positive number
`N` there are a kernel, an outcome with the values `0` and `1`, a failed run of five tokens with
positive probability and a token `a` for which the following holds. After every history that is not
an initial piece of the run, no single token has a probability above `1 / N`. The first change puts
`a` at step `0`, and the second puts `a` at step `1`. The recursion gives the lower bound `0` for
the chance that the first replay fails and the second succeeds, given the run. And for every sampler
with this kernel the chance is at least `1/8`. -/
def TwoChangesWithUnlikelyTokens : Prop :=
  ∀ N : ℕ, 0 < N →
    ∃ (K : TokenKernel (Bool × Fin N)) (g : List (Bool × Fin N) → ℝ) (s : Fin 5 → Bool × Fin N)
      (a : Bool × Fin N),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      g (List.ofFn s) = 0 ∧ a ≠ s 0 ∧ a ≠ s 1 ∧
      (∀ h, ¬ h <+: List.ofFn s → ∀ b, K h b ≤ 1 / N) ∧
      pairLow (replayRows K s 0 a) (replayRows K s 1 a) (rescues g) 5 [] [] = 0 ∧
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List (Bool × Fin N) → U → Bool × Fin N}, IsSampler K 5 μ f →
        1 / 8 ≤ pairBlame μ f (rescues g) s 0 a 1 a

end WhichStep.Replay
