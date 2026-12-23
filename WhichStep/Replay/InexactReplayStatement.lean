module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: replays on an engine that does not always repeat itself

With the same stored noise and the same history an engine can give another token than before,
because of rounding, the size of the batch or the hardware. How wrong can a verdict then be? Divide
the chance of an error at a step by the probability of the token that the run took there.

The stored noise of a step and everything else that the engine reads at this step are one variable
`z` of law `μ`. The sampler `f` and the engine `e` both answer to `z`. The variables of different
steps are independent. So a fault may depend on the stored noise of its own step in any way, and the
noise and the fault of one step together are independent of those of the other steps.

* `InexactReplay`: given the run, the bound for the chance that the replay of a change is wrong,
  and for the error of the mean outcome.
* `InexactReplayOnAverage`: on average over all runs the faults do not have to be divided. The
  change may look at the run up to the step where it is made.
* `InexactReplayAttained`: both bounds are attained, for all probabilities of the tokens of the run
  and all chances of a fault. In particular an event of probability `ε` can have probability
  `ε / α` given a token of probability `α`.

`Examples/InexactReplayConditions.lean` shows that the independence and the condition on the change
cannot be dropped.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (MeasurableFibres uniformRank)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe u v

section Definitions

variable {V : Type u} {U : Type v}

/-- The transcript of the replay with `a` at step `t`: the tokens of the run `s` before step `t`,
then `a`, then the answers of `f` to the noises `u` of the later steps. -/
def lateRun (f : List V → U → V) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V) (u : Fin T → U) :
    List V :=
  before [] s t ++ [a] ++ List.ofFn (rollout f (before [] s t ++ [a]) (T - (t + 1))
    fun i => u ⟨t + 1 + i, by omega⟩)

/-- After every history of a length `r` with `t < r < T`, the engine `e` gives another token than
the sampler `f` with probability at most `ε r`. -/
def FaultsAtMost [MeasurableSpace U] (μ : Measure U) (f e : List V → U → V) (T t : ℕ)
    (ε : ℕ → ℝ) : Prop :=
  ∀ h : List V, t < h.length → h.length < T → μ.real {z | e h z ≠ f h z} ≤ ε h.length

end Definitions

/-- **Inexact replay, given the run.** The run `s` has positive probability, and `α r` is the
probability of its token at step `r`. At every step `r` after `t` the engine `e` makes a fault with
probability at most `ε r`. Given the run, the replay of the change on the engine differs from the
exact replay with probability at most `1 - ∏ (1 - min 1 (ε r / α r))`, where the product runs over
the steps after `t`. This is at most the sum of the `ε r / α r`. For an outcome in `[0, 1]` the mean
outcome of the replays on the engine, given the run, differs from the blame by at most the same
number. -/
def InexactReplay : Prop :=
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f e : List V → U → V}, IsSampler K T μ f → (∀ h, MeasurableFibres (e h)) →
    ∀ (t : Fin T) (a : V) {ε : ℕ → ℝ}, FaultsAtMost μ f e T t ε →
      let given := ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}
      let bound := 1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - min 1 (ε r / taken K s r))
      given.real {u | lateRun e s t a u ≠ lateRun f s t a u} ≤ bound ∧
        bound ≤ ∑ r ∈ Finset.Ico (t.val + 1) T, ε r / taken K s r ∧
        ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) →
          |∫ u, g (lateRun e s t a u) ∂given - blame μ f g s t a| ≤ bound

/-- **Inexact replay, on average over all runs.** The change puts the token `a p` at step `t`, where
`p` is the run up to and including step `t`. So the change may depend on the run, but not on the
tokens after step `t`. For every run take the chance, given this run, that the replay of the change
on the engine differs from the exact one. The average of this chance over all runs is at most
`1 - ∏ (1 - ε r)`, where the product runs over the steps after `t`, and this is at most the sum of
the `ε r`. -/
def InexactReplayOnAverage : Prop :=
  ∀ {V : Type u} [Countable V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f e : List V → U → V},
    (∀ h, MeasurableFibres (f h)) → (∀ h, MeasurableFibres (e h)) →
    ∀ {T : ℕ} (t : Fin T) (a : List V → V) {ε : ℕ → ℝ}, (∀ r, ε r ≤ 1) →
      FaultsAtMost μ f e T t ε →
      let change := fun s : Fin T → V => a ((List.ofFn s).take (t + 1))
      let wrong := fun s : Fin T → V =>
        (ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}).real
          {u | lateRun e s t (change s) u ≠ lateRun f s t (change s) u}
      ∫ u, wrong (rollout f [] T u) ∂tapeLaw μ T ≤ 1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - ε r) ∧
        1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - ε r) ≤ ∑ r ∈ Finset.Ico (t.val + 1) T, ε r

/-- **The bounds are attained.** Choose the number of steps, the step `t`, the probabilities `α r`
of the tokens of the run in `(0, 1]` and the chances `ε r` of a fault in `[0, 1]`. There are an
agent with two tokens and the outcomes `0` and `1`, a run, a sampler and an engine with these
numbers for which every bound above is an equation.

At every history of length `r` the engine makes a fault with probability `ε r`. Given that the
noise of step `r` gives the run its token, the same fault has probability `min 1 (ε r / α r)`. So
dividing by `α r` is right. Given the run, the replay of the change to `a` is wrong with probability
`1 - ∏ (1 - min 1 (ε r / α r))`, and its mean outcome differs from the blame by this number. On
average over all runs the replay is wrong with probability `1 - ∏ (1 - ε r)`. -/
def InexactReplayAttained : Prop :=
  ∀ {T : ℕ} (t : Fin T) {α ε : ℕ → ℝ}, (∀ r, α r ∈ Ioc (0 : ℝ) 1) → (∀ r, ε r ∈ Icc (0 : ℝ) 1) →
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin T → Bool) (a : Bool)
      (f e : List Bool → ℝ → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, K (before [] s r) (s r) = α r) ∧
      a ≠ s t ∧ IsSampler K T uniformRank f ∧ (∀ h, MeasurableFibres (e h)) ∧
      (∀ h, uniformRank.real {z | e h z ≠ f h z} = ε h.length) ∧
      (∀ (r : Fin T) (h : List Bool), h.length = r →
        (ProbabilityTheory.cond uniformRank {z | f (before [] s r) z = s r}).real
          {z | e h z ≠ f h z} = min 1 (ε r / α r)) ∧
      let given := ProbabilityTheory.cond (tapeLaw uniformRank T) {u | rollout f [] T u = s}
      let bound := 1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - min 1 (ε r / α r))
      let wrong := fun s : Fin T → Bool =>
        (ProbabilityTheory.cond (tapeLaw uniformRank T) {u | rollout f [] T u = s}).real
          {u | lateRun e s t a u ≠ lateRun f s t a u}
      wrong s = bound ∧
        |∫ u, g (lateRun e s t a u) ∂given - blame uniformRank f g s t a| = bound ∧
        ∫ u, wrong (rollout f [] T u) ∂tapeLaw uniformRank T =
          1 - ∏ r ∈ Finset.Ico (t.val + 1) T, (1 - ε r)

end WhichStep.Replay
