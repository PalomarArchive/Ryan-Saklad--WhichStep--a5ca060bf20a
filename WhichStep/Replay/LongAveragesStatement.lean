module

public import WhichStep.Basic.Processes
public import WhichStep.Replay.StepBlameStatement

/-! # Statements: averages over long runs hardly depend on the sampler

An agent moves among finitely many states, and its step law is the same at every step. One step of
a run is changed, and the outcome is the average score of `T` states in a row after the change.
Suppose that one state can be reached from every state that can follow the change. Let `ρ` be the
average score of an endless run, and let `D` be the largest mean number of steps to this state.

* `LongAverages`: for every sampler and every `c > 0` the blame differs from `ρ` by at most
  `D * (1 + c * √T) / T`, except for runs of total probability at most `2 * exp (-2 * c ^ 2)`.
* `LongAveragesAnyReplay`: the same for every pair of a run and a replay, if the replay by itself is
  a run of the agent. The run can come from another agent, and the noises can depend on each other.
* `LongAveragesOneTable`: a bound of order `√(log T / T)` for all samplers at once that use the same
  table of answers at every step.
* `LongAveragesCoins`: an agent that tosses coins. No bound of smaller order than `1 / √T` holds,
  even for a single sampler with one table. If the table can change from step to step, then for
  every run the blame can be `0` and it can be `1`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic eventMass fairCoin pushMass)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (TokenKernel before traceMass)
open Basic.Processes (HasCommonState IsLongAverage IsMeanSteps)

universe u v w

section Definitions

variable {V Z : Type u}

/-- The states of the agent move by the step law `P`, which is the same at every step: after every
history `h` the state after the next token has the law `P (state h)`. This holds if the law of the
next token depends only on the current state, and the token updates the state. -/
def HasStepLaw [Fintype V] [DecidableEq Z] (K : TokenKernel V) (state : List V → Z)
    (P : Z → Z → ℝ) : Prop :=
  ∀ h, pushMass (fun b => state (h ++ [b])) (K h) = P (state h)

/-- The average score of `T` states in a row on the transcript `y`: the states after
`m, m + 1, …, m + T - 1` tokens. -/
noncomputable def averageScore (state : List V → Z) (r : Z → ℝ) (m T : ℕ) (y : List V) : ℝ :=
  (∑ i ∈ Finset.range T, r (state (y.take (m + i)))) / T

/-- The step law of an agent that draws the token `b` from the law `law z` in the state `z` and then
moves to the state `next z b`. -/
def stepLaw [Fintype V] [DecidableEq Z] (law : Z → V → ℝ) (next : Z → V → Z) : Matrix Z Z ℝ :=
  fun z => pushMass (next z) (law z)

end Definitions

/-- **Averages over long runs hardly depend on the sampler.** The states of an agent with the kernel
`K` move by the step law `P`. A run cannot leave the set `S` of states, and the state `goal` can be
reached from every state in `S`. The scores of the states in `S` lie between `0` and `1`. Let `ρ` be
the average score of an endless run in `S`, and let `D` be the largest mean number of steps from a
state in `S` to `goal`. Both exist.

Take any sampler of `N` steps. It can use other rules at every step and look at the whole history.
Change step `t` to the token `a`. Let the outcome be the average score of `T` states in a row after
the change, those after `m, …, m + T - 1` tokens with `t < m`, and let `c > 0`.

* Let `h` be a history before the change after which the change leads to a state in `S`. Among the
  runs that begin with `h`, those whose blame differs from `ρ` by more than `D * (1 + c * √T) / T`
  have a share of at most `2 * exp (-2 * c ^ 2)`.
* If the change leads to a state in `S` on every possible run, then all runs whose blame differs
  from `ρ` by more than `D * (1 + c * √T) / T` have total probability at most
  `2 * exp (-2 * c ^ 2)`.

The state before the first token can be any state. So runs that start after a history `h₀` are
included: this is the agent `fun h => K (h₀ ++ h)` with the states `fun h => state (h₀ ++ h)`, and
its states move by the same step law. -/
def LongAverages : Prop :=
  ∀ {V Z : Type u} [Fintype V] [Fintype Z] [DecidableEq Z] (K : TokenKernel V)
    (state : List V → Z) (P : Matrix Z Z ℝ) (r : Z → ℝ) (S : Set Z) (goal : Z),
    IsRowStochastic K → IsRowStochastic P → HasStepLaw K state P → HasCommonState P S goal →
    (∀ z ∈ S, r z ∈ Icc (0 : ℝ) 1) →
    ∃ ρ D : ℝ, (∀ z ∈ S, IsLongAverage P r z ρ) ∧
      IsGreatest {d | ∃ z ∈ S, IsMeanSteps P goal z d} D ∧
      ∀ {U : Type v} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
        (f : List V → U → V) {N : ℕ}, IsSampler K N μ f →
      ∀ (t : Fin N) (a : V) (m T : ℕ) (c : ℝ), t < m → m + T ≤ N + 1 → 0 < T → 0 < c →
        (∀ h, state (h ++ [a]) ∈ S →
          eventMass (traceMass K [] N) {s | before [] s t = h ∧
              D * (1 + c * √T) / T < |blame μ f (averageScore state r m T) s t a - ρ|} ≤
            2 * Real.exp (-2 * c ^ 2) *
              eventMass (traceMass K [] N) {s | before [] s t = h}) ∧
        ((∀ s, 0 < traceMass K [] N s → state (before [] s t ++ [a]) ∈ S) →
          eventMass (traceMass K [] N)
              {s | D * (1 + c * √T) / T < |blame μ f (averageScore state r m T) s t a - ρ|} ≤
            2 * Real.exp (-2 * c ^ 2))

/-- **Any run and any replay.** The agent, the set `S` with the state `goal`, the average score `ρ`
and the number `D` are as in `LongAverages`. On one probability space there are an observation `run`
with finitely many values and `n` tokens `replay`, which by themselves have the law of the next `n`
tokens of the agent after the history `h`. Nothing is assumed about how the two depend on each
other. So `run` can be a run of this agent or of another one, with the same noises or with others,
and the noises of different steps can depend on each other. Then the mean of the average score of
`T` states in a row of the replay, given the value of `run`, differs from `ρ` by at most
`D * (1 + c * √T) / T`, except for values of `run` of total probability at most
`2 * exp (-2 * c ^ 2)`. If `run` is the replay itself, this is the bound for the average score of
one run. -/
def LongAveragesAnyReplay : Prop :=
  ∀ {V Z : Type u} [Fintype V] [Fintype Z] [DecidableEq Z] (K : TokenKernel V)
    (state : List V → Z) (P : Matrix Z Z ℝ) (r : Z → ℝ) (S : Set Z) (goal : Z),
    IsRowStochastic K → IsRowStochastic P → HasStepLaw K state P → HasCommonState P S goal →
    (∀ z ∈ S, r z ∈ Icc (0 : ℝ) 1) →
    ∃ ρ D : ℝ, (∀ z ∈ S, IsLongAverage P r z ρ) ∧
      IsGreatest {d | ∃ z ∈ S, IsMeanSteps P goal z d} D ∧
      ∀ {Ω : Type v} {R : Type w} [MeasurableSpace Ω] [Fintype R] (ν : Measure Ω)
        [IsProbabilityMeasure ν] (run : Ω → R) {n : ℕ} (replay : Ω → Fin n → V) (h : List V),
      MeasurableFibres run → MeasurableFibres replay →
      IsCalibrated ν replay (traceMass K h n) → state h ∈ S →
      ∀ (m T : ℕ) (c : ℝ), h.length ≤ m → m + T ≤ h.length + n + 1 → 0 < T → 0 < c →
        eventMass (fun s => ν.real {ω | run ω = s})
            {s | D * (1 + c * √T) / T <
              |∫ ω, averageScore state r m T (h ++ List.ofFn (replay ω))
                ∂ProbabilityTheory.cond ν {ω | run ω = s} - ρ|} ≤
          2 * Real.exp (-2 * c ^ 2)

/-- **All samplers with one table at once.** In the state `z` the agent draws its next token `b`
from the law `law z` and moves to the state `next z b`. A run cannot leave the set `S` of states,
and the state `goal` can be reached from every state in `S`. Then there is a constant `C` that
depends only on these data, such that the following holds.

Give every state in `S` a score between `0` and `1`, and let `ρ` be the average score of an endless
run in `S`. Change step `t` of a run of `N` tokens to the token `a`, and let the change lead to a
state in `S` on every possible run. Let the outcome be the average score of `T ≥ 2` states in a row
after the change, and let the first of them come at most `T` steps after the change. Then some set
`bad` of runs has total probability at most `1 / T`, and for every other run the blame differs from
`ρ` by at most `C * √(log T / T)` for all samplers that use one table `F` at every step: the answer
after the history `h` is `F (state h)`. The set `bad` is the same for all these samplers. -/
def LongAveragesOneTable : Prop :=
  ∀ {V Z : Type u} [Fintype V] [Fintype Z] [DecidableEq Z] (law : Z → V → ℝ) (next : Z → V → Z)
    (S : Set Z) (goal : Z),
    IsRowStochastic law → HasCommonState (stepLaw law next) S goal →
    ∃ C : ℝ, ∀ r : Z → ℝ, (∀ z ∈ S, r z ∈ Icc (0 : ℝ) 1) →
    ∃ ρ : ℝ, (∀ z ∈ S, IsLongAverage (stepLaw law next) r z ρ) ∧
      ∀ state : List V → Z, (∀ h b, state (h ++ [b]) = next (state h) b) →
      ∀ {N : ℕ} (t : Fin N) (a : V) (m T : ℕ), t < m → m ≤ t + 1 + T → m + T ≤ N + 1 → 2 ≤ T →
      (∀ s, 0 < traceMass (fun h => law (state h)) [] N s → state (before [] s t ++ [a]) ∈ S) →
      ∃ bad : Set (Fin N → V), eventMass (traceMass (fun h => law (state h)) [] N) bad ≤ 1 / T ∧
        ∀ s ∉ bad, ∀ {U : Type v} [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ]
          (F : Z → U → V), (∀ z, MeasurableFibres (F z)) → (∀ z, IsCalibrated μ (F z) (law z)) →
          |blame μ (fun h => F (state h)) (averageScore state r m T) s t a - ρ| ≤
            C * √(Real.log T / T)

/-! ### Coins -/

/-- The state of an agent that tosses coins: its first token and its last token. -/
def coinState (h : List Bool) : Option Bool × Option Bool := (h.head?, h.getLast?)

/-- A new token becomes the last token. It is also the first token if there is none yet. -/
def coinNext (z : Option Bool × Option Bool) (b : Bool) : Option Bool × Option Bool :=
  (z.1.or (some b), some b)

/-- Heads has the score `1`, and tails has the score `0`. -/
noncomputable def headsScore (z : Option Bool × Option Bool) : ℝ :=
  if z.2 = some true then 1 else 0

/-- The number of heads after the first token. -/
def headCount {T : ℕ} (s : Fin (T + 1) → Bool) : ℕ := ∑ i : Fin T, (s i.succ).toNat

/-- **Coins.** Every token is a fair coin, and the agent remembers its first and its last token. The
first token of a run is changed. The outcome is the share of heads in the next `T` tokens.

* This agent satisfies the conditions of `LongAveragesOneTable`. Endless runs have the average score
  `1 / 2`.
* For every `θ` between `0` and `1` some sampler with one table gives the blame
  `1 / 2 + (2 * θ - 1) * (j / T - 1 / 2)` to every run with `j` heads after the first token. So for
  every run the blames of these samplers fill an interval of length `|2 * j - T| / T`.
* The mean of this length over all runs is at least `0.7 / √T` and at most `0.8 / √T + 1 / T`.
* No bound of smaller order than `1 / √T` holds, for all samplers at once or for a single one. For
  some sampler with one table the blame differs from `1 / 2` by at least `1 / (4 * √T)` with
  probability at least `3 / 16`, for every `T`.
* Samplers that change their table from step to step have to be excluded. For every run, some
  sampler whose answers depend on the step, the state and the noise has the blame `1`, and another
  one has the blame `0`. -/
def LongAveragesCoins : Prop :=
  (∀ a : Bool, ∃ (S : Set (Option Bool × Option Bool)) (goal : Option Bool × Option Bool),
    HasCommonState (stepLaw (fun _ => fairCoin) coinNext) S goal ∧ coinState [a] ∈ S ∧
      ∀ z ∈ S, IsLongAverage (stepLaw (fun _ => fairCoin) coinNext) headsScore z (1 / 2)) ∧
  (∀ θ ∈ Icc (0 : ℝ) 1, ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
    (_ : IsProbabilityMeasure μ) (F : Option Bool × Option Bool → U → Bool),
    (∀ z, MeasurableFibres (F z)) ∧ (∀ z, IsCalibrated μ (F z) fairCoin) ∧
      ∀ (T : ℕ) (s : Fin (T + 1) → Bool), 0 < T →
        blame μ (fun h => F (coinState h)) (averageScore coinState headsScore 2 T) s 0 (!s 0) =
          1 / 2 + (2 * θ - 1) * (headCount s / T - 1 / 2)) ∧
  (∀ T : ℕ, 0 < T →
    ∑ s : Fin (T + 1) → Bool, traceMass (fun _ => fairCoin) [] (T + 1) s *
      (|2 * (headCount s : ℝ) - T| / T) ∈ Icc (0.7 / √T) (0.8 / √T + 1 / T)) ∧
  (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
    (F : Option Bool × Option Bool → U → Bool),
    (∀ z, MeasurableFibres (F z)) ∧ (∀ z, IsCalibrated μ (F z) fairCoin) ∧
      ∀ (T : ℕ) (a : Bool), 0 < T →
        3 / 16 ≤ eventMass (traceMass (fun _ => fairCoin) [] (T + 1)) {s | 1 / (4 * √T) ≤
          |blame μ (fun h => F (coinState h)) (averageScore coinState headsScore 2 T) s 0 a -
            1 / 2|}) ∧
  ∀ (T : ℕ) (s : Fin (T + 1) → Bool), 0 < T → ∀ v ∈ ({0, 1} : Set ℝ),
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (F : ℕ → Option Bool × Option Bool → U → Bool),
      IsSampler (fun _ => fairCoin) (T + 1) μ (fun h => F h.length (coinState h)) ∧
        blame μ (fun h => F h.length (coinState h)) (averageScore coinState headsScore 2 T) s 0
          (!s 0) = v

end WhichStep.Replay
