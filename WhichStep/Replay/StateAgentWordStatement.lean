module

public import Mathlib.Computability.Language
public import WhichStep.Replay.RescueFewStatesStatement

/-! # Finite state tables and rescue probabilities

A `StateTable` specifies the token probabilities and the next state for each step and state.
The token probabilities share a denominator. The last state determines success.

`StateTable.IsOneChange` requires valid probability rows, a possible recorded prefix and a
replacement different from its last token. The run and the replay then take the same number
of further steps on the same noise. `StateTable.rescuesByState` collects the chances that
the run fails and the replay succeeds as the sampler varies. Each sampler reads only the
step, the state and the noise.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsProbVec)
open Basic.Sequence (traceMass)

/-- The tables of an agent that is given by states. The tokens are the numbers
`0, …, tokens - 1`, and the states are the numbers `0, …, states - 1`. In the state `x`
the token of step `r` is `a` with the probability `parts r x a / denominator`, and then the state
becomes `next r x a`. Steps are counted from zero. The values at steps from `steps` on have no
meaning. -/
structure StateTable where
  /-- The number of tokens. -/
  tokens : ℕ
  /-- The number of states. -/
  states : ℕ
  /-- The number of steps. -/
  steps : ℕ
  /-- The common denominator of all probabilities. -/
  denominator : ℕ
  /-- The state before the first token. -/
  start : Fin states
  /-- The numerators of the probabilities of the next token. -/
  parts : ℕ → Fin states → Fin tokens → ℕ
  /-- The state after the next token. -/
  next : ℕ → Fin states → Fin tokens → Fin states
  /-- The last states that count as a success. -/
  good : Fin states → Bool

namespace StateTable

/-- The agent whose tables are given by formulas in numbers. It has `q` tokens, `N` states and `T`
steps, the common denominator is `D`, and the first state is `0`. If a value of `next` is not below
`N`, its remainder modulo `N` takes its place. -/
abbrev ofNumbers (q N T D : ℕ) (pos : 0 < N) (p next : ℕ → ℕ → ℕ → ℕ) (good : ℕ → Bool) :
    StateTable where
  tokens := q
  states := N
  steps := T
  denominator := D
  start := ⟨0, pos⟩
  parts r x a := p r x a
  next r x a := ⟨next r x a % N, Nat.mod_lt _ pos⟩
  good x := good x

variable (A : StateTable)

/-- The agent that the tables describe. -/
noncomputable def agent : StateAgent (Fin A.tokens) (Fin A.states) where
  start := A.start
  law r x a := A.parts r x a / A.denominator
  next := A.next
  good := A.good

/-- A well-posed question about one change with `m` later steps. The recorded tokens `s` are those
of the steps `0, …, t`, and `m` more tokens follow. The change puts the token `a` in the place of
the last recorded one. In every state the probabilities of the next token are those of a probability
vector, the recorded tokens have a positive probability, and the change is a real one. -/
structure IsOneChange (m : ℕ) {t : ℕ} (s : Fin (t + 1) → Fin A.tokens) (a : Fin A.tokens) :
    Prop where
  rows : ∀ r < A.steps, ∀ x, IsProbVec (A.agent.law r x)
  steps : A.steps = t + 1 + m
  possible : 0 < traceMass A.agent.kernel [] (t + 1) s
  differs : a ≠ s (Fin.last t)

/-- The values of the rescue probability under the samplers that read only the step, the state and
the noise. The run has the recorded tokens `s`, the replay has the token `a` in the place of the
last one, and `m` more tokens follow on the same noise. The rescue probability is the chance that
the run fails and the replay succeeds. -/
noncomputable def rescuesByState (m : ℕ) {t : ℕ} (s : Fin (t + 1) → Fin A.tokens)
    (a : Fin A.tokens) : Set ℝ :=
  A.agent.stateValues m (List.ofFn s) (List.ofFn (Function.update s (Fin.last t) a))

end StateTable

end WhichStep.Replay
