module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination
public import Mathlib.Probability.Distributions.Geometric
public import WhichStep.Basic.Transformer

/-! # Which switches change a decision of the decoder?

An agent built on a run of the reference decoder reads a prompt and the answers of its tools. Both
are set by binary switches: a message is shown or left out, a tool returns one text or another. A
decision is read off the generated tokens. A replay keeps the noise tape and changes the switches.
So the noise tapes are the units of `Recovers`, and the replays are its reads.

* `SwitchedLoop`: the prompt, the answers of the tools and the decision.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset MeasureTheory Basic.Transformer

universe u v w

/-- **An agent loop with binary switches.** The switches `x` set the prompt `first x :: tail x` and
the tokens `env x` that the environment returns in place of the draws of the decoder. A decision is
read off the first `length` tokens. -/
structure SwitchedLoop (V I Y : Type*) where
  /-- The first token of the prompt. -/
  first : (I → Bool) → V
  /-- The rest of the prompt. -/
  tail : (I → Bool) → List V
  /-- The token that the environment returns after a given output, if it returns one. -/
  env : (I → Bool) → List V → Option V
  /-- The number of tokens that are generated. -/
  length : ℕ
  /-- The decision that is read off the tokens. -/
  read : (Fin length → V) → Y

namespace SwitchedLoop

variable {V : Type*} [Fintype V] [DecidableEq V] {d h q f l : ℕ} {U B Q Ω : Type*}
  [MeasurableSpace Ω] {I : Type u} {Y : Type v}
  (E : SwitchedLoop V I Y) (R : DecoderRun V d h q f l U B Q Ω) (s : U)

/-- The decision of the checkpoint of seed `s` on a noise tape, as a function of the switches. -/
noncomputable def decision (tape : Fin E.length → Ω) (x : I → Bool) : Y :=
  E.read (R.agentTranscript s (E.first x) (E.tail x) (E.env x) E.length tape)

end SwitchedLoop

end WhichStep.Parents
