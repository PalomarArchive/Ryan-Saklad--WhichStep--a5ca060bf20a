module

public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Topology.Instances.Real.Lemmas

/-! # Seeded training and optimizer trajectories -/

@[expose] public section

section

/-! ## Iteration of a time-dependent update -/

namespace WhichStep.Basic.Optimization

variable {E : Type*}

/-- The run of a time-dependent update `step` from `initial`: state `0` is
`initial` and state `t + 1` is `step t` applied to state `t`. -/
def trajectory (step : ℕ → E → E) (initial : E) : ℕ → E
  | 0 => initial
  | t + 1 => step t (trajectory step initial t)

end WhichStep.Basic.Optimization

end

section

/-! ## Seeded training runs

A `Training U B E` is an executed run as a function of its seed `u : U`: the seed
fixes the initial state, the ordered stream of batches `B`, and every source of
randomness used by the update. The state `E` is the optimizer's full state, so it
may carry momentum buffers, moments and clocks besides the weights. The states of
the run are `Training.iterates`, a `trajectory` of the update along the loader.

A run built from an optimizer and a gradient field is `Training.ofOptimizer`
(`Basic/Optimization.lean`).
-/

namespace WhichStep.Basic.Optimization

/-- The seed selects initialization, minibatches, and all randomness used by the
update with that minibatch. The state may include momentum and loader state. -/
structure Training (U B E : Type*) where
  init : U → E
  loader : U → ℕ → B
  update : U → ℕ → B → E → E

/-- The states of the run with seed `u`: state `t + 1` is the update at time `t`
with the `t`-th batch applied to state `t`. -/
def Training.iterates {U B E : Type*} (P : Training U B E) (u : U) : ℕ → E :=
  trajectory (fun t ↦ P.update u t (P.loader u t)) (P.init u)

end WhichStep.Basic.Optimization

end

section

/-! ## Optimizers as values of one type -/

namespace WhichStep.Basic.Optimization

/-- An optimizer on parameters `P` with full state `S`. `step t gradient s` is the
state after the update at time `t` from state `s`, when the loss at that update has
gradient field `gradient`; time-dependent hyperparameters such as the learning-rate
schedule read `t`. -/
structure Optimizer (P S : Type*) where
  /-- The state at the start of training from the given weights. -/
  start : P → S
  /-- The update at time `t` with gradient field `gradient`. -/
  step : ℕ → (P → P) → S → S
  /-- The weights stored in a state. -/
  weights : S → P

variable {U B P S : Type*}

/-- The seeded run of optimizer `O`: the seed `u` fixes the initial state `init u`
and the batches `loader u t`, and the update at time `t` is `O.step t` on the
gradient field `gradient u t batch` of the loss on the current batch. A fresh start
from weights `w u` is `init u = O.start (w u)`. -/
def Training.ofOptimizer (O : Optimizer P S) (init : U → S) (loader : U → ℕ → B)
    (gradient : U → ℕ → B → P → P) : Training U B S where
  init := init
  loader := loader
  update u t batch := O.step t (gradient u t batch)

end WhichStep.Basic.Optimization

end
