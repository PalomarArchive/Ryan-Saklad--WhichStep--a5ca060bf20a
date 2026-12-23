module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Tactic
public import WhichStep.Structural.Older

/-! # Small errors in the table

An investigation works with a model `M`. The true model `T` has the same variables, but its
equations are not known exactly. So `T` is random. For each single intervention, both models give
the same results with probability at least `1 - ε`. How likely is it that they give the same
verdict on a single variable `x` under the modified definition?

A yes rests on two answers of the true model. A no rests on many (`SmallErrors`).
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Structural

/-- The variable `x` alone is a cause of `y` under the modified definition of Halpern and Pearl. -/
def CauseAlone {U ι : Type} {V : ι → Type} (M : Model U ι V) (u : U) (x y : ι) : Prop :=
  Version.modified.Cause M u (fun k => k = x) y

/-- **Small errors.** Fix a context `u`. The true model `T ω` is random and has the same variables
as `M`. For every intervention `d`, including the one that sets nothing, the probability is at
most `ε` that some variable gets different values in the two models.

* If `x` alone is a cause of `y` in `M`, then the probability is at least `1 - 2 * ε` that it is
  one in the true model.
* Let `D` be the set of the variables other than `x` and `y` of which `x` alone is a cause in `M`.
  Let `D` be finite with `c` members, and let `x` have `m` values. If `x` alone is not a cause of
  `y` in `M`, then the probability is at least `1 - (1 + (m - 1) * 2 ^ c) * ε` that it is not a
  cause of `y` in the true model.

The set of variables may be infinite, and the order of the variables in the true model may be
another one. -/
def SmallErrors : Prop :=
  ∀ (Ω U ι : Type) (V : ι → Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Model U ι V) (T : Ω → Model U ι V) (u : U) (x y : ι) (ε : ℝ),
    (∀ d : Act V, μ.real {ω | ∃ k, (T ω).solve u d k ≠ M.solve u d k} ≤ ε) →
    (CauseAlone M u x y → 1 - 2 * ε ≤ μ.real {ω | CauseAlone (T ω) u x y}) ∧
    ∀ [Fintype (V x)] (D : Finset ι), (∀ k, k ∈ D ↔ k ≠ x ∧ k ≠ y ∧ CauseAlone M u x k) →
      ¬ CauseAlone M u x y →
        1 - (1 + ((Fintype.card (V x) : ℝ) - 1) * 2 ^ D.card) * ε ≤
          μ.real {ω | ¬ CauseAlone (T ω) u x y}

end WhichStep.Joint
