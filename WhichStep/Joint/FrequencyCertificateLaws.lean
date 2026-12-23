module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Embedding
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
public import Mathlib.Order.SaddlePoint
public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Probability

/-! # Probability vectors with a common denominator

For a positive denominator, the row probabilities sum to one exactly when the
natural-number numerators sum to the denominator.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open scoped Finset Nat

/-- Natural numbers over a common denominator form a probability vector exactly if they add up to
the denominator. -/
theorem isProbVec_fractions_iff {ι : Type} [Fintype ι] {N : ℕ} (posN : 0 < N) {p : ι → ℕ} :
    IsProbVec (fun c => (p c : ℝ) / N) ↔ ∑ c, p c = N := by
  have real : (0 : ℝ) < N := Nat.cast_pos.mpr posN
  have sum : ∑ c, (p c : ℝ) / N = 1 ↔ ∑ c, p c = N := by
    rw [← Finset.sum_div, div_eq_one_iff_eq real.ne', ← Nat.cast_sum, Nat.cast_inj]
  exact ⟨fun law => sum.mp law.sum_eq_one,
    fun eq => ⟨fun c => div_nonneg (Nat.cast_nonneg _) real.le, sum.mpr eq⟩⟩

end WhichStep.Joint
