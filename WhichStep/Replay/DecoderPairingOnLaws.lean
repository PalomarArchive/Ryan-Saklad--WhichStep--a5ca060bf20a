module

public import Mathlib.Algebra.Order.Interval.Set.Group
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.Analysis.InnerProductSpace.Trace
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Sign
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Set.Finite.List
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import WhichStep.Basic.Transformer

/-! # The finite set of laws served by a decoder

`servedLaws` collects the next-token laws after all output histories shorter than the horizon.
`servedLaws_finite` proves that this set is finite.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Transformer

universe u

variable {n d h r f l : ℕ} {U B S Ω : Type*} [MeasurableSpace Ω]

/-- The next-token laws that a decoder uses when it writes at most `T` tokens after the prompt
`first :: tail`: its laws after all outputs shorter than `T`. -/
noncomputable def servedLaws (R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω) (u : U) (first : Fin (n + 3))
    (tail : List (Fin (n + 3))) (T : ℕ) : Set (Fin (n + 3) → ℝ) :=
  R.kernel u first tail '' {output | output.length < T}

variable {R : DecoderRun (Fin (n + 3)) d h r f l U B S Ω} {u : U} {first : Fin (n + 3)}
  {tail : List (Fin (n + 3))}

/-- A decoder uses finitely many laws. -/
theorem servedLaws_finite (T : ℕ) : (servedLaws R u first tail T).Finite :=
  (List.finite_length_lt _ T).image _

end WhichStep.Replay
