module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.IntegralCompProd
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-! # Two outcomes that are compared in pairs -/

@[expose] public section

section

/-! ## Discordance in a paired binary comparison

Two measurable success events on one probability space encode every joint
law for the two outcomes, with arbitrary dependence.
-/

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval
noncomputable section

namespace WhichStep.Basic.PairedEvaluation

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The two runs return different binary outcomes. -/
def disagreement (A B : Set Ω) : Set Ω := (A \ B) ∪ (B \ A)

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {A B : Set Ω}

theorem difference_abs_le_discordance (ha : MeasurableSet A) (hb : MeasurableSet B) :
    |μ.real A - μ.real B| ≤ μ.real (disagreement A B) :=
  abs_measureReal_sub_le_measureReal_symmDiff ha.nullMeasurableSet hb.nullMeasurableSet

end WhichStep.Basic.PairedEvaluation

end

end

section

/-! ## The probability that two outputs differ -/

open MeasureTheory Set

noncomputable section

namespace WhichStep.Basic.PairedEvaluation.Examples

variable {V Ω : Type*}

/-- The mismatch probability of two categorical outputs is the complement
of the sum of their common diagonal masses. -/
theorem mismatch_probability [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (a b : Ω → V) (ha : Measurable a) (hb : Measurable b) :
    μ.real {x | a x ≠ b x} = 1 - ∑ i, μ.real {x | a x = i ∧ b x = i} := by
  let E := fun i ↦ {x | a x = i ∧ b x = i}
  have hE (i : V) : MeasurableSet (E i) :=
    (ha (measurableSet_singleton i)).inter (hb (measurableSet_singleton i))
  have hd : Pairwise (fun i j ↦ Disjoint (E i) (E j)) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun x hx h' ↦ hij (hx.1.symm.trans h'.1)
  have he : {x | a x ≠ b x} = (⋃ i, E i)ᶜ := by
    ext x
    simp [E, eq_comm]
  rw [he, measureReal_compl (MeasurableSet.iUnion hE), measureReal_iUnion_fintype hd hE, probReal_univ]

end WhichStep.Basic.PairedEvaluation.Examples

end

end
