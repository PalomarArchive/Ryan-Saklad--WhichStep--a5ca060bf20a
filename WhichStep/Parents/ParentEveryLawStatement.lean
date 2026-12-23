module

public import WhichStep.Parents.ParentCostStatement

/-! # Units from any probability space

The cost `leastReads` is defined with finite populations. Here a unit is drawn from any probability
measure. The answers need no structure. It is enough that equal answers can be recognised: for each
pair of settings the event of equal answers is measurable.

* `ParentLaw`: an admissible population with any law.
* `RecoversEveryLaw`: a procedure that works for all of them.
* `FinitePopulationsSuffice`: the same numbers of reads suffice in both settings.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset MeasureTheory Basic.Probability Basic.Sequence

universe u v w

/-- **An admissible population with any law.** A unit `ω` is drawn from the probability measure `P`
and answers the setting `x` with `F ω x`. Equal answers can be recognised: for each pair of settings
the event of equal answers is measurable. The set `S` consists of the inputs that are pivotal with
positive probability, the functional parents. Each of them is pivotal with probability at least
`γ`. -/
structure ParentLaw {I : Type u} {Y : Type v} {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Ω → (I → Bool) → Y) (S : Finset I) (γ : ℝ) : Prop where
  compare : ∀ x x', MeasurableSet {ω | F ω x = F ω x'}
  mem_iff : ∀ i, i ∈ S ↔ 0 < P {ω | Pivotal (F ω) i}
  mass : ∀ i ∈ S, γ ≤ P.real {ω | Pivotal (F ω) i}

/-- **A randomized procedure for every law of the units.** As in `Recovers`, the procedure draws a
seed and then runs an adaptive tree, with at most `T` reads on every transcript. The units are now
independent draws from any probability measure `P` such that equal answers can be recognised. The
returned set is a random variable for each seed, and the error is at most `δ` for every admissible
population. -/
def RecoversEveryLaw (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (r : ℕ) (γ δ : ℝ)
    (T : ℕ) : Prop :=
  ∃ (n m : ℕ) (μ : Fin m → ℝ) (tree : Fin m → QueryTree (UnitQuery (Fin n) I) Y (Finset I)),
    IsProbVec μ ∧ (∀ k answers, (tree k).depth answers ≤ T) ∧
    ∀ {Ω : Type w} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      {F : Ω → (I → Bool) → Y} {S : Finset I}, ParentLaw P F S γ → #S ≤ r →
      (∀ k A, MeasurableSet {z : Fin n → Ω | (tree k).run (unitAnswers F z) = A}) ∧
      ∑ k, μ k * (Measure.pi fun _ : Fin n => P).real
        {z | (tree k).run (unitAnswers F z) ≠ S} ≤ δ

/-- **Finite populations suffice.** Let `γ > 0`. A procedure with at most `T` reads and error at
most `δ` exists for all laws of the units if and only if it exists for all finite populations. -/
def FinitePopulationsSuffice : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (r T : ℕ) (γ δ : ℝ), 0 < γ →
    (RecoversEveryLaw.{u, v, w} I Y r γ δ T ↔ Recovers I Y r γ δ T)

end WhichStep.Parents
