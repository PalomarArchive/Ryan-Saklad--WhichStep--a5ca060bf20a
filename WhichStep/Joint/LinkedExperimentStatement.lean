module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Probability.Independence.Basic

/-! # Two yes or no answers per run

Each step has a binary address. A cut reads the same position of every address and splits
the steps into two groups. Before a run choose some steps and a measurable set for each.
Each group reports one bit, whether all its chosen readings belong to their sets.
The experiment can use different choices on different fresh runs. It requires access to
the readings as they occur, with no need to store or replay them.

The criterion uses covariance within each setting. The cut lower bound is specific to
that criterion. Comparing rates across settings can also show dependence, for instance
by comparing a joint report to the product of separately measured single-step rates.
-/

@[expose] public section

namespace WhichStep.Joint.LinkedExperiment

open MeasureTheory ProbabilityTheory

variable {T m : ℕ} {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U]

/-- The event that all readings at the chosen steps pass their respective tests. -/
def report (X : Fin T → Ω → U) (S : Finset (Fin T)) (A : Fin T → Set U) : Set Ω :=
  ⋂ i ∈ S, X i ⁻¹' A i

/-- Absolute covariance of the two reports for one choice of cut and tests. -/
noncomputable def discrepancy (c : Fin T → Fin m → Bool) (P : Measure Ω)
    (X : Fin T → Ω → U) (A : Fin T → Set U) (k : Fin m) (S : Finset (Fin T)) : ℝ :=
  |P.real (report X S A) -
    P.real (report X (S.filter fun i => c i k = true) A) *
    P.real (report X (S.filter fun i => c i k ≠ true) A)|

/-- For each cut and choice of tests the probability that both bits are true differs
from the product of their probabilities by at most `δ`. These are population quantities. -/
def Checks (c : Fin T → Fin m → Bool) (P : Measure Ω) (X : Fin T → Ω → U) (δ : ℝ) : Prop :=
  ∀ (k : Fin m) (S : Finset (Fin T)) (A : Fin T → Set U),
    (∀ i ∈ S, MeasurableSet (A i)) → discrepancy c P X A k S ≤ δ

/-- A family of cuts detects all failures of mutual independence, for all measurable
readings on any probability space. The readings may be the noises or functions of them. -/
def Detects (c : Fin T → Fin m → Bool) : Prop :=
  ∀ {Ω U : Type} [MeasurableSpace Ω] [MeasurableSpace U] (P : Measure Ω)
    [IsProbabilityMeasure P] (X : Fin T → Ω → U), (∀ i, Measurable (X i)) →
      (Checks c P X 0 ↔ iIndepFun X P)

/-- Exactly the codes with distinct addresses work. The budget counts cuts, not the
number of choices of measurable sets tested at each cut or the number of runs. -/
def CutBudget : Prop :=
  (∀ {T m : ℕ} (c : Fin T → Fin m → Bool), Detects c ↔ Function.Injective c) ∧
  (∀ T m : ℕ, (∃ c : Fin T → Fin m → Bool, Detects c) ↔ T ≤ 2 ^ m)

end WhichStep.Joint.LinkedExperiment
