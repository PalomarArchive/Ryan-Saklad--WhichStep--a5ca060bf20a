module

public import WhichStep.Joint.StoppedStatement

/-! # Conditional probabilities and independent groups of histories -/

@[expose] public section

namespace WhichStep.Joint.Stopped

open MeasureTheory ProbabilityTheory Basic.Sequence
open scoped ENNReal

variable {V : Type}

/-- A test only asks for answers from the specified histories. -/
def uses (H : Set (List V)) (q : Query V) : Prop := ∀ p ∈ q, p.1 ∈ H

/-- The information available from the answers at a group of histories. -/
abbrev rowInfo (H : Set (List V)) : MeasurableSpace (List V → V) :=
  MeasurableSpace.generateFrom {E | ∃ h ∈ H, ∃ A : Set V, E = {u | u h ∈ A}}

/-- Separation between blocks of histories means that their responses are independent.
For step independence, separate blocks using disjoint depths. For chain independence,
separate disjoint blocks on a common chain. -/
def BlockEquations : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (μ : ProbabilityMeasure (List V → V)) (separate : Set (Set (List V) × Set (List V))),
    (∀ d : Query V × Query V, (∃ p ∈ separate, uses p.1 d.1 ∧ uses p.2 d.2) → factors μ d) ↔
    ∀ p ∈ separate, Indep (rowInfo p.1) (rowInfo p.2) (μ : Measure (List V → V))

variable [MeasurableSpace V]

/-- The attainable probabilities of a pass conditional on the record. -/
noncomputable def conditionalMasses (K : TokenKernel V) (s : Query V) (b : ℝ)
    (D : Set (Query V × Query V)) (W : Set (Query V)) : Set ℝ≥0∞ :=
  (fun μ : ProbabilityMeasure (List V → V) =>
    cond (μ : Measure (List V → V)) (agrees s) (⋃ q ∈ W, agrees q)) ''
    {μ | fits K s b D μ}

/-- The least conditional probability is the supremum of the finite-test infima. -/
def ConditionalMinimum : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (W : Set (Query V)), 0 < b → (∃ μ, fits K s b D μ) →
    IsLeast (conditionalMasses K s b D W)
      (⨆ A ⊆ W, ⨆ (_ : A.Finite), ⨆ B ⊆ D, ⨆ (_ : B.Finite),
        sInf (conditionalMasses K s b B A))

end WhichStep.Joint.Stopped
