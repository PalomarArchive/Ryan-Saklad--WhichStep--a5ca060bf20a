module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import WhichStep.Basic.Sequence

/-! # Finite tests for an unbounded stopping horizon

A verdict can be witnessed by a finite number of answers. There need be no common bound
on their depths. The factual record, too, is specified by finitely many answers.
-/

@[expose] public section

namespace WhichStep.Joint.Stopped

open MeasureTheory Basic.Sequence
open scoped ENNReal

variable {V : Type}

/-- Required answers at finitely many histories. An edited token requires no natural answer. -/
abbrev Query (V : Type) := Finset (List V × V)

/-- A table gives all the requested answers. -/
def agrees (q : Query V) : Set (List V → V) := {u | ∀ p ∈ q, u p.1 = p.2}

/-- The recorded answers hold and one of the finite witnesses works. -/
def passes (s : Query V) (W : Set (Query V)) : Set (List V → V) :=
  agrees s ∩ ⋃ q ∈ W, agrees q

variable [MeasurableSpace V]

/-- A split into two groups of answers whose joint probability must factor.
Impose all splits across disjoint depths for independent steps. For the chain
condition, impose just the splits of distinct histories along a chain. -/
def factors (μ : ProbabilityMeasure (List V → V)) (pair : Query V × Query V) : Prop :=
  (μ : Measure (List V → V)).real (agrees pair.1 ∩ agrees pair.2) =
    (μ : Measure (List V → V)).real (agrees pair.1) *
      (μ : Measure (List V → V)).real (agrees pair.2)

/-- All one-history marginals, prescribed record mass and the selected independence tests. -/
def fits (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (μ : ProbabilityMeasure (List V → V)) : Prop :=
  (∀ h a, (μ : Measure (List V → V)).real {u | u h = a} = K h a) ∧
    (μ : Measure (List V → V)).real (agrees s) = b ∧ ∀ d ∈ D, factors μ d

/-- **Unbounded witnesses.** One calibrated law can keep the joint mass of a record
and a pass at most `c` exactly when this is possible separately for each finite list of
witnesses and each finite list of factorization tests. For a positive record mass `b`,
take `c = b * p` to test a bound `p` on the conditional probability. -/
def StoppedPass : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (W : Set (Query V)) (c : ℝ≥0∞),
    (∃ μ, fits K s b D μ ∧ (μ : Measure (List V → V)) (passes s W) ≤ c) ↔
    ∀ A ⊆ W, A.Finite → ∀ B ⊆ D, B.Finite →
      ∃ μ, fits K s b B μ ∧ (μ : Measure (List V → V)) (passes s A) ≤ c

/-- Attainable joint probabilities of the factual record and a finite-witness pass. -/
def masses (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (W : Set (Query V)) : Set ℝ≥0∞ :=
  (fun μ : ProbabilityMeasure (List V → V) => (μ : Measure (List V → V)) (passes s W)) ''
    {μ | fits K s b D μ}

/-- The minimum over all calibrated tables exists and equals the supremum of the
finite-test infima. The minimizing law need not be chosen in advance. -/
def StoppedMinimum : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (W : Set (Query V)), (∃ μ, fits K s b D μ) →
    IsLeast (masses K s b D W)
      (⨆ A ⊆ W, ⨆ (_ : A.Finite), ⨆ B ⊆ D, ⨆ (_ : B.Finite), sInf (masses K s b B A))

end WhichStep.Joint.Stopped
