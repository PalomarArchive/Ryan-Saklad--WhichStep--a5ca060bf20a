module

public import WhichStep.Joint.StoppedStatement

/-! # Finite pooling for countable rows -/

@[expose] public section

namespace WhichStep.Joint.Stopped

open MeasureTheory Set

variable {V : Type}

open Classical in
/-- Truth values of the finitely many answer tests. -/
noncomputable def flags (R : Query V) (u : List V → V) (p : R) : Bool :=
  decide (u p.val.1 = p.val.2)

/-- A realizable pattern of the finite tests. This type is finite even for infinite tokens. -/
noncomputable abbrev Pattern (R : Query V) := Set.range (flags R)

/-- Pool each row's unmentioned answers into a single outcome. -/
noncomputable def pool (R : Query V) (u : List V → V) : Pattern R :=
  ⟨flags R u, u, rfl⟩

/-- Any representative of a pattern gives the same answers on the tests. -/
noncomputable def representative (R : Query V) (z : Pattern R) : List V → V :=
  z.property.choose

/-- The pool at a row is its collection of unmentioned answers. -/
def outside (R : Query V) (h : List V) : Set (List V → V) := {u | (h, u h) ∉ R}

/-- The probabilities of each mentioned answer and of the residual at each tested row.
Only finitely many equalities occur. -/
def poolMarginals [MeasurableSpace V] (R : Query V) (P : ProbabilityMeasure (List V → V))
    (Q : ProbabilityMeasure (Pattern R)) : Prop :=
  ∀ p : R, (Q : Measure (Pattern R)) {z | representative R z p.val.1 = p.val.2} =
      (P : Measure (List V → V)) {u | u p.val.1 = p.val.2} ∧
    (Q : Measure (Pattern R)) (representative R ⁻¹' outside R p.val.1) =
      (P : Measure (List V → V)) (outside R p.val.1)

/-- A finite law lifts to the prescribed countable marginals exactly when the masses
of the mentioned answers and the residual pools match. The reference law supplies only
the marginals. -/
def FinitePooling : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (R : Query V) (P : ProbabilityMeasure (List V → V)) (Q : ProbabilityMeasure (Pattern R)),
    (∃ μ : ProbabilityMeasure (List V → V),
      (∀ h a, (μ : Measure (List V → V)) {u | u h = a} =
        (P : Measure (List V → V)) {u | u h = a}) ∧
      (μ : Measure (List V → V)).map (pool R) = Q) ↔
    poolMarginals R P Q

open Basic.Sequence
open scoped ENNReal

/-- Finite constraints and a finite witness family reduce exactly to a law on a finite
type. Each record, witness and equation is evaluated on representatives of its patterns. -/
def FiniteReduction : Prop :=
  ∀ {V : Type} [Countable V] [MeasurableSpace V] [MeasurableSingletonClass V]
    (K : TokenKernel V) (s : Query V) (b : ℝ) (D : Set (Query V × Query V))
    (W : Set (Query V)) (P : ProbabilityMeasure (List V → V)),
    (∀ h a, (P : Measure (List V → V)).real {u | u h = a} = K h a) →
    D.Finite → W.Finite →
    ∃ R : Query V, Finite (Pattern R) ∧ ∀ c : ℝ≥0∞,
      c ∈ masses K s b D W ↔ ∃ Q : ProbabilityMeasure (Pattern R), poolMarginals R P Q ∧
        (Q : Measure (Pattern R)).real (representative R ⁻¹' agrees s) = b ∧
        (∀ d ∈ D, (Q : Measure (Pattern R)).real
          (representative R ⁻¹' (agrees d.1 ∩ agrees d.2)) =
          (Q : Measure (Pattern R)).real (representative R ⁻¹' agrees d.1) *
            (Q : Measure (Pattern R)).real (representative R ⁻¹' agrees d.2)) ∧
        (Q : Measure (Pattern R)) (representative R ⁻¹' passes s W) = c

end WhichStep.Joint.Stopped
