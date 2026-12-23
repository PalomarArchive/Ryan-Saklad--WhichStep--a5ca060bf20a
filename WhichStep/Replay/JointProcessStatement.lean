module

public import WhichStep.Replay.JointPairingStatement

/-! # The law of the answers on an arbitrary family of token distributions -/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

universe u

/-- Uniqueness of the law on the product sigma algebra. This compares all measurable
events even when the family is infinite and each individual answer table has mass zero. -/
def JointLawIsForced {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) : Prop :=
  ∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)},
    (∀ r, MeasurableFibres (S r)) → (∀ r, MeasurableFibres (S' r)) →
    IsCalibratedOn F μ S → IsCalibratedOn F μ' S' → IsStableOn F μ S → IsStableOn F μ' S' →
    μ.map (fun ω (p : F) => S p ω) = μ'.map (fun ω (p : F) => S' p ω)

/-- A sufficient condition with no bound on the family size or restriction on zeros.
Each finite set of queries must be contained in a finite list within the family that forces
its answers. For a star, adjoining the centre to the queries suffices. -/
def JointLawFromFiniteLists : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 3) → ℝ)}, (∀ r ∈ F, IsProbVec r) →
    ((∀ G ⊆ F, G.Finite → ∃ H, G ⊆ H ∧ H ⊆ F ∧ H.Finite ∧ JointIsForced.{u} H) →
      JointLawIsForced.{u} F) ∧ (IsStar F → JointLawIsForced.{u} F)

end WhichStep.Replay
