module

public import WhichStep.Replay.JointProcessStatement

/-! # Testing uniqueness of a stable sampling process by finite lists -/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

/-- For every finite query and every positive tolerance there is a finite list of laws
including the query on which all exact stable samplers agree within that tolerance about
the probability of the specified answers. Each test only uses the joint distribution
of the answers on the finite list. -/
def FiniteAnswerTests {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) : Prop :=
  ∀ G ⊆ F, G.Finite → ∀ (t : (Fin (n + 3) → ℝ) → Fin (n + 3)) (ε : ℝ), 0 < ε →
    ∃ H, G ⊆ H ∧ H ⊆ F ∧ H.Finite ∧
      ∀ {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
        [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
        {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)},
        (∀ r, MeasurableFibres (S r)) → (∀ r, MeasurableFibres (S' r)) →
        IsCalibratedOn H μ S → IsCalibratedOn H μ' S' → IsStableOn H μ S → IsStableOn H μ' S' →
        |μ.real {ω | ∀ p ∈ G, S p ω = t p} - μ'.real {ω | ∀ p ∈ G, S' p ω = t p}| < ε

/-- **Any family of laws on at least three tokens.** All exact stable samplers have
the same law on the product sigma algebra exactly when the finite tests work at all
positive tolerances. The family can be uncountable, and probabilities can be zero. -/
def JointLawIsForcedIffTests : Prop :=
  ∀ {n : ℕ} (F : Set (Fin (n + 3) → ℝ)), JointLawIsForced.{0} F ↔ FiniteAnswerTests F

end WhichStep.Replay
