module

public import WhichStep.Joint.Statement

/-! # An open verdict on a group really has two answers

A verdict on a group is open if neither answer is final. Then each answer occurs on some
replay of the recorded run, in some refinement. One sampler shows this for all groups.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

/-- One sampler with the given kernel serves every record, every grader, every group and every
definition. If neither verdict on the group is final, then for each of the two answers some
refinement gives this answer with positive probability given the record. -/
def GroupOpen : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] (T : ℕ) {K : TokenKernel V}, IsRowStochastic K →
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      ∀ (s : Fin T → V) (g : List V → Bool) (C : Finset (Fin T)) (v : Version),
        (∀ b, ¬ Sure K s (Fixed v g C b)) → ∀ b : Bool,
          ∃ (ν : Type) (W : ν → Type)
            (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
            Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
            0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
              {w | v.Cause N (response f w) (old (group C)) (.inl none) ↔ b = true}

end WhichStep.Joint
