module

public import WhichStep.Joint.CountableStatement

/-! # Arbitrary edits and countably supported natural answers

An alphabet can be uncountable even though every natural answer comes from a discrete law.
A paid edit may use any token. The positive atoms can vary with the history.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Replay

/-- **Certainty for arbitrary edits.** On any alphabet, the auxiliary value is one exactly
when some subset passes almost surely given the record under all compatible samplers.
The same holds with the chain condition. A strict deficit gives a measurable event of
failures with a stated lower bound. No measurability of the union over edits is required. -/
def AtomicCertainty : Prop :=
  ∀ {V : Type} [Inhabited V] {T : ℕ} {K : TokenKernel V}, CountableRows K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (D : Finset (Fin T)) (k : ℕ),
    (Sure K s (Within g D k) ↔ bestChance K s g D T [] k = 1) ∧
    (ChainSure K s (Within g D k) ↔ bestChance K s g D T [] k = 1) ∧
    (∀ δ : ℝ, δ = 1 - bestChance K s g D T [] k → 0 < δ →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          ∃ A : Set (Fin T → Ω), MeasurableSet A ∧
            A ⊆ {w | rollout f [] T w = s} ∩ {w | ¬ Within g D k (response f w)} ∧
            ∏ r : Fin T, min 1 (δ / (T * K (before [] s r) (s r))) ≤
              (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).real A)

/-- On almost every tape, the histories where a natural answer lies outside the row's atoms
form an open set at each depth. The empty set is allowed. -/
def OpenMisses {V Ω : Type} [TopologicalSpace V] [MeasurableSpace Ω] {T : ℕ}
    (K : TokenKernel V) (P : Measure (Fin T → Ω)) (f : List V → Ω → V) : Prop :=
  ∀ᵐ w ∂P, ∀ i : Fin T,
    IsOpen {x : Fin i.val → V | K (List.ofFn x) (f (List.ofFn x) (w i)) = 0}

/-- **Possibility for arbitrary edits.** For a separable alphabet, an open set of unsupported
answers at each depth suffices to recover the positive test. If the test fails then every
such sampler, even under the chain condition, fails almost surely. If the test succeeds then
some sampler with independent steps, answering within support everywhere, passes on a
measurable event of positive probability. -/
def RegularPossibility : Prop :=
  ∀ {V : Type} [Inhabited V] [TopologicalSpace V] [TopologicalSpace.SeparableSpace V]
    {T : ℕ} {K : TokenKernel V}, CountableRows K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ (D : Finset (Fin T)) (k : ℕ),
    (Can K s g D T [] k →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ (∀ h z, 0 < K h (f h z)) ∧
        ∃ A : Set (Fin T → Ω), MeasurableSet A ∧
          A ⊆ {w | rollout f [] T w = s} ∩ {w | Within g D k (response f w)} ∧
          0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} A) ∧
    (¬ Can K s g D T [] k →
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P]
        {f : List V → Ω → V}, LooksRight K 0 P f → OpenMisses K P f →
        ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s},
          ¬ Within g D k (response f w))

end WhichStep.Joint
