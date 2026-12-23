module

public import WhichStep.Joint.FamilyStatement
public import WhichStep.Joint.NessRateStatement

/-! # The largest probability of a complete list and of a whole family of causes

A sampler and a recorded run are fixed. Only the added variables vary. One refinement gives a
prescribed list, or a prescribed family, at every response table where any refinement can give
it. So the probability of this event is attained, and no refinement does better. The list and
the family may depend on the response table. No support condition is needed, since every
statement compares two events of the same posterior law.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Structural

/-- The largest conditional probability of blaming exactly the steps in `S` is the conditional
probability that the other steps do not pass. One refinement attains it for every sampler and
every record. It gives the list under all three definitions with each listed step a cause on
its own. No refinement gives a larger probability of the list, even under one definition and
if membership in any cause counts. -/
def ListMaximum : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} (g : List V → Bool)
    (S : (List V → V) → Finset (Fin T)),
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ (s : Fin T → V) {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
        onRun μ f s (fun u => AllLists N (S u) u) = onRun μ f s (fun u => ¬ Pass g (S u)ᶜ u) ∧
        ∀ (v : Version) (ν' : Type) (W' : ν' → Type)
          (N' : Model (List V → V) (Option (Fin T) ⊕ ν') (Sum.elim (Value V) W')),
          Refines (Sum.inl (α := Option (Fin T))) N' (model T g) →
          onRun μ f s (fun u => BlamedList N' (S u) v u) ≤
            onRun μ f s (fun u => ¬ Pass g (S u)ᶜ u)

/-- The largest conditional probability that the causes with a step in them are exactly a
prescribed antichain is the conditional probability of the edit test for this antichain: every
accepted transcript has a suitable member of the family among its edited steps. One refinement
attains it for every sampler and every failed record. -/
def FamilyMaximum : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} (v : Version) (g : List V → Bool)
    (F : (List V → V) → Family T), (∀ u, ProperFamily (F u)) →
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ {s : Fin T → V}, g (List.ofFn s) = false →
      ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {K : TokenKernel V} {f : List V → Ω → V}, IsSampler K T μ f →
        onRun μ f s (fun u => HasFamily N v (F u) u) =
          onRun μ f s (fun u => FamilyEdits v s g (F u) u) ∧
        ∀ (ν' : Type) (W' : ν' → Type)
          (N' : Model (List V → V) (Option (Fin T) ⊕ ν') (Sum.elim (Value V) W')),
          Refines (Sum.inl (α := Option (Fin T))) N' (model T g) →
          onRun μ f s (fun u => HasFamily N' v (F u) u) ≤
            onRun μ f s (fun u => FamilyEdits v s g (F u) u)

end WhichStep.Joint
