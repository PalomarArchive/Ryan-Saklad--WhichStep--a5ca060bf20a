module

public import WhichStep.Joint.Statement

/-! # Which lists of steps can be blamed together?

A step on a list can belong to a group, possibly containing new variables.
A stronger witness makes each listed step a singleton cause, under all three
definitions with one refinement. Both use the modified pass test on the
complement of the list.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- The old steps belonging to at least one minimal cause are exactly `S`. -/
def BlamedList (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (S : Finset (Fin T)) (v : Version) (u : List V → V) : Prop :=
  ∀ i, v.Blames N u (.inl (some i)) (.inl none) ↔ i ∈ S

/-- All three versions agree on the entire list, with each step a cause on its own. -/
def AllLists (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (S : Finset (Fin T)) (u : List V → V) : Prop :=
  ∀ v : Version, BlamedList N S v u ∧ ∀ i ∈ S,
    v.Cause N u (fun x => x = .inl (some i)) (.inl none)

/-- Occurs with positive probability under the posterior of at least one compatible sampler. -/
def PossibleOnRun [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (P : (List V → V) → Prop) : Prop :=
  ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
    0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} {w | P (response f w)}

/-- Some single refinement realizes the list under the chosen quantifier on tables. -/
def RealizesList (g : List V → Bool) (S : Finset (Fin T))
    (Q : ((List V → V) → Prop) → Prop) : Prop :=
  ∃ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Q (AllLists N S)

/-- Simultaneous blame. A list can occur exactly if it meets every group whose
pass is forced. One refinement can give that list for every sampler, almost
surely given the record, exactly if it meets every group whose pass is possible. -/
def JointLists : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ S : Finset (Fin T),
    (RealizesList g S (PossibleOnRun K s) ↔
      ∀ D, Force K s g D T [] D.card → ∃ i ∈ D, i ∈ S) ∧
    (RealizesList g S (Sure K s) ↔
      ∀ D, Can K s g D T [] D.card → ∃ i ∈ D, i ∈ S)

end WhichStep.Joint
