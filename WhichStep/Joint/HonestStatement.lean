module

public import WhichStep.Joint.Statement

/-! # Which passing groups can a transcript-only grader ever see?

An added field may change a step under intervention, but a free step must
remain in the kernel support and a free outcome must always grade the actual
transcript. These requirements apply even to interventions on added fields.
The refinement itself preserves all old interventions at every response table.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- The old step records under an arbitrary intervention on an enlarged model. -/
def transcript (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (u : List V → V) (d : Act (Sum.elim (Value V (T := T)) W)) : Fin T → V :=
  fun i => N.solve u d (.inl (some i))

/-- On supported contexts and under every intervention, a free outcome
judges the transcript and a free step gives an answer in the support.
This does not restrict the settings of intervened steps. -/
def Honest (K : TokenKernel V) (g : List V → Bool)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)) : Prop :=
  ∀ u : List V → V, (∀ h : List V, h.length < T → 0 < K h (u h)) →
  ∀ d : Act (Sum.elim (Value V (T := T)) W),
    (d (.inl none) = none → N.solve u d (.inl none) = g (List.ofFn (transcript N u d))) ∧
    ∀ i : Fin T, d (.inl (some i)) = none →
      0 < K (before [] (transcript N u d) i) (transcript N u d i)

/-- Modified passing by old steps in the enlarged model. Holds may include
the new fields. -/
def PassIn (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (C : Finset (Fin T)) (u : List V → V) : Prop :=
  Passes N u (Keeps N u (.inl none)) (old (group C))

/-- The old order of the steps is forced by refinement at all tables,
even when the observed kernel itself has independent steps. -/
def Chronological : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} {g : List V → Bool}
    {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
    ∀ i j : Fin T, i < j → N.rank (.inl (some i)) < N.rank (.inl (some j))

/-- Under a transcript-only grader, `Force` is exactly the universal pass
test and `Can` is a pointwise upper bound in every supported context.
One refinement with a bit per step and token attains that upper bound
simultaneously at all tables compatible with the record, for all groups. -/
def HonestPasses : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ}
    {K : TokenKernel V}, IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    (∀ C : Finset (Fin T),
      (∀ (ν : Type) (W : ν → Type)
          (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        Honest K g N → Sure K s (PassIn N C)) ↔ Force K s g C T [] C.card) ∧
    (∀ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) → Honest K g N →
      ∀ u, Legal K s u → ∀ C, PassIn N C u → Can K s g C T [] C.card) ∧
    (∃ N : Model (List V → V) (Option (Fin T) ⊕ Fin T × V)
        (Sum.elim (Value V) (fun _ => Bool)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
      ∀ u, Legal K s u → ∀ C, PassIn N C u ↔ Can K s g C T [] C.card)

end WhichStep.Joint
