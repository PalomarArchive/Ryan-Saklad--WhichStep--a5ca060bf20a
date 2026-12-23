module

public import WhichStep.Joint.HonestStatement

/-! # A small honest refinement for one chosen transcript

One bit per step and token makes all possible groups pass at once. For a single target transcript
it suffices to add one bit before each step outside the group whose token differs from the record.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

/-- The steps outside `D` at which the target `x` differs from the record `s`. -/
abbrev Helped {V : Type} {T : ℕ} (s x : Fin T → V) (D : Finset (Fin T)) : Type :=
  {i : Fin T // i ∉ D ∧ x i ≠ s i}

/-- **One bit per differing step.** Let the recorded run have positive probability and fail. The
mark `Can` holds for `D` exactly if there is a successful transcript whose token at each step
outside `D` is the recorded one, or is possible after a history that differs from the record. For
each such transcript there is an honest refinement with one bit for each step outside `D` at which
the transcript differs from the record, so with at most `T - |D|` bits, in which `D` passes at every
table compatible with the record. -/
def OneTarget : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    let Target (x : Fin T → V) := g (List.ofFn x) = true ∧ ∀ i, i ∈ D ∨ x i = s i ∨
      (0 < K (before [] x i) (x i) ∧ before [] x i ≠ before [] s i)
    (Can K s g D T [] D.card ↔ ∃ x, Target x) ∧
    ∀ x, Target x → Nat.card (Helped s x D) ≤ T - D.card ∧
      ∃ N : Model (List V → V) (Option (Fin T) ⊕ Helped s x D)
          (Sum.elim (Value V) (fun _ => Bool)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
          ∀ u, Legal K s u → PassIn N D u

end WhichStep.Joint
