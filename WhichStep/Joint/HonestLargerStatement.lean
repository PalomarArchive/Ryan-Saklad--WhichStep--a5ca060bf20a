module

public import WhichStep.Joint.MixedStatement

/-! # Can a step belong to a larger cause, if the grader reads only the transcript?

A larger cause contains the step and at least one other variable. The other variable can be a step
or a variable that a refinement has added. The two tests for a whole group of steps decide both
cases.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

/-- At the table `u`, step `i` belongs to a cause under the modified definition that has another
member, old or added. -/
def LargerCause {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)) (i : Fin T)
    (u : List V → V) : Prop :=
  ∃ C, Version.modified.Cause N u C (.inl none) ∧ C (.inl (some i)) ∧
    ∃ k, C k ∧ k ≠ .inl (some i)

/-- **Larger causes with an honest grader.** Let the recorded run have positive probability and
fail. Step `i` belongs to a larger cause in some honest refinement, with positive probability given
the run on some sampler, exactly if one of the following holds.

* The first test, for causes made of steps alone, holds for some group with at least two steps, one
  of them `i`.
* The second test, for causes that also contain an added variable, holds for some group that
  contains `i`. The group may be `{i}`. -/
def HonestLarger : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ i : Fin T,
    (∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
          PossibleOnRun K s (LargerCause N i)) ↔
      (∃ D : Finset (Fin T), i ∈ D ∧ 1 < D.card ∧ ProjectionTest K s g D false) ∨
      ∃ D : Finset (Fin T), i ∈ D ∧ ProjectionTest K s g D true

end WhichStep.Joint
