module

public import WhichStep.Joint.HonestStatement
public import WhichStep.Joint.ListStatement

/-! # When is one step a cause on its own, if the grader reads only the transcript?

In an honest refinement a free grade depends on the transcript alone and every free step gives a
possible token. For a group with one member, passing and being a cause on its own are the same.
So the two marks of the backward test decide the question for a single step.

* `SingleIn`: step `i` on its own is a cause under the modified definition.
* `HonestSingles`: the two exact tests, and the second one under full support.
* `SingleVerdicts`: what the marks say with and without the promise about the grader.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

/-- In the refined model `N` at the table `u`, step `i` on its own is a cause of the outcome under
the modified definition. -/
def SingleIn {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)) (i : Fin T)
    (u : List V → V) : Prop :=
  Version.modified.Cause N u (fun k => k = .inl (some i)) (.inl none)

/-- **One step with an honest grader.** Let the recorded run have positive probability and fail.

* Step `i` is a modified cause on its own in every honest refinement, almost surely on every
  sampler, exactly if `Force` holds for the group `{i}`.
* It is one in some honest refinement, with positive probability given the run on some sampler,
  exactly if `Can` holds for the group `{i}`.
* If every token is possible after every history shorter than the run, then `Can` holds for `{i}`
  exactly if some successful transcript agrees with the record before step `i` and has another
  token at step `i`. -/
def HonestSingles : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ i : Fin T,
    ((∀ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) → Honest K g N →
          Sure K s (SingleIn N i)) ↔ Force K s g {i} T [] 1) ∧
    ((∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
          PossibleOnRun K s (SingleIn N i)) ↔ Can K s g {i} T [] 1) ∧
    ((∀ h : List V, h.length < T → ∀ a, 0 < K h a) →
      (Can K s g {i} T [] 1 ↔
        ∃ x : Fin T → V, (∀ j < i, x j = s j) ∧ x i ≠ s i ∧ g (List.ofFn x) = true))

/-- **What the marks say about one step.** Let the recorded run have positive probability and fail.

* If `Force` holds for `{i}`, then step `i` is a cause on its own under each of the three
  definitions, in every refinement and almost surely on every sampler.
* If `Can` fails for `{i}`, then step `i` is not a modified cause on its own, in every honest
  refinement and almost surely on every sampler.
* Without the promise about the grader no step is excluded. In some refinement step `i` is a cause
  on its own under each of the three definitions, almost surely on every sampler. -/
def SingleVerdicts : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ i : Fin T,
    (Force K s g {i} T [] 1 → ∀ (v : Version) (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
          Sure K s fun u => v.Cause N u (fun k => k = .inl (some i)) (.inl none)) ∧
    (¬ Can K s g {i} T [] 1 → ∀ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) → Honest K g N →
          Sure K s fun u => ¬ SingleIn N i u) ∧
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ v : Version, Sure K s fun u => v.Cause N u (fun k => k = .inl (some i)) (.inl none)

end WhichStep.Joint
