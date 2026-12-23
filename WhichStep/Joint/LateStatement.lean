module

public import WhichStep.Joint.Statement

/-! # Added fields that all come after the last step need not suffice

Three steps write bits. The first two answer zero. The third answers one exactly after `01`.
The record is `000`, and only `111` succeeds. So a success needs an edit of the last step, and
some refinement blames this step alone. No refinement does so under the original definition if
all its added fields come after the steps.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

namespace Late

/-- The answer at each history: zero for the first two steps, and one for the third step
exactly after the bits zero and one. -/
def echo : List Bool → Bool
  | [a, b] => !a && b
  | _ => false

/-- Only three ones succeed. -/
def accept : List Bool → Bool
  | [a, b, c] => a && b && c
  | _ => false

/-- The recorded run. -/
def zeros : Fin 3 → Bool := fun _ => false

/-- Every step has one possible answer. -/
def kernel : TokenKernel Bool := fun h b => if b = echo h then 1 else 0

end Late

/-- The example with late fields. All answers are certain, so there is one legal table. The
last step alone is a possible list there, since the first two steps together do not pass. But
in every refinement whose added fields all come after the three steps, one of the first two
steps is a cause on its own under the original definition. The fields may have any number and
any values, and their equations may depend on the table. -/
def LateFields : Prop :=
  IsRowStochastic Late.kernel ∧ Observed Late.kernel Late.zeros ∧
  Late.accept (List.ofFn Late.zeros) = false ∧
  (∀ u, Legal Late.kernel Late.zeros u ↔ u = Late.echo) ∧
  ¬ Pass Late.accept ({2} : Finset (Fin 3))ᶜ Late.echo ∧
  ∀ {ν : Type} {W : ν → Type}
    (N : Model (List Bool → Bool) (Option (Fin 3) ⊕ ν) (Sum.elim (Value Bool) W)),
    Refines (Sum.inl (α := Option (Fin 3))) N (model 3 Late.accept) →
    (∀ (i : Fin 3) (k : ν), N.rank (.inl (some i)) < N.rank (.inr k)) →
    ∃ i : Fin 3, i ≠ 2 ∧
      Version.original.Cause N Late.echo (fun k => k = .inl (some i)) (.inl none)

end WhichStep.Joint
