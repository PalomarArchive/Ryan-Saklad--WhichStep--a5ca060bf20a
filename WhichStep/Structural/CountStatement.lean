module

public import WhichStep.Structural.Main

/-! # How many added variables freedom needs: statement

`OneBitEnough` realizes every permitted choice of passing groups with one added bit for each
variable except the first. In general fewer variables are not enough, whatever values they can
take.
-/

@[expose] public section

namespace WhichStep.Structural

/-- **How many variables are needed.** For every `n` there is a model with `n` variables, which
come one after the other, and a permitted choice of groups with the following property. In every
refinement in which exactly the chosen groups of old variables before `y` pass for `y`, for all
`y`, there are at least `n - 1` added variables. That is, `n - 1` different added variables can
be named. They can have any values, and the refinement can order its variables in any way. -/
def CountNeeded : Prop :=
  ∀ n : Nat, ∃ (M : Model Unit (Fin n) (fun _ => Bool))
    (F : Unit → Fin n → (Fin n → Prop) → Prop), (∀ i, M.rank i = i.val) ∧ Choice M F ∧
    ∀ (ν : Type) (V' : ν → Type) (N : Model Unit (Fin n ⊕ ν) (Sum.elim (fun _ => Bool) V')),
      Refines (Sum.inl (α := Fin n)) N M →
      (∀ y (C : Fin n → Prop), (∀ i, C i → i < y) →
        (Passes N () (Keeps N () (.inl y)) (old C) ↔ F () y C)) →
      ∃ g : Fin (n - 1) → ν, ∀ i j, g i = g j → i = j

end WhichStep.Structural
