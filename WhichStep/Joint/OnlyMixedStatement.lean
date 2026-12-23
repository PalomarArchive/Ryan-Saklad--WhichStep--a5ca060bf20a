module

public import WhichStep.Joint.MixedStatement

/-! # A step that needs an added variable to be blamed

Two steps have the three tokens `0`, `1` and `2`. The first step gives `0` or `1` with equal
probability, and the second always gives `0`. The recorded run is `0, 0`. The grader reads only the
transcript. It accepts if the first token is `2` or if both tokens are `1`. Steps are counted from
zero, so `0` is the first step and `1` the second.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Structural

/-- **The second step can be blamed only together with an added variable.** The refinements are
honest, so the grade stays a function of the transcript.

* At every table that fits the record, changing the first token to `2` gives success. So the first
  step passes alone. The second step does not.
* In every honest refinement and at every such table, no cause that consists of steps alone contains
  the second step.
* One supported table answers `1` at the first step. At this table the second step alone is a
  smallest group of editable steps, with the recorded tokens as holds.
* One honest refinement has a single added bit. At every table that fits the record, the bit and the
  second step together are a cause, and neither of them passes alone. -/
def OnlyMixed : Prop :=
  let K : TokenKernel (Fin 3) := fun h a =>
    if h = [] then (if a = 2 then 0 else 1 / 2) else if a = 0 then 1 else 0
  let s : Fin 2 → Fin 3 := fun _ => 0
  let g : List (Fin 3) → Bool := fun h =>
    h.getD 0 0 == 2 || (h.getD 0 0 == 1 && h.getD 1 0 == 1)
  (∀ u, Legal K s u →
    g [2, u [2]] = true ∧ Pass g {(0 : Fin 2)} u ∧ ¬ Pass g {(1 : Fin 2)} u) ∧
  (∀ (ν : Type) (W : ν → Type)
    (N : Model (List (Fin 3) → Fin 3) (Option (Fin 2) ⊕ ν) (Sum.elim (Value (Fin 3)) W)),
    Refines (Sum.inl (α := Option (Fin 2))) N (model 2 g) → Honest K g N →
    ∀ u, Legal K s u → ∀ D : Finset (Fin 2), 1 ∈ D →
      ¬ Version.modified.Cause N u (old (group D)) (.inl none)) ∧
  (∃ w, SupportedTable K 2 w ∧ w [] = 1 ∧ MinimalAt s g w {(1 : Fin 2)}) ∧
  ∃ N : Model (List (Fin 3) → Fin 3) (Option (Fin 2) ⊕ Fin 1)
      (Sum.elim (Value (Fin 3)) fun _ => Bool),
    Refines (Sum.inl (α := Option (Fin 2))) N (model 2 g) ∧ Honest K g N ∧
    ∀ u, Legal K s u →
      Version.modified.Cause N u (fun k => k = .inl (some 1) ∨ k = .inr 0) (.inl none) ∧
      ¬ Version.modified.Passes N u (fun k => k = .inl (some 1)) (.inl none) ∧
      ¬ Version.modified.Passes N u (fun k => k = .inr 0) (.inl none)

end WhichStep.Joint
