module

public import WhichStep.Structural.Older

/-! # When do older contingencies give exactly the modified test?

Observe the full successful state, including any intervenable intermediates.
Each variable outside the candidate group must have its actual value or
the value of its own equation at the predecessors in this same state. This
permits setting an off-record value if the setting is redundant. The rule
applies only to the successful branch, leaving all restoration tests intact.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {U κ : Type} {W : κ → Type}

/-- A local check of the entire resulting assignment, including new variables. -/
def Conforming (N : Model U κ W) (u : U) (C : κ → Prop) (x : (k : κ) → W k) : Prop :=
  ∀ k, ¬ C k → x k = N.actual u k ∨ x k = N.eqn u k (fun j _ => x j)

/-- The original definition if `updated = false` and the updated one if true.
The same successful assignment must both change the outcome and pass the check. -/
def FilteredPass (updated : Bool) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  ∃ (w : Act W) (c : (k : κ) → W k),
    Contingency N u C y w ∧
    (updated = true → ∀ P Z : κ → Prop, N.solve u (reset N u C w P Z) y = N.actual u y) ∧
    N.solve u (setGroup C c w) y ≠ N.actual u y ∧
    Conforming N u C (N.solve u (setGroup C c w))

/-- Minimality uses the same check on every smaller candidate. -/
def FilteredCause (updated : Bool) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  ¬ C y ∧ FilteredPass updated N u C y ∧
    ∀ D : κ → Prop, (∀ k, D k → C k) → FilteredPass updated N u D y → ∀ k, C k → D k

/-- The check is exact for reproducing the whole state and suffices to
recover every modified verdict. No assumption on supports or the grader. -/
def ContingencyTest : Prop :=
  ∀ {U κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (C : κ → Prop),
    (∀ x, Conforming N u C x ↔ ∃ d, Budget N u C d ∧ N.solve u d = x) ∧
    ∀ (updated : Bool) (y : κ),
      (FilteredPass updated N u C y ↔ Version.modified.Passes N u C y) ∧
      (FilteredCause updated N u C y ↔ Version.modified.Cause N u C y)

end WhichStep.Joint
