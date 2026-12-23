module

public import WhichStep.Joint.ListStatement

/-! # Repairing a recorded failure by interventions confined to a given group

A but-for repair can change any member of the group, with no minimality
requirement. Every step outside the group runs at the new prefix, with the
same random input as in the recorded run. No other setting is permitted,
even a hold at a recorded answer.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ}

/-- Backward repair test. A group member can take any token. Every other
step must return a natural response to its current prefix. -/
def repairTest (Q : List V → (V → Prop) → Prop) (g : List V → Bool)
    (D : Finset (Fin T)) : ℕ → List V → Prop
  | 0, h => g h = true
  | n+1, h =>
    ∃ i : Fin T, h.length = i.val ∧
      ((i ∈ D ∧ ∃ a, repairTest Q g D n (h ++ [a])) ∨
        Q h (fun a => repairTest Q g D n (h ++ [a])))

/-- Adversarial natural responses. -/
abbrev requiredRepair (K : TokenKernel V) (s : Fin T → V) :=
  repairTest (T := T) (fun h P => ∀ a, Allowed K s h a → P a)

/-- Cooperative natural responses. -/
abbrev possibleRepair (K : TokenKernel V) (s : Fin T → V) :=
  repairTest (T := T) (fun h P => ∃ a, Allowed K s h a ∧ P a)

/-- A fixed response table. -/
abbrev tableRepair (u : List V → V) (g : List V → Bool) (D : Finset (Fin T)) :=
  repairTest (fun h P => P (u h)) g D

/-- Pointwise invariance under any refinement. No sampler assumptions are needed. -/
def RepairInvariant : Prop :=
  ∀ {V : Type} {T : ℕ} {g : List V → Bool} {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
    ∀ (D : Finset (Fin T)) u, CanChange N u (old (group D)) (.inl none) ↔
      CanChange (model T g) u (group D) none

/-- Exact universal and possible tests for a but-for repair by a group,
including histories at which the recorded token is no longer supported. -/
def GroupRepairTest : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ D : Finset (Fin T),
    (Sure K s (fun u => CanChange (model T g) u (group D) none) ↔ requiredRepair K s g D T []) ∧
    (PossibleOnRun K s (fun u => CanChange (model T g) u (group D) none) ↔ possibleRepair K s g D T [])

end WhichStep.Joint
