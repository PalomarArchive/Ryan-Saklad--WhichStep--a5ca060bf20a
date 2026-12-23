module

public import WhichStep.Joint.CertaintyStatement

/-! # Exact families of singleton causes with one Boolean field

The field records a failed check following an edit in the designated set.
No draft or copy of a step is needed for the modified and updated versions.
The original version also works at a table repeating every recorded token.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

namespace Field

variable {V : Type} {T : ℕ}

abbrev Index (T : ℕ) := Option (Fin T) ⊕ Unit
abbrev Values (T : ℕ) (V : Type) : Index T → Type :=
  Sum.elim (Value V) (fun _ => Bool)

abbrev step (i : Fin T) : Index T := .inl (some i)
abbrev flag : Index T := .inr ()
abbrev result : Index T := .inl none

/-- The new check runs exactly when a listed step is edited. -/
def Trigger (s : Fin T → V) (u : List V → V) (B : Finset (Fin T)) (x : Fin T → V) : Prop :=
  ∃ i ∈ B, Edited s u x i

def level : Index T → ℕ
  | .inl (some i) => i.val
  | .inr _ => T
  | .inl none => T + 1

open Classical in
/-- Insert a single field at the specified table u. Its value records that
the check ran and rejected. The grader accepts if the check ran and the
field is low. Elsewhere the original grader is unchanged and the field is
constant. The steps themselves use their original equations everywhere. -/
noncomputable def build (s : Fin T → V) (g : List V → Bool)
    (u : List V → V) (B : Finset (Fin T)) :
    Model (List V → V) (Index T) (Values T V) where
  rank := level
  eqn v
    | .inl (some i) => fun z => v (List.ofFn fun j : Fin i.val =>
        z (step ⟨j.val, j.isLt.trans i.isLt⟩) j.isLt)
    | .inr _ => fun z =>
        let x : Fin T → V := fun i => z (step i) i.isLt
        if v = u then decide (Trigger s u B x ∧ g (List.ofFn x) = false) else false
    | .inl none => fun z =>
        let x : Fin T → V := fun i => z (step i) (Nat.lt_succ_of_lt i.isLt)
        if v = u then decide (Trigger s u B x ∧ (z flag (Nat.lt_succ_self T) : Bool) = false)
        else g (List.ofFn x)

/-- The entire family of minimal causes, allowing candidates with the added
field, consists of exactly the singleton steps in B. -/
def OnlySingletons (N : Model (List V → V) (Index T) (Values T V))
    (u : List V → V) (B : Finset (Fin T)) (v : Version) : Prop :=
  ∀ C, v.Cause N u C result ↔ ∃ i ∈ B, C = fun k => k = step i

end Field

/-- One field realizes the complete singleton family at every chosen table
where the complement fails to pass. The same model serves both newer
definitions and, at repeating tables, the original definition too. -/
def OneField : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} {s : Fin T → V} {K : TokenKernel V}
    {u : List V → V}, Legal K s u → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ B : Finset (Fin T), ¬ Pass g Bᶜ u →
      let N := Field.build s g u B
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      Field.OnlySingletons N u B .modified ∧
      Field.OnlySingletons N u B .updated ∧
      (Repeats s u → Field.OnlySingletons N u B .original)

end WhichStep.Joint
