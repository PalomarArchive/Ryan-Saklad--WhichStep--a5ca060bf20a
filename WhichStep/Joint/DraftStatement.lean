module

public import WhichStep.Joint.Statement

/-! # Drafts before the steps make one flag enough for all three definitions

Each step in a set `A` gets a draft. The draft is the answer of the sampler at the current
history, and the step copies it. A flag after the last step records that a listed step was
changed against its draft although the run failed. An intervention on a step now shows even if
the answer at the changed history is not the recorded one.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence

namespace Draft

variable {V : Type} {T : ℕ} {A : Finset (Fin T)}

/-- The steps and the outcome, one draft for each step in `A`, and one flag. -/
abbrev Index (A : Finset (Fin T)) := Option (Fin T) ⊕ ({i // i ∈ A} ⊕ Unit)

/-- A draft has the values of a step. The flag is a bit. -/
abbrev Values (V : Type) (A : Finset (Fin T)) : Index A → Type :=
  Sum.elim (Value V) (Sum.elim (fun _ => V) fun _ => Bool)

/-- A step of the run. -/
abbrev step (i : Fin T) : Index A := .inl (some i)
/-- The draft before a step in `A`. -/
abbrev draft (i : {i // i ∈ A}) : Index A := .inr (.inl i)
/-- The added flag. -/
abbrev flag : Index A := .inr (.inr ())
/-- The outcome. -/
abbrev result : Index A := .inl none

/-- The draft of a step comes right before the step. The flag comes after all steps. -/
def level : Index A → ℕ
  | .inl (some i) => 2 * i.val + 1
  | .inr (.inl i) => 2 * i.1.val
  | .inr (.inr _) => 2 * T
  | .inl none => 2 * T + 1

/-- Some listed step differs both from the record and from its own draft. -/
def Trigger (s : Fin T → V) (B : Finset (Fin T)) (x : Fin T → V) (q : {i // i ∈ A} → V) : Prop :=
  ∃ i : {i // i ∈ A}, i.1 ∈ B ∧ x i.1 ≠ s i.1 ∧ x i.1 ≠ q i

/-- The tables with the recorded answers at which the list `B u` is attainable. At all other
tables the equations of the outcome and of the steps stay as they were. -/
def Active [Inhabited V] (s : Fin T → V) (g : List V → Bool)
    (B : (List V → V) → Finset (Fin T)) (u : List V → V) : Prop :=
  Legal (fun _ _ => 1) s u ∧ ¬ Pass g (B u)ᶜ u

open Classical in
/-- The model with drafts and one flag. A draft is the answer of the table at the current
history. A step with a draft copies it. The flag is high if a listed step differs from the
record and from its draft and the transcript fails. The outcome is a success if there is such
a step and the flag is low. -/
noncomputable def build [Inhabited V] (s : Fin T → V) (g : List V → Bool) (A : Finset (Fin T))
    (B : (List V → V) → Finset (Fin T)) : Model (List V → V) (Index A) (Values V A) where
  rank := level
  eqn u
    | .inl (some i) => fun z =>
        if h : i ∈ A then z (draft ⟨i, h⟩) (Nat.lt_succ_self _)
        else u (List.ofFn fun j : Fin i.val => z (step ⟨j.val, j.isLt.trans i.isLt⟩)
          (by have := j.isLt; simp only [level]; omega))
    | .inr (.inl i) => fun z =>
        u (List.ofFn fun j : Fin i.1.val => z (step ⟨j.val, j.isLt.trans i.1.isLt⟩)
          (by have := j.isLt; simp only [level]; omega))
    | .inr (.inr _) => fun z =>
        let x : Fin T → V := fun i => z (step i) (by have := i.isLt; simp only [level]; omega)
        let q : {i // i ∈ A} → V := fun i =>
          z (draft i) (by have := i.1.isLt; simp only [level]; omega)
        if Active s g B u then decide (Trigger s (B u) x q ∧ g (List.ofFn x) = false) else false
    | .inl none => fun z =>
        let x : Fin T → V := fun i => z (step i) (by have := i.isLt; simp only [level]; omega)
        let q : {i // i ∈ A} → V := fun i =>
          z (draft i) (by have := i.1.isLt; simp only [level]; omega)
        if Active s g B u then
          decide (Trigger s (B u) x q ∧ (z flag (Nat.lt_succ_self _) : Bool) = false)
        else g (List.ofFn x)

end Draft

/-- Drafts for the steps in `A` and one flag preserve every old intervention. At every legal
table where the unlisted steps do not pass, the causes are exactly the single steps on the
list `B u`, under all three definitions. This excludes every mixed cause and every cause made
only of added fields. The list may depend on the table. For one fixed list `S` take `A = S`
and `B u = S`. The table need not repeat the recorded answers after an edit. -/
def DraftFields : Prop :=
  ∀ {V : Type} [Inhabited V] [Nontrivial V] {T : ℕ} {s : Fin T → V} {g : List V → Bool},
    g (List.ofFn s) = false →
    ∀ (A : Finset (Fin T)) (B : (List V → V) → Finset (Fin T)), (∀ u, B u ⊆ A) →
      let N := Draft.build s g A B
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ {K : TokenKernel V} {u : List V → V}, Legal K s u → ¬ Pass g (B u)ᶜ u →
        ∀ (v : Version) C, v.Cause N u C Draft.result ↔
          ∃ i ∈ B u, C = fun k => k = Draft.step i

end WhichStep.Joint
