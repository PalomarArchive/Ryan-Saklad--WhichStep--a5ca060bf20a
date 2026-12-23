module

public import WhichStep.Joint.Edits
public import WhichStep.Joint.ListStatement

/-! # When replays of one edit are certain, and which answers are never final

Three facts behind the table of final answers. One specified edit surely works on replay exactly
if fresh reruns after it always work, and it surely fails exactly if they never work. An edit of
one step that is accepted with all other tokens held fixed makes this step a final cause. No
step and no group is ever finally free of blame.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Replay Structural

/-- Replace the token of step `t` by `a` and let all later steps run. The chance that fresh
reruns succeed is one (for `b = true`) or zero (for `b = false`) exactly if every supported
continuation has the grade `b`. This is also exactly the case in which every replay on every
sampler has the grade `b`, in any refinement. -/
def CertainRepair : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ (g : List V → Bool) (t : Fin T) {a : V}, a ≠ s t →
  ∀ b : Bool,
    (rerunBlame K (indicator g) s t a = asReal b ↔
      ∀ y : Fin (T - (t + 1)) → V, 0 < traceMass K (before [] s t ++ [a]) (T - (t + 1)) y →
        g (before [] s t ++ [a] ++ List.ofFn y) = b) ∧
    ∀ {ν : Type} {W : ν → Type}
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
      (Sure K s (fun u => N.solve u (extend (edit t a)) (.inl none) = b) ↔
        rerunBlame K (indicator g) s t a = asReal b)

/-- If the record with another token at step `t` is accepted as it stands, then step `t` is a
cause on its own in every refinement on every sampler, under each definition. For the last
step this covers a token that calls a review which always repairs the answer. -/
def CertainCause : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
    {g : List V → Bool}, g (List.ofFn s) = false → ∀ (t : Fin T) (a : V),
    g (List.ofFn (Function.update s t a)) = true → ∀ v : Version, Sure K s (Fixed v g {t} true)

/-- One refinement blames every step at every table under all three definitions, with each step
a cause on its own. So the answer that no member of a nonempty group is blamed is never final. -/
def NeverSpared : Prop :=
  (∀ {V : Type} [Nontrivial V] {T : ℕ} (g : List V → Bool),
    ∃ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ ∀ u, AllLists N Finset.univ u) ∧
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s → ∀ (g : List V → Bool)
    {D : Finset (Fin T)}, D.Nonempty → ∀ v : Version,
    ¬ Sure K s fun u => ∀ (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        ∀ i ∈ D, ¬ v.Blames N u (.inl (some i)) (.inl none)

end WhichStep.Joint
