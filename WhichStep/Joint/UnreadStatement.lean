module

public import WhichStep.Joint.Passive
public import WhichStep.Joint.ToolLogged

/-! # Fields that no old variable reads change nothing

A log is passive if no equation of an old variable reads it. The example is a copy of the
rejection field of the checker that the outcome does not read.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

/-- No equation of an old variable depends on the values of the new variables. Then no new
variable has an old descendant, since on a path from a new to an old variable some old variable
reads a new one. -/
def Unread {U ι ν : Type} {V : ι → Type} {W : ν → Type} (N : Model U (ι ⊕ ν) (Sum.elim V W)) :
    Prop :=
  ∀ u i (a a' : (j : ι ⊕ ν) → N.rank j < N.rank (.inl i) → Sum.elim V W j),
    (∀ j h, a (.inl j) h = a' (.inl j) h) → N.eqn u (.inl i) a = N.eqn u (.inl i) a'

/-- In a refinement with unread fields the old part of every solution is the old solution, also
when an intervention sets new fields. So the old causes are the same in both models, for all
three definitions and in every context. -/
def UnreadPassive : Prop :=
  ∀ {U ι ν : Type} {V : ι → Type} {W : ν → Type} (N : Model U (ι ⊕ ν) (Sum.elim V W))
    (M : Model U ι V), Refines (Sum.inl (α := ι)) N M → Unread N →
    Passive N M ∧ ∀ (v : Version) (u : U) (C : ι → Prop) (y : ι),
      v.Cause N u (old C) (.inl y) ↔ v.Cause M u C y

namespace Tool

/-- The three bits with a passive log. The field has the equation of the rejection field `L`, and
the outcome keeps its first equation. -/
noncomputable abbrev copied : Model Context Field Extended :=
  addOne flat Y rejection fun _ x _ => (x B && x C : Bool)

/-- The first column of the table of causes. After every intervention on the old variables the
passive log has the same value as the field `L` of the checker. But the causes made of old steps
are those without a log. They are the pair `B`, `C` under the modified definition, and the single
steps `B` and `C` under the two older ones. -/
def PassiveLog : Prop :=
  Refines (Sum.inl (α := Step)) copied flat ∧
  (∀ u d D, Lifts (W := Extended) (Sum.inl (α := Step)) d D →
    copied.solve u D L = logged.solve u D L) ∧
  ∀ (v : Version) (D : Step → Prop), v.Cause copied zeros (old D) (.inl Y) ↔
    match v with
    | .modified => D = fun i => i = B ∨ i = C
    | _ => (D = fun k => k = B) ∨ (D = fun k => k = C)

end Tool

end WhichStep.Joint
