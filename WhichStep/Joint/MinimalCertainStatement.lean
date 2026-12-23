module

public import WhichStep.Joint.CertaintyStatement

/-! # Minimal certain groups are causes at one table

If the recorded tokens stay possible, all certain groups can be read from one table, the one that
repeats every recorded token. The smallest certain groups are the modified causes there.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

/-- Before refinement and at any table, a group of steps is a modified cause exactly if it passes
and no proper part of it passes. -/
def CauseIsMinimal : Prop :=
  ∀ {V : Type} {T : ℕ} (g : List V → Bool) (D : Finset (Fin T)) (u : List V → V),
    Version.modified.Cause (model T g) u (group D) none ↔
      Pass g D u ∧ ∀ C ⊂ D, ¬ Pass g C u

/-- Suppose that every recorded token has positive probability after every history of its length.
Then one table compatible with the record repeats all recorded tokens. The certain groups that are
minimal for inclusion are exactly the modified causes at this table before refinement. -/
def MinimalCertain : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  RecordedPossible K s → ∃ u, Legal K s u ∧ Repeats s u ∧ ∀ D : Finset (Fin T),
    (Force K s g D T [] D.card ∧ ∀ C ⊂ D, ¬ Force K s g C T [] C.card) ↔
      Version.modified.Cause (model T g) u (group D) none

end WhichStep.Joint
