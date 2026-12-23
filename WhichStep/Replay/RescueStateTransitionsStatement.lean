module

public import WhichStep.Replay.RescueFewStatesStatement

/-! # State-only responses for rescue tables -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsProbVec pushMass)

universe u v

namespace StateAgent

variable {V : Type u} {X : Type v} [Fintype V] [DecidableEq X]

/-- Draw the successor state directly, with the law induced by all tokens leading to it. -/
noncomputable def transitions (A : StateAgent V X) : StateAgent X X where
  start := A.start
  law r x := pushMass (A.next r x) (A.law r x)
  next _ _ y := y
  good := A.good

/-- A simultaneous answer at each state determines one map of states to their successors. -/
def successorMap (A : StateAgent V X) (r : ℕ) (φ : X → V) (x : X) : X :=
  A.next r x (φ x)

end StateAgent

open StateAgent

/-- The laws of all successor states together are exactly those with the induced
one-state marginals. Replacing tokens by successor states leaves every exact
backward table and every grid test unchanged. A grid test thus needs only one
variable per map of states to states, even for an arbitrarily large vocabulary. -/
def RescueStateTransitions : Prop :=
  ∀ {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X), (∀ r x, IsProbVec (A.law r x)) →
    (∀ r, pushMass (A.successorMap r) '' A.answerLaws r = A.transitions.answerLaws r) ∧
    (∀ n r, A.rescueTables n r = A.transitions.rescueTables n r) ∧
    (∀ {N : ℕ}, 0 < N → ∀ r (i' i : GridTable X N),
      ((A.gridProgram N r i' i).IsSolvable ↔ (A.transitions.gridProgram N r i' i).IsSolvable)) ∧
    ∀ {N : ℕ}, 0 < N → ∀ n r, A.gridTables N n r = A.transitions.gridTables N n r

end WhichStep.Replay
