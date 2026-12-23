module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Order.SaddlePoint
public import WhichStep.Replay.RoleColouringStatement

/-! # Sequential colouring tests with one choice of role -/

@[expose] public section

namespace WhichStep.Replay.Amplify

open MeasureTheory
open Basic.Sequence (TokenKernel)
open Basic.Probability (pushMass uniformVec)

variable {n c : ℕ} {E : Type} [Fintype E] [DecidableEq E] {V : Type} [DecidableEq V]

/-- Two fresh steps at two run histories and a shared replay history. The role of
the run is held fixed throughout all rounds. -/
structure Round (K : TokenKernel V) (first second : E → Fin n) (tok : RoleToken n c E → V)
    (h : Bool → List V) (h' : List V) : Prop where
  vertex : ∀ s, K (h s) =
    pushMass (fun i => tok (.vertex (placeVertex first second i s))) (uniformVec (E × Bool))
  test : K h' = pushMass (fun i => tok (.test i)) (uniformVec (E × Bool))
  colour : ∀ s v, K (h s ++ [tok (.vertex v)]) =
    pushMass (fun x => tok (.colour x)) (uniformVec (Fin c))
  colours : ∀ i, K (h' ++ [tok (.test i)]) =
    pushMass (fun y => tok (.colours y.1)) (uniformVec (AllowedColours c i.2))

/-- How the invariant on the three histories is preserved. Fitting both roles
after the new step entails fitting both earlier and on the new test. -/
structure Tests (K : TokenKernel V) (first second : E → Fin n) (tok : RoleToken n c E → V)
    (d T : ℕ) (P Fit : ℕ → (Bool → List V) → List V → Prop) : Prop where
  steps : ∀ j < d, ∀ h h', P j h h' → Round K first second tok h h'
  len : ∀ j < d, ∀ h h', P j h h' → (∀ s, (h s).length + 2 ≤ T) ∧ h'.length + 2 ≤ T
  keep : ∀ j < d, ∀ h h', P j h h' →
    ∀ (v : Bool → Fin n) (x : Bool → Fin c) (i : E × Bool) (y : AllowedColours c i.2),
      let g := fun s => h s ++ [tok (.vertex (v s))] ++ [tok (.colour (x s))]
      let g' := h' ++ [tok (.test i)] ++ [tok (.colours y.1)]
      P (j + 1) g g' ∧ (Fit (j + 1) g g' →
        Fit j h h' ∧ ∀ s, v s = placeVertex first second i s ∧ x s = placeColour y.1 s)

end WhichStep.Replay.Amplify
