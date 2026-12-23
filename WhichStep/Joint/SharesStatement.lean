module

public import WhichStep.Basic.Sensitivity
public import WhichStep.Structural.SameVerdict

/-! # Shares of blame among declared variables

A rule for declared variables may look at the table of these variables, and nothing else. One such
rule gives numbers. The players of a game are the declared variables other than the outcome, and a
group wins if it could have changed the outcome. The share of a variable is its Shapley value.

For two switches that light a lamp and a third switch that is connected to nothing, the first two
have the share one half each, and the third has the share 0 (`SharesOfBlame`).
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sensitivity.Pivotality

/-- The three switches and the lamp. -/
instance : Fintype Switches where
  elems := {.a, .b, .idle, .lit}
  complete s := by cases s <;> simp

section

variable {U ι : Type} {V : ι → Type} [Fintype ι] [DecidableEq ι]

/-- The game of the declared variables other than the outcome `y`. A group of them has the value 1
if it could have changed `y`, and the value 0 otherwise. -/
noncomputable def changeGame (A : Declared U ι V) (u : U) (y : ι) (S : Finset {i // i ≠ y}) : ℝ :=
  open Classical in
  if CanChange A.model u (old fun i => ∃ h : i ≠ y, ⟨i, h⟩ ∈ S) (.inl y) then 1 else 0

/-- The **share** of the declared variable `x` in the blame for `y`: its Shapley value in the game
in which a group wins if it could have changed `y`. -/
noncomputable def changeShare (A : Declared U ι V) (u : U) (y : ι) (x : {i // i ≠ y}) : ℝ :=
  Shapley.shapleyValue (changeGame A u y) x

end

/-- **Shares of blame.**

* The shares depend only on the table of the declared variables. So they do not change when
  undeclared variables are added or substituted out.
* Let the declared variables be three switches and a lamp. The lamp is lit if one of the first two
  switches is on, and the third switch is connected to nothing. All switches are on. Then the
  first two switches have the share one half each, and the third one has the share 0. This holds in
  every model with these declared variables that refines the lamp with three switches. -/
def SharesOfBlame : Prop :=
  (∀ (U ι : Type) (V : ι → Type) [Fintype ι] [DecidableEq ι] (A B : Declared U ι V),
    A.table = B.table → ∀ u y x, changeShare A u y x = changeShare B u y x) ∧
  ∀ (U : Type) (A : Declared U Switches (fun _ => Bool)),
    Refines (W := Sum.elim (fun _ => Bool) A.V') Sum.inl A.model threeSwitches → ∀ u : U,
      changeShare A u .lit ⟨.a, nofun⟩ = 1 / 2 ∧ changeShare A u .lit ⟨.b, nofun⟩ = 1 / 2 ∧
        changeShare A u .lit ⟨.idle, nofun⟩ = 0

end WhichStep.Joint
