module

public import WhichStep.Structural.FinalVerdicts
public import WhichStep.Structural.Fix
public import WhichStep.Structural.Ness

/-! # Two more tests: counterfactual NESS and active routes

This file defines two tests for causes from the literature and states what added variables can do
to their verdicts.

* Beckers (2021) calls `x` a *counterfactual NESS cause* of `y` if a chain of direct NESS causes
  leads from `x` to `y`, and some value of `x` would not have had the same effect along this chain
  or along a part of it (`CounterfactualNess`).
* Hitchcock (2001) asks for an *active route*. This is a chain of arrows from `x` to `y`. If all
  variables on the other routes keep their actual values, then some value of `x` changes `y`
  (`ActiveRoute`).

On the lamp both tests behave like the Halpern-Pearl definition and the NESS test
(`TestsOnTheLamp`). But their verdicts stay open. One added variable can give every variable
before `y` an active route to `y`, and with the same variable only those are counterfactual NESS
causes that could have changed `y` alone (`OneRecord`). Two added variables can turn all these
verdicts around (`TwoRecords`). So a verdict of the counterfactual NESS test is final only if `x`
alone could have changed `y`, and a verdict on active routes is never final (`WhenFinal`,
`TestsNeverFinal`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-! ## Counterfactual NESS -/

/-- A **chain of direct NESS causes** from `x` to `y`. The list contains the variables between
them, in the order of the chain. If it is empty, then `x` is a direct NESS cause of `y`. -/
def NessAlong (N : Model U κ W) (u : U) (y : κ) : κ → List κ → Prop
  | x, [] => DirectNess N u x y
  | x, z :: p => DirectNess N u x z ∧ NessAlong N u y z p

/-- **Counterfactual NESS cause.** A chain of direct NESS causes leads from `x` to `y` through
the variables of a list `p`. And there is a value `x'` that would not have had the same effect in
this way: in the model in which `x` is fixed at `x'`, either `y` has another value than before,
or no chain of direct NESS causes leads from `x` to `y` through variables of `p` alone. -/
def CounterfactualNess (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  ∃ p : List κ, NessAlong N u y x p ∧ ∃ x' : W x,
    ¬ ((N.fix x x').actual u y = N.actual u y ∧
      ∃ q : List κ, (∀ k, k ∈ q → k ∈ p) ∧ NessAlong (N.fix x x') u y x q)

/-! ## Active routes -/

/-- A **route** from `x` to `y` is a chain of arrows: the equation of each variable depends on the
variable before it. The list contains the variables between `x` and `y`, in the order of the
route. -/
def Route (N : Model U κ W) (u : U) (y : κ) : κ → List κ → Prop
  | x, [] => Reads N u y x
  | x, z :: p => Reads N u z x ∧ Route N u y z p

/-- `z` lies between `x` and `y` on some route. -/
def Between (N : Model U κ W) (u : U) (x y z : κ) : Prop := ∃ p, Route N u y x p ∧ z ∈ p

/-- Set `x` to `x'`, and hold every variable at its actual value that lies between `x` and `y` on
some route, but not on the route `p`. -/
noncomputable def holdOtherRoutes (N : Model U κ W) (u : U) (x y : κ) (p : List κ) (x' : W x) :
    Act W :=
  also (fun k => if Between N u x y k ∧ k ∉ p then some (N.actual u k) else none) x x'

/-- **Active route.** There is a route from `x` to `y` such that `y` depends on `x` when the other
routes are blocked. That is, all variables between `x` and `y` that are not on this route keep
their actual values, and some value of `x` then changes `y`. -/
def ActiveRoute (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  ∃ p, Route N u y x p ∧ ∃ x' : W x, N.solve u (holdOtherRoutes N u x y p x') y ≠ N.actual u y

/-! ## Both tests as rules -/

/-- The two tests of this file. -/
inductive ChainTest
  | counterfactualNess
  | activeRoute

/-- The test `t` **blames** `x` for `y`. -/
def ChainTest.Blames (t : ChainTest) (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  match t with
  | .counterfactualNess => CounterfactualNess N u x y
  | .activeRoute => ActiveRoute N u x y

/-- The test as a rule: it blames some member of the group. For a group with one member this is
the verdict on this member. -/
def ChainTest.rule {U : Type} (t : ChainTest) : Rule U Prop :=
  fun _ _ N u C y => ∃ x, C x ∧ t.Blames N u x y

end

/-! ## The lamp -/

/-- **The lamp.** The verdicts of both tests on "this switch is a cause of the light". In the first
description it is "yes" for `a` and "no" for `b`. In the second description it is the other way
round. In the full log it is "yes" for both switches. -/
def TestsOnTheLamp : Prop :=
  ∀ (U : Type) (u : U) (t : ChainTest),
    (t.Blames lampFirst u .a .lit ∧ ¬ t.Blames lampFirst u .b .lit) ∧
    (¬ t.Blames lampSecond u .a .lit ∧ t.Blames lampSecond u .b .lit) ∧
    (t.Blames lampThree u .a .lit ∧ t.Blames lampThree u .b .lit)

/-! ## Added variables -/

/-- **One added variable.** Every model has a refinement with one more variable in which the two
tests come apart. Every `x` before `y` then has an active route to `y`, as long as both have a
value other than the actual one. But only those variables are counterfactual NESS causes of `y`
that could have changed `y` alone. If the model has finitely many variables, then these are exactly
the counterfactual NESS causes of `y`. The same refinement serves all contexts and all `x`. -/
def OneRecord : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (y : ι),
    ∃ (V' : Unit → Type) (N : Model U (ι ⊕ Unit) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (u : U) (x : ι),
        (M.rank x < M.rank y → (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
          ActiveRoute N u (.inl x) (.inl y)) ∧
        (CounterfactualNess N u (.inl x) (.inl y) → CanChange M u (fun k => k = x) y) ∧
        ((∃ l : List ι, ∀ i, i ∈ l) → x ≠ y → CanChange M u (fun k => k = x) y →
          CounterfactualNess N u (.inl x) (.inl y))

/-- **Two added variables.** Every model has two refinements with two more variables each. In one
of them, every `x` before `y` is a counterfactual NESS cause of `y`, as long as both have a value
other than the actual one. In the other one, no old variable has an active route to `y`, not even
one that could have changed `y` alone. Both refinements serve all contexts and all `x`. -/
def TwoRecords : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (y : ι),
    (∃ (V' : Bool → Type) (N : Model U (ι ⊕ Bool) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (u : U) (x : ι), M.rank x < M.rank y →
        (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
        CounterfactualNess N u (.inl x) (.inl y)) ∧
    ∃ (V' : Bool → Type) (N : Model U (ι ⊕ Bool) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (u : U) (x : ι), ¬ ActiveRoute N u (.inl x) (.inl y)

/-! ## Final verdicts -/

/-- **When a verdict is final.** Let `x` be before `y` in a model with finitely many variables,
and let both have a value other than the actual one. Only refinements with finitely many variables
count.
* The verdict of the counterfactual NESS test on `x` is final if and only if `x` alone could have
  changed `y`. In this case it is "yes".
* The verdict on active routes from `x` to `y` is not final. -/
def WhenFinal : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (u : U) (x y : ι), (∃ l : List ι, ∀ i, i ∈ l) →
    M.rank x < M.rank y → (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
    (Final (fun κ => ∃ l : List κ, ∀ k, k ∈ l) ChainTest.counterfactualNess.rule M u
      (fun k => k = x) y ↔ CanChange M u (fun k => k = x) y) ∧
    (CanChange M u (fun k => k = x) y → CounterfactualNess M u x y) ∧
    ¬ Final (fun κ => ∃ l : List κ, ∀ k, k ∈ l) ChainTest.activeRoute.rule M u (fun k => k = x) y

/-- **No verdict is final.** Let `x` and `y` have at least two values each. In no model with `x`
before `y` is the verdict on active routes from `x` to `y` final, however `y` responds to `x`. The
same holds for the counterfactual NESS test if `x` alone could not have changed `y`. The models
and refinements that count can be all of them, or only the finite ones. -/
def TestsNeverFinal : Prop :=
  ∀ (U : Type) (V : Pair → Type) (K : Type → Prop), SizeLimit K →
    (∀ c : V .x, ∃ d, d ≠ c) → (∀ c : V .y, ∃ d, d ≠ c) →
    ∀ (a : U → V .x) (f : U → V .x → V .y) (u : U),
      NeverFinal K ChainTest.activeRoute.rule a f u ∧
      ((∀ v, f u v = f u (a u)) → NeverFinal K ChainTest.counterfactualNess.rule a f u)

end WhichStep.Structural
