module

public import WhichStep.Structural.TwoMoreTestsStatement

/-! # Gallow's causal networks

This file defines causes in the theory of Gallow (2021, *A model-invariant theory of causation*,
Philosophical Review 130) and states what added variables can do to its verdicts.

The theory follows a change along the arrows of the model. A *network* from `x` to `y` is a union
of directed paths from `x` to `y`. Every variable on it has a *contrast*, a second value next to
the actual one. The contrast of `x` can be chosen. Every other contrast is the value of the
equation if the inputs along arrows of the network have their contrasts and all other inputs have
their actual values. The network is *causal* if the contrast of `y` is not its actual value and if
it meets a condition on *deviant* values. This condition is about paths outside of the network
that lead from one of its variables to another one. The actual values of these two variables have
to be more deviant than their contrasts (`CausalNetwork`). Then `x` is a cause of `y` if there is
a minimal causal network from `x` to `y` (`GallowCause`).

So a model of this theory also says which values are more deviant than others. For the variables of
the given model this can be any relation (`Deviance`). The values of added variables get grades,
and a value is more deviant than another one if its grade is larger (`withGrades`). Any grades are
allowed.

* On the lamp the theory agrees with the Halpern-Pearl definition and the NESS test
  (`GallowOnTheLamp`).
* Every finite model has a refinement in which the grades of the added variables decide everything
  (`GradesDecide`). If the actual values of the added variables are the least deviant ones, then
  `x` is a cause of `y` exactly if `x` alone could have changed `y`. If they are the most deviant
  ones, then every `x` before `y` is a cause of `y`.
* So a verdict is final exactly if `x` alone could have changed `y` (`GallowFinal`).
* `VerdictsStayOpen` puts three theories together: active routes, counterfactual NESS and Gallow's
  theory. `ProductiveStaysOpen` is about a narrower form of Gallow's theory.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-! ## Networks -/

/-- **What counts as deviant.** `dev k v w` says that the value `v` of the variable `k` is more
deviant than the value `w`. Any relation is allowed. -/
abbrev Deviance {κ : Type} (W : κ → Type) : Type := (k : κ) → W k → W k → Prop

/-- `k` is a variable **on the network** `n`: some arrow of `n` starts or ends at `k`. -/
def OnNetwork (n : κ → κ → Prop) (k : κ) : Prop := (∃ j, n j k) ∨ ∃ l, n k l

/-- A **path outside of the network** `n` leads from `d` to `r`. Each of its steps is an arrow of
the model that does not belong to `n`. The variables between `d` and `r` can be on the network. If
`d` and `r` are on it, then `d` is a *departure variable* and `r` is a *return variable*. -/
def Outside (N : Model U κ W) (u : U) (n : κ → κ → Prop) : κ → κ → Prop :=
  Relation.TransGen fun j k => Reads N u k j ∧ ¬ n j k

/-- **Causal network** from `x` to `y` (Gallow 2021, p. 77). Here `n j k` says that the arrow from
`j` to `k` belongs to the network, and `c` contains the contrasts. -/
structure CausalNetwork (N : Model U κ W) (dev : Deviance W) (u : U) (x y : κ)
    (n : κ → κ → Prop) (c : (k : κ) → W k) : Prop where
  /-- Every arrow of the network is an arrow of the model: the equation of `k` depends on `j`. -/
  arrows : ∀ j k, n j k → Reads N u k j
  /-- Every arrow of the network leads on to `y`. -/
  onward : ∀ j k, n j k → k = y ∨ Relation.TransGen n k y
  /-- Every arrow starts at `x` or continues another one, and the conditions (a) and (b) on the
  contrasts hold: the contrast of `y` is not its actual value, and the other contrasts follow from
  the contrast of `x` along the arrows of the network. -/
  network : Network N u x y n c
  /-- Condition (c): the departure variables and the return variables have actual values that are
  more deviant than their contrasts. -/
  deviant : ∀ d r, OnNetwork n d → OnNetwork n r → Outside N u n d r →
    dev d (N.actual u d) (c d) ∧ dev r (N.actual u r) (c r)

/-- The network `n` is **minimal**: no other causal network from `x` to `y` is a part of it. -/
def MinimalNetwork (N : Model U κ W) (dev : Deviance W) (u : U) (x y : κ)
    (n : κ → κ → Prop) : Prop :=
  ∀ (n' : κ → κ → Prop) (c' : (k : κ) → W k), CausalNetwork N dev u x y n' c' →
    (∀ j k, n' j k → n j k) → ∀ j k, n j k → n' j k

/-- **Cause with contrasts.** There is a minimal causal network from `x` to `y`, and in some
causal choice of its contrasts, `x` has the contrast `v` and `y` has the contrast `w`. -/
def CausesRather (N : Model U κ W) (dev : Deviance W) (u : U) (x y : κ) (v : W x) (w : W y) :
    Prop :=
  ∃ (n : κ → κ → Prop) (c : (k : κ) → W k), CausalNetwork N dev u x y n c ∧
    MinimalNetwork N dev u x y n ∧ c x = v ∧ c y = w

/-- **Cause in Gallow's theory** (p. 87). There is a minimal causal network from `x` to `y`. In
this wide form nothing is asked of the actual values of `x` and `y`. Gallow leaves it open which
values and contrasts a cause and an effect can have (p. 88). -/
def GallowCause (N : Model U κ W) (dev : Deviance W) (u : U) (x y : κ) : Prop :=
  ∃ v w, CausesRather N dev u x y v w

/-- **Productive cause in Gallow's theory** (p. 83). In this narrow form, the actual values of `x`
and `y` also have to be more deviant than their contrasts. -/
def GallowProductive (N : Model U κ W) (dev : Deviance W) (u : U) (x y : κ) : Prop :=
  ∃ v w, CausesRather N dev u x y v w ∧ dev x (N.actual u x) v ∧ dev y (N.actual u y) w

end

/-! ## Refinements with grades -/

section

variable {U ι ν : Type} {V : ι → Type} {V' : ν → Type}

/-- **Deviance in a refinement.** The values of the old variables are as deviant as before. A value
of an added variable is more deviant than another one if its grade is larger. -/
def withGrades (dev : Deviance V) (grade : (a : ν) → V' a → Nat) : Deviance (Sum.elim V V')
  | .inl i => dev i
  | .inr a => fun v w => grade a w < grade a v

/-- The actual values of the added variables are **at rest**: they are the least deviant ones, and
all other values are more deviant. -/
noncomputable def atRest (N : Model U (ι ⊕ ν) (Sum.elim V V')) (u : U) (a : ν) (v : V' a) : Nat :=
  if v = N.actual u (.inr a) then 0 else 1

/-- The actual values of the added variables are **remarkable**: they are the most deviant ones,
and all other values are less deviant. -/
noncomputable def remarkable (N : Model U (ι ⊕ ν) (Sum.elim V V')) (u : U) (a : ν) (v : V' a) :
    Nat :=
  if v = N.actual u (.inr a) then 1 else 0

/-- **Some refinement** of `M` with finitely many added variables has the property `P`, for
suitable grades of the values of the added variables. -/
def SomeRefinement (M : Model U ι V) (P : ∀ (ν : Type) (V' : ν → Type),
    Model U (ι ⊕ ν) (Sum.elim V V') → ((a : ν) → V' a → Nat) → Prop) : Prop :=
  ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V'))
    (grade : (a : ν) → V' a → Nat),
    (∃ l : List ν, ∀ a, a ∈ l) ∧ Refines (Sum.inl (α := ι)) N M ∧ P ν V' N grade

end

/-! ## The statements -/

/-- **"On" is more deviant than "off"**, for every variable. -/
def onIsDeviant {κ : Type} : Deviance (fun _ : κ => Bool) := fun _ v w => v = true ∧ w = false

/-- **The lamp.** Let "on" be more deviant than "off". In the first description of the lamp, the
switch `a` is a cause of the light and `b` is not. In the second description it is the other way
round. In the full log both switches are causes. This is so in the wide form of the theory and in
the narrow one, because a productive cause is a cause. -/
def GallowOnTheLamp : Prop :=
  ∀ (U : Type) (u : U),
    (GallowProductive lampFirst onIsDeviant u .a .lit ∧
      ¬ GallowCause lampFirst onIsDeviant u .b .lit) ∧
    (¬ GallowCause lampSecond onIsDeviant u .a .lit ∧
      GallowProductive lampSecond onIsDeviant u .b .lit) ∧
    (GallowProductive lampThree onIsDeviant u .a .lit ∧
      GallowProductive lampThree onIsDeviant u .b .lit)

/-- **One refinement, and the grades decide.** Let `M` be a model with finitely many variables, and
let `b` be a value of `y` for every context. Some refinement of `M` with finitely many variables
has the following property in every context, for every `x` other than `y`, and whatever counts as
deviant for the variables of `M`.
* If the actual values of the added variables are at rest, then `x` is a cause of `y` if and only if
  `x` alone could have changed `y`.
* If they are remarkable, then every `x` before `y` is a cause of `y`, as long as `b` is not the
  actual value of `y`. The contrast of `x` can be any value other than the actual one, and the
  contrast of `y` is `b`. -/
def GradesDecide : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (y : ι) (b : U → V y),
    (∃ l : List ι, ∀ i, i ∈ l) →
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ a, a ∈ l) ∧ Refines (Sum.inl (α := ι)) N M ∧
      ∀ (u : U) (dev : Deviance V) (x : ι), x ≠ y →
        (GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y) ↔
          CanChange M u (fun k => k = x) y) ∧
        (M.rank x < M.rank y → b u ≠ M.actual u y → ∀ v, v ≠ M.actual u x →
          CausesRather N (withGrades dev (remarkable N u)) u (.inl x) (.inl y) v (b u))

/-- **When a verdict of Gallow's theory is final.** Let `x` be before `y` in a model with finitely
many variables, and let both have a value other than the actual one. The verdict on `x` is the same
in all refinements with finitely many variables, for all grades of the added values, if and only if
`x` alone could have changed `y`. In this case it is "yes". -/
def GallowFinal : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    (∃ l : List ι, ∀ i, i ∈ l) → M.rank x < M.rank y →
    (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
    ((¬ SomeRefinement M fun _ _ N grade =>
        ¬ (GallowCause N (withGrades dev grade) u (.inl x) (.inl y) ↔ GallowCause M dev u x y)) ↔
      CanChange M u (fun k => k = x) y) ∧
    (CanChange M u (fun k => k = x) y → GallowCause M dev u x y)

/-- Three theories of causes. -/
inductive OpenTheory
  /-- Active routes (Hitchcock 2001). -/
  | activeRoutes
  /-- Counterfactual NESS (Beckers 2021). -/
  | counterfactualNess
  /-- Causal networks (Gallow 2021), in the wide form. -/
  | causalNetworks

/-- `x` is a **cause** of `y` in the theory `t`. Only Gallow's theory uses what is deviant. -/
def OpenTheory.Blames (t : OpenTheory) {U κ : Type} {W : κ → Type} (N : Model U κ W)
    (dev : Deviance W) (u : U) (x y : κ) : Prop :=
  match t with
  | .activeRoutes => ActiveRoute N u x y
  | .counterfactualNess => CounterfactualNess N u x y
  | .causalNetworks => GallowCause N dev u x y

/-- **Three verdicts that stay open.** Let `x` be before `y` in a model `M` with finitely many
variables, and let both have a value other than the actual one. Suppose that `x` alone could not
have changed `y`. Take active routes, counterfactual NESS or Gallow's theory. Then some refinement
of `M` with finitely many variables makes `x` a cause of `y`, and another one does not. In Gallow's
theory the values of the added variables have suitable grades. -/
def VerdictsStayOpen : Prop :=
  ∀ (t : OpenTheory) (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U)
    (x y : ι), (∃ l : List ι, ∀ i, i ∈ l) → M.rank x < M.rank y →
    (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) → ¬ CanChange M u (fun k => k = x) y →
    (SomeRefinement M fun _ _ N grade =>
      t.Blames N (withGrades dev grade) u (.inl x) (.inl y)) ∧
    (SomeRefinement M fun _ _ N grade =>
      ¬ t.Blames N (withGrades dev grade) u (.inl x) (.inl y))

/-- **Productive causes.** The narrow form of Gallow's theory asks that the actual values of `x`
and `y` are more deviant than their contrasts. Let `x` be before `y` in a model `M` with finitely
many variables.
* Suppose that the actual value of `x` is more deviant than some other value of `x`, that the same
  holds for `y`, and that `x` alone could not have changed `y`. Then some refinement of `M` makes
  `x` a productive cause of `y`, and another one does not.
* If one of the two actual values is not more deviant than any other value, then no refinement makes
  `x` a productive cause of `y`. -/
def ProductiveStaysOpen : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    (∃ l : List ι, ∀ i, i ∈ l) → M.rank x < M.rank y →
    ((∃ a, a ≠ M.actual u x ∧ dev x (M.actual u x) a) →
      (∃ b, b ≠ M.actual u y ∧ dev y (M.actual u y) b) → ¬ CanChange M u (fun k => k = x) y →
      (SomeRefinement M fun _ _ N grade =>
        GallowProductive N (withGrades dev grade) u (.inl x) (.inl y)) ∧
      (SomeRefinement M fun _ _ N grade =>
        ¬ GallowProductive N (withGrades dev grade) u (.inl x) (.inl y))) ∧
    (((∀ a, ¬ dev x (M.actual u x) a) ∨ ∀ b, ¬ dev y (M.actual u y) b) →
      ¬ SomeRefinement M fun _ _ N grade =>
        GallowProductive N (withGrades dev grade) u (.inl x) (.inl y))

end WhichStep.Structural
