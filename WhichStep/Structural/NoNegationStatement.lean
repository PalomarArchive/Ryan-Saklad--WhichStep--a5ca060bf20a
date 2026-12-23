module

public import WhichStep.Structural.EarlierDegree

/-! # Models without negation: the statements

A model is **without negation** if it has finitely many yes/no variables and all its equations
are increasing (`NoNegation`). This file states what added variables can do to verdicts if all
descriptions have this form. The proofs are in `NoNegation.lean`, `NoNegationCriterion.lean`,
`NoNegationRange.lean` and `NoNegationExample.lean`.

* `HoldingIsUseless`. Holding variables at their actual values makes no difference to which
  groups pass. So the modified Halpern-Pearl version agrees with but-for about groups.
* `BlameWithoutNegation`. A model consists of `y` and of inputs. Which sets of inputs can be
  the set of all blamed inputs, in some refinement without negation?
* `SurelyBlamed`. The inputs that are blamed in every such refinement are those that belong to
  a set of inputs that is just enough for `y`.
* `SomebodyIsBlamed`. This extends a theorem of Burnat to refinements.
* `BystanderIsBlamed`, `LampWithoutNegation`, `LoaderWithoutNegation` and `ThreeValuesClear`
  are examples.

The value `1` of a yes/no variable is `true`, and `0` is `false`. Most statements cover both
values of `y` at once. Read them first for `y = 1`. Then "the same value as `y`" means that a
variable is on.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Increasing equations -/

section

variable {U κ : Type}

/-- All equations are **increasing** for the orders `le` of the values: if the inputs of an
equation go up or stay, then its value does not go down. -/
def IncreasingFor {W : κ → Type} (le : (k : κ) → W k → W k → Prop) (N : Model U κ W) : Prop :=
  ∀ u k (a b : (j : κ) → N.rank j < N.rank k → W j), (∀ j h, le j (a j h) (b j h)) →
    le k (N.eqn u k a) (N.eqn u k b)

/-- All equations of a model with yes/no variables are increasing. -/
abbrev Increasing (N : Model U κ (fun _ => Bool)) : Prop :=
  IncreasingFor (fun _ a b => a = true → b = true) N

/-- A model is **without negation** if it has finitely many yes/no variables and all its
equations are increasing. -/
structure NoNegation (N : Model U κ (fun _ => Bool)) : Prop where
  /-- There are finitely many variables. -/
  finite : ∃ l : List κ, ∀ k, k ∈ l
  /-- All equations are increasing. -/
  increasing : Increasing N

end

/-- **Holding variables is useless without negation.**
* A group `C` passes for `y` in the modified version if and only if a change of members of `C`
  alone can change `y`. So the modified version agrees with but-for about groups.
* Let a refinement `N` of `M` have increasing equations. The map `e` places the variables of
  `M` among those of `N`. Then `N` and `M` have the same causes in the modified version among
  the groups of old variables. -/
def HoldingIsUseless : Prop :=
  (∀ (U κ : Type) (N : Model U κ (fun _ => Bool)), Increasing N → ∀ u y (C : κ → Prop),
    Passes N u (Keeps N u y) C ↔ CanChange N u C y) ∧
  ∀ (U ι κ : Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j) (N : Model U κ (fun _ => Bool))
    (M : Model U ι (fun _ => Bool)), Refines (W := fun _ => Bool) e N M → Increasing N →
    ∀ u y (C : ι → Prop), Version.modified.Cause N u (fun k => ∃ i, C i ∧ e i = k) (e y) ↔
      Version.modified.Cause M u C y

/-! ## The range -/

/-- The four definitions: the three Halpern-Pearl versions and the NESS test. -/
inductive FourTests
  /-- One of the three Halpern-Pearl versions. -/
  | version (v : Version)
  /-- The NESS test. -/
  | ness

/-- The definition `t` **blames** `x` for `y`. For the Halpern-Pearl versions this means that
`x` belongs to a cause of `y`. For the NESS test it means that `x` is a NESS cause of `y`. -/
def FourTests.Blames (t : FourTests) {U κ : Type} {W : κ → Type} (N : Model U κ W) (u : U)
    (x y : κ) : Prop :=
  match t with
  | .version v => v.Blames N u x y
  | .ness => Ness N u x y

section

variable {U ι : Type}

/-- The model consists of `y` and of **inputs**: the equations of all other variables depend
on the context only. -/
def OnlyInputs (M : Model U ι (fun _ => Bool)) (y : ι) : Prop :=
  ∀ u i, i ≠ y → Input M u i

/-- `C` contains all NESS causes of `y` in `M`, and all members of `C` have the same value
as `y`. -/
def Blamable (M : Model U ι (fun _ => Bool)) (u : U) (y : ι) (C : ι → Prop) : Prop :=
  (∀ i, Ness M u i y → C i) ∧ ∀ i, C i → M.actual u i = M.actual u y

/-- `C` is the set of **all blamed inputs** in the refinement `N` under the definition `t`. -/
def BlamedSet (t : FourTests) {ν : Type} (N : Model U (ι ⊕ ν) (fun _ => Bool)) (u : U) (y : ι)
    (C : ι → Prop) : Prop :=
  ∀ i, i ≠ y → (t.Blames N u (.inl i) (.inl y) ↔ C i)

end

/-- **Blame without negation.** Let `M` be a model without negation that consists of `y` and
of inputs. In a refinement of `M` an input may depend on added variables. Fix a context, and
let `C` be a set of inputs.
* For each of the four definitions, `C` is the set of all blamed inputs in some refinement
  without negation if and only if `C` contains all NESS causes of `y` in `M` and all members of
  `C` have the same value as `y`. For `y = 1` the last condition says that they are `1`.
* For each such `C`, one refinement with three added variables does this for all four
  definitions at once.
* It can do so in all contexts at once, with another set `C u` for each context `u`. -/
def BlameWithoutNegation : Prop :=
  ∀ (U ι : Type) (M : Model U ι (fun _ => Bool)) (y : ι), NoNegation M → OnlyInputs M y →
    (∀ (u : U) (C : ι → Prop), ¬ C y →
      (∀ t : FourTests,
        (∃ (ν : Type) (N : Model U (ι ⊕ ν) (fun _ => Bool)), NoNegation N ∧
          Refines (W := fun _ => Bool) Sum.inl N M ∧ BlamedSet t N u y C) ↔ Blamable M u y C) ∧
      (Blamable M u y C → ∃ N : Model U (ι ⊕ Fin 3) (fun _ => Bool), NoNegation N ∧
        Refines (W := fun _ => Bool) Sum.inl N M ∧ ∀ t : FourTests, BlamedSet t N u y C)) ∧
    ∀ C : U → ι → Prop, (∀ u, ¬ C u y ∧ Blamable M u y (C u)) →
      ∃ N : Model U (ι ⊕ Fin 3) (fun _ => Bool), NoNegation N ∧
        Refines (W := fun _ => Bool) Sum.inl N M ∧
          ∀ (t : FourTests) (u : U), BlamedSet t N u y (C u)

/-- The set `P` is **just enough** for the actual value of `y`. -/
structure JustEnough {U ι : Type} (M : Model U ι (fun _ => Bool)) (u : U) (y : ι)
    (P : ι → Prop) : Prop where
  /-- All members of `P` have the same value as `y`. For `y = 1` they are on. -/
  same : ∀ i, P i → M.actual u i = M.actual u y
  /-- As long as they keep it, so does `y`, whatever the other inputs do. -/
  enough : ∀ s : ι → Bool, (∀ i, P i → s i = M.actual u i) →
    M.eqn u y (fun j _ => s j) = M.actual u y
  /-- No member can be left out. -/
  needed : ∀ i, P i → ∃ s : ι → Bool, (∀ j, P j → j ≠ i → s j = M.actual u j) ∧
    M.eqn u y (fun j _ => s j) ≠ M.actual u y

/-- **Who is surely blamed.** Let `M` be a model without negation that consists of `y` and of
inputs. The NESS causes of `y` in `M` are the members of the sets that are just enough for
`y`. Exactly these inputs are blamed in every refinement without negation, and this holds for
each of the four definitions. An input that does not have the value of `y` is blamed in none. -/
def SurelyBlamed : Prop :=
  ∀ (U ι : Type) (M : Model U ι (fun _ => Bool)) (y : ι) (u : U), NoNegation M →
    OnlyInputs M y → ∀ x, x ≠ y →
    (Ness M u x y ↔ ∃ P, JustEnough M u y P ∧ P x) ∧
    (∀ t : FourTests, Ness M u x y ↔ ∀ (ν : Type) (N : Model U (ι ⊕ ν) (fun _ => Bool)),
      NoNegation N → Refines (W := fun _ => Bool) Sum.inl N M →
        t.Blames N u (.inl x) (.inl y)) ∧
    (M.actual u x ≠ M.actual u y → ∀ (t : FourTests) (ν : Type)
      (N : Model U (ι ⊕ ν) (fun _ => Bool)), NoNegation N →
        Refines (W := fun _ => Bool) Sum.inl N M → ¬ t.Blames N u (.inl x) (.inl y))

/-! ## Somebody is blamed -/

/-- `y` would be `0` if all inputs were `0`. -/
def ZeroIfAllZero {U ι : Type} (M : Model U ι (fun _ => Bool)) (u : U) (y : ι) : Prop :=
  M.eqn u y (fun _ _ => false) = false

/-- **Somebody is blamed.** Let `M` be a model without negation that consists of `y` and of
inputs, and let `y = 1`.
* In `M` itself, somebody is blamed if and only if `y` would be `0` with all inputs at `0`.
* Suppose that this is so. Then `y` has a NESS cause in `M`. Let `N` be any refinement of `M`
  without negation, or `M` itself. The map `e` places the variables of `M` among those of `N`.
  Then some input is blamed by all four definitions in `N`. Moreover, let the list `l` contain
  the inputs that are `1`, and let `m` be its length. Then some input that is `1` has a degree
  of responsibility of at least `1/m` in `N`, under both older versions. The degree is the one
  of Chockler and Halpern.
* Suppose that `y` would still be `1` with all inputs at `0`. Then `y` has no NESS cause in
  `M`, and nobody is blamed in `M`. But in some refinement without negation, all four
  definitions blame every input that is `1`.

Burnat proves the first statement and the bound `1/m` for the model `M` itself. -/
def SomebodyIsBlamed : Prop :=
  ∀ (U ι : Type) (M : Model U ι (fun _ => Bool)) (y : ι) (u : U), NoNegation M →
    OnlyInputs M y → M.actual u y = true →
    (∀ t : FourTests, (∃ i, t.Blames M u i y) ↔ ZeroIfAllZero M u y) ∧
    (ZeroIfAllZero M u y → (∃ i, Ness M u i y) ∧
      ∀ (κ : Type) (N : Model U κ (fun _ => Bool)) (e : ι → κ), NoNegation N →
        (∀ i j, e i = e j → i = j) → Refines (W := fun _ => Bool) e N M →
        (∃ i, i ≠ y ∧ ∀ t : FourTests, t.Blames N u (e i) (e y)) ∧
        ∀ l : List ι, (∀ i, i ≠ y → M.actual u i = true → i ∈ l) →
          ∃ i, i ≠ y ∧ M.actual u i = true ∧ ∀ v : Version, v = .original ∨ v = .updated →
            1 / (l.length : Rat) ≤ earlierDegree v N u (e i) (e y)) ∧
    (¬ ZeroIfAllZero M u y → (∀ i, ¬ Ness M u i y) ∧
      ∃ N : Model U (ι ⊕ Fin 3) (fun _ => Bool), NoNegation N ∧
        Refines (W := fun _ => Bool) Sum.inl N M ∧ ∀ t : FourTests,
          BlamedSet t N u y (fun i => i ≠ y ∧ M.actual u i = true))

/-! ## Examples -/

section

variable {U : Type}

/-- Two switches are on, and only `a` works: `a = b = 1` and `lit = a`. -/
def oneWire : Model U Lamp (fun _ => Bool) where
  rank | .a => 0 | .b => 1 | .lit => 2
  eqn _ i s := match i with
    | .a => true
    | .b => true
    | .lit => s .a (by decide)

/-- Add the variable `g = a` to `oneWire`, and let `lit = g ∨ (a ∧ b)`. Here `g` is
`.inr ()`. -/
def twoWires : Model U (Lamp ⊕ Unit) (fun _ => Bool) where
  rank | .inl .a => 0 | .inl .b => 1 | .inr () => 2 | .inl .lit => 3
  eqn _ i s := match i with
    | .inl .a => true
    | .inl .b => true
    | .inr () => s (.inl .a) (by decide)
    | .inl .lit => s (.inr ()) (by decide) || (s (.inl .a) (by decide) && s (.inl .b) (by decide))

/-- Add the variable `U = a ∧ b` to the loader story, and let `d = c ∨ U`. Here `U` is
`.inr ()`. -/
def loaderPair : Model U (Loader ⊕ Unit) (fun _ => Bool) where
  rank | .inl .a => 0 | .inl .b => 1 | .inl .c => 2 | .inr () => 3 | .inl .d => 4
  eqn _ i s := match i with
    | .inl .a => true
    | .inl .b => false
    | .inl .c => true
    | .inr () => s (.inl .a) (by decide) && s (.inl .b) (by decide)
    | .inl .d => s (.inl .c) (by decide) || s (.inr ()) (by decide)

/-- Add the variables `T = c`, `U = a ∧ b` and `K = a ∧ c` to the loader story, and let
`d = T ∨ U ∨ K`. Here `T`, `U` and `K` are `.inr 0`, `.inr 1` and `.inr 2`. -/
def loaderGates : Model U (Loader ⊕ Fin 3) (fun _ => Bool) where
  rank | .inl .a => 0 | .inl .b => 1 | .inl .c => 2 | .inr _ => 3 | .inl .d => 4
  eqn _ i s := match i with
    | .inl .a => true
    | .inl .b => false
    | .inl .c => true
    | .inr 0 => s (.inl .c) (by decide)
    | .inr 1 => s (.inl .a) (by decide) && s (.inl .b) (by decide)
    | .inr 2 => s (.inl .a) (by decide) && s (.inl .c) (by decide)
    | .inl .d => s (.inr 0) (by decide) || s (.inr 1) (by decide) || s (.inr 2) (by decide)

/-- The values in the last example. The added variable has three values. -/
abbrev OneOfThree : Lamp ⊕ Unit → Type := Sum.elim (fun _ => Bool) (fun _ => Fin 3)

/-- The order of these values. -/
def OneOfThree.Le : (k : Lamp ⊕ Unit) → OneOfThree k → OneOfThree k → Prop
  | .inl _ => fun a b : Bool => a = true → b = true
  | .inr _ => fun a b : Fin 3 => a ≤ b

/-- The value `2` if `b` is on, and the value of `a` otherwise. -/
def level (b a : Bool) : Fin 3 := if b then 2 else if a then 1 else 0

/-- Is the value at least `1`? -/
def atLeastOne (v : Fin 3) : Bool := decide (1 ≤ v)

/-- Add a variable `V` with the values `0`, `1` and `2` to the lamp. Let `V = 2` if `b` is on,
and `V = a` otherwise. The lamp is lit if `V` is at least `1`. Here `V` is `.inr ()`. -/
def threeValued : Model U (Lamp ⊕ Unit) OneOfThree where
  rank | .inl .a => 0 | .inl .b => 1 | .inr () => 2 | .inl .lit => 3
  eqn _ i s := match i with
    | .inl .a => true
    | .inl .b => true
    | .inr () => level (s (.inl .b) (by decide)) (s (.inl .a) (by decide))
    | .inl .lit => atLeastOne (s (.inr ()) (by decide))

end

/-- **A bystander is blamed.** Let `a = b = 1` and `lit = a`. Then `b` has no influence: no
equation reads it, and none of the four definitions blames it. Now add `g = a`, and let
`lit = g ∨ (a ∧ b)`. This is a refinement, and both models are without negation.
* In both older versions, `b` on its own is now a cause of `lit`.
* In the modified version, `b` and `g` together are a cause of `lit`.
* `b` is a NESS cause of `lit`. -/
def BystanderIsBlamed : Prop :=
  ∀ (U : Type) (u : U),
    (NoNegation (oneWire (U := U)) ∧ NoNegation (twoWires (U := U)) ∧
      Refines (W := fun _ => Bool) Sum.inl twoWires (oneWire (U := U))) ∧
    ((∀ k, ¬ Reads (oneWire (U := U)) u k .b) ∧
      ∀ t : FourTests, ¬ t.Blames (oneWire (U := U)) u .b .lit) ∧
    (∀ v : Version, v = .original ∨ v = .updated →
      v.Cause (twoWires (U := U)) u (fun k => k = .inl .b) (.inl .lit)) ∧
    Version.modified.Cause (twoWires (U := U)) u (fun k => k = .inl .b ∨ k = .inr ())
      (.inl .lit) ∧
    Ness (twoWires (U := U)) u (.inl .b) (.inl .lit)

/-- **The lamp.** All four definitions blame both switches in every refinement without
negation. -/
def LampWithoutNegation : Prop :=
  ∀ (U ν : Type) (u : U) (N : Model U (Lamp ⊕ ν) (fun _ => Bool)), NoNegation N →
    Refines (W := fun _ => Bool) Sum.inl N (lamp (U := U)) →
      ∀ (t : FourTests) (s : Lamp), s ≠ .lit → t.Blames N u (.inl s) (.inl .lit)

/-- **The loader.** One soldier has loaded (`a`), the second has not shot (`b`), and the third
has (`c`). The prisoner is dead (`d`).
* In every refinement without negation, all four definitions blame the third soldier, and none
  of them blames the second.
* In one refinement without negation, no definition blames the first soldier.
* In another one, all four definitions blame him. -/
def LoaderWithoutNegation : Prop :=
  ∀ (U : Type) (u : U),
    (∀ (ν : Type) (N : Model U (Loader ⊕ ν) (fun _ => Bool)), NoNegation N →
      Refines (W := fun _ => Bool) Sum.inl N (loader (U := U)) → ∀ t : FourTests,
        t.Blames N u (.inl .c) (.inl .d) ∧ ¬ t.Blames N u (.inl .b) (.inl .d)) ∧
    (NoNegation (loaderPair (U := U)) ∧
      Refines (W := fun _ => Bool) Sum.inl loaderPair (loader (U := U)) ∧
      ∀ t : FourTests, ¬ t.Blames (loaderPair (U := U)) u (.inl .a) (.inl .d)) ∧
    NoNegation (loaderGates (U := U)) ∧
      Refines (W := fun _ => Bool) Sum.inl loaderGates (loader (U := U)) ∧
      ∀ t : FourTests, t.Blames (loaderGates (U := U)) u (.inl .a) (.inl .d)

/-- **Two values are needed.** In the model of the lamp, the switch `a` is a NESS cause of the
light. The refinement `threeValued` has increasing equations, and one of its variables has
three values. There `a` is no NESS cause of the light. -/
def ThreeValuesClear : Prop :=
  ∀ (U : Type) (u : U), IncreasingFor OneOfThree.Le (threeValued (U := U)) ∧
    Refines (W := OneOfThree) Sum.inl threeValued (lamp (U := U)) ∧
    Ness (lamp (U := U)) u .a .lit ∧ ¬ Ness (threeValued (U := U)) u (.inl .a) (.inl .lit)

end WhichStep.Structural
