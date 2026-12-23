module

public import WhichStep.Structural.FinalVerdicts
public import WhichStep.Structural.Fix
public import WhichStep.Structural.Layer

/-! # Productive actual causes: definition and statements

Lee and Bareinboim (2026) define when the value of a variable `x` is a *productive actual
cause* of the value of an outcome `y`. Their test has three clauses.

* C1: another value of `x`, together with a setting of some other variables, changes `y`. No
  proper part of this change does so (`Depends`).
* C2: some directed path leads from `x` to `y`, and every variable on it is a cause of the same
  outcome itself (`Works`).
* C3: once `x` is fixed at the other value, this value is no cause of the same outcome
  (`Productive`).

The printed text and the algorithms of that paper differ in what they ask of the variables on
the path (`Reading`). All statements below hold for both readings.

The statements say what added variables can do to such a verdict. Two of them can clear every
variable before `y` at once (`TwoVariablesClear`). At most two are needed to make a given
variable a cause (`TwoVariablesBlame`). In both directions one can be too few
(`OneVariableTooFew`). So no such verdict is final (`ProductiveNeverFinal`), and it can
alternate forever along one chain of refinements (`ProductiveAlternates`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The definition -/

section

variable {U κ : Type} {W : κ → Type}

/-- **Clause C1.** The variable `x` is set to `x'`, and other variables are set as `w` says. The
outcome is `y`, and `t` is the value that is to be explained. -/
structure Depends (N : Model U κ W) (u : U) (y : κ) (t : W y) (x : κ) (x' : W x)
    (w : Act W) : Prop where
  /-- `x'` is not the actual value of `x`. -/
  other : x' ≠ N.actual u x
  /-- `w` sets neither `x` nor `y`. -/
  outside : w x = none ∧ w y = none
  /-- The variables that `w` sets keep their actual values when only `x` is set to `x'`. -/
  keeps : ∀ k, w k ≠ none → N.solve u (setOne x x') k = N.actual u k
  /-- Both settings together change `y`. -/
  changes : N.solve u (also w x x') y ≠ t
  /-- If at least one of these variables is left alone, then `y` keeps the value `t`, whatever
  the values of the others are. Only `x` has no other choice than `x'`. -/
  least : ∀ d : Act W, (∀ k, d k ≠ none → k = x ∨ w k ≠ none) →
    (d x = none ∨ d x = some x') → (∃ k, (k = x ∨ w k ≠ none) ∧ d k = none) → N.solve u d y = t

/-- A **directed path** from `x` to `y`. Every variable strictly between them satisfies `G`. -/
inductive Linked (N : Model U κ W) (u : U) (G : κ → Prop) (y : κ) : κ → Prop
  | direct {x : κ} : Reads N u y x → Linked N u G y x
  | step {x p : κ} : Reads N u p x → G p → Linked N u G y p → Linked N u G y x

/-- The two readings of clause C2. -/
inductive Reading
  /-- Every variable on the path uses the value it takes when `x` is set to `x'` and the others
  as `w` says, and it uses the same `w`. -/
  | printed
  /-- Every variable on the path may use its own value and its own setting. -/
  | algorithms

/-- **Clauses C1 and C2** for `x`, the other value `x'` and the setting `w`. Every variable `p`
on the path is left alone by `w`, changes its value, and is a cause of the same outcome: it
satisfies C1 and C2 for some value `p'` and some setting `w'`, and C3 as well. In the printed
reading, `p'` is the value that `p` takes, and `w'` is `w`. The ranks between those of `x` and
`y` are no further condition, since every path from `x` to `y` has them. They show that the
definition is not circular. -/
def Works (r : Reading) (u : U) (y : κ) (t : W y) (N : Model U κ W) (x : κ) (x' : W x)
    (w : Act W) : Prop :=
  Depends N u y t x x' w ∧
    Linked N u (fun p => ∃ _ : N.rank x < N.rank p ∧ N.rank p < N.rank y,
      w p = none ∧ N.solve u (also w x x') p ≠ N.actual u p ∧
      ∃ (p' : W p) (w' : Act W),
        (r = .printed → p' = N.solve u (also w x x') p ∧ w' = w) ∧
        Works r u y t N p p' w' ∧
        ¬ ∃ (p'' : W p) (w'' : Act W), (N.fix p p').actual u y = t ∧
          Works r u y t (N.fix p p') p p'' w'') y x
termination_by N.rank y - N.rank x
decreasing_by
  all_goals first | omega | (simp only [Model.fix]; omega)

/-- **Productive actual cause.** The actual value of `x` is a productive actual cause of the
actual value of `y`. Some other value `x'` and some setting `w` satisfy C1 and C2. Clause C3
says that this is not so with the roles of the two values exchanged: in the model in which `x`
is fixed at `x'`, it is not the case that `y` still has its old value and that `x'` satisfies C1
and C2 for it. -/
def Productive (r : Reading) (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  ∃ (x' : W x) (w : Act W), Works r u y (N.actual u y) N x x' w ∧
    ¬ ∃ (x'' : W x) (w'' : Act W), (N.fix x x').actual u y = N.actual u y ∧
      Works r u y (N.actual u y) (N.fix x x') x x'' w''

end

/-! ## Two added variables are enough -/

/-- **Two added variables clear everything before the outcome.** For every model and every
outcome `y` some refinement with two more variables has no old variable that is a productive
actual cause of `y`. The same refinement serves all contexts and both readings. -/
def TwoVariablesClear : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (y : ι),
    ∃ (V' : Two → Type) (N : Model U (ι ⊕ Two) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ (r : Reading) (u : U) (x : ι), ¬ Productive r N u (.inl x) (.inl y)

/-- **At most two added variables blame.** Let `x` be before `y`, and let both have a value
other than the actual one. Then `x` is a productive actual cause of `y` in some refinement with
one or two more variables, in both readings. -/
def TwoVariablesBlame : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (u : U) (x y : ι),
    M.rank x < M.rank y → (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ a b : ν, ∀ k, k = a ∨ k = b) ∧ Refines (Sum.inl (α := ι)) N M ∧
        ∀ r : Reading, Productive r N u (.inl x) (.inl y)

/-! ## One added variable can be too few -/

/-- `x` is off, and `y` copies it. -/
def copyPair : Model Unit Pair (fun _ => Bool) where
  rank | .x => 0 | .y => 1
  eqn _ i s := match i with
    | .x => false
    | .y => s .x (by decide)

/-- The three variables of the second example. -/
inductive Gate
  | z
  | x
  | y
  deriving DecidableEq

/-- The variable `z` has the values 0, 1 and 2. The other two are on or off. -/
abbrev GateVal : Gate → Type
  | .z => Fin 3
  | .x => Bool
  | .y => Bool

/-- `z` is 0. `x` is on if `z` is 2. `y` is on if `z` is 1 and `x` is off. -/
def gate : Model Unit Gate GateVal where
  rank | .z => 0 | .x => 1 | .y => 2
  eqn _ i s := match i with
    | .z => (0 : Fin 3)
    | .x => decide (s .z (by decide) = (2 : Fin 3))
    | .y => decide (s .z (by decide) = (1 : Fin 3)) && !(s .x (by decide))

/-- **One added variable can be too few, in both directions.** Let `ν` have at most one element.
In every refinement of `copyPair` by `ν`, the variable `x` is a productive actual cause of `y`.
In every refinement of `gate` by `ν`, it is not. The added variable can have any values. -/
def OneVariableTooFew : Prop :=
  (∀ (ν : Type) (_ : ∀ a b : ν, a = b) (V' : ν → Type)
    (N : Model Unit (Pair ⊕ ν) (Sum.elim (fun _ => Bool) V')),
    Refines (Sum.inl (α := Pair)) N copyPair →
      ∀ r, Productive r N () (.inl .x) (.inl .y)) ∧
  ∀ (ν : Type) (_ : ∀ a b : ν, a = b) (V' : ν → Type)
    (N : Model Unit (Gate ⊕ ν) (Sum.elim GateVal V')),
    Refines (Sum.inl (α := Gate)) N gate → ∀ r, ¬ Productive r N () (.inl .x) (.inl .y)

/-! ## No verdict is final -/

/-- Productive actual causation as a rule: the group has a member that is a productive actual
cause of `y`. For a group with one member this is the verdict on this member. -/
def productiveRule {U : Type} (r : Reading) : Rule U Prop :=
  fun _ _ N u C y => ∃ x, C x ∧ Productive r N u x y

/-- **No verdict is final.** Let `x` and `y` have at least two values each. In no model with
`x` before `y` is the verdict on `x` and `y` final, however `y` responds to `x`. The models and
refinements that count can be all of them, or only the finite ones. -/
def ProductiveNeverFinal : Prop :=
  ∀ (U : Type) (V : Pair → Type) (K : Type → Prop), SizeLimit K →
    (∀ c : V .x, ∃ d, d ≠ c) → (∀ c : V .y, ∃ d, d ≠ c) →
    ∀ (a : U → V .x) (f : U → V .x → V .y) (u : U) (r : Reading),
      NeverFinal K (productiveRule r) a f u

/-- A model in which a candidate `x` and an outcome `y` are marked. -/
structure Stage (U : Type) where
  /-- The variables. -/
  κ : Type
  /-- Their values. -/
  W : κ → Type
  /-- The model. -/
  model : Model U κ W
  /-- The candidate. -/
  x : κ
  /-- The outcome. -/
  y : κ

/-- The second model refines the first one, has one or two more variables, and marks the same
candidate and the same outcome. -/
inductive Stage.Next {U : Type} : Stage U → Stage U → Prop
  | mk {κ ν : Type} {W : κ → Type} {V' : ν → Type} (M : Model U κ W)
      (N : Model U (κ ⊕ ν) (Sum.elim W V')) (x y : κ) :
      Refines (Sum.inl (α := κ)) N M → (∃ a b : ν, ∀ k, k = a ∨ k = b) →
      Stage.Next ⟨κ, W, M, x, y⟩ ⟨κ ⊕ ν, Sum.elim W V', N, .inl x, .inl y⟩

/-- **The verdict can alternate forever.** Start with any model in which `x` is before `y` and
both have a value other than the actual one. Then there is an endless chain of models. Each of
them refines the one before and has at most two more variables. In the first, third, fifth
refinement and so on, `x` is a productive actual cause of `y`. In the others it is not. -/
def ProductiveAlternates : Prop :=
  ∀ (U : Type) (A : Stage U) (u : U) (r : Reading), A.model.rank A.x < A.model.rank A.y →
    (∃ a, a ≠ A.model.actual u A.x) → (∃ b, b ≠ A.model.actual u A.y) →
    ∃ s : Nat → Stage U, s 0 = A ∧ ∀ n, Stage.Next (s n) (s (n + 1)) ∧
      (Productive r (s (n + 1)).model u (s (n + 1)).x (s (n + 1)).y ↔ n % 2 = 0)

end WhichStep.Structural
