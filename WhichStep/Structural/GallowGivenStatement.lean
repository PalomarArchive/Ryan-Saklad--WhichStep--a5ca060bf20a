module

public import WhichStep.Structural.GallowStatement

/-! # Gallow's theory if deviant values are given

`GradesDecide` in `GallowStatement.lean` chooses which values of the added variables are deviant.
This file states what added variables can do without this choice.

* `OnIsAlwaysDeviant`: all variables are yes/no variables, and "on" is more deviant than "off" for
  each of them, old or added. Then both verdicts can still occur. What counts is which variables are
  added.
* `ProductiveWithoutChoice`: for productive causes, one added variable is enough for a "yes",
  whatever counts as deviant.
* Other rules for the added variables can make a verdict final. `NoStaysAtRest` has a "no" that
  stays if all added variables are at rest. `YesStaysRemarkable` has a "yes" that stays if all added
  variables are remarkable. The switch `a` in the first description of the lamp is an example.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- **"On" is always the deviant value.** Let `M` be a model with finitely many yes/no variables.
Fix a context and a variable `y`. Then `M` has two refinements with finitely many variables, which
are all yes/no variables. Let "on" be more deviant than "off" for every variable, old or added.
* In the first refinement, every `x` before `y` is a cause of `y`. It is a productive cause if and
  only if `x` and `y` are on.
* In the second refinement, `x` is a cause of `y` if and only if `x` alone could have changed
  `y`. -/
def OnIsAlwaysDeviant : Prop :=
  ∀ (U ι : Type) (M : Model U ι (fun _ => Bool)) (u : U) (y : ι), (∃ l : List ι, ∀ i, i ∈ l) →
    ∃ (ν : Type) (N₁ N₂ : Model U (ι ⊕ ν) (fun _ => Bool)), (∃ l : List ν, ∀ a, a ∈ l) ∧
      Refines (W := fun _ => Bool) Sum.inl N₁ M ∧ Refines (W := fun _ => Bool) Sum.inl N₂ M ∧
      ∀ x, x ≠ y →
        (M.rank x < M.rank y → GallowCause N₁ onIsDeviant u (.inl x) (.inl y) ∧
          (GallowProductive N₁ onIsDeviant u (.inl x) (.inl y) ↔
            M.actual u x = true ∧ M.actual u y = true)) ∧
        (GallowCause N₂ onIsDeviant u (.inl x) (.inl y) ↔ CanChange M u (fun k => k = x) y)

/-- **Productive causes need no choice.** Let `b` be a value of `y` for every context. Every model
has a refinement with one more variable in which the following holds, whatever counts as deviant
for the old variables and for the added one. Let `x` be before `y`. Suppose that the actual value of
`x` is more deviant than some other value `v`, and that the actual value of `y` is more deviant than
`b`, which is another value. Then `x` is a productive cause of `y`. -/
def ProductiveWithoutChoice : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (y : ι) (b : U → V y),
    ∃ (V' : Unit → Type) (N : Model U (ι ⊕ Unit) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
      ∀ (u : U) (dev : Deviance (Sum.elim V V')) (x : ι) (v : V x), M.rank x < M.rank y →
        v ≠ M.actual u x → b u ≠ M.actual u y → dev (.inl x) (M.actual u x) v →
        dev (.inl y) (M.actual u y) (b u) → GallowProductive N dev u (.inl x) (.inl y)

/-- **A "no" that stays.** Suppose that at most one variable of `M` has an actual value that is more
deviant than another one of its values. For example, all variables can be "off", with "on" as the
deviant value. Let all added variables be at rest. Then in every refinement of `M` with finitely
many variables, `x` is a cause of `y` if and only if `x` alone could have changed `y`. -/
def NoStaysAtRest : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    (∃ l : List ι, ∀ i, i ∈ l) → x ≠ y →
    (∀ i j, (∃ v, dev i (M.actual u i) v) → (∃ v, dev j (M.actual u j) v) → i = j) →
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ a, a ∈ l) → Refines (Sum.inl (α := ι)) N M →
      (GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y) ↔
        CanChange M u (fun k => k = x) y)

/-- **A "yes" that stays.** Let the intervention `d` change `y`. Apart from `x`, it only holds
variables at their actual values. Suppose that every variable that changes has an actual value that
is more deviant than its new value. Let all added variables be remarkable. Then `x` is a cause of
`y` in every refinement with finitely many variables.

In the first description of the lamp, let "on" be more deviant than "off". Then this applies to
the switch `a`. -/
def YesStaysRemarkable : Prop :=
  (∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι)
    (d : Act V), (∃ l : List ι, ∀ i, i ∈ l) → x ≠ y →
    (∀ i, i ≠ x → d i = none ∨ d i = some (M.actual u i)) → M.solve u d y ≠ M.actual u y →
    (∀ i, M.solve u d i ≠ M.actual u i → dev i (M.actual u i) (M.solve u d i)) →
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ a, a ∈ l) → Refines (Sum.inl (α := ι)) N M →
      GallowCause N (withGrades dev (remarkable N u)) u (.inl x) (.inl y)) ∧
  ∀ (U ν : Type) (u : U) (V' : ν → Type)
    (N : Model U (LampFirst ⊕ ν) (Sum.elim (fun _ => Bool) V')), (∃ l : List ν, ∀ a, a ∈ l) →
    Refines (Sum.inl (α := LampFirst)) N (lampFirst (U := U)) →
    GallowCause N (withGrades onIsDeviant (remarkable N u)) u (.inl .a) (.inl .lit)

end WhichStep.Structural
