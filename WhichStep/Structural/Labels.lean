module

public import WhichStep.Structural.Names

/-! # Theories with labels on the values

Some theories of causation use a label on each value of a variable, such as normal or deviant.
The labels are not part of the model. A `LabelTheory` gives a verdict on every group and outcome in
a model whose values have labels.

Fix the labels of all variables in advance. Then such a theory is a rule that may look at names
(`LabelTheory.fix`), and the results of `Names.lean` apply to it for every choice of labels. If the
theory is stable with these labels and spares bystanders, then it blames a single variable only if
the but-for test does (`LabelTheory.no_blame`). If it is stable and plain, then it is the but-for
test (`LabelTheory.unique`).
-/

@[expose] public section

namespace WhichStep.Structural

section

variable {U κ L β : Type}

/-- A **theory with labels**. It gives a verdict on every group of variables and every outcome
variable, in every context and in every model in which each value of each variable has a label. -/
abbrev LabelTheory (U L β : Type) :=
  (ι : Type) → (V : ι → Type) → Model U ι V → ((i : ι) → V i → L) → U → (ι → Prop) → ι → β

/-- **Fix the labels of all variables in advance**: `label k A a` is the label of the value `a` of
the variable with the name `k`, if the values of this variable are the elements of `A`. Then the
theory is a rule that may look at names. -/
def LabelTheory.fix (T : LabelTheory U L β) (label : κ → (A : Type) → A → L) : NamedRule U κ β :=
  fun S W N u C y => T {k // S k} W N (fun k => label k.val (W k)) u C y

variable {S : κ → Prop} {W : {k // S k} → Type}

/-- **No blame without but-for, with labels.** Fix the labels of all variables. If the theory is
stable with these labels and gives bystanders the verdict `zero`, then it gives `zero` to every
variable that could not have changed the outcome on its own. -/
theorem LabelTheory.no_blame {zero : β} (T : LabelTheory U L β)
    (label : κ → (A : Type) → A → L) (st : (T.fix label).Stable)
    (sp : (T.fix label).SparesBystanders zero) (N : Model U {k // S k} W) (u : U)
    {x y : {k // S k}} (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    T {k // S k} W N (fun k => label k.val (W k)) u (fun k => k = x) y = zero :=
  (T.fix label).no_blame st sp N u ne cannot

/-- **Uniqueness, with labels.** Fix the labels of all variables. If the theory is stable and plain
with these labels, then it is the but-for test, and the labels make no difference. -/
theorem LabelTheory.unique (T : LabelTheory U L Prop) (label : κ → (A : Type) → A → L)
    (st : (T.fix label).Stable) (pl : (T.fix label).Plain) (N : Model U {k // S k} W) (u : U)
    (C : {k // S k} → Prop) (y : {k // S k}) (hy : ¬ C y) :
    T {k // S k} W N (fun k => label k.val (W k)) u C y ↔ CanChange N u C y :=
  (T.fix label).unique st pl N u C y hy

end

end WhichStep.Structural
