module

public import WhichStep.Structural.GallowStatement
public import WhichStep.Structural.Normality

/-! # Gallow's test when added variables are at rest

The test uses only old variables and their intervention table. Ranks need not be preserved
by a refinement, so any recursive presentation of the same table is allowed.
-/

@[expose] public section

namespace WhichStep.Structural

/-- A state changes the outcome. Except for the candidate, each variable violating its
equation takes a less deviant value, and some earlier variable changes to a less deviant value.
The earlier variable may be the candidate. The comparison uses the actual state at `u`. -/
def RestWitness {U ι : Type} {V : ι → Type} (M : Model U ι V) (dev : Deviance V)
    (u : U) (x y : ι) : Prop :=
  ∃ (P : Model U ι V) (s : (i : ι) → V i), (∀ a d, P.solve a d = M.solve a d) ∧
    s y ≠ M.actual u y ∧ ∀ i, i ≠ x → ¬ Obeys P u s i →
      dev i (M.actual u i) (s i) ∧
      ∃ j, P.rank j < P.rank i ∧ s j ≠ M.actual u j ∧ dev j (M.actual u j) (s j)

/-- **Which verdicts can occur with the added variables at rest?** A yes is possible exactly
when the old variables admit a witness. A no is possible exactly when changing the candidate
alone cannot change the outcome. These are the wide verdicts of Gallow (2021). -/
def GallowAtRestCriterion : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    (∃ l : List ι, ∀ i, i ∈ l) → x ≠ y →
    ((∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ i, i ∈ l) ∧ Refines (Sum.inl (α := ι)) N M ∧
      GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y)) ↔
      RestWitness M dev u x y) ∧
    ((∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ i, i ∈ l) ∧ Refines (Sum.inl (α := ι)) N M ∧
      ¬ GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y)) ↔
      ¬ CanChange M u (fun k => k = x) y)

/-- A verdict agrees with the original in every finite refinement with the added variables
at rest exactly if the candidate alone could change the outcome, or there is no witness. -/
def GallowAtRestFinal : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    (∃ l : List ι, ∀ i, i ∈ l) → x ≠ y →
    ((∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ i, i ∈ l) → Refines (Sum.inl (α := ι)) N M →
      (GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y) ↔
        GallowCause M dev u x y)) ↔
      CanChange M u (fun k => k = x) y ∨ ¬ RestWitness M dev u x y)

end WhichStep.Structural
