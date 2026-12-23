module

public import WhichStep.Structural.GallowStatement

/-! # Chains of changes under remarkable additions -/

@[expose] public section

namespace WhichStep.Structural

/-- With one chosen variable set and any other holds at actual values, the second variable
changes. The two endpoints carry their resulting values. Every variable that changes takes a
less deviant value. -/
def RemarkableLink {U ι : Type} {V : ι → Type} (M : Model U ι V) (dev : Deviance V)
    (u : U) (p q : Sigma V) : Prop :=
  p.1 ≠ q.1 ∧ ∃ d : Act V, Budget M u (fun k => k = p.1) d ∧
    M.solve u d p.1 = p.2 ∧ M.solve u d q.1 = q.2 ∧ q.2 ≠ M.actual u q.1 ∧
    ∀ i, M.solve u d i ≠ M.actual u i → dev i (M.actual u i) (M.solve u d i)

/-- **Matching the output of each intervention to the input of the next.** A nonempty
chain suffices for a wide cause in every finite refinement with remarkable new variables. -/
def GallowRemarkableChain : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U)
    (p q : Sigma V), (∃ l : List ι, ∀ i, i ∈ l) →
    Relation.TransGen (RemarkableLink M dev u) p q →
    ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ i, i ∈ l) → Refines (Sum.inl (α := ι)) N M →
      GallowCause N (withGrades dev (remarkable N u)) u (.inl p.1) (.inl q.1)

/-- The original verdict stays fixed under all finite remarkable refinements exactly
when it is a yes. -/
def GallowRemarkableFinal {U ι : Type} {V : ι → Type} (M : Model U ι V)
    (dev : Deviance V) (u : U) (x y : ι) : Prop :=
    ((∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      (∃ l : List ν, ∀ i, i ∈ l) → Refines (Sum.inl (α := ι)) N M →
      (GallowCause N (withGrades dev (remarkable N u)) u (.inl x) (.inl y) ↔
        GallowCause M dev u x y)) ↔ GallowCause M dev u x y)

/-- **One mediator.** Suppose the only possible intermediate variable has its actual
value more deviant than all alternatives. With remarkable additions every original wide
yes persists. When both endpoints can vary and the candidate comes first, a yes is
always attainable, so precisely the original yes verdicts are final. -/
def GallowRemarkableMediator : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    M.rank x < M.rank y → (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
    (∃ l : List ι, ∀ i, i ∈ l) →
    (∀ i j, Between M u x y i → Between M u x y j → i = j) →
    (∀ i, Between M u x y i → ∀ v, v ≠ M.actual u i → dev i (M.actual u i) v) →
    GallowRemarkableFinal M dev u x y

/-- Directed paths with disjoint interiors, all of length at least two. Only arrows
between vertices on the paths matter. -/
def ParallelRoutes {U ι : Type} {V : ι → Type} (M : Model U ι V) (u : U) (x y : ι) : Prop :=
  let along := fun i => i = x ∨ i = y ∨ Between M u x y i
  ¬ Reads M u y x ∧ ∀ z, Between M u x y z → ∀ i j, along i → along j →
    (Reads M u z i → Reads M u z j → i = j) ∧
    (Reads M u i z → Reads M u j z → i = j)

/-- With parallel routes and remarkable intermediate variables every wide yes remains
a yes under all remarkable additions. A no can always change if both endpoints have an
alternative value and the candidate comes before the outcome. -/
def GallowRemarkableParallel : Prop :=
  ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U) (x y : ι),
    M.rank x < M.rank y → (∃ a, a ≠ M.actual u x) → (∃ b, b ≠ M.actual u y) →
    (∃ l : List ι, ∀ i, i ∈ l) → ParallelRoutes M u x y →
    (∀ i, Between M u x y i → ∀ v, v ≠ M.actual u i → dev i (M.actual u i) v) →
    GallowRemarkableFinal M dev u x y

end WhichStep.Structural
