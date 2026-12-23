module

public import WhichStep.Joint.HonestStatement
public import WhichStep.Joint.ListStatement

/-! # When can a group belong to a minimal cause with a transcript-only grader?

On the successful branch we may keep settings of added variables fixed,
including holds, and read the resulting responses to all old prefixes.
The resulting table is supported. A switch away from the recorded path
is possible if some of these added variables are members of the cause.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- The answer at every history has positive probability. Unlike `Legal`
this definition does not require replaying the record. -/
def SupportedTable (K : TokenKernel V) (T : ℕ) (w : List V → V) : Prop :=
  ∀ h : List V, h.length < T → 0 < K h (w h)

/-- Grade a path using the recorded values for holds, even when `w` would
give a different unedited run. -/
def PathAt (s : Fin T → V) (g : List V → Bool) (w : List V → V)
    (D : Finset (Fin T)) : Prop :=
  ∃ x : Fin T → V, g (List.ofFn x) = true ∧
    ∀ i, i ∈ D ∨ x i = s i ∨ x i = w (before [] x i)

/-- A smallest-by-inclusion set of editable positions at this table. -/
def MinimalAt (s : Fin T → V) (g : List V → Bool) (w : List V → V)
    (D : Finset (Fin T)) : Prop :=
  PathAt s g w D ∧ ∀ E ⊆ D, PathAt s g w E → D ⊆ E

/-- The cause has old part `D`, and includes added variables exactly when
`mixed` is true. -/
def Projects (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (D : Finset (Fin T)) (mixed : Bool) (u : List V → V) : Prop :=
  ∃ C, Version.modified.Cause N u C (.inl none) ∧
    (∀ i, C (.inl (some i)) ↔ i ∈ D) ∧ ((∃ k, C (.inr k)) ↔ mixed = true)

/-- The criterion only involves tables in the original signature. -/
def ProjectionTest [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) : Bool → Prop
  | false => ∃ u, Legal K s u ∧ MinimalAt s g u D
  | true => ¬ Force K s g D T [] D.card ∧
      ∃ w, SupportedTable K T w ∧ MinimalAt s g w D

/-- Quantification over all honest refinements is exact, and any positive
number of added bits suffices. In the mixed case every bit of the constructed
refinement belongs to the exhibited minimal cause. -/
def HonestGroups : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ}
    {K : TokenKernel V}, IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ D : Finset (Fin T), D.Nonempty → ∀ mixed : Bool,
    ((∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
        PossibleOnRun K s (Projects N D mixed)) ↔ ProjectionTest K s g D mixed) ∧
    (ProjectionTest K s g D mixed → ∀ m : ℕ,
      ∃ N : Model (List V → V) (Option (Fin T) ⊕ Fin (m+1)) (Sum.elim (Value V) (fun _ => Bool)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Honest K g N ∧
        PossibleOnRun K s (fun u => Version.modified.Cause N u
          (Sum.elim (group D) (fun _ => mixed = true)) (.inl none)))

end WhichStep.Joint
