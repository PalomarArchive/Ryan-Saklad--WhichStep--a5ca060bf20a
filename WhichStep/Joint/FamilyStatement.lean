module

public import WhichStep.Joint.CertaintyStatement

/-! # Prescribing a whole family of causes, including exclusions of mixed causes

An allowed request is an antichain of nonempty sets of steps. The antichain
itself can be empty. Under the original test it must consist of singletons.
Under the updated or original test, only a requested singleton can cover
a previously passing group. The modified test allows any requested member.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ}

abbrev Family (T : ℕ) := Finset (Fin T) → Prop

def ProperFamily (F : Family T) : Prop :=
  (∀ D, F D → D.Nonempty) ∧ ∀ C D, F C → F D → C ⊆ D → D ⊆ C

/-- A family specifies all causes with a step in them. The right hand side
rules out every cause that also has an added field in it. -/
def HasFamily {ν : Type} {W : ν → Type}
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (v : Version) (F : Family T) (u : List V → V) : Prop :=
  ∀ G, (∃ i : Fin T, G (.inl (some i))) →
    (v.Cause N u G (.inl none) ↔ ∃ D, F D ∧ G = old (group D))

def Eligible (v : Version) (F : Family T) : Prop :=
  v = .original → ∀ D, F D → ∃ i, D = {i}

def Covers (v : Version) (F : Family T) (C : Finset (Fin T)) : Prop :=
  ∃ D, F D ∧ D ⊆ C ∧ (v = .modified ∨ ∃ i, D = {i})

/-- The obstruction phrased entirely in terms of the original model. -/
def FamilyRule (v : Version) (g : List V → Bool) (F : Family T) (u : List V → V) : Prop :=
  Eligible v F ∧ ∀ C, Pass g C u → Covers v F C

/-- The obstruction as a condition on every successful transcript. -/
def FamilyEdits (v : Version) (s : Fin T → V) (g : List V → Bool)
    (F : Family T) (u : List V → V) : Prop :=
  Eligible v F ∧ ∀ x : Fin T → V, g (List.ofFn x) = true →
    ∃ D, F D ∧ (∀ i ∈ D, Edited s u x i) ∧ (v = .modified ∨ ∃ i, D = {i})

/-- One refinement attains the greatest event possible for a prescribed
family, even when the request depends on the whole response table. -/
def FamilyRange : Prop :=
  ∀ {V : Type} [Nontrivial V] {T : ℕ} (v : Version) (g : List V → Bool)
    (F : (List V → V) → Family T), (∀ u, ProperFamily (F u)) →
      (∀ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        ∀ u, HasFamily N v (F u) u → FamilyRule v g (F u) u) ∧
      ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        ∀ u, HasFamily N v (F u) u ↔ FamilyRule v g (F u) u

/-- A fixed request with a chosen probability quantifier. -/
def RealizesFamily (v : Version) (g : List V → Bool) (F : Family T)
    (Q : ((List V → V) → Prop) → Prop) : Prop :=
  ∃ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧ Q (HasFamily N v F)

/-- The successful-transcript test gives both positive occurrence and
attainment by a single refinement under every compatible sampler. -/
def FamilyTests : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ}
    {K : TokenKernel V}, IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (v : Version) (F : Family T), ProperFamily F →
      (RealizesFamily v g F (PossibleOnRun K s) ↔ ∃ u, Legal K s u ∧ FamilyEdits v s g F u) ∧
      (RealizesFamily v g F (Sure K s) ↔ ∀ u, Legal K s u → FamilyEdits v s g F u)

end WhichStep.Joint
