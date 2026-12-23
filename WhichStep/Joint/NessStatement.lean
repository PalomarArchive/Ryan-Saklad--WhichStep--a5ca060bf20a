module

public import WhichStep.Joint.ListStatement
public import WhichStep.Structural.Ness

/-! # Lists of structural NESS causes of a failed run

A list of old steps has to fix the outcome and to be sufficient for each of
its own members. A response table is permitted to vary off the factual path.
Use positive support for possible realizations, and the whole support for
realizations guaranteed across all samplers.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability Structural

variable {V : Type} {T : ℕ} {ν : Type} {W : ν → Type}

/-- The list of old NESS causes of the outcome, allowing paths through new variables. -/
def NessList (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (S : Finset (Fin T)) (u : List V → V) : Prop :=
  ∀ i, Ness N u (.inl (some i)) (.inl none) ↔ i ∈ S

/-- A refinement gives exactly that list under the chosen quantifier on tables.
The finite reason hypothesis holds for every finite refinement. -/
def RealizesNess (g : List V → Bool) (S : Finset (Fin T))
    (Q : ((List V → V) → Prop) → Prop) : Prop :=
  ∃ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
    (∀ u, FiniteReasons N u) ∧ Q (NessList N S)

/-- All complete assignments agreeing with the listed steps must fail.
At every prefix of such an assignment immediately before a listed step, the
recorded answer must meet the row condition `Q`. No reachability filter applies
to these assignments, since the other steps can be forced arbitrarily. -/
def Protects (Q : List V → V → Prop) (s : Fin T → V) (g : List V → Bool)
    (S : Finset (Fin T)) : Prop :=
  ∀ x : Fin T → V, (∀ i ∈ S, x i = s i) →
    g (List.ofFn x) = false ∧ ∀ i ∈ S, Q (before [] x i) (s i)

/-- Exact list tests for structural NESS. At a factual prefix the recorded
answer is forced by conditioning, even if it had probability less than one. -/
def JointNessLists : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ S : Finset (Fin T),
    (RealizesNess g S (PossibleOnRun K s) ↔ Protects (Allowed K s) s g S) ∧
    (RealizesNess g S (Sure K s) ↔
      Protects (fun h a => ∀ b, Allowed K s h b → b = a) s g S)

end WhichStep.Joint
