module

public import WhichStep.Joint.ListStatement

/-! # Certain groups and the test by editing the recorded transcript

The group need not be minimal. Blame means belonging to some minimal
cause, even if that cause also contains a variable added by the refinement.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Sequence Basic.Probability

variable {V : Type} {T : ℕ}

/-- At least one member of D occurs in a cause at this table under every refinement. -/
def HitsEveryList (v : Version) (g : List V → Bool) (D : Finset (Fin T)) (u : List V → V) : Prop :=
  ∀ (ν : Type) (W : ν → Type)
    (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
      ∃ i ∈ D, v.Blames N u (.inl (some i)) (.inl none)

/-- The statement that some member is blamed is certain under any HP
version exactly for a forced group. Otherwise the whole complement, and
only that complement, can be named simultaneously by all versions. -/
def CertainGroup : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ (D : Finset (Fin T)) (v : Version),
    (Sure K s (HitsEveryList v g D) ↔ Force K s g D T [] D.card) ∧
    (RealizesList g Dᶜ (PossibleOnRun K s) ↔ ¬ Force K s g D T [] D.card)

/-- Each recorded token remains possible at every prefix of its length. -/
def RecordedPossible (K : TokenKernel V) (s : Fin T → V) : Prop :=
  ∀ (i : Fin T) (h : List V), h.length = i.val → 0 < K h (s i)

/-- All natural responses at every relevant depth reproduce the record. -/
def Repeats (s : Fin T → V) (u : List V → V) : Prop :=
  ∀ (i : Fin T) (h : List V), h.length = i.val → u h = s i

/-- A token is edited when neither a hold nor a natural continuation produces it. -/
def Edited (s : Fin T → V) (u : List V → V) (x : Fin T → V) (i : Fin T) : Prop :=
  x i ≠ s i ∧ x i ≠ u (before [] x i)

/-- Positions where the target differs from the recording. -/
noncomputable def differences (s x : Fin T → V) : Finset (Fin T) := by
  classical
  exact Finset.univ.filter fun i => x i ≠ s i

/-- A successful transcript differing from the record only in D, and there at
most k times. Every other token stays fixed, independently of the table. -/
def AcceptedEdit (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T)) (k : ℕ) : Prop :=
  ∃ x, g (List.ofFn x) = true ∧ differences s x ⊆ D ∧ (differences s x).card ≤ k

/-- An accepted edit always forces a successful repair. The converse requires
only support for the recorded token, including at changed histories. A single
repeating table then serves all groups and budgets. -/
def EditTest : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    (∀ D k, AcceptedEdit s g D k → Force K s g D T [] k) ∧
    (RecordedPossible K s →
      ∃ u, Legal K s u ∧ Repeats s u ∧ ∀ D k,
        (Force K s g D T [] k ↔ AcceptedEdit s g D k) ∧
        (Within g D k u ↔ AcceptedEdit s g D k))

end WhichStep.Joint
