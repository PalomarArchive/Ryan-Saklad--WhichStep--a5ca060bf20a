module

public import WhichStep.Joint.Statement

/-! # Continuing a set of histories through a stretch of steps

The set of histories reachable at depth `u` allows all supported natural answers,
whether or not they can be realized together. On a stretch without a variable step,
every legal table realizes this entire set.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence

open Classical in
/-- Extend one of the starts in `B` to length `u`. On an editable step all tokens are
available. On every other step use the recorded token or a possible natural answer.
Only the steps between the two depths are tested. -/
noncomputable def propagate {V : Type} [Fintype V] {T n : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (D : Finset (Fin T)) (u : ℕ) (B : Finset (Fin n → V)) :
    Finset (Fin u → V) :=
  Finset.univ.filter fun y => n ≤ u ∧
    (∃ x ∈ B, ∀ (i : Fin n) (hi : i.val < u), y ⟨i, hi⟩ = x i) ∧
    ∀ (i : Fin T), n ≤ i.val → ∀ hi : i.val < u,
      i ∈ D ∨ y ⟨i, hi⟩ = s i ∨ Allowed K s ((List.ofFn y).take i) (y ⟨i, hi⟩)

end WhichStep.Joint
