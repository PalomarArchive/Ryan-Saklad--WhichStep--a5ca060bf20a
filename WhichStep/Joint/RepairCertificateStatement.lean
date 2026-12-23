module

public import WhichStep.Joint.Statement

/-! # One verified repair with a certain continuation is a certificate

Change the tokens of some steps. If every other step is held at its recorded token or has only one
possible answer after the changed history, then one successful replay settles the matter for every
sampler and every refinement.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural

/-- **A repair with a certain continuation.** Let the recorded run have positive probability and
fail, and let the transcript `x` succeed. Suppose that at each step outside `D` the token of `x` is
the recorded one or has probability one after the history of `x`. Then under each definition, in
every refinement and almost surely on every sampler, some step of `D` belongs to a cause. If `D`
has only one member, this step is a cause on its own. -/
def RepairCertificate : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ (D : Finset (Fin T)) (x : Fin T → V),
    g (List.ofFn x) = true → (∀ i ∉ D, x i = s i ∨ K (before [] x i) (x i) = 1) →
    ∀ (v : Version) (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
        Sure K s (fun u => ∃ i ∈ D, v.Blames N u (.inl (some i)) (.inl none)) ∧
        ∀ i, D = {i} → Sure K s fun u => v.Cause N u (fun k => k = .inl (some i)) (.inl none)

end WhichStep.Joint
