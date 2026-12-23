module

public import WhichStep.Joint.EarlyProfilesCostStatement

/-! # Comparing the profile optimum with the attainable pass optimum -/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open Basic.Sequence Basic.Probability
open EarlyDefaults

/-- All row tables whose answers lie in the recorded conditional support at every history. -/
def legalTables {V : Type} {T : ℕ} (K : TokenKernel V) (s : Fin T → V) :
    Set ((i : Fin T) → StepRow V i) :=
  {z | ∀ i h, Allowed K s (List.ofFn h) (z i h)}

open Classical in
/-- Minimizing masked profile costs gives the exact attainable minimum when no early rows
are forced. If we force nearly certain answers, the error is at most the sum of the
exception budgets over depths. Every profile solution gives an attainable upper bound
after adding that same budget. -/
def ProfilePass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∀ (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
      (I : Finset (Fin T)) (δ : Fin T → ℝ), (∀ i ∈ I, i < r) →
      (∀ i ∈ I, δ i ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s i (A i) (d i) (δ i)) →
      let P := attainable K s (Pass g D)
      let C := {c | ∃ q : (i : Fin T) → StepRow V i → ℝ,
        (∀ i, PosteriorRow K s i (q i)) ∧ cost K s g D r u A d I q = c}
      (∃ p c, IsLeast P p ∧ IsLeast C c ∧ |p - c| ≤ ∑ i ∈ I, δ i) ∧
      (∀ c ∈ C, ∃ p ∈ P, p ≤ c + ∑ i ∈ I, δ i)

end WhichStep.Joint.EarlyProfiles
