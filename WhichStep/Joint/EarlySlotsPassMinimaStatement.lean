module

public import WhichStep.Joint.EarlyPassStatement

/-! # The intermediate minima for a frozen early history tree -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Sequence Basic.Probability
open EarlyDefaults EarlyComponents EarlyPass PassGrid
open scoped Classical

/-- **Joint approximation of the frozen pass minimum.** The minimum `p₀` over
posterior rows, the minimum `W` over early laws and independent feasible grid vectors,
and the minimum `W'` over early laws and fixed common schedules are all attained.
The mesh costs at most `2/m` once across all selected groups. Using fixed schedules
then costs at most `3δ/2`. The defaults need no probability budget until restoration. -/
def FrozenMinima : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∀ (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
      (I : Finset (Fin T)), (∀ i ∈ I, i < r) →
      let P := tree K s D r A d I
      let n := P.sites.card + 1
      ∀ {m M N : ℕ} {δ : ℝ}, 0 < m → 0 < M → 0 < N → 0 < δ →
        (n : ℝ) ^ 2 * Fintype.card (Grid m) ≤ δ ^ 2 * M → (n : ℝ) ≤ δ * N →
        let F := EarlyGrid.feasible K s r m P.group (EarlyProfiles.profile K s g D r u)
        ∀ fee : Group V T → (Fin M → Grid m) → ℝ, RoundedCharge F N fee →
        ∃ p₀ W W' : ℝ,
          IsLeast {c | ∃ q : (i : Fin T) → StepRow V i → ℝ,
            (∀ i, PosteriorRow K s i (q i)) ∧ eventMass (tensor q) (wins s g D A d I) = c} p₀ ∧
          IsLeast {c | ∃ q : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (q i)) ∧
            ∃ w, Admits F w ∧ vectorCost (tensor q) (EarlyGrid.cost m P.selected) w = c} W ∧
          IsLeast (scores K P fee) W' ∧
          p₀ ≤ W ∧ W ≤ p₀ + 2 / m ∧ W ≤ W' ∧ W' ≤ W + 3 * δ / 2

end WhichStep.Joint.EarlySlots
