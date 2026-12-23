module

public import WhichStep.Joint.EarlyLabelsGuess
public import WhichStep.Joint.EarlyPassStatement

/-! # Finite search for a joint schedule with bounded uncertain early histories -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open EarlySlots EarlyComponents PassGrid
open scoped Classical

/-- **Finite schedule search.** The minimum over guesses subject to the linear constraints
lies below every true schedule score. One true schedule for a product of admissible
posterior rows is within `2δ` of that minimum. The same penalty codes define the guesses
for every schedule. -/
def FiniteSearch : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ (P : CutTree V T), Observed K P.s →
    ∀ {m M N Q : ℕ} {τ δ : ℝ} {A : Group V T → Set (Grid m → ℝ)}
      {d : Group V T → (Fin M → Grid m) → ℝ},
      RoundedCharge A N d → 0 < m → 0 < M → 0 < N → 0 < Q → 0 < τ →
      let n := P.sites.card + 1
      let L := (Fintype.card (Grid m) ^ M * (N + 1) * n) ^ n
      2 * (n : ℝ) * L * τ ≤ δ → ((n : ℝ) + 1) * n * L * (1 / Q) ≤ δ →
      ∃ v, (∀ c ∈ EarlyPass.scores K P d, v ≤ c) ∧
        (∃ c ∈ EarlyPass.scores K P d, c ≤ v + 2 * δ) ∧
        ∃ pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1),
          (∀ i x l, d (some (i.val, x)) l = fee (encode P.tag pen i x l)) ∧
          IsLeast (guessScores K P d pen Q τ) v

end WhichStep.Joint.EarlyLabels
