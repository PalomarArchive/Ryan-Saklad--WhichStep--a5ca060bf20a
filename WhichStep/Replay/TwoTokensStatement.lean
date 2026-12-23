module

public import WhichStep.Basic.BanInvariance

/-! # Statement: with two tokens all stable samplers are the same

`WhichPairing` is about at least three tokens. There an exact sampler cannot be stable and have the
order property at once. With two tokens it can, and there is nothing to choose.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (clocks draw inverseCDF uniformRank)
open Basic.BanInvariance (Exact)

universe u

/-- **Two tokens.** Let `S` be an exact sampler on two tokens. Let it be stable: the token does not
change from `i` to `j ≠ i` unless the odds of `j` against `i` rise. Then for one uniform number `W`,
which is a function of the noise, the token `S p` is almost surely the inverse CDF of `p` at `W`,
for every law `p`. So the answers to every finite list of laws have the joint law of the inverse
CDF, and this is also the joint law of Gumbel-max. -/
def TwoTokens : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {S : (Fin 2 → ℝ) → Ω → Fin 2}, (∀ p, Measurable (S p)) → Exact μ S →
    (∀ p q, IsProbVec p → IsProbVec q → ∀ i j, i ≠ j → q j * p i ≤ q i * p j →
      μ {ω | S p ω = i ∧ S q ω = j} = 0) →
    (∃ W : Ω → ℝ, Measurable W ∧ μ.map W = uniformRank ∧
      ∀ p, IsProbVec p → ∀ᵐ ω ∂μ, S p ω = inverseCDF p (W ω)) ∧
    ∀ (r : ℕ) (p : Fin r → Fin 2 → ℝ), (∀ k, IsProbVec (p k)) → ∀ a : Fin r → Fin 2,
      μ {ω | ∀ k, S (p k) ω = a k} = uniformRank {w | ∀ k, inverseCDF (p k) w = a k} ∧
      μ {ω | ∀ k, S (p k) ω = a k} = clocks (Fin 2) {z | ∀ k, draw (p k) z = a k}

end WhichStep.Replay
