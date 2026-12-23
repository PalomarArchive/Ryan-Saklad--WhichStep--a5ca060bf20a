module

public import WhichStep.Basic.Coupling

/-! # Statement: which pairing of reruns

One sampler serves every next-token law: it is a function `S p ω` of a law `p` on `n + 3` tokens
and a noise `ω`, and it is exact when `S p` has the law `p` for every `p`. The choice of `S`
decides how the answers to different laws are paired. `WhichPairing` relates four properties that
one could ask of the pairing.

* `BanInvariant`: removing tokens that were not chosen changes nothing.
* `Stable`: the token does not change from `i` to `j` unless the odds of `j` against `i` rise.
* `HasOrderProperty`: moving mass upward in the order of the tokens never lowers the token.
* `IsPairwiseMaximalOn`: any two answers agree as often as their laws allow.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (inverseCDF uniformRank)
open Basic.Coupling (IsPairwiseMaximalOn)
open Basic.BanInvariance (BanInvariant Exact GumbelResponseLaw Stable)

universe u

/-- For the order of the tokens, moving mass upward never lowers the token. -/
def HasOrderProperty {Ω : Type u} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (S : (Fin n → ℝ) → Ω → Fin n) : Prop :=
  ∀ p q, IsProbVec p → IsProbVec q →
    (∀ k, ∑ i with k ≤ i, p i ≤ ∑ i with k ≤ i, q i) → ∀ᵐ ω ∂μ, S p ω ≤ S q ω

/-- **Which pairing.** Let `S` be an exact sampler on at least three tokens.

* Removal, stability, and having the joint law of Gumbel-max for every finite list of laws are
  equivalent.
* `S` has the order property exactly when it is the inverse CDF of one uniform number, almost
  surely for each law.
* `S` does not have maximal agreement, and it does not have both stability and the order
  property. -/
def WhichPairing : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, (∀ p, Measurable (S p)) → Exact μ S →
    ((BanInvariant μ S ↔ Stable μ S) ∧ (Stable μ S ↔ GumbelResponseLaw μ S)) ∧
    (HasOrderProperty μ S ↔ ∃ W : Ω → ℝ, Measurable W ∧ μ.map W = uniformRank ∧
      ∀ p, IsProbVec p → ∀ᵐ ω ∂μ, S p ω = inverseCDF p (W ω)) ∧
    ¬ IsPairwiseMaximalOn {p | IsProbVec p} μ S ∧
    ¬ (Stable μ S ∧ HasOrderProperty μ S)

end WhichStep.Replay
