module

public import WhichStep.Basic.BanInvariance

/-! # Statement: a method that agrees like Gumbel-max names the tokens

A method reads a law `p` and the noise and returns a value `f p ω` of any kind. Nobody says that
the value is a token, and nobody asks for exactness. `LabelsAreTokens` assumes only that for all
laws `p` and `q` the two values are equal with the probability with which two Gumbel-max samplers
on one noise agree. Then the values are names of tokens, and the named tokens are drawn by an exact
sampler with the joint law of Gumbel-max.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (clocks draw)
open Basic.BanInvariance (Exact GumbelResponseLaw)

universe u v

/-- **Arbitrary labels are tokens.** Let `f p ω` have values in any type, and for all laws `p` and
`q` on at least three tokens let `f p = f q` have the probability with which two Gumbel-max samplers
with one noise agree. Then almost surely the values at the point masses are different names, one for
each token. There is an exact sampler `S` such that for every law `p` the value `f p ω` is almost
surely the name of the token `S p ω`. The sampler has the joint law of Gumbel-max. -/
def LabelsAreTokens : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ} {W : Type v}
    {f : (Fin (n + 3) → ℝ) → Ω → W},
    (∀ p q, IsProbVec p → IsProbVec q → MeasurableSet {ω | f p ω = f q ω}) →
    (∀ p q, IsProbVec p → IsProbVec q →
      μ {ω | f p ω = f q ω} = clocks (Fin (n + 3)) {z | draw p z = draw q z}) →
    (∀ᵐ ω ∂μ, Function.Injective fun a => f (Pi.single a 1) ω) ∧
    ∃ S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3), (∀ p, Measurable (S p)) ∧ Exact μ S ∧
      (∀ p, IsProbVec p → ∀ᵐ ω ∂μ, f p ω = f (Pi.single (S p ω) 1) ω) ∧ GumbelResponseLaw μ S

end WhichStep.Replay
