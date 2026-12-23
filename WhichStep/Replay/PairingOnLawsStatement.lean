module

public import WhichStep.Basic.BanInvariance

/-! # Statements: which lists of laws force one pairing

`WhichPairingStatement` is about samplers that serve every next-token law. A sampler that is
stable for all laws has the joint law of Gumbel-max. Here a sampler has to be exact and stable
only for the laws in a finite list, and every token has positive probability.

* `PairIsForcedIff`: the answers to two laws `p` and `q` of the list are paired in one way only if
  the ratios `q a / p a` agree for all tokens but two, one with a larger and one with a smaller
  ratio, and if the list contains the law in the middle, which is proportional to the larger of
  `p` and `q` once these are scaled to agree on the common tokens. This condition is also
  sufficient.
* `OnlyGumbel`: a pair of exact samplers that agree on every two laws at least as often as
  Gumbel-max does is one sampler with the joint law of Gumbel-max.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres clocks draw)
open Basic.BanInvariance (Exact GumbelResponseLaw)

universe u

/-- Stability asked only of the laws in `F`: when one law of `F` is replaced by another, the token
changes from `i` to `j ≠ i` with probability zero unless the odds of `j` against `i` rise. -/
def IsStableOn {Ω : Type u} [MeasurableSpace Ω] {n : ℕ} (F : Set (Fin (n + 3) → ℝ))
    (μ : Measure Ω) (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) : Prop :=
  ∀ p ∈ F, ∀ q ∈ F, ∀ i j, i ≠ j → q j * p i ≤ q i * p j → μ {ω | S p ω = i ∧ S q ω = j} = 0

/-- The laws in `F` force the pairing of `p` and `q`: any two samplers that are exact and stable
on `F` give the same joint law to their answers to `p` and `q`. -/
def PairIsForced {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) (p q : Fin (n + 3) → ℝ) : Prop :=
  ∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)},
    (∀ r, MeasurableFibres (S r)) → (∀ r, MeasurableFibres (S' r)) →
    IsCalibratedOn F μ S → IsCalibratedOn F μ' S' → IsStableOn F μ S → IsStableOn F μ' S' →
    ∀ i j, μ {ω | S p ω = i ∧ S q ω = j} = μ' {ω | S' p ω = i ∧ S' q ω = j}

/-- **When a finite list forces a pairing.** Let `F` be a finite list of laws on at least three
tokens in which every token has positive probability, and let `p` and `q` be in `F`. The pairing
of `p` and `q` is forced if and only if, for two tokens `i ≠ j` and a number `ρ`, the law `q` is
`ρ * p` at all other tokens, at least `ρ * p` at `i` and at most `ρ * p` at `j`, and `F` contains
the law proportional to the larger of `ρ * p` and `q`. -/
def PairIsForcedIff : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 3) → ℝ)}, F.Finite → (∀ r ∈ F, IsProbVec r ∧ ∀ a, 0 < r a) →
    ∀ p ∈ F, ∀ q ∈ F,
      (PairIsForced.{u} F p q ↔ ∃ (i j : Fin (n + 3)) (ρ : ℝ), i ≠ j ∧
        (∀ a, a ≠ i → a ≠ j → q a = ρ * p a) ∧ ρ * p i ≤ q i ∧ q j ≤ ρ * p j ∧
        (fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)) ∈ F)

/-- **No sampler is better than Gumbel-max.** Two parties read the same noise and draw a token
from the laws `p` and `q`, each with an exact sampler. If for every two laws they agree at least
as often as they would with Gumbel-max, then the two samplers are equal almost surely for each
law, and they have the joint law of Gumbel-max. -/
def OnlyGumbel : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {S S' : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, (∀ p, Measurable (S p)) →
    (∀ p, Measurable (S' p)) → Exact μ S → Exact μ S' →
    (∀ p q, IsProbVec p → IsProbVec q →
      clocks (Fin (n + 3)) {z | draw p z = draw q z} ≤ μ {ω | S p ω = S' q ω}) →
    GumbelResponseLaw μ S ∧ ∀ p, IsProbVec p → S p =ᵐ[μ] S' p

end WhichStep.Replay
