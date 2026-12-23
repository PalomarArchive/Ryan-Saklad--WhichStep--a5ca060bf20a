module

public import WhichStep.Joint.FrequencyHardStatement

/-! # Statements: the smallest probability of a pass has a short certificate

An agent has failed, and all its samplers with independent steps are allowed. How small can the
conditional probability be that a group passes? `FrequencyHard` says that this number can encode a
graph. Here are the statements that the number has a short certificate.

Given the run, the complete rows of the steps are independent, and the possible laws of one row form
a polytope (`PosteriorRow`). The probability of a table property is affine in the law of each row.
So its extremes occur at vertices. A vertex is a law with few atoms, and its weights are fractions
with short numerators and denominators (`IsShortLaw`).

* `FrequencyCertificate`: for every table property, both ends of its exact range are probabilities
  for independent rows with short laws.
* `BlameCertificate`: the same for the smallest probability that a given step is blamed, over all
  samplers with independent steps and all refinements.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability
open Structural
open scoped Finset Nat

open Classical in
/-- **A law that can be written down.** A row of step `r` has one answer for each of the `|V| ^ r`
histories of this length. So there are `|V| ^ (r + 1)` pairs of a history and an answer. The law `q`
of the row is short for the number `N` if it has these two properties.

* At most `1 + |V| ^ (r + 1)` rows have positive weight.
* All weights are fractions with one common denominator `Δ j`. Here `Δ` is at most the factorial of
  `1 + |V| ^ (r + 1)`, and `j` is at most `N`. The numerators are at most `Δ j`.

With `M = 1 + |V| ^ (r + 1)` the numerators and the denominator have at most
`M log₂ M + log₂ N + 1` binary digits, since `M ! ≤ M ^ M`. This is a polynomial in the size of the
table of step `r` and in the length of `N`. -/
structure IsShortLaw {V : Type} [Fintype V] {r : ℕ} (q : StepRow V r → ℝ) (N : ℕ) : Prop where
  atoms : #{z | q z ≠ 0} ≤ 1 + Fintype.card V ^ (r + 1)
  weights : ∃ Δ j : ℕ, 0 < Δ ∧ Δ ≤ (1 + Fintype.card V ^ (r + 1))! ∧ 0 < j ∧ j ≤ N ∧
    ∀ z, ∃ i ≤ Δ * j, q z = i / (Δ * j)

/-- **Both ends of the range have short certificates.** Take a finite alphabet, a kernel whose
probabilities are multiples of `1 / N`, a run of positive probability and any table property, for
example that a group passes. Given the run, its probabilities over all samplers with independent
steps form a closed interval. Each end of the interval is the probability for independent rows whose
laws are possible given the run and short for `N`.

To check such a certificate one adds up a product of `T` weights for every choice of one atom for
each step for which the property holds. There are at most `∏ r, (1 + |V| ^ (r + 1))` choices. If the
number `T` of steps is fixed, this is a polynomial in the number of tokens. The constraints
`PosteriorRow` show that the certificate is honest: by `RowLaws` some sampler with independent steps
has exactly these laws of its rows. -/
def FrequencyCertificate : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {N : ℕ}, (∀ h a, ∃ m : ℕ, K h a = m / N) →
  ∀ P : (List V → V) → Prop,
    ∃ lo hi : (r : Fin T) → StepRow V r → ℝ,
      (∀ r, PosteriorRow K s r (lo r) ∧ IsShortLaw (lo r) N) ∧
      (∀ r, PosteriorRow K s r (hi r) ∧ IsShortLaw (hi r) N) ∧
      attainable K s P = Set.Icc (rowMean lo P) (rowMean hi P)

/-- **The smallest probability of blame has a short certificate.** In the setting of
`FrequencyCertificate` let the alphabet have at least two tokens. For every grade and every step
there are short laws of the rows, possible given the run, such that the probability of a pass under
these laws is the smallest probability of a pass. It is also the smallest probability that the step
is blamed, over all samplers with independent steps and all refinements, for each of the three
definitions of a cause and for both ways to count. -/
def BlameCertificate : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
  ∀ {N : ℕ}, (∀ h a, ∃ m : ℕ, K h a = m / N) → ∀ (g : List V → Bool) (i : Fin T),
    ∃ lo : (r : Fin T) → StepRow V r → ℝ,
      (∀ r, PosteriorRow K s r (lo r) ∧ IsShortLaw (lo r) N) ∧
      IsLeast (attainable K s (Pass g {i})) (rowMean lo (Pass g {i})) ∧
      ∀ (v : Version) (member : Bool),
        IsLeast (stepChances K s g i v member) (rowMean lo (Pass g {i}))

end WhichStep.Joint
