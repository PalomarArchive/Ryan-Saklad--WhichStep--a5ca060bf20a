module

public import WhichStep.Replay.PairingOnLawsStatement

/-! # Statements: which lists of laws force the joint law of all answers

`PairingOnLawsStatement` is about the answers to two laws of a finite list. Here the question is
when all samplers that are exact and stable on the list give the same joint law to the answers to
all its laws. Every token has positive probability.

* `JointIsForcedIffMiddle`: for three tokens the joint law is forced exactly if the list contains
  the law in the middle between every two of its laws.
* `JointIsForcedIffStar`: for four or more tokens it is forced exactly if the list is a star. One
  law of the list is the centre, and every law of the list lowers the odds of at most one token of
  the centre.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsFullSupport IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

universe u

/-- The laws in `F` force the joint law of all answers: for any two samplers that are exact and
stable on `F`, and for every table `t` that gives each law a token, the probability that all laws
in `F` get the tokens of the table is the same. -/
def JointIsForced {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) : Prop :=
  ∀ {Ω Ω' : Type u} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {μ' : Measure Ω'}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure μ']
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} {S' : (Fin (n + 3) → ℝ) → Ω' → Fin (n + 3)},
    (∀ r, MeasurableFibres (S r)) → (∀ r, MeasurableFibres (S' r)) →
    IsCalibratedOn F μ S → IsCalibratedOn F μ' S' → IsStableOn F μ S → IsStableOn F μ' S' →
    ∀ t : (Fin (n + 3) → ℝ) → Fin (n + 3),
      μ {ω | ∀ r ∈ F, S r ω = t r} = μ' {ω | ∀ r ∈ F, S' r ω = t r}

/-- `F` contains the law in the middle between `p` and `q`. This is the condition of
`PairIsForcedIff`: for two tokens `i ≠ j` and a number `ρ`, the law `q` is `ρ * p` at all other
tokens, at least `ρ * p` at `i` and at most `ρ * p` at `j`, and `F` contains the law proportional
to the larger of `ρ * p` and `q`. -/
def HasMiddle {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) (p q : Fin (n + 3) → ℝ) : Prop :=
  ∃ (i j : Fin (n + 3)) (ρ : ℝ), i ≠ j ∧ (∀ a, a ≠ i → a ≠ j → q a = ρ * p a) ∧
    ρ * p i ≤ q i ∧ q j ≤ ρ * p j ∧
    (fun a => max (ρ * p a) (q a) / ∑ b, max (ρ * p b) (q b)) ∈ F

/-- The law `p` lowers the odds of at most one token of the law `c`: for a token `j` and a number
`ρ`, it is `ρ * c` at all tokens but `j`, and at most `ρ * c` at `j`. -/
def LowersOne {n : ℕ} (c p : Fin (n + 3) → ℝ) : Prop :=
  ∃ (j : Fin (n + 3)) (ρ : ℝ), (∀ a, a ≠ j → p a = ρ * c a) ∧ p j ≤ ρ * c j

/-- `F` is a star: it contains a law `c`, the centre, such that every law in `F` lowers the odds
of at most one token of `c`. -/
def IsStar {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) : Prop := ∃ c ∈ F, ∀ p ∈ F, LowersOne c p

/-- **Three tokens.** Let `F` be a finite list of laws on three tokens in which every token has
positive probability. The joint law of all answers is forced if and only if `F` contains the law
in the middle between every two of its laws. For two such laws there are always `i`, `j` and `ρ`
as in `HasMiddle`: the ratio `q a / p a` is largest at `i`, smallest at `j`, and equal to `ρ` at
the third token. -/
def JointIsForcedIffMiddle : Prop :=
  ∀ {F : Set (Fin 3 → ℝ)}, F.Finite → (∀ r ∈ F, IsProbVec r ∧ IsFullSupport r) →
    (JointIsForced.{u} F ↔ ∀ p ∈ F, ∀ q ∈ F, HasMiddle F p q)

/-- **Four or more tokens.** Let `F` be a nonempty finite list of laws on at least four tokens in
which every token has positive probability. The joint law of all answers is forced if and only if
`F` is a star. -/
def JointIsForcedIffStar : Prop :=
  ∀ {n : ℕ} {F : Set (Fin (n + 4) → ℝ)}, F.Finite → F.Nonempty →
    (∀ r ∈ F, IsProbVec r ∧ IsFullSupport r) → (JointIsForced.{u} F ↔ IsStar F)

end WhichStep.Replay
