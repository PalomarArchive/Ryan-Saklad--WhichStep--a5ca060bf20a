module

public import WhichStep.Basic.Probability

/-! # Gain from exploring a unit on which two settings disagree -/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v w

/-- The unknown directions revealed by single-bit flips at the first endpoint. -/
def sensitive {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]
    (f : (I → Bool) → Y) (x : I → Bool) : Finset I :=
  univ.filter fun i => f (Function.update x i (!x i)) ≠ f x

/-- At a disagreement suppose the procedure certifies at least one input and misses at
most `η` sensitive directions on average. Sum the expected gain over the first endpoint
for **any fixed** second endpoint. Dividing by the size of the cube gives the one-trial
bound for a uniform first endpoint. -/
def SameUnitGain : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]
    {U : Type w} [Fintype U] (f : (I → Bool) → Y) (y : I → Bool)
    (found : (I → Bool) → U → Finset I) {w : U → ℝ} {η : ℝ},
    IsProbVec w → η ≤ 1 →
    (∀ x, f x ≠ f y → ∀ u, (found x u).Nonempty) →
    (∀ x, f x ≠ f y → (∑ u, w u * (#(sensitive f x \ found x u) : ℝ)) ≤ η) →
    (2 - η) * ((#(univ.image f) - 1 : ℕ) : ℝ) * 2 ^ Fintype.card I ≤
      4 * ∑ x with f x ≠ f y, ∑ u, w u * ((2 : ℝ) ^ #(found x u) - 1)

end WhichStep.Parents
