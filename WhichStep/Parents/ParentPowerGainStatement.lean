module

public import WhichStep.Parents.ParentExplorationStatement

/-! # Gain from exploring a unit, measured with any exponent -/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability

universe u v w

/-- **Gain with any exponent.** Fix a table `f` of answers and a second setting `y`. Draw the first
setting `x` uniformly. If the answers at `x` and `y` differ, the search explores the unit at `x`
and finds the inputs `found x u`, where `u` is its random seed. Suppose that it then finds at least
one input and misses at most `η` sensitive directions of `x` on average.

Let `ℓ` be the number of inputs found and let `p a` be the probability of the answer `a` at a
uniform setting. For every exponent `t ≥ 0` the expected value of `2^(t ℓ) - 1`, counted only when
the answers differ, is at least

`(1 - 2^(-t)) 2^(-t η) ∑ p(a)^(1-t)`,

where the sum runs over all attained answers other than `f y`. -/
def PowerGain : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] {U : Type w} [Fintype U]
    (f : (I → Bool) → Y) (y : I → Bool) (found : (I → Bool) → U → Finset I) {w : U → ℝ}
    {η t : ℝ}, IsProbVec w → 0 ≤ t →
    (∀ x, f x ≠ f y → ∀ u, (found x u).Nonempty) →
    (∀ x, f x ≠ f y → (∑ u, w u * (#(sensitive f x \ found x u) : ℝ)) ≤ η) →
    (1 - (2 : ℝ) ^ (-t)) * 2 ^ (-(t * η)) *
        ∑ a ∈ (univ.image f).erase (f y), pushMass f (uniformVec (I → Bool)) a ^ (1 - t) ≤
      ∑ x with f x ≠ f y, uniformVec (I → Bool) x *
        ∑ u, w u * ((2 : ℝ) ^ (t * #(found x u)) - 1)

end WhichStep.Parents
