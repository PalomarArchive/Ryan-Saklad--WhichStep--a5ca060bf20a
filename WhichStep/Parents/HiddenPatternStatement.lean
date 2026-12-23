module

public import WhichStep.Basic.Sequence

/-! # A lower bound for discovery by adaptive experiments

The query type can include a unit identifier as well as a setting. Each experiment has an
activity flag, possibly identical to those of other queries on its unit. The hidden pattern is
uniform independently of the full schedule of flags. A response is positive only when both
the flag and the pattern match.
-/

@[expose] public section

namespace WhichStep.Parents

open Basic.Probability Basic.Sequence

universe u v w z

/-- The response when the mechanism activates at one hidden bit pattern. -/
def patternAnswer {I : Type u} [Fintype I] [DecidableEq I] {Q : Type v}
    (read : Q → I → Bool) (active : Q → Bool) (c : I → Bool) (q : Q) : Bool :=
  active q && decide (read q = c)

/-- The probability of a different answer from an adaptive decision tree on the alternative
and null mechanisms is at most `T γ / 2^r`. Only the depth on the all-zero transcript matters.
No independence between different activity flags is assumed. -/
def HiddenPatternBound : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {Q : Type v} {O : Type w} [DecidableEq O]
    {A : Type z} [Fintype A] (tree : QueryTree Q Bool O) (read : Q → I → Bool)
    (active : A → Q → Bool) {w : A → ℝ} {γ : ℝ}, IsProbVec w →
    (∀ q, (∑ a, if active a q then w a else 0) ≤ γ) →
    (∑ a, w a * ∑ c : I → Bool, if
        tree.run (patternAnswer read (active a) c) ≠ tree.run (fun _ => false)
        then uniformVec (I → Bool) c else 0) ≤
      tree.depth (fun _ => false) * γ / 2 ^ Fintype.card I

end WhichStep.Parents
