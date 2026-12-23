module

public import WhichStep.Joint.RowLawStatement

/-! # A linear program for costs bounded by a finite set of envelopes

An envelope `e` specifies a set of permitted answers at each history. The program keeps the
probability of the envelope and the joint probability of the envelope and each single answer.
It has no variable indexed by a whole table of answers.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

/-- The variables are `w e`, the mass of envelope `e`, and `x e h b`, the mass of answering `b`
at history `h` with that envelope. They obey the posterior caps and pin the factual answer. -/
structure EnvelopeLP {V E : Type} [Fintype V] [Fintype E] {T : ℕ}
    (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (fits : (Fin r → V) → V → E → Prop) (w : E → ℝ)
    (x : E → (Fin r → V) → V → ℝ) : Prop where
  law : IsProbVec w
  nonneg : ∀ e h b, 0 ≤ x e h b
  total : ∀ e h, ∑ b, x e h b = w e
  recorded : ∀ e b, b ≠ s r → x e (past s r) b = 0
  cap : ∀ h b, K (before [] s r) (s r) * ∑ e, x e h b ≤ K (List.ofFn h) b
  cover : ∀ e h b, ¬ fits h b e → x e h b = 0

open Classical in
/-- **Optimal envelope cost.** Every row has a least-cost covering envelope `mark z`. The
LP minimum is attained and equals the minimum mean cost of that envelope over posterior row
laws. If envelope rounding overestimates each row value by at most `ε`, the LP optimum is at
most `ε` above the true optimum. Every optimal LP solution gives a feasible row of at most the
LP cost. -/
def PassEnvelope : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] {T : ℕ}
    {K : TokenKernel V} {s : Fin T → V} {r : Fin T},
    (∃ q, PosteriorRow K s r q) →
    ∀ (fits : (Fin r → V) → V → E → Prop) (area : E → ℝ)
      (mark : StepRow V r → E) (value : StepRow V r → ℝ) (ε : ℝ),
    (∀ z h, fits h (z h) (mark z)) →
    (∀ z e, (∀ h, fits h (z h) e) → area (mark z) ≤ area e) →
    (∀ z, value z ≤ area (mark z)) → (∀ z, area (mark z) ≤ value z + ε) →
    ∃ L U : ℝ,
      IsLeast {c | ∃ q, PosteriorRow K s r q ∧ ∑ z, q z * value z = c} L ∧
      IsLeast {c | ∃ q, PosteriorRow K s r q ∧ ∑ z, q z * area (mark z) = c} U ∧
      IsLeast {c | ∃ w x, EnvelopeLP K s r fits w x ∧ ∑ e, w e * area e = c} U ∧
      L ≤ U ∧ U ≤ L + ε

end WhichStep.Joint
