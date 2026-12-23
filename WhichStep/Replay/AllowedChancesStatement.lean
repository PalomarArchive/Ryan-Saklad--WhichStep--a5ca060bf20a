module

public import WhichStep.Replay.PairingOnLawsStatement

/-! # Statement: the finite program behind two answers

A finite list of laws need not force the joint law of two answers. `allowedChances` collects the
probabilities of two given answers over all samplers that are exact and stable on the list.
`AllowedChancesAreAProgram` says that this set is computed by a finite linear program. Its unknowns
are the probabilities of the tables that give one answer to each law of the list.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres)

/-- The probabilities of the answer `a` to `p` and `b` to `q` on one noise, over all samplers that
are exact and stable on the laws in `F`. -/
def allowedChances {n : ℕ} (F : Set (Fin (n + 3) → ℝ)) (p q : Fin (n + 3) → ℝ) (a b : Fin (n + 3)) :
    Set ℝ :=
  {x | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
    (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)), IsProbabilityMeasure μ ∧
      (∀ r, MeasurableFibres (S r)) ∧ IsCalibratedOn F μ S ∧ IsStableOn F μ S ∧
      μ.real {ω | S p ω = a ∧ S q ω = b} = x}

/-- The table `t` gives the answer `t k` to the law `law k`. It is stable on the list if two
different answers occur only where the odds of the second token against the first rise. -/
def StableOnList {m n : ℕ} (law : Fin m → Fin (n + 3) → ℝ) (t : Fin m → Fin (n + 3)) : Prop :=
  ∀ k l, t k ≠ t l → law l (t k) * law k (t l) < law l (t l) * law k (t k)

/-- Weights `v` on tables of answers that solve the constraints of the program: they add up to one,
only stable tables have positive weight, and the answers to `law k` have the law `law k`. -/
structure IsTablePlan {m n : ℕ} (law : Fin m → Fin (n + 3) → ℝ) {E : Type*} [Fintype E]
    (T : E → Fin m → Fin (n + 3)) (v : E → ℝ) : Prop where
  prob : IsProbVec v
  stable : ∀ x, 0 < v x → StableOnList law (T x)
  marginal : ∀ k a, ∑ x, (if T x k = a then v x else 0) = law k a

/-- **The finite program.** Let `law` be a finite list of laws on at least three tokens. The
probabilities that samplers which are exact and stable on the list can give to two answers are the
values of a linear program over the tables of answers. -/
def AllowedChancesAreAProgram : Prop :=
  ∀ {m n : ℕ} {law : Fin m → Fin (n + 3) → ℝ} {i j : Fin m} {a b : Fin (n + 3)} {x : ℝ},
    x ∈ allowedChances (Set.range law) (law i) (law j) a b ↔
      ∃ v : (Fin m → Fin (n + 3)) → ℝ, IsTablePlan law id v ∧
        ∑ t, (if t i = a ∧ t j = b then v t else 0) = x

end WhichStep.Replay
