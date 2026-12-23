module

public import WhichStep.Joint.FreshCallsStatement

/-! # The law of the answers to fresh calls

The answers are a run of the agent whose next-answer law after the past `h` is the row of the
history `ask h`. The law of such a run is known.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay

variable {V Ω : Type} {K : TokenKernel V} {T : ℕ} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {f : List V → Ω → V} {ask : List V → List V}

/-- The probability of one sequence of answers. -/
theorem answers_law (hf : IsSampler K T μ f) (short : ∀ past, (ask past).length < T) (n : ℕ)
    (y : Fin n → V) :
    (tapeLaw μ n).real {w | answers f ask n w = y} = ∏ i, K (ask (before [] y i)) (y i) :=
  (rollout_law μ _ (fun past => K (ask past)) (fun past => hf.law _ (short past)) [] n y).trans
    (traceMass_prod _ [] n y)

omit [IsProbabilityMeasure μ] in
/-- The probability of a set of sequences is the sum over its members. -/
theorem answers_sum [Countable V] (hf : IsSampler K T μ f) (n : ℕ) (A : Set (Fin n → V)) :
    tapeLaw μ n {w | answers f ask n w ∈ A} =
      ∑' y : A, tapeLaw μ n {w | answers f ask n w = y} := by
  have split : {w | answers f ask n w ∈ A} = ⋃ y ∈ A, {w | answers f ask n w = y} := by
    ext w
    simp
  rw [split]
  refine measure_biUnion A.to_countable (fun y _ z _ ne => ?_) fun y _ =>
    measurableFibres_rollout _ (fun past => hf.fibres (ask past)) [] n y
  exact Set.disjoint_left.mpr fun w hy hz => ne (hy.symm.trans hz)

theorem fresh_calls : FreshCalls := by
  intro V K T ask short n
  refine ⟨fun hf y => answers_law hf short n y, ?_⟩
  intro _ Ω Ω' _ _ μ μ' _ _ f f' hf hf' A
  rw [measureReal_def, measureReal_def, answers_sum hf, answers_sum hf']
  refine congrArg ENNReal.toReal (tsum_congr fun y => ?_)
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
  exact (answers_law hf short n y).trans (answers_law hf' short n y).symm

end WhichStep.Joint
