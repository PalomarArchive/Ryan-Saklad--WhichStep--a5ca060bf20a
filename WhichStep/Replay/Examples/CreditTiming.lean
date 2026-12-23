module

public import WhichStep.Replay.FairSplit

/-! # Zero credit for a step that matters half of the time

A run has three fair bits. The outcome is the second bit if the first bit is `false`, and the
third bit if the first bit is `true` (`chosenBit`).

* The expected outcome is `1/2` after either first bit. So the first step gets no credit in any
  run (`first_credit_eq_zero`).
* Under every sampler, a flip of the first bit changes the outcome of a random run with
  probability `1/2` (`flip_matters_half`). The two outcomes are an answer of the second step and
  an answer of the third step, and the noise of the third step makes the latter a fair bit.
* So a fair split ignores a step that matters in half of all runs (`zero_credit_matters_half`).
  Total, linear, null and pairing-free are enough for this. The proof needs no copies
  (`first_step_gets_nothing`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory
open Basic.Probability (eventMass_def fairCoin fairCoin_apply)
open Basic.Sampling (IsCalibrated MeasurableFibres measureReal_mem_eq_eventMass)
open Basic.Sequence (before measurePreserving_tape_eval rollout tapeLaw tapeLaw_iIndepFun)
open Basic.Sensitivity.Luck (proposerChronologicalCredit)

/-- The second of three bits if the first one is `false`, and the third bit if the first one is
`true`. The value is `1` for the bit `true` and `0` for the bit `false`. Lists of another length
have the value `0`. -/
def chosenBit : List Bool → ℝ
  | [false, b, _] => if b then 1 else 0
  | [true, _, b] => if b then 1 else 0
  | _ => 0

/-- **No credit for the first step.** In every run of three fair bits the expected outcome does
not change at the first step. -/
theorem first_credit_eq_zero (s : Fin 3 → Bool) :
    proposerChronologicalCredit (fun _ => fairCoin) chosenBit s 0 = 0 := by
  refine (credit_eq_value_sub _ _ s 0).trans ?_
  cases h : s 0 <;> norm_num [before, h, value_one_step, value_at_end, chosenBit]

section Flip

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List Bool → U → Bool}

/-- The answer of the second step after `false` and the answer of the third step after `true`
differ with probability `1/2`. -/
private theorem answers_differ (sampler : IsSampler (fun _ => fairCoin) 3 μ f) :
    (tapeLaw μ 3).real {w | f [true, f [true] (w 1)] (w 2) ≠ f [false] (w 1)} = 1 / 2 := by
  -- Both answers of the second step, and the answer of the third step.
  let pair (z : U) : Bool × Bool := (f [false] z, f [true] z)
  let φ (w : Fin 3 → U) : (Bool × Bool) × Bool := (pair (w 1), f [true, (pair (w 1)).2] (w 2))
  have pair_fibres : MeasurableFibres pair := fun p => by
    have eq : {z | pair z = p} = {z | f [false] z = p.1} ∩ {z | f [true] z = p.2} := by
      ext z
      simp [pair, Prod.ext_iff]
    rw [eq]
    exact (sampler.fibres _ _).inter (sampler.fibres _ _)
  have box (p : Bool × Bool) (b : Bool) : {w | φ w = (p, b)} =
      (fun w => w 1) ⁻¹' {z | pair z = p} ∩ (fun w => w 2) ⁻¹' {z | f [true, p.2] z = b} := by
    ext w
    simp only [φ, Prod.mk.injEq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
    exact and_congr_right fun h => by rw [h]
  have φ_fibres : MeasurableFibres φ := fun ⟨p, b⟩ => by
    rw [box]
    exact (measurable_pi_apply 1 (pair_fibres p)).inter
      (measurable_pi_apply 2 (sampler.fibres _ _))
  have law (p : Bool × Bool) (b : Bool) :
      (tapeLaw μ 3).real {w | φ w = (p, b)} = μ.real {z | pair z = p} * (1 / 2) := by
    have fair := sampler.law [true, p.2] (by simp) b
    rw [fairCoin_apply] at fair
    have independent := (tapeLaw_iIndepFun μ 3).indepFun (show (1 : Fin 3) ≠ 2 by decide)
    rw [box, measureReal_def, independent.measure_inter_preimage_eq_mul _ _ (pair_fibres p)
      (sampler.fibres _ _), ENNReal.toReal_mul,
      (measurePreserving_tape_eval μ 1).measure_preimage (pair_fibres p).nullMeasurableSet,
      (measurePreserving_tape_eval μ 2).measure_preimage (sampler.fibres _ _).nullMeasurableSet,
      ← measureReal_def, ← measureReal_def, fair]
  have total : ∑ p, μ.real {z | pair z = p} = 1 :=
    (IsCalibrated.isProbVec pair_fibres fun _ => rfl).sum_eq_one
  have event : {w : Fin 3 → U | f [true, f [true] (w 1)] (w 2) ≠ f [false] (w 1)} =
      {w | φ w ∈ {q : (Bool × Bool) × Bool | q.2 ≠ q.1.1}} := rfl
  rw [event, measureReal_mem_eq_eventMass _ φ_fibres, eventMass_def, Fintype.sum_prod_type]
  simp only [law]
  rw [Fintype.sum_prod_type] at total ⊢
  simp only [Fintype.sum_bool] at total ⊢
  simp only [Set.mem_ofPred_eq]
  norm_num
  linarith

/-- **The first step matters half of the time.** For every sampler of three fair bits, flip the
first bit of a random run and keep the noise of the other steps. The outcome changes with
probability `1/2`. -/
theorem flip_matters_half (sampler : IsSampler (fun _ => fairCoin) 3 μ f) :
    (tapeLaw μ 3).real {w |
      chosenBit (List.ofFn (rollout (changed f 0 (!f [] (w 0))) [] 3 w)) ≠
        chosenBit (List.ofFn (rollout f [] 3 w))} = 1 / 2 := by
  rw [← answers_differ sampler]
  congr 1
  ext w
  have run : List.ofFn (rollout f [] 3 w) =
      [f [] (w 0), f [f [] (w 0)] (w 1), f [f [] (w 0), f [f [] (w 0)] (w 1)] (w 2)] := rfl
  have flipped (a : Bool) : List.ofFn (rollout (changed f 0 a) [] 3 w) =
      [a, f [a] (w 1), f [a, f [a] (w 1)] (w 2)] := rfl
  have numbers (a b : Bool) : ((if a then (1 : ℝ) else 0) ≠ if b then 1 else 0) ↔ a ≠ b := by
    cases a <;> cases b <;> simp
  rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, run, flipped]
  cases f [] (w 0)
  · exact numbers _ _
  · exact (numbers _ _).trans ne_comm

end Flip

variable {Φ : CreditRule 3} {U : Type} [MeasurableSpace U] {μ : Measure U}
  {f : List Bool → U → Bool} {u : Fin 3 → U}

/-- A rule that is total, gives nothing for constants and allows additions gives the first of
three fair bits no credit for the chosen bit. Every rule that is total, linear, null and
pairing-free is of this kind. -/
theorem first_step_gets_nothing (total : Φ.Total) (constants : Φ.Constants)
    (additions : Φ.Additions) (case : IsCase (fun _ => fairCoin) μ f u) :
    Φ (fun _ => fairCoin) μ f chosenBit u 0 = 0 := by
  have equal : EquallyLikely (fun _ => fairCoin) 3 2 := fun _ _ _ => .inr (by simp)
  rw [credit_eq_of_equally_likely total constants additions case equal]
  exact first_credit_eq_zero _

/-- **Zero credit for a step that matters half of the time.** Take three fair bits, any sampler
and any run. Every fair split gives the first step no credit for the chosen bit. Yet, under the
same sampler, a flip of the first bit changes the outcome of a random run with probability
`1/2`. -/
theorem zero_credit_matters_half (fair : IsFairSplit Φ)
    (case : IsCase (fun _ => fairCoin) μ f u) :
    Φ (fun _ => fairCoin) μ f chosenBit u 0 = 0 ∧
      (tapeLaw μ 3).real {w |
        chosenBit (List.ofFn (rollout (changed f 0 (!f [] (w 0))) [] 3 w)) ≠
          chosenBit (List.ofFn (rollout f [] 3 w))} = 1 / 2 := by
  have _ := case.prob
  obtain ⟨total, constants, additions, -⟩ := isFairSplit_iff.mp fair
  exact ⟨first_step_gets_nothing total constants additions case, flip_matters_half case.sampler⟩

end WhichStep.Replay.Examples
