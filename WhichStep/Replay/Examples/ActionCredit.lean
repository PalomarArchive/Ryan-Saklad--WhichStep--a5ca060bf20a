module

public import WhichStep.Replay.ActionCreditRange
public import WhichStep.Replay.FairSplit

/-! # Three fair bits: the credit of an action depends on the sampler

An action, an answer of the world and a second action are fair bits. The run succeeds if the second
action equals the answer (`matchesAnswer`). The run `false, false, true` failed.

Let `c` be the chance that the world would have answered `true` after the other first action, given
that it answered `false` in the run (`otherAnswer`).

* `credit_three_bits`: the first action has the credit `-c / 4` and the second one `-1 / 2 + c / 4`.
* `exists_otherAnswer_eq`: some sampler of three fair bits has this chance `c`, for every `c` in
  `[0, 1]`. If the two answers of the world are independent, then `c = 1 / 2`
  (`otherAnswer_of_indepFun`).
* `chronological_three_bits`: the change of the expected outcome puts all of `-1 / 2` on the second
  action.
* `credit_range_three_bits`: the credit of the first action has the range `[-1 / 4, 0]` and the
  credit of the second one the range `[-1 / 2, -1 / 4]`.
* `least_credits_need_two_samplers`: no sampler gives both actions their least credit, and none
  gives both their greatest credit.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory ProbabilityTheory Set
open Basic.Bounds (nominal_mem_envelope)
open Basic.Probability (IsRowStochastic fairCoin fairCoin_apply isProbVec_fairCoin
  measureReal_cond_eq_div)
open Basic.Sequence (TokenKernel before sum_cons)
open Basic.Sensitivity.Luck (proposerChronologicalCredit)
open Basic.Sensitivity.Pivotality.Shapley (integral_mix)

universe v

/-- The outcome of an action, an answer and a second action: `1` if the second action equals the
answer and `0` otherwise. Lists of another length have the value `0`. -/
def matchesAnswer : List Bool → ℝ
  | [_, x, b] => if b = x then 1 else 0
  | _ => 0

section Sampler

variable {U : Type v} [MeasurableSpace U]

/-- The chance that the world answers `true` after the first action `true`, given that its noise
gives the answer `false` after the first action `false`. -/
noncomputable def otherAnswer (μ : Measure U) (f : List Bool → U → Bool) : ℝ :=
  (ProbabilityTheory.cond μ {z | f [false] z = false}).real {z | f [true] z = true}

private theorem rows : IsRowStochastic fun _ : List Bool => fairCoin := fun _ => isProbVec_fairCoin

private theorem possible (r : Fin 3) : 0 < (fun _ : List Bool => fairCoin)
    (before [] ![false, false, true] r) (![false, false, true] r) := by
  norm_num

private theorem sum_three (F : (Fin 3 → Bool) → ℝ) : ∑ x, F x = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  simp only [sum_cons, Fintype.sum_unique]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => congrArg F ?_
  funext i
  fin_cases i <;> rfl

variable {μ : Measure U} [IsProbabilityMeasure μ] {f : List Bool → U → Bool}

/-- The answers of the world to the other first action, given the run. -/
private theorem answer_rows (hf : IsSampler (fun _ => fairCoin) 3 μ f) :
    posteriorKernel μ f ![false, false, true] f [true] true = otherAnswer μ f ∧
      posteriorKernel μ f ![false, false, true] f [true] false = 1 - otherAnswer μ f := by
  have first : posteriorKernel μ f ![false, false, true] f [true] true = otherAnswer μ f := by
    simp [posteriorKernel, noiseGiven, otherAnswer, before]
  have row := (posteriorKernel_mem_rowEnvelope rows hf possible
    (show [true].length < 3 by decide)).2
  rw [Fintype.sum_bool, first] at row
  exact ⟨first, by linarith⟩

/-- **The credits of the two actions.** Let `c` be the chance that the world would have answered
`true` after the other first action. Under every sampler of three fair bits the credit of the first
action in the run `false, false, true` is `-c / 4`, and the credit of the second action is
`-1 / 2 + c / 4`. -/
theorem credit_three_bits (hf : IsSampler (fun _ => fairCoin) 3 μ f) :
    actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 0 = -otherAnswer μ f / 4 ∧
      actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 2 =
        -1 / 2 + otherAnswer μ f / 4 := by
  obtain ⟨yes, no⟩ := answer_rows hf
  have own := posteriorKernel_on_run hf possible 1
  have history (a b c : Bool) : before [] ![a, b, c] 1 = [a] := by simp [before]
  rw [history] at own
  have world : ({0, 2} : Finset (Fin 3))ᶜ = {1} := by decide
  have others : ({0, 2} : Finset (Fin 3)).erase 0 = {2} := by decide
  have others' : ({0, 2} : Finset (Fin 3)).erase 2 = {0} := by decide
  constructor
  · rw [actionCredit_eq_sum hf possible _ (by decide), sum_three]
    simp only [world, Finset.prod_singleton, history, actionWeight, others, integral_mix,
      fairCoin_apply, Fintype.sum_bool, own]
    simp [matchesAnswer]
    rw [yes, no]
    ring
  · rw [actionCredit_eq_sum hf possible _ (by decide), sum_three]
    simp only [world, Finset.prod_singleton, history, actionWeight, others', integral_mix,
      fairCoin_apply, Fintype.sum_bool, own]
    simp [matchesAnswer]
    rw [yes, no]
    ring

/-- The chance of the other answer is a probability. -/
theorem otherAnswer_mem_Icc (hf : IsSampler (fun _ => fairCoin) 3 μ f) :
    otherAnswer μ f ∈ Icc (0 : ℝ) 1 := by
  obtain ⟨yes, no⟩ := answer_rows hf
  have row := (posteriorKernel_mem_rowEnvelope rows hf possible
    (show [true].length < 3 by decide)).1
  have h := (row true).1
  have h' := (row false).1
  rw [yes] at h
  rw [no] at h'
  exact ⟨h, by linarith⟩

omit [IsProbabilityMeasure μ] in
/-- **Independent answers.** If the answers of the world after the two first actions are
independent, then the chance of the other answer is `1 / 2`. -/
theorem otherAnswer_of_indepFun (hf : IsSampler (fun _ => fairCoin) 3 μ f)
    (independent : IndepFun (f [false]) (f [true]) μ) : otherAnswer μ f = 1 / 2 := by
  have both := independent.measure_inter_preimage_eq_mul {false} {true}
    (MeasurableSet.singleton _) (MeasurableSet.singleton _)
  have law := hf.law [false] (by decide) false
  have law' := hf.law [true] (by decide) true
  rw [fairCoin_apply] at law law'
  have joint : μ.real ({z | f [false] z = false} ∩ {z | f [true] z = true}) =
      μ.real {z | f [false] z = false} * μ.real {z | f [true] z = true} := by
    rw [measureReal_def, measureReal_def, measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal both
  rw [otherAnswer, measureReal_cond_eq_div _ (hf.fibres _ _), joint, law, law']
  norm_num

end Sampler

/-- **Every chance occurs.** For every number `c` in `[0, 1]` some sampler of three fair bits gives
the answer `true` after the other first action with the chance `c`. -/
theorem exists_otherAnswer_eq {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsProbabilityMeasure μ ∧ IsSampler (fun _ => fairCoin) 3 μ f ∧ otherAnswer μ f = c := by
  let row : TokenKernel Bool := fun h => if h = [true] then fun b => if b then c else 1 - c
    else fairCoin
  have allowed (h : List Bool) (hh : h.length < 3) : row h ∈
      Basic.Bounds.rowEnvelope fairCoin
        (taken (fun _ => fairCoin) ![false, false, true] h.length) := by
    have half : taken (fun _ => fairCoin) ![false, false, true] h.length = 1 / 2 := by
      rw [taken, dite_eq_left hh, fairCoin_apply]
    rw [half]
    by_cases eq : h = [true]
    · simp only [row, ite_eq_left eq]
      refine ⟨fun b => ?_, by simp⟩
      cases b <;> norm_num <;> [exact ⟨hc.2, hc.1⟩; exact hc]
    · simp only [row, ite_eq_right eq]
      exact nominal_mem_envelope _ isProbVec_fairCoin (by norm_num) (by norm_num)
  obtain ⟨U, _, μ, f, _, hf, hit⟩ := exists_sampler_of_rows rows possible allowed
  refine ⟨U, _, μ, f, inferInstance, hf, ?_⟩
  rw [← (answer_rows hf).1, hit [true] (by decide) (by simp)]
  simp [row]

/-- **The change of the expected outcome.** In the run `false, false, true` this credit is zero for
the first action and for the answer, and it is `-1 / 2` for the second action. -/
theorem chronological_three_bits :
    proposerChronologicalCredit (fun _ => fairCoin) matchesAnswer ![false, false, true] 0 = 0 ∧
      proposerChronologicalCredit (fun _ => fairCoin) matchesAnswer ![false, false, true] 1 = 0 ∧
      proposerChronologicalCredit (fun _ => fairCoin) matchesAnswer ![false, false, true] 2 =
        -1 / 2 := by
  refine ⟨(credit_eq_value_sub _ _ _ (0 : Fin 3)).trans ?_,
    (credit_eq_value_sub _ _ _ (1 : Fin 3)).trans ?_,
    (credit_eq_value_sub _ _ _ (2 : Fin 3)).trans ?_⟩ <;>
  norm_num [before, value_one_step, value_at_end, matchesAnswer]

/-- **The two ranges.** Over all samplers of three fair bits, the credit of the first action has the
least value `-1 / 4` and the greatest value `0`. The credit of the second action has the least value
`-1 / 2` and the greatest value `-1 / 4`. -/
theorem credit_range_three_bits :
    leastCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 0 = -1 / 4 ∧
      greatestCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 0 = 0 ∧
      leastCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 2 = -1 / 2 ∧
      greatestCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 2 = -1 / 4 := by
  have low (t : Fin 3) (ht : t ∈ ({0, 2} : Finset (Fin 3))) :=
    isLeast_leastCredit (A := {0, 2}) rows possible matchesAnswer ht
  have high (t : Fin 3) (ht : t ∈ ({0, 2} : Finset (Fin 3))) :=
    isGreatest_greatestCredit (A := {0, 2}) rows possible matchesAnswer ht
  obtain ⟨U, _, μ, f, _, hf, zero⟩ := exists_otherAnswer_eq (c := 0) (by simp)
  obtain ⟨U', _, μ', f', _, hf', one⟩ := exists_otherAnswer_eq (c := 1) (by simp)
  have at_zero := credit_three_bits hf
  have at_one := credit_three_bits hf'
  rw [zero] at at_zero
  rw [one] at at_one
  refine ⟨(low 0 (by decide)).unique ⟨⟨U', _, μ', f', inferInstance, hf', ?_⟩, ?_⟩,
    (high 0 (by decide)).unique ⟨⟨U, _, μ, f, inferInstance, hf, ?_⟩, ?_⟩,
    (low 2 (by decide)).unique ⟨⟨U, _, μ, f, inferInstance, hf, ?_⟩, ?_⟩,
    (high 2 (by decide)).unique ⟨⟨U', _, μ', f', inferInstance, hf', ?_⟩, ?_⟩⟩
  · rw [at_one.1]
  · rintro _ ⟨_, _, _, _, _, h, rfl⟩
    rw [(credit_three_bits h).1]
    linarith [(otherAnswer_mem_Icc h).2]
  · rw [at_zero.1]; norm_num
  · rintro _ ⟨_, _, _, _, _, h, rfl⟩
    rw [(credit_three_bits h).1]
    linarith [(otherAnswer_mem_Icc h).1]
  · rw [at_zero.2]; norm_num
  · rintro _ ⟨_, _, _, _, _, h, rfl⟩
    rw [(credit_three_bits h).2]
    linarith [(otherAnswer_mem_Icc h).1]
  · rw [at_one.2]; norm_num
  · rintro _ ⟨_, _, _, _, _, h, rfl⟩
    rw [(credit_three_bits h).2]
    linarith [(otherAnswer_mem_Icc h).2]

/-- **The least credits of the two actions need different samplers.** No sampler of three fair bits
gives both actions their least credit, and no sampler gives both their greatest credit. Under every
sampler the two credits add up to `-1 / 2`. -/
theorem least_credits_need_two_samplers {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool} (hf : IsSampler (fun _ => fairCoin) 3 μ f) :
    ¬ (actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 0 =
          leastCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 0 ∧
        actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 2 =
          leastCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 2) ∧
      ¬ (actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 0 =
          greatestCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 0 ∧
        actionCredit μ f matchesAnswer {0, 2} ![false, false, true] 2 =
          greatestCredit (fun _ => fairCoin) matchesAnswer {0, 2} ![false, false, true] 2) := by
  obtain ⟨least, greatest, least', greatest'⟩ := credit_range_three_bits
  obtain ⟨first, second⟩ := credit_three_bits hf
  rw [least, greatest, least', greatest', first, second]
  constructor <;> rintro ⟨h, h'⟩ <;> linarith

end WhichStep.Replay.Examples
