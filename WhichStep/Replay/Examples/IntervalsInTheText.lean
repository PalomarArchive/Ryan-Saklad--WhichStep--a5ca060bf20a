module

public import WhichStep.Replay.Examples.FourStepsNotExact
public import WhichStep.Replay.Examples.OppositeBlame
public import WhichStep.Replay.Examples.RankedSteps
public import WhichStep.Replay.OneRunRemarksStatement
public import WhichStep.Replay.QuickBound

/-! # Intervals of small examples

* `orderExample_intervals`: in the example of `oppositeBlame` the blame of each of the two steps can
  be any number in `[0, 1]`. The run is lost at its second step.
* `rankedSteps_third_lt`: in the example of `rankedSteps` every sampler blames the second step more
  than the third. So the second step has the most blame.
* `separateRuns`: two failed runs start with the same bit. The change of this bit has the interval
  `[0, 1]` in each of them, but the two blames add up to one.
* `noShortInterval`: two scores that are `0` or `3`, each with probability `1/2`. No interval that
  is shorter than from `-3` to `3` contains their difference with a chance above `1/2` for every
  sampler.
* `fiveSteps_chances`: in the example of `fiveSteps` the change lowers the chance of success from
  `5/8` to `1/2`.
* `fourSteps_each`: in the example of `fourSteps_mem_Icc` each of the two changes alone has the
  blame `1/2` for every sampler.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec bernoulliVec_apply_false
  bernoulliVec_apply_true)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel before)

universe v

/-! ### Two orders of the tokens -/

/-- The second token of the run had probability `1/2` and the third one `1/6`. -/
private theorem taken_order : taken orderKernel orderRun 1 = 1 / 2 ∧
    taken orderKernel orderRun 2 = 1 / 6 := by
  constructor <;> simp [taken, orderKernel, before, orderRun]

/-- With one token left after `1, 0`, `0, 0` or `0, 1`, the worst case is `0` and the best case
is `1`. -/
private theorem order_last (h : List (Fin 3)) (hh : h = [1, 0] ∨ h = [0, 0] ∨ h = [0, 1]) :
    worst orderKernel (taken orderKernel orderRun) orderOutcome 1 h = 0 ∧
      best orderKernel (taken orderKernel orderRun) orderOutcome 1 h = 1 := by
  have h0 := taken_pos orderRun_pos
  have h1 := taken_le_one orderKernel_stochastic orderRun
  have ends (B : Finset (Fin 3)) (len : h.length = 2) (half : ∑ b ∈ B, orderKernel h b = 1 / 2)
      (out : ∀ b, orderOutcome (h ++ [b]) = if b ∈ B then 1 else 0) :
      worst orderKernel (taken orderKernel orderRun) orderOutcome 1 h = 0 ∧
        best orderKernel (taken orderKernel orderRun) orderOutcome 1 h = 1 := by
    rw [(ends_one_step orderKernel_stochastic h0 h1 out).1,
      (ends_one_step orderKernel_stochastic h0 h1 out).2, len, taken_order.2, half]
    norm_num
  rcases hh with rfl | rfl | rfl
  · refine ends {0, 1} rfl ?_ fun b => ?_
    · rw [Finset.sum_pair (by decide)]
      norm_num [orderKernel]
    · fin_cases b <;> simp [orderOutcome]
  all_goals
    refine ends {2} rfl ?_ fun b => ?_
    · rw [Finset.sum_singleton]
      norm_num [orderKernel]
    · fin_cases b <;> simp [orderOutcome]

/-- **Both intervals are the whole unit interval.** In the example of `oppositeBlame` the interval
for the change of the first token to `0` is `[0, 1]`, and so is the interval for the change of the
second token to `0`. After the first token of the run the chance of success is still `1/4`. After
its second token it is `0`, so there the run is lost for every sampler. -/
theorem orderExample_intervals :
    worstBlame orderKernel orderOutcome orderRun 0 0 = 0 ∧
      bestBlame orderKernel orderOutcome orderRun 0 0 = 1 ∧
      worstBlame orderKernel orderOutcome orderRun 1 0 = 0 ∧
      bestBlame orderKernel orderOutcome orderRun 1 0 = 1 ∧
      value orderKernel orderOutcome 2 [1] = 1 / 4 ∧
      value orderKernel orderOutcome 1 [1, 1] = 0 := by
  have h0 := taken_pos orderRun_pos
  have h1 := taken_le_one orderKernel_stochastic orderRun
  have next (b : Fin 3) (hb : 0 < orderKernel [0] b) :
      [0] ++ [b] = [1, 0] ∨ [0] ++ [b] = [0, 0] ∨ [0] ++ [b] = [0, 1] := by
    fin_cases b
    · simp
    · simp
    · simp [orderKernel] at hb
  refine ⟨?_, ?_, (order_last [1, 0] (.inl rfl)).1, (order_last [1, 0] (.inl rfl)).2, ?_, ?_⟩
  · exact worst_of_flat orderKernel_stochastic h0 h1 (n := 1) (h := [0])
      fun b hb => (order_last _ (next b hb)).1
  · exact best_of_flat orderKernel_stochastic h0 h1 (n := 1) (h := [0])
      fun b hb => (order_last _ (next b hb)).2
  · simp only [value_one_step, value_at_end, Fin.sum_univ_three]
    norm_num [orderKernel, orderOutcome]
  · simp only [value_one_step, value_at_end, Fin.sum_univ_three]
    norm_num [orderKernel, orderOutcome]

/-! ### The most blame -/

/-- **The third step has less blame than the second.** In the example of `rankedSteps` every sampler
blames the second step more than the third. With `rankedSteps` the second step has the most blame
under every sampler. -/
theorem rankedSteps_third_lt {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List (Fin 2) → U → Fin 2} (hf : IsSampler rankKernel 3 μ f) :
    blame μ f rankOutcome rankRun 2 0 < blame μ f rankOutcome rankRun 1 0 := by
  have range := blameRange rankKernel_stochastic rankOutcome rankRun rankRun_pos hf
  have third := (range 2 0 (by decide)).2
  have second := (range 1 0 (by decide)).1
  rw [rankedSteps_third.2.1] at third
  rw [rankedSteps_second.1] at second
  linarith

/-! ### Two runs that share a part of their trees -/

/-- **Separate runs share parts of their trees.** An agent with two bits has two failed runs that
begin with the same bit. The same change of the first bit has the interval `[0, 1]` in each of
them. But under every sampler the two blames add up to one. So one sampler cannot have the blame
`0` in both runs. -/
theorem separateRuns : SeparateRuns.{v} := by
  let K : TokenKernel Bool := bitKernel fun _ => 1 / 2
  let g (h : List Bool) : ℝ := if h = [true, true] then 1 else 0
  let s (x : Bool) : Fin 2 → Bool := ![false, x]
  have hK : IsRowStochastic K := isRowStochastic_bitKernel fun _ => by norm_num
  have half (h : List Bool) (b : Bool) : K h b = 1 / 2 := by
    change bernoulliVec ((1 / 2 : ℚ) : ℝ) b = 1 / 2
    cases b <;> norm_num [bernoulliVec_apply_true, bernoulliVec_apply_false]
  have pos (x : Bool) (r : Fin 2) : 0 < K (before [] (s x) r) (s x r) := by rw [half]; norm_num
  have ends (x : Bool) : worstBlame K g (s x) 0 true = 0 ∧ bestBlame K g (s x) 0 true = 1 := by
    have level : taken K (s x) 1 = 1 / 2 := by
      rw [taken, dite_eq_left one_lt_two, half]
    have out (b : Bool) : g ([true] ++ [b]) = if b ∈ ({true} : Finset Bool) then 1 else 0 := by
      cases b <;> simp [g]
    obtain ⟨low, high⟩ :=
      ends_one_step hK (taken_pos (pos x)) (taken_le_one hK (s x)) (h := [true]) out
    rw [List.length_singleton, level, Finset.sum_singleton, half] at low high
    exact ⟨low.trans (by norm_num), high.trans (by norm_num)⟩
  refine ⟨K, g, s false, s true, hK, fun h => ?_, rfl, rfl, pos false, pos true, by simp [g, s],
    by simp [g, s], (ends false).1, (ends false).2, (ends true).1, (ends true).2,
    fun {U} _ {μ} _ {f} hf => ?_⟩
  · simp only [g]
    split <;> simp
  · have key (x : Bool) : blame μ f g (s x) 0 true =
        2 * sharedNoiseTable μ (f [false]) (f [true]) x true := by
      rw [blame_eq_value hf (pos x)]
      change value (posteriorKernel μ f (s x) f) g 1 [true] = _
      rw [value_one_step, Fintype.sum_bool, value_at_end, value_at_end,
        show g ([true] ++ [true]) = 1 by simp [g], show g ([true] ++ [false]) = 0 by simp [g],
        mul_one, mul_zero, add_zero, posteriorKernel_eq_div hf (s x) f (h := [true]) one_lt_two,
        half]
      change sharedNoiseTable μ (f [false]) (f [true]) x true / (1 / 2) = _
      ring
    have table := (hf.law [false] one_lt_two).isCoupling (hf.law [true] one_lt_two) (hf.fibres _)
      (hf.fibres _)
    have sum := table.col true
    rw [Fintype.sum_bool, half] at sum
    rw [key, key]
    linarith

/-! ### Differences of scores -/

/-- **Name the possible values, not an interval.** After each of two histories an agent draws one
more token, and its score is then `0` or `3`, each with probability `1/2`. So the difference of the
two scores is `-3`, `0` or `3`. But for every interval that is shorter than `6`, some sampler has a
difference in this interval with probability at most `1/2`. -/
theorem noShortInterval : NoShortInterval := by
  classical
  let x : List Bool → ℚ := fun _ => 1 / 2
  have range (h : List Bool) : x h ∈ Icc (0 : ℚ) 1 := by norm_num [x]
  refine ⟨bitKernel x, fun h => 3 * (lastBit h : ℝ), isRowStochastic_bitKernel range, fun h => ?_,
    ?_, ?_, fun lo hi short => ?_⟩
  · rcases lastBit_eq_zero_or_one h with e | e <;> simp [e]
  · simp [value_one_step, value_at_end, bitKernel, bernoulliVec_apply_true, lastBit, x]
    norm_num
  · simp [value_one_step, value_at_end, bitKernel, bernoulliVec_apply_true, lastBit, x]
    norm_num
  -- the same bit in both worlds, or opposite bits if the interval contains `0`
  let up (h : List Bool) : Bool := decide ((0 : ℝ) ∈ Icc lo hi) && h.head? == some true
  let c (h h' : List Bool) : ℚ :=
    if 3 * (lastBit h' : ℝ) - 3 * (lastBit h : ℝ) ∈ Icc lo hi then 1 else 0
  refine ⟨ℝ, inferInstance, uniformRank, rankedBits x up, inferInstance,
    isSampler_rankedBits range up 2, ?_⟩
  have cast : (fun h h' => (Icc lo hi).indicator (fun _ => (1 : ℝ))
      (3 * (lastBit h' : ℝ) - 3 * (lastBit h : ℝ))) = fun h h' => (c h h' : ℝ) := by
    funext h h'
    simp only [indicator, c]
    split <;> simp
  have at_diff {h h' : List Bool} {d : ℝ} (e : 3 * (lastBit h' : ℝ) - 3 * (lastBit h : ℝ) = d) :
      c h h' = if d ∈ Icc lo hi then 1 else 0 := by simp only [c, e]
  have both : c [false, true] [true, true] = _ := at_diff (d := 0) (by norm_num [lastBit])
  have none : c [false, false] [true, false] = _ := at_diff (d := 0) (by norm_num [lastBit])
  have loss : c [false, true] [true, false] = _ := at_diff (d := -3) (by norm_num [lastBit])
  have gain : c [false, false] [true, true] = _ := at_diff (d := 3) (by norm_num [lastBit])
  rw [cast, pairMean_rankedBits range]
  simp only [bitRanked, bitMean, List.cons_append, List.nil_append, both, none, loss, gain, x]
  by_cases zero : (0 : ℝ) ∈ Icc lo hi
  · have opposite : up [false] ≠ up [true] := by simp [up, zero]
    rw [ite_eq_right opposite, ite_eq_left zero]
    by_cases three : (3 : ℝ) ∈ Icc lo hi
    · have minus : (-3 : ℝ) ∉ Icc lo hi := fun h => by linarith [three.2, h.1]
      rw [ite_eq_right minus]
      split <;> norm_num
    · rw [ite_eq_right three]
      split <;> norm_num
  · have same : up [false] = up [true] := by simp [up, zero]
    rw [ite_eq_left same, ite_eq_right zero]
    norm_num

/-! ### Four and five later steps -/

/-- **The change lowers the chance of success.** In the example of `fiveSteps` the run succeeds with
probability `5/8` without the change and with probability `1/2` with it. -/
theorem fiveSteps_chances :
    value (bitKernel fiveChance) (fun h => (lastBit h : ℝ)) 5 [false] = 5 / 8 ∧
      value (bitKernel fiveChance) (fun h => (lastBit h : ℝ)) 5 [true] = 1 / 2 := by
  constructor <;>
    · simp [value_one_step, value_at_end, bitKernel, bernoulliVec_apply_true,
        bernoulliVec_apply_false, fiveChance, lastBit]
      norm_num

/-- **Each correction alone.** In the example of `fourSteps_mem_Icc` the interval for the change of
the first step is the one number `1/2`, and so is the interval for the change of the second step.
So every sampler has both blames `1/2`. -/
theorem fourSteps_each {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List Bool → U → Bool} (hf : IsSampler (bitKernel fourChance) 5 μ f) :
    blame μ f (fun h => (lastBit h : ℝ)) fourRun 0 true = 1 / 2 ∧
      blame μ f (fun h => (lastBit h : ℝ)) fourRun 1 true = 1 / 2 := by
  let K := bitKernel fourChance
  let g (h : List Bool) : ℝ := lastBit h
  have hK : IsRowStochastic K := fourKernel_stochastic
  have h0 := taken_pos fourRun_pos
  have h1 := taken_le_one hK fourRun
  -- every later step except step `2` has a certain token in the run
  have level (r : ℕ) (hr : r ≠ 0) (hr' : r ≠ 2) : taken K fourRun r = 1 := by
    unfold taken
    split
    · rename_i h
      interval_cases r <;>
        simp_all [K, bitKernel, fourChance, before, fourRun, bernoulliVec_apply_false]
    · rfl
  have settled (t : Fin 5) (value_eq : rerunBlame K g fourRun t true = 1 / 2)
      (rest : Settled K (taken K fourRun) g (5 - (t + 1)) (before [] fourRun t ++ [true])) :
      blame μ f g fourRun t true = 1 / 2 := by
    obtain ⟨low, high⟩ := (blameCases hK h0 h1 g _ _).1 rest
    have mem := blameRange hK g fourRun fourRun_pos hf t true (by simp [fourRun])
    rw [worstBlame, bestBlame, low, high] at mem
    exact (le_antisymm mem.2 mem.1).trans value_eq
  constructor
  · refine settled 0 ?_ fun k y hk _ => ?_
    · change value K g 4 [true] = _
      simp [value_one_step, value_at_end, K, g, bitKernel, bernoulliVec_apply_true,
        bernoulliVec_apply_false, fourChance, lastBit]
      norm_num
    · by_cases two : k = 1
      · subst two
        have certain (b : Bool)
            (hb : 0 < K (before [] fourRun 0 ++ [true] ++ List.ofFn y) b) : b = false := by
          rw [show before [] fourRun 0 ++ [true] ++ List.ofFn y = [true, y 0] by
            simp [before, List.ofFn_succ]] at hb
          cases b
          · rfl
          · simp [K, bitKernel, fourChance, bernoulliVec_apply_true] at hb
        exact .inr fun b b' hb hb' => by rw [certain b hb, certain b' hb']
      · exact .inl (level _ (by simp [before]) (by simp [before]; omega))
  · refine settled 1 ?_ fun k y hk _ => ?_
    · change value K g 3 [false, true] = _
      simp [value_one_step, value_at_end, K, g, bitKernel, bernoulliVec_apply_true,
        bernoulliVec_apply_false, fourChance, lastBit]
      norm_num
    · by_cases two : k = 0
      · subst two
        have half (b : Bool) : value K g 2 [false, true, b] = 1 / 2 := by
          cases b <;>
            norm_num [value_one_step, value_at_end, K, g, bitKernel, bernoulliVec_apply_true,
              bernoulliVec_apply_false, fourChance, lastBit]
        have start (b : Bool) :
            before [] fourRun 1 ++ [true] ++ List.ofFn y ++ [b] = [false, true, b] := by
          simp [before, fourRun, List.ofFn_succ]
        refine .inr fun b b' _ _ => ?_
        rw [start, start]
        exact (half b).trans (half b').symm
      · exact .inl (level _ (by simp [before]) (by simp [before]; omega))

end WhichStep.Replay.Examples
