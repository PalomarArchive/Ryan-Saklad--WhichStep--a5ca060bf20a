module

public import WhichStep.Replay.TwoWorldsRanking

/-! # Agents that do not see all tokens: the interval can be too wide

The interval for the blame of a step is best possible when every step may read the whole history.
In a system of several agents a step often reads only a part of it. Then the interval still holds,
but it can be much too wide.

All tokens are bits, with `true` for `1`. The run is `0, 0, 0` and it fails. The change puts a `1`
at the first step. After the change agent A flips a fair coin `x`, then agent B flips a fair coin
`y`, and success means that the two coins are equal. Without the change agent A always gives `0`,
and success is not possible. So the run gave the token of A probability `1` and the token of B
probability `1/2`.

* `privateViews_interval`: the interval for the blame of the first step is `[0, 1]`. Given the run,
  `y` can have any law, and this law may depend on `x`.
* `privateViews`: if agent B does not see `x`, then the blame is exactly `1/2`. Given the run, `x`
  is still a fair coin, and `y` is independent of it.
* `exists_privateViews`: there is such a sampler.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Bounds (lowerTail lowerTail_indicator upperTail upperTail_indicator)
open Basic.Probability (IsRowStochastic bernoulliVec)
open Basic.Sampling (uniformRank)
open Basic.Sequence (before)

universe v

/-- The chance that the next bit is `1`: agent A gives `0` if the first bit is `0`, and all other
bits are fair. -/
def viewChance : List Bool → ℚ
  | [false] => 0
  | _ => 1 / 2

/-- The outcome: `1` if the first bit is `1` and the two coins are equal, and `0` otherwise. -/
def viewOutcome : List Bool → ℝ
  | [true, x, y] => if y = x then 1 else 0
  | _ => 0

/-- The run of the example: three bits `0`. -/
def viewRun : Fin 3 → Bool := fun _ => false

private theorem range_view (h : List Bool) : viewChance h ∈ Icc (0 : ℚ) 1 := by
  unfold viewChance
  split <;> norm_num

private theorem stochastic_view : IsRowStochastic (bitKernel viewChance) :=
  isRowStochastic_bitKernel range_view

private theorem taken_view : taken (bitKernel viewChance) viewRun 1 = 1 ∧
    taken (bitKernel viewChance) viewRun 2 = 1 / 2 := by
  constructor <;> norm_num [taken, bitKernel, bernoulliVec, viewChance, viewRun, before]

/-- The run of the example has positive probability. -/
theorem viewRun_pos (r : Fin 3) :
    0 < bitKernel viewChance (before [] viewRun r) (viewRun r) := by
  fin_cases r <;> norm_num [bitKernel, bernoulliVec, viewChance, viewRun, before]

/-- **The interval for the blame of the first step is `[0, 1]`.** -/
theorem privateViews_interval :
    worstBlame (bitKernel viewChance) viewOutcome viewRun 0 true = 0 ∧
      bestBlame (bitKernel viewChance) viewOutcome viewRun 0 true = 1 := by
  have half (x y : Bool) : bitKernel viewChance [true, x] y = 1 / 2 := by
    cases y <;> norm_num [bitKernel, bernoulliVec, viewChance]
  have low (x : Bool) :
      worst (bitKernel viewChance) (taken (bitKernel viewChance) viewRun) viewOutcome 1 [true, x] =
        0 := by
    refine (congrArg (fun α => lowerTail _ α _) taken_view.2).trans ?_
    have := lowerTail_indicator (stochastic_view [true, x]) (α := 1 / 2) (by norm_num)
      (by norm_num) {x}
    norm_num [half] at this
    exact this
  have high (x : Bool) :
      best (bitKernel viewChance) (taken (bitKernel viewChance) viewRun) viewOutcome 1 [true, x] =
        1 := by
    refine (congrArg (fun α => upperTail _ α _) taken_view.2).trans ?_
    have := upperTail_indicator (stochastic_view [true, x]) (α := 1 / 2) (by norm_num)
      (by norm_num) {x}
    norm_num [half] at this
    exact this
  constructor
  · refine (congrArg₂ (lowerTail (bitKernel viewChance [true])) taken_view.1 (funext low)).trans ?_
    simpa using lowerTail_indicator (stochastic_view [true]) one_pos le_rfl ∅
  · refine (congrArg₂ (upperTail (bitKernel viewChance [true])) taken_view.1
      (funext high)).trans ?_
    have := upperTail_indicator (stochastic_view [true]) one_pos le_rfl Finset.univ
    rw [(stochastic_view [true]).sum_eq_one] at this
    simpa using this

/-- **If agent B does not see the coin of agent A, the blame is `1/2`.** Not to see the coin means
that the answer of B to its noise is the same for both values of the coin. -/
theorem privateViews {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List Bool → U → Bool} (hf : IsSampler (bitKernel viewChance) 3 μ f)
    (blind : f [true, false] = f [true, true]) : blame μ f viewOutcome viewRun 0 true = 1 / 2 := by
  have row (h : List Bool) (hh : h.length < 3) :=
    posteriorKernel_mem_rowEnvelope stochastic_view hf viewRun_pos hh
  -- given the run, the coin of agent A is still fair
  have coin (b : Bool) : posteriorKernel μ f viewRun f [true] b = 1 / 2 := by
    obtain ⟨le, sum⟩ := row [true] (by simp)
    have no := (le false).2
    have yes := (le true).2
    rw [List.length_singleton, taken_view.1] at no yes
    norm_num [bitKernel, bernoulliVec, viewChance] at no yes
    rw [Fintype.sum_bool] at sum
    cases b <;> linarith
  have same : posteriorKernel μ f viewRun f [true, false] =
      posteriorKernel μ f viewRun f [true, true] := by
    funext b
    simp [posteriorKernel, blind]
  have sum := (row [true, true] (by simp)).2
  rw [Fintype.sum_bool] at sum
  rw [blame_eq_value hf viewRun_pos]
  change value (posteriorKernel μ f viewRun f) viewOutcome 2 [true] = 1 / 2
  simp only [value_one_step, value_at_end, Fintype.sum_bool, coin]
  simp [viewOutcome, same]
  linarith

/-- **There is such a sampler.** For instance, every step reads one uniform number and returns `1`
for the least numbers. -/
theorem exists_privateViews : ∃ f : List Bool → ℝ → Bool,
    IsSampler (bitKernel viewChance) 3 uniformRank f ∧ f [true, false] = f [true, true] :=
  ⟨rankedBits viewChance fun _ => false, isSampler_rankedBits range_view _ 3, rfl⟩

end WhichStep.Replay.Examples
