module

public import WhichStep.Replay.Examples.ThreeStepsNotExact

/-! # By how much would a change improve a score? Four later steps

For outcomes `0` and `1` the recursion over pairs of histories gives the least chance of a rescue
exactly, as long as at most four tokens are drawn after the change. Here the outcome is a score
with the values `0`, `1` and `2`. The question is the mean improvement: the score of the second run
minus the score of the first run, or `0` if this is negative.

All tokens are bits, with `true` for `1`. After the history `0` the next token is a fair bit `i`,
the one after it is `0`, and the third one is a fair bit `x`. After the history `1` the next token
is `0`, the one after it is a fair bit `j`, and the third one is a fair bit `y`. The fourth token
decides the score. In the table, "`2` (`1/4`) or `0`" means that the score is `2` with chance `1/4`
and `0` otherwise.

| | after `0`, `i = 0` | after `0`, `i = 1` | after `1`, `j = 0` | after `1`, `j = 1` |
|---|---|---|---|---|
| `x = 0`, `y = 0` | `2` (`1/4`) or `0` | `2` (`3/4`) or `0` | `1` (`1/4`) or `0` | `1` |
| `x = 1`, `y = 1` | `1` | `1` (`1/4`) or `0` | `2` (`1/2`) or `1` | `2` (`3/4`) or `0` |

For `i = j = 0` the mean improvement is least if `x = y`. For the other three pairs it is least if
`x ≠ y`. The recursion meets these four demands and gives `5/16`. A sampler answers all histories
with one noise, and its four answers in the third step cannot meet all four demands.

* `improvement_recursion`: the recursion gives `5/16`.
* `le_improvement`, `improvement_attained`: every sampler has at least `6/16`, and one has exactly
  `6/16`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (bernoulliVec_apply_true)
open Basic.Sampling (uniformRank)

universe v

/-- The improvement of a score from the first run to the second. It is `0` if the score falls. -/
noncomputable def improvement {V : Type*} (g : List V → ℝ) (h h' : List V) : ℝ :=
  max 0 (g h' - g h)

/-- The chance that the next bit is `1`. -/
def gainChance : List Bool → ℚ
  | [true] | [false, _] => 0
  | [false, false, _, false] | [false, true, _, true] | [true, _, false, false] => 1 / 4
  | [false, true, _, false] | [true, _, true, true] => 3 / 4
  | _ => 1 / 2

/-- The score of a complete run. -/
def gainScore : List Bool → ℚ
  | [false, false, _, true, _] | [true, _, true, false, _] => 1
  | [false, true, _, true, u] | [true, _, false, false, u] => u.toNat
  | [true, _, false, true, u] => 1 + u.toNat
  | [_, _, _, _, u] => 2 * u.toNat
  | _ => 0

/-- The first three later steps of the example are those of two worlds with one free bit each. -/
theorem oneFreeBitEach_gain : OneFreeBitEach gainChance where
  range h := by
    unfold gainChance
    split <;> norm_num
  first := by decide +kernel
  second := by decide +kernel
  third := by decide +kernel

/-- The improvement of the score, as a rational number. -/
private def gain (h h' : List Bool) : ℚ := max 0 (gainScore h' - gainScore h)

private theorem improvement_cast :
    improvement (fun h => (gainScore h : ℝ)) = fun h h' => (gain h h' : ℝ) := by
  funext h h'
  simp [improvement, gain]

/-- **The recursion gives `5/16`.** -/
theorem improvement_recursion :
    pairLow (fun g => {bitKernel gainChance g}) (fun g => {bitKernel gainChance g})
      (improvement fun h => (gainScore h : ℝ)) 4 [false] [true] = 5 / 16 := by
  rw [improvement_cast, pairLow_bits oneFreeBitEach_gain.range,
    show bitLow gainChance gain 4 [false] [true] = 5 / 16 by decide +kernel]
  norm_num

/-- **Every sampler has a mean improvement of at least `6/16`.** -/
theorem le_improvement {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List Bool → U → Bool} (hf : IsSampler (bitKernel gainChance) 5 μ f) :
    6 / 16 ≤ pairMean μ f (improvement fun h => (gainScore h : ℝ)) 4 [false] [true] := by
  obtain ⟨M, hM, eq⟩ := oneFreeBitEach_gain.exists_law (m := 1) hf
    fun h h' => (gain h h' : ℝ)
  -- the four pairs together have a bound that is linear in the four answers of the third step
  let tilt (w : Bool × Bool → Bool) : ℚ := 3 / 2 * (w (false, true)).toNat +
    3 / 2 * (w (true, false)).toNat + 3 / 4 * (w (true, true)).toNat -
      3 / 4 * (w (false, false)).toNat
  have low : ∀ w, tilt w ≤ ∑ i, ∑ j, bitLow gainChance gain 1 [false, i, false, w (false, i)]
      [true, false, j, w (true, j)] := by
    decide +kernel
  have below (w : Bool × Bool → Bool) : (tilt w : ℝ) ≤ ∑ i, ∑ j, pairMean μ f
      (fun h h' => (gain h h' : ℝ)) 1 [false, i, false, w (false, i)]
        [true, false, j, w (true, j)] := by
    have cast := Rat.cast_le (K := ℝ) |>.mpr (low w)
    simp only [Rat.cast_sum] at cast
    refine cast.trans (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_)
    rw [← pairLow_bits oneFreeBitEach_gain.range]
    exact (pairMean_mem_Icc (isRowStochastic_bitKernel oneFreeBitEach_gain.range) _ (m := 1)
      (h := [false, i, false, w (false, i)]) (h' := [true, false, j, w (true, j)]) rfl hf).1
  have fair (k : Bool × Bool) : ∑ w, M w * ((w k).toNat : ℝ) = 1 / 2 := by
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
      ((hM.2.2 k true).trans (bernoulliVec_apply_true _))
    by_cases hk : w k = true <;> simp [hk]
  have mean := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (below w) (hM.1 w)
  simp only [tilt] at mean
  push_cast at mean
  simp only [mul_add, mul_sub, mul_left_comm (M _), Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, fair] at mean
  rw [improvement_cast]
  refine le_of_le_of_eq ?_ eq.symm
  linarith

/-- **This is attained.** Let every step read one uniform number and return `1` for the least
numbers. Only the third step after the history `1` returns `1` for the greatest numbers. Then the
mean improvement is `6/16`. -/
theorem improvement_attained :
    pairMean uniformRank (rankedBits gainChance fun h => h.length == 3 && h.head? == some true)
      (improvement fun h => (gainScore h : ℝ)) 4 [false] [true] = 6 / 16 := by
  rw [improvement_cast, pairMean_rankedBits oneFreeBitEach_gain.range,
    show bitRanked gainChance (fun h => h.length == 3 && h.head? == some true) gain 4
      [false] [true] = 6 / 16 by decide +kernel]
  norm_num

end WhichStep.Replay.Examples
