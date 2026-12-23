module

public import WhichStep.Replay.LastTwoSteps
public import WhichStep.Replay.TwoWorldsRanking

/-! # Would a change give a better score? Three later steps

Here the outcome is a score with the values `0`, `1`, `2` and `3`. The question is how likely it is
that the second run has a greater score than the first.

All tokens are bits, with `true` for `1`. After the history `0` the next token is a fair bit `i`
and the one after it is `0`. After the history `1` the next token is `0` and the one after it is a
fair bit `j`. The third token decides the score. If the chance is `q` that it is `1` after `i = 1`
and after `j = 0`, then the scores are as follows.

| history | score | values |
|---|---|---|
| after `0`, `i = 0` | `X₀` | `1` or `3`, each with chance `1/2` |
| after `0`, `i = 1` | `X₁` | `2` with chance `q`, else `0` |
| after `1`, `j = 0` | `Y₀` | `2` with chance `q`, else `0` |
| after `1`, `j = 1` | `Y₁` | `1` or `3`, each with chance `1/2` |

A sampler answers all histories with one noise. In all 16 cases the four scores satisfy

`[Y₀ > X₀] + [Y₁ > X₀] + [Y₀ > X₁] + [Y₁ > X₁] ≥ 1 + [Y₁ = 3] - [X₀ = 3] + [Y₀ = 2] - [X₁ = 2]`.

The right side has the mean `1`, and each pair `i`, `j` has the chance `1/4`. So every sampler has
at least `1/4`. The recursion takes the best joint law for each pair alone, and it gives less.

* `le_isBetter`: every sampler has at least `1/4`, for every `q`.
* `isBetter_recursion`: the recursion gives `(1 - q) / 4` for `q` at most `1/2`. This is `3/16` for
  `q = 1/4` and `1/8` for `q = 1/2`.
* `isBetter_attained`: for `q` at most `1/2` one sampler has exactly `1/4`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (bernoulliVec_apply_true pushMass_integral)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Compatibility (pairMass)

universe v

/-- The chance that the next bit is `1`. The third later token has the chance `q` or `1/2`. -/
def betterChance (q : ℚ) : List Bool → ℚ
  | [true] | [false, _] => 0
  | [false, true, _] | [true, _, false] => q
  | _ => 1 / 2

/-- The score of a complete run. -/
def betterScore : List Bool → ℚ
  | [false, false, _, x] | [true, _, true, x] => 1 + 2 * x.toNat
  | [_, _, _, x] => 2 * x.toNat
  | _ => 0

/-- `1` if the second run has a greater score than the first, and `0` otherwise. -/
def isBetter (h h' : List Bool) : ℚ := if betterScore h < betterScore h' then 1 else 0

/-- **Every sampler has at least `1/4`.** This holds for every chance `q`. -/
theorem le_isBetter {q : ℚ} {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel (betterChance q)) 4 μ f) :
    1 / 4 ≤ pairMean μ f (fun h h' => (isBetter h h' : ℝ)) 3 [false] [true] := by
  let c (h h' : List Bool) : ℝ := isBetter h h'
  -- in the first two steps one of the two tokens is certain
  have step {h h' : List Bool} (hh : h.length < 4) (hh' : h'.length < 4)
      (sure : betterChance q h = 0 ∨ betterChance q h' = 0) (n : ℕ) : pairMean μ f c (n + 1) h h' =
        bitMean (betterChance q h : ℝ) (betterChance q h') 0 fun b b' =>
          pairMean μ f c n (h ++ [b]) (h' ++ [b']) := by
    obtain ⟨eq, low, high⟩ := sum_coupling_bits
      ((hf.law h hh).isCoupling (hf.law h' hh') (hf.fibres h) (hf.fibres h'))
      fun b b' => pairMean μ f c n (h ++ [b]) (h' ++ [b'])
    have zero : sharedNoiseTable μ (f h) (f h') true true = 0 := by
      refine le_antisymm (high.trans ?_) ((le_max_left _ _).trans low)
      rcases sure with e | e <;> simp [e]
    rw [pairMean_succ_eq_sum hf.fibres, eq, zero]
  have first : pairMean μ f c 3 [false] [true] =
      1 / 4 * ∑ i, ∑ j, pairMean μ f c 1 [false, i, false] [true, false, j] := by
    have second (i : Bool) := step (h := [false, i]) (h' := [true, false]) (by simp) (by simp)
      (.inl rfl) 1
    rw [step (by simp) (by simp) (.inr rfl)]
    simp [bitMean, second, betterChance]
    ring
  -- the four answers of the third step have a joint law
  let third (k : Bool × Bool) : List Bool := if k.1 then [true, false, k.2] else
    [false, k.2, false]
  have len (k : Bool × Bool) : (third k).length < 4 := by
    rcases k with ⟨_ | _, i⟩ <;> simp [third]
  obtain ⟨M, hM, pair⟩ := exists_table_of_answers μ (d := fun k => f (third k))
    (fun k => hf.fibres _) (p := fun k => bitKernel (betterChance q) (third k))
    fun k => hf.law _ (len k)
  have last (i j : Bool) : pairMean μ f c 1 [false, i, false] [true, false, j] =
      ∑ w, M w * c [false, i, false, w (false, i)] [true, false, j, w (true, j)] := by
    have read := pushMass_integral (fun w : Bool × Bool → Bool => (w (false, i), w (true, j))) M
      fun b => c [false, i, false, b.1] [true, false, j, b.2]
    rw [Fintype.sum_prod_type] at read
    have table : sharedNoiseTable μ (f [false, i, false]) (f [true, false, j]) =
      pairMass M (false, i) (true, j) := (pair (false, i) (true, j)).symm
    rw [pairMean_succ_eq_sum hf.fibres, table]
    simp only [pairMean_zero]
    exact read
  have law (k : Bool × Bool) : ∑ w, M w * ((w k).toNat : ℝ) = betterChance q (third k) := by
    refine Eq.trans (Finset.sum_congr rfl fun w _ => ?_)
      ((hM.2.2 k true).trans (bernoulliVec_apply_true _))
    by_cases hk : w k = true <;> simp [hk]
  have low : ∀ w : Bool × Bool → Bool, (1 + (w (true, true)).toNat - (w (false, false)).toNat +
      (w (true, false)).toNat - (w (false, true)).toNat : ℚ) ≤
        ∑ i, ∑ j, isBetter [false, i, false, w (false, i)] [true, false, j, w (true, j)] := by
    decide +kernel
  have mean := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (low w)) (hM.1 w)
  have law₀₀ := law (false, false)
  have law₀₁ := law (false, true)
  have law₁₀ := law (true, false)
  have law₁₁ := law (true, true)
  push_cast at mean
  simp only [third, betterChance, Bool.false_eq_true, ite_true, ite_false]
    at law₀₀ law₀₁ law₁₀ law₁₁
  simp only [mul_add, mul_sub, mul_one, Fintype.sum_bool, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, law₀₀, law₀₁, law₁₀, law₁₁, hM.2.1] at mean
  rw [show pairMean μ f (fun h h' => (isBetter h h' : ℝ)) 3 [false] [true] = _ from first]
  simp only [last, Fintype.sum_bool, c]
  linarith

private theorem range_better {q : ℚ} (hq : q ∈ Icc (0 : ℚ) (1 / 2)) (h : List Bool) :
    betterChance q h ∈ Icc (0 : ℚ) 1 := by
  unfold betterChance
  split <;> first
    | exact Icc_subset_Icc_right (by norm_num) hq
    | norm_num

/-- **The recursion gives `(1 - q) / 4`.** For `q > 0` this is less than `1/4`. For `q = 1/4` it is
`3/16`. -/
theorem isBetter_recursion {q : ℚ} (hq : q ∈ Icc (0 : ℚ) (1 / 2)) :
    pairLow (fun g => {bitKernel (betterChance q) g}) (fun g => {bitKernel (betterChance q) g})
      (fun h h' => (isBetter h h' : ℝ)) 3 [false] [true] = (1 - q) / 4 := by
  have value : bitLow (betterChance q) isBetter 3 [false] [true] = (1 - q) / 4 := by
    have none : max 0 (q + q - 1) = 0 := max_eq_left (by linarith [hq.2])
    norm_num [bitLow, bitMean, betterChance, isBetter, betterScore, none, hq.1]
    rw [min_eq_right hq.2, min_eq_left hq.2, max_eq_left (by linarith [hq.2]),
      max_eq_left (by linarith [hq.2]), min_eq_right (by linarith [hq.1]),
      min_eq_left (by linarith [hq.1])]
    ring
  rw [pairLow_bits (range_better hq), value]
  push_cast
  rfl

/-- **One sampler has exactly `1/4`.** Every step reads one uniform number and returns `1` for the
least numbers. -/
theorem isBetter_attained {q : ℚ} (hq : q ∈ Icc (0 : ℚ) (1 / 2)) :
    pairMean uniformRank (rankedBits (betterChance q) fun _ => false)
      (fun h h' => (isBetter h h' : ℝ)) 3 [false] [true] = 1 / 4 := by
  have value : bitRanked (betterChance q) (fun _ => false) isBetter 3 [false] [true] = 1 / 4 := by
    norm_num [bitRanked, bitMean, betterChance, isBetter, betterScore]
    rw [min_eq_right hq.2, min_eq_left hq.2]
    ring
  rw [pairMean_rankedBits (range_better hq), value]
  norm_num

end WhichStep.Replay.Examples
