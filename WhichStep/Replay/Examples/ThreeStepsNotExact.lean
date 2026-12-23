module

public import WhichStep.Replay.TwoWorldsRanking
public import WhichStep.Replay.TwoWorldsShort

/-! # Three later steps are too many for an arbitrary question

All tokens are bits, with `true` for `1`. After the history `0` the next token is a fair bit `i`,
the one after it is `0`, and the third one is a fair bit `x`. After the history `1` the next token
is `0`, the one after it is a fair bit `j`, and the third one is a fair bit `y`. The question is
whether `x + y` is different from `i j`, as bits.

| the chance of `x + y ≠ i j` | least | greatest |
|---|---|---|
| in the recursion | `0` | `1` |
| under a sampler | `1/4` | `3/4` |

The recursion takes the best joint law of `x` and `y` for every pair of `i` and `j`. So it meets
each of the four demands `x + y = i j` with certainty. A sampler answers all histories with one
noise. Let `x₀`, `x₁` be its answers for `i = 0, 1`, and `y₀`, `y₁` those for `j = 0, 1`. In the
sum of the four demands every answer occurs twice, but the right sides add up to `1`. So an odd
number of demands fails, one or three. Each pair has the chance `1/4`, which gives the second row.

* `threeSteps`: the values that samplers give are exactly the numbers between `1/4` and `3/4`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (bernoulliVec pushMass_integral)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Compatibility (pairMass tablePolytope)

universe v

/-! ### Two worlds with one free bit each -/

/-- The first three steps after the histories `0` and `1`, for the chances `x` of the bit `1`.
After `0` come a fair bit, `0` and a fair bit. After `1` come `0` and two fair bits. -/
structure OneFreeBitEach (x : List Bool → ℚ) : Prop where
  range : ∀ h, x h ∈ Icc (0 : ℚ) 1
  first : x [false] = 1 / 2 ∧ x [true] = 0
  second : ∀ i, x [false, i] = 0 ∧ x [true, false] = 1 / 2
  third : ∀ i, x [false, i, false] = 1 / 2 ∧ x [true, false, i] = 1 / 2

/-- **Four answers from one noise.** Let the first three steps be as in `OneFreeBitEach`. For every
sampler the third step has a joint law `M` of its four answers `w (false, i)` in the first world
and `w (true, j)` in the second. Each answer is a fair bit. The mean of a question is the mean over
`M` of the average over the four pairs `i`, `j`. -/
theorem OneFreeBitEach.exists_law {x : List Bool → ℚ} (hx : OneFreeBitEach x) {m : ℕ} {U : Type v}
    [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel x) (m + 4) μ f) (c : List Bool → List Bool → ℝ) :
    ∃ M ∈ tablePolytope fun _ : Bool × Bool => bernoulliVec (1 / 2),
      pairMean μ f c (m + 3) [false] [true] = 1 / 4 * ∑ w, M w * ∑ i, ∑ j,
        pairMean μ f c m [false, i, false, w (false, i)] [true, false, j, w (true, j)] := by
  have law (h : List Bool) (hh : h.length < m + 4) := hf.law h hh
  let third : Bool × Bool → List Bool := fun k => if k.1 then [true, false, k.2] else
    [false, k.2, false]
  have fair (k : Bool × Bool) : bitKernel x (third k) = bernoulliVec (1 / 2) := by
    rcases k with ⟨_ | _, i⟩
    · simp [third, bitKernel, (hx.third i).1]
    · simp [third, bitKernel, (hx.third i).2]
  have len (k : Bool × Bool) : (third k).length < m + 4 := by
    rcases k with ⟨_ | _, i⟩ <;> simp [third]
  obtain ⟨M, hM, pair⟩ := exists_table_of_answers μ (d := fun k => f (third k))
    (fun k => hf.fibres _) (p := fun _ => bernoulliVec (1 / 2)) fun k => fair k ▸ law _ (len k)
  refine ⟨M, hM, ?_⟩
  -- in the first two steps one of the two bits is `0`, so the pair is determined
  have step {h h' : List Bool} (hh : h.length < m + 4) (hh' : h'.length < m + 4)
      (sure : x h = 0 ∨ x h' = 0) (n : ℕ) : pairMean μ f c (n + 1) h h' =
        bitMean (x h : ℝ) (x h') 0 fun b b' => pairMean μ f c n (h ++ [b]) (h' ++ [b']) := by
    obtain ⟨eq, low, high⟩ := sum_coupling_bits
      ((law h hh).isCoupling (law h' hh') (hf.fibres h) (hf.fibres h'))
      fun b b' => pairMean μ f c n (h ++ [b]) (h' ++ [b'])
    have zero : sharedNoiseTable μ (f h) (f h') true true = 0 := by
      refine le_antisymm (high.trans ?_) ((le_max_left _ _).trans low)
      rcases sure with e | e <;> simp [e]
    rw [pairMean_succ_eq_sum hf.fibres, eq, zero]
  have last (i j : Bool) : pairMean μ f c (m + 1) [false, i, false] [true, false, j] = ∑ w, M w *
      pairMean μ f c m [false, i, false, w (false, i)] [true, false, j, w (true, j)] := by
    have read := pushMass_integral (fun w : Bool × Bool → Bool => (w (false, i), w (true, j))) M
      fun b => pairMean μ f c m ([false, i, false] ++ [b.1]) ([true, false, j] ++ [b.2])
    rw [Fintype.sum_prod_type] at read
    rw [pairMean_succ_eq_sum hf.fibres]
    have table : sharedNoiseTable μ (f [false, i, false]) (f [true, false, j]) =
      pairMass M (false, i) (true, j) := (pair (false, i) (true, j)).symm
    rw [table]
    exact read
  have second (i : Bool) : pairMean μ f c (m + 2) [false, i] [true, false] =
      1 / 2 * ∑ j, pairMean μ f c (m + 1) [false, i, false] [true, false, j] := by
    rw [step (by simp) (by simp) (.inl (hx.second i).1), (hx.second i).1, (hx.second i).2]
    simp only [bitMean, Fintype.sum_bool, List.cons_append, List.nil_append]
    push_cast
    ring
  rw [show m + 3 = m + 2 + 1 from rfl, step (by simp) (by simp) (.inr hx.first.2), hx.first.1,
    hx.first.2]
  simp only [bitMean, List.cons_append, List.nil_append, second, last, Fintype.sum_bool, mul_add,
    Finset.sum_add_distrib]
  push_cast
  ring

/-! ### The example -/

/-- The chance that the next bit is `1`. -/
def threeChance : List Bool → ℚ
  | [true] | [false, _] => 0
  | _ => 1 / 2

/-- The question is `1` if the last two bits `x` and `y` do not add up to `i j`, and `0`
otherwise. -/
def parityQuestion : List Bool → List Bool → ℚ
  | [_, i, _, x], [_, _, j, y] => if (x ^^ y) = (i && j) then 0 else 1
  | _, _ => 0

/-- The first three steps of the example are those of two worlds with one free bit each. -/
theorem oneFreeBitEach_three : OneFreeBitEach threeChance where
  range h := by
    unfold threeChance
    split <;> norm_num
  first := by decide +kernel
  second := by decide +kernel
  third := by decide +kernel

/-- **Every sampler gives at least `1/4` and at most `3/4`.** -/
theorem threeSteps_mem_Icc {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel threeChance) 4 μ f) :
    pairMean μ f (fun g g' => (parityQuestion g g' : ℝ)) 3 [false] [true] ∈
      Icc (1 / 4 : ℝ) (3 / 4) := by
  obtain ⟨M, hM, eq⟩ := oneFreeBitEach_three.exists_law (m := 0) hf
    fun g g' => (parityQuestion g g' : ℝ)
  -- one or three of the four demands fail
  have fails : ∀ w : Bool × Bool → Bool,
      1 ≤ ∑ i, ∑ j, parityQuestion [false, i, false, w (false, i)] [true, false, j, w (true, j)] ∧
        ∑ i, ∑ j, parityQuestion [false, i, false, w (false, i)] [true, false, j, w (true, j)] ≤
          3 := by
    decide +kernel
  have low := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (fails w).1) (hM.1 w)
  have high := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (Rat.cast_le (K := ℝ) |>.mpr (fails w).2) (hM.1 w)
  rw [← Finset.sum_mul, hM.2.1] at low high
  push_cast at low high
  have done (h h' : List Bool) :
      pairMean μ f (fun g g' => (parityQuestion g g' : ℝ)) 0 h h' = parityQuestion h h' := by
    simp [pairMean]
  simp only [done] at eq
  have mean : pairMean μ f (fun g g' => (parityQuestion g g' : ℝ)) 3 [false] [true] = _ := eq
  rw [mean]
  constructor <;> linarith

/-- **Both ends occur.** Let every step read one uniform number and return `1` for the least
numbers. Then the chance is `1/4`. If the steps in the world that starts with `1` return `1` for the
greatest numbers instead, it is `3/4`. -/
theorem threeSteps_attained :
    pairMean uniformRank (rankedBits threeChance fun _ => false)
        (fun g g' => (parityQuestion g g' : ℝ)) 3 [false] [true] = 1 / 4 ∧
      pairMean uniformRank (rankedBits threeChance fun h => h.head? == some true)
        (fun g g' => (parityQuestion g g' : ℝ)) 3 [false] [true] = 3 / 4 := by
  rw [pairMean_rankedBits oneFreeBitEach_three.range,
    pairMean_rankedBits oneFreeBitEach_three.range]
  constructor
  · rw [show bitRanked threeChance (fun _ => false) parityQuestion 3 [false] [true] = 1 / 4 by
      decide +kernel]
    norm_num
  · rw [show bitRanked threeChance (fun h => h.head? == some true) parityQuestion 3 [false] [true] =
      3 / 4 by decide +kernel]
    norm_num

/-- **The exact range for three later steps.** A number is the chance of `x + y ≠ i j` under some
sampler with the kernel of the example exactly when it lies between `1/4` and `3/4`. -/
theorem threeSteps {r : ℝ} :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsProbabilityMeasure μ ∧ IsSampler (bitKernel threeChance) 4 μ f ∧
        pairMean μ f (fun g g' => (parityQuestion g g' : ℝ)) 3 [false] [true] = r) ↔
      r ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact threeSteps_mem_Icc hf
  · intro hr
    exact exists_sampler_between (m := 3) (h := [false]) (h' := [true])
      (isRowStochastic_bitKernel oneFreeBitEach_three.range)
      (fun g g' => (parityQuestion g g' : ℝ)) rfl
      (isSampler_rankedBits oneFreeBitEach_three.range (fun _ => false) 4)
      (isSampler_rankedBits oneFreeBitEach_three.range (fun h => h.head? == some true) 4)
      (by rwa [threeSteps_attained.1, threeSteps_attained.2])

end WhichStep.Replay.Examples
