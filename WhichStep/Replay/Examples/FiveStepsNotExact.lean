module

public import WhichStep.Replay.Examples.ThreeStepsNotExact

/-! # Bounds that no sampler attains: five later steps

All tokens are bits, with `true` for `1`. Step 1 is changed from `0` to `1`. Without the change
step 2 is a fair bit `i` and step 3 is `0`. With the change step 2 is `0` and step 3 is a fair bit
`j`. Steps 4 and 5 are fair bits. Step 4 is called `x` without and `y` with the change, and step 5
is called `u`. Step 6 is `1`, which means success, with these chances.

| | without, `i = 0` | without, `i = 1` | with, `j = 0` | with, `j = 1` |
|---|---|---|---|---|
| `u = 0` | `x/2` | `1/2` | `y/2` | `y/2` |
| `u = 1` | `1` | `(1+x)/2` | `(1+y)/2` | `(2-y)/2` |

How often does the run without the change fail and the run with the change succeed?

| the chance of a rescue | least | greatest |
|---|---|---|
| in the recursion | `0` | `3/8` |
| under a sampler | `1/32` | `11/32` |

The pair `i`, `j` need not rescue any run if `x` and `y` are equal, or, for the pair `1`, `1`, if
they differ. Each of these four demands can be met alone, so the recursion gives `0`. A sampler
answers all histories with one noise, and its four answers in step 4 cannot meet all four demands.
At least one demand fails. A demand can fail in two ways, and one of them rescues a run with
probability at least `1/4`. All bits are fair, so on average half of the failures are of this kind.
Each pair `i`, `j` has the chance `1/4`. So every sampler has at least `1/4 * 1/2 * 1/4 = 1/32`.

* `fiveSteps`: the values that samplers give are exactly the numbers between `1/32` and `11/32`.
* `fiveSteps_recursion`: the recursion gives `0` and `3/8`.
* `rescueRange_needs_four_steps`: so four cannot be replaced by five in
  `WhichStep.Replay.RescueRangeAttained`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec_apply_false bernoulliVec_apply_true pushMass)
open Basic.Sampling (uniformRank)
open Basic.Sequence (TokenKernel)

universe v

/-- The outcome of a run of bits: `1` if the last bit is `1`, and `0` otherwise. -/
def lastBit (h : List Bool) : ℚ := if h.getLast? = some true then 1 else 0

/-- The outcome has the values `0` and `1`. -/
theorem lastBit_eq_zero_or_one (h : List Bool) : (lastBit h : ℝ) = 0 ∨ (lastBit h : ℝ) = 1 := by
  unfold lastBit
  split <;> simp

/-- The chance that the next bit is `1`. After five bits this is the table of the example. -/
def fiveChance : List Bool → ℚ
  | [true] | [false, _] => 0
  | [false, false, _, x, false] => x.toNat / 2
  | [false, false, _, _, true] => 1
  | [false, true, _, _, false] => 1 / 2
  | [false, true, _, x, true] => (1 + x.toNat) / 2
  | [true, _, _, y, false] => y.toNat / 2
  | [true, _, false, y, true] => (1 + y.toNat) / 2
  | [true, _, true, y, true] => (2 - y.toNat) / 2
  | _ => 1 / 2

/-- The first three later steps of the example are those of two worlds with one free bit each. -/
theorem oneFreeBitEach_five : OneFreeBitEach fiveChance where
  range h := by
    unfold fiveChance
    split <;> first
      | norm_num; done
      | rename_i b; cases b <;> norm_num
  first := by decide +kernel
  second := by decide +kernel
  third := by decide +kernel

/-- **The recursion gives `0` and `3/8`.** -/
theorem fiveSteps_recursion :
    pairLow (fun g => {bitKernel fiveChance g}) (fun g => {bitKernel fiveChance g})
        (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = 0 ∧
      pairHigh (fun g => {bitKernel fiveChance g}) (fun g => {bitKernel fiveChance g})
        (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = 3 / 8 := by
  rw [rescues_cast, pairLow_bits oneFreeBitEach_five.range, pairHigh_bits oneFreeBitEach_five.range]
  constructor
  · rw [show bitLow fiveChance (fun h h' => (1 - lastBit h) * lastBit h') 5 [false] [true] = 0 by
      decide +kernel]
    norm_num
  · rw [show bitHigh fiveChance (fun h h' => (1 - lastBit h) * lastBit h') 5 [false] [true] = 3 / 8
      by decide +kernel]
    norm_num

/-- **Every sampler rescues with chance at least `1/32` and at most `11/32`.** -/
theorem fiveSteps_mem_Icc {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel fiveChance) 6 μ f) :
    pairMean μ f (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] ∈
      Icc (1 / 32 : ℝ) (11 / 32) := by
  let c (h h' : List Bool) : ℚ := (1 - lastBit h) * lastBit h'
  have question : rescues (fun h => (lastBit h : ℝ)) = fun h h' => (c h h' : ℝ) := rescues_cast _
  obtain ⟨M, hM, eq⟩ := oneFreeBitEach_five.exists_law (m := 2) hf fun h h' => (c h h' : ℝ)
  have mean : pairMean μ f (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = _ :=
    (congrArg (fun q => pairMean μ f q 5 [false] [true]) question).trans eq
  -- the last two steps lie between the two ends of the recursion
  have ends (w : Bool × Bool → Bool) (i j : Bool) :
      pairMean μ f (fun h h' => (c h h' : ℝ)) 2 [false, i, false, w (false, i)]
          [true, false, j, w (true, j)] ∈
        Icc (bitLow fiveChance c 2 [false, i, false, w (false, i)]
            [true, false, j, w (true, j)] : ℝ)
          (bitHigh fiveChance c 2 [false, i, false, w (false, i)]
            [true, false, j, w (true, j)]) := by
    have := pairMean_mem_Icc (isRowStochastic_bitKernel oneFreeBitEach_five.range)
      (fun h h' => (c h h' : ℝ)) (m := 2) (h := [false, i, false, w (false, i)])
      (h' := [true, false, j, w (true, j)]) rfl hf
    rwa [pairLow_bits oneFreeBitEach_five.range, pairHigh_bits oneFreeBitEach_five.range] at this
  -- the four pairs together have bounds that are linear in the four answers of step 4
  let tilt (w : Bool × Bool → Bool) : ℚ := (if w (false, false) = false then 1 else 0) +
    (if w (false, true) = false then 1 else 0) + if w (true, false) = true then 1 else 0
  have low : ∀ w, 1 / 4 * tilt w - 1 / 4 ≤ ∑ i, ∑ j,
      bitLow fiveChance c 2 [false, i, false, w (false, i)] [true, false, j, w (true, j)] := by
    decide +kernel
  have high : ∀ w, ∑ i, ∑ j,
      bitHigh fiveChance c 2 [false, i, false, w (false, i)] [true, false, j, w (true, j)] ≤
        1 / 4 * tilt w + 1 := by
    decide +kernel
  have mass (k : Bool × Bool) (b : Bool) : ∑ w, M w * (if w k = b then 1 else 0) = 1 / 2 := by
    have := hM.2.2 k b
    simp only [pushMass] at this
    simp only [mul_ite, mul_one, mul_zero, this]
    cases b
    · rw [bernoulliVec_apply_false]
      norm_num
    · rw [bernoulliVec_apply_true]
  have average (C : ℝ) : ∑ w, M w * (1 / 4 * (tilt w : ℝ) + C) = 3 / 8 + C := by
    have cast (P : Prop) [Decidable P] :
        ((if P then 1 else 0 : ℚ) : ℝ) = if P then 1 else 0 := by
      split <;> simp
    have split (w : Bool × Bool → Bool) : M w * (1 / 4 * (tilt w : ℝ) + C) =
        1 / 4 * (M w * if w (false, false) = false then 1 else 0) +
          1 / 4 * (M w * if w (false, true) = false then 1 else 0) +
          1 / 4 * (M w * if w (true, false) = true then 1 else 0) + C * M w := by
      simp only [tilt, Rat.cast_add, cast]
      ring
    simp only [split, Finset.sum_add_distrib, ← Finset.mul_sum, mass, hM.2.1]
    ring
  let total (w : Bool × Bool → Bool) : ℝ := ∑ i, ∑ j, pairMean μ f (fun h h' => (c h h' : ℝ)) 2
    [false, i, false, w (false, i)] [true, false, j, w (true, j)]
  have below (w : Bool × Bool → Bool) : 1 / 4 * (tilt w : ℝ) + -1 / 4 ≤ total w := by
    have cast := Rat.cast_le (K := ℝ) |>.mpr (low w)
    simp only [Rat.cast_sum, Rat.cast_sub, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] at cast
    refine le_trans (by linarith) (cast.trans (Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => (ends w i j).1))
  have above (w : Bool × Bool → Bool) : total w ≤ 1 / 4 * (tilt w : ℝ) + 1 := by
    have cast := Rat.cast_le (K := ℝ) |>.mpr (high w)
    simp only [Rat.cast_sum, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_one,
      Rat.cast_ofNat] at cast
    exact (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (ends w i j).2).trans cast
  have left := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (below w) (hM.1 w)
  have right := Finset.sum_le_sum fun w (_ : w ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (above w) (hM.1 w)
  rw [average] at left right
  rw [mean]
  constructor <;> linarith

/-- **Both ends occur.** Let every step read one uniform number and return `1` for the least
numbers. Then the chance of a rescue is `1/32`. If the steps without the change return `1` for the
greatest numbers instead, it is `11/32`. -/
theorem fiveSteps_attained :
    pairMean uniformRank (rankedBits fiveChance fun _ => false)
        (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = 1 / 32 ∧
      pairMean uniformRank (rankedBits fiveChance fun h => h.head? == some false)
        (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = 11 / 32 := by
  rw [rescues_cast, pairMean_rankedBits oneFreeBitEach_five.range,
    pairMean_rankedBits oneFreeBitEach_five.range]
  constructor
  · rw [show bitRanked fiveChance (fun _ => false) (fun h h' => (1 - lastBit h) * lastBit h') 5
      [false] [true] = 1 / 32 by decide +kernel]
    norm_num
  · rw [show bitRanked fiveChance (fun h => h.head? == some false)
      (fun h h' => (1 - lastBit h) * lastBit h') 5 [false] [true] = 11 / 32 by decide +kernel]
    norm_num

/-- **The exact range for five later steps.** A number is the chance of a rescue under some sampler
with the kernel of the example exactly when it lies between `1/32` and `11/32`. -/
theorem fiveSteps {r : ℝ} :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsProbabilityMeasure μ ∧ IsSampler (bitKernel fiveChance) 6 μ f ∧
        pairMean μ f (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] = r) ↔
      r ∈ Icc (1 / 32 : ℝ) (11 / 32) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact fiveSteps_mem_Icc hf
  · intro hr
    exact exists_sampler_between (m := 5) (h := [false]) (h' := [true])
      (isRowStochastic_bitKernel oneFreeBitEach_five.range) (rescues fun h => (lastBit h : ℝ)) rfl
      (isSampler_rankedBits oneFreeBitEach_five.range (fun _ => false) 6)
      (isSampler_rankedBits oneFreeBitEach_five.range (fun h => h.head? == some false) 6)
      (by rwa [fiveSteps_attained.1, fiveSteps_attained.2])

/-- **Four cannot be replaced by five.** The statement
`WhichStep.Replay.RescueRangeAttained` is false for `m ≤ 5` in place of `m ≤ 4`. -/
theorem rescueRange_needs_four_steps :
    ¬ ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
      ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
      ∀ {m : ℕ}, m ≤ 5 → ∀ {h h' : List V}, h.length = h'.length → h ≠ h' →
      ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) m h h')
          (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) m h h'),
        ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧
            pairMean μ f (rescues g) m h h' = r := by
  intro all
  obtain ⟨low, high⟩ := fiveSteps_recursion
  obtain ⟨U, _, μ, f, _, hf, eq⟩ := all (isRowStochastic_bitKernel oneFreeBitEach_five.range)
    lastBit_eq_zero_or_one le_rfl (h := [false]) (h' := [true]) rfl (by decide) 0
    (by rw [low, high]; norm_num)
  have := (fiveSteps_mem_Icc hf).1
  rw [eq] at this
  norm_num at this

end WhichStep.Replay.Examples
