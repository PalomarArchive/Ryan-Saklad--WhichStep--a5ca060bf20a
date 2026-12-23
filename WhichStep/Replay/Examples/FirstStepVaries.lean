module

public import WhichStep.Replay.Examples.FiveStepsNotExact
public import WhichStep.Replay.FirstStepVaries

/-! # Runs that differ at the changed step: bounds that no sampler attains

The runs draw one of two tokens at the changed step, `some false` or `some true`, with probability
one half each. The change puts a third token there, `none`. Four more tokens follow. How often does
the change save a failed run?

The example is that of `FiveStepsNotExact.lean`, one step shorter. There the change is made at
step 1, and step 2 of the run is a fair bit `i`. Here the token of the changed step plays the part
of `i`. A run that starts with `some i` goes on like a run there that starts with `0, i`, and the
replay goes on like a run there that starts with `1, 0` (`asFive`).

| the chance that a failed run is saved | least |
|---|---|
| in the recursion | `0` |
| under a sampler | `1/32` |

So for runs that differ at the changed step the recursion is exact for at most three later steps
(`WhichStep.Replay.rescueRateRange`), and not always for four
(`rescueRateNeedsThreeSteps`).

*Proof.* Every sampler for the kernel here gives a sampler for the kernel there with the same chance
(`fiveSampler`, `rescueRate_eq_pairMean_fiveSampler`), and there the chance is at least `1/32`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec_apply_false bernoulliVec_apply_true
  isProbVec_pushMass pushMass)
open Basic.Sampling (IsCalibrated MeasurableFibres uniformRank)
open Basic.Sequence (TokenKernel)
open Basic.Coupling (outcomeTable_integral)

universe v

/-! ### The kernel -/

/-- The history in the example with five later steps for which a history stands. The first token
`some i` stands for the bits `0, i`, and the first token `none` stands for the bits `1, 0`. The
later tokens are bits. A later token `none` never occurs, and it is read as `0`. -/
def asFive : List (Option Bool) → List Bool
  | [] => []
  | none :: r => true :: false :: r.map (·.getD false)
  | some i :: r => false :: i :: r.map (·.getD false)

/-- One more token of the history is one more bit there. -/
theorem asFive_append {h : List (Option Bool)} (ne : h ≠ []) (x : Option Bool) :
    asFive (h ++ [x]) = asFive h ++ [x.getD false] := by
  match h, ne with
  | none :: r, _ => simp [asFive]
  | some i :: r, _ => simp [asFive]

/-- The kernel of the example. The next token is a bit, and its law is that of the next bit in the
example with five later steps. -/
noncomputable def varyKernel : TokenKernel (Option Bool) :=
  fun h => pushMass some (bitKernel fiveChance (asFive h))

/-- The token `some b` has the probability of the bit `b` in the example with five later steps. -/
private theorem varyKernel_some (h : List (Option Bool)) (b : Bool) :
    varyKernel h (some b) = bitKernel fiveChance (asFive h) b := by
  simp [varyKernel, pushMass]

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_varyKernel : IsRowStochastic varyKernel := fun _ =>
  isProbVec_pushMass _ (isRowStochastic_bitKernel oneFreeBitEach_five.range _)

/-- At the changed step the run draws `some false` or `some true`, with probability one half
each. -/
theorem varyKernel_first (i : Bool) : varyKernel [] (some i) = 1 / 2 := by
  have chance : fiveChance [] = 1 / 2 := rfl
  rw [varyKernel_some, asFive, bitKernel, chance]
  cases i
  · rw [bernoulliVec_apply_false]
    norm_num
  · rw [bernoulliVec_apply_true]
    norm_num

/-- The outcome of a run: `1` if its last token is `some true`, and `0` otherwise. -/
noncomputable def varyOutcome (h : List (Option Bool)) : ℝ := (lastBit (asFive h) : ℝ)

/-! ### The recursion -/

/-- After the first token the recursion returns at most what it returns in the example with five
later steps. -/
private theorem pairLow_varyKernel_le (c : List Bool → List Bool → ℝ) (n : ℕ)
    {h h' : List (Option Bool)} (ne : h ≠ []) (ne' : h' ≠ []) :
    pairLow (fun g => {varyKernel g}) (fun g => {varyKernel g})
        (fun g g' => c (asFive g) (asFive g')) n h h' ≤
      pairLow (fun g => {bitKernel fiveChance g}) (fun g => {bitKernel fiveChance g}) c n
        (asFive h) (asFive h') := by
  induction n generalizing h h' with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨J, hJ, eq⟩ := exists_coupling_pairLow_kernel
      (isRowStochastic_bitKernel oneFreeBitEach_five.range) c n (asFive h) (asFive h')
    have least := pairLow_succ_le (Q := fun g => {varyKernel g}) (Q' := fun g => {varyKernel g})
      (h := h) (h' := h')
      (fun p hp => by rw [mem_singleton_iff.mp hp]; exact isRowStochastic_varyKernel h) rfl rfl
      (hJ.outcomeTable some some) (fun g g' => c (asFive g) (asFive g')) n
    rw [outcomeTable_integral] at least
    rw [eq]
    refine least.trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
      mul_le_mul_of_nonneg_left ?_ (hJ.nonneg b b'))
    refine (ih (by simp) (by simp)).trans (le_of_eq ?_)
    rw [asFive_append ne, asFive_append ne']
    rfl

/-- **The recursion gives `0`.** -/
theorem rescueRateLow_varyKernel : rescueRateLow varyKernel varyOutcome none 4 [] = 0 := by
  refine Finset.sum_eq_zero fun b hb => mul_eq_zero_of_right _ (le_antisymm ?_ ?_)
  · obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.mp (Finset.mem_erase.mp hb).1
    refine (pairLow_varyKernel_le (rescues fun h => (lastBit h : ℝ)) 4 (h := [some i])
      (h' := [none]) (by simp) (by simp)).trans (le_of_eq ?_)
    rw [rescues_cast, pairLow_bits oneFreeBitEach_five.range]
    have zero : ∀ i, bitLow fiveChance (fun h h' => (1 - lastBit h) * lastBit h') 4 [false, i]
        [true, false] = 0 := by decide +kernel
    exact (congrArg _ (zero i)).trans Rat.cast_zero
  · exact (le_max_left _ _).trans (max_zero_sub_le_pairLow isRowStochastic_varyKernel
      (fun h => lastBit_eq_zero_or_one (asFive h)) _ _ _)

/-! ### Every sampler -/

/-- The history that stands for a history in the example with five later steps, if there is one. -/
def fromFive : List Bool → Option (List (Option Bool))
  | false :: i :: r => some (some i :: r.map some)
  | true :: false :: r => some (none :: r.map some)
  | _ => none

/-- `asFive` undoes `fromFive`, and the history there is one token longer. -/
private theorem asFive_of_fromFive {g : List Bool} {h : List (Option Bool)}
    (eq : fromFive g = some h) : asFive h = g ∧ h.length + 1 = g.length := by
  unfold fromFive at eq
  split at eq
  · cases eq
    simp [asFive, Function.comp_def]
  · cases eq
    simp [asFive, Function.comp_def]
  · cases eq

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List (Option Bool) → U → Option Bool}

/-- A sampler for the example with five later steps. After a history for which some history stands
here, it answers as `f`. After the other histories it reads a second noise, a uniform number. -/
noncomputable def fiveSampler (f : List (Option Bool) → U → Option Bool) (g : List Bool)
    (p : U × ℝ) : Bool :=
  match fromFive g with
  | some h => (f h p.1).getD false
  | none => rankedBits fiveChance (fun _ => false) g p.2

/-- The sampler has the kernel of the example with five later steps. -/
theorem isSampler_fiveSampler (hf : IsSampler varyKernel 5 μ f) :
    IsSampler (bitKernel fiveChance) 6 (μ.prod uniformRank) (fiveSampler f) := by
  have other := isSampler_rankedBits oneFreeBitEach_five.range (fun _ => false) 6
  have fibres (h : List (Option Bool)) : MeasurableFibres fun z => (f h z).getD false :=
    fun b => (hf.fibres h).measurableSet_preimage {x | x.getD false = b}
  constructor
  · intro g b
    unfold fiveSampler
    split
    · rename_i h _
      exact measurable_fst (fibres h b)
    · exact measurable_snd (other.fibres g b)
  · intro g hg
    unfold fiveSampler
    split
    · rename_i h eq
      obtain ⟨rfl, len⟩ := asFive_of_fromFive eq
      refine IsCalibrated.comp_measurePreserving measurePreserving_fst (fibres h) fun b => ?_
      have law := hf.law h (by omega)
      rw [← varyKernel_some, ← law (some b)]
      refine measureReal_congr ?_
      filter_upwards [ae_exists_draw law] with z hz
      obtain ⟨x, hx⟩ := hz
      rw [hx, Option.getD_some, Option.some_inj]
    · exact IsCalibrated.comp_measurePreserving measurePreserving_snd (other.fibres g)
        (other.law g hg)

/-- After the first step the two samplers give every question the same mean. -/
private theorem pairMean_fiveSampler (hf : IsSampler varyKernel 5 μ f)
    (c : List Bool → List Bool → ℝ) (n : ℕ) (i : Bool) (r r' : List Bool) (len : r.length + n ≤ 4)
    (len' : r'.length + n ≤ 4) :
    pairMean (μ.prod uniformRank) (fiveSampler f) c n (false :: i :: r) (true :: false :: r') =
      pairMean μ f (fun h h' => c (asFive h) (asFive h')) n (some i :: r.map some)
        (none :: r'.map some) := by
  induction n generalizing r r' with
  | zero => simp [pairMean_zero, asFive, Function.comp_def]
  | succ n ih =>
    rw [pairMean_succ (isSampler_fiveSampler hf).fibres, pairMean_succ hf.fibres]
    have first := integral_fun_fst (μ := μ) (ν := uniformRank) fun z =>
      pairMean (μ.prod uniformRank) (fiveSampler f) c n
        (false :: i :: r ++ [(f (some i :: r.map some) z).getD false])
        (true :: false :: r' ++ [(f (none :: r'.map some) z).getD false])
    rw [probReal_univ, one_smul] at first
    refine first.trans (integral_congr_ae ?_)
    filter_upwards [ae_exists_draw (hf.law (some i :: r.map some) (by simp; omega)),
      ae_exists_draw (hf.law (none :: r'.map some) (by simp; omega))] with z hz hz'
    obtain ⟨b, hb⟩ := hz
    obtain ⟨b', hb'⟩ := hz'
    simp only [hb, hb', Option.getD_some]
    have next := ih (r ++ [b]) (r' ++ [b']) (by simp; omega) (by simp; omega)
    simpa using next

/-- **The same chance with one step more.** The chance that the change saves a failed run is the
chance of a rescue in the example with five later steps, under the sampler `fiveSampler f`. -/
theorem rescueRate_eq_pairMean_fiveSampler (hf : IsSampler varyKernel 5 μ f) :
    rescueRate μ f varyOutcome none 4 [] = pairMean (μ.prod uniformRank) (fiveSampler f)
      (rescues fun h => (lastBit h : ℝ)) 5 [false] [true] := by
  have five := isSampler_fiveSampler hf
  rw [rescueRate_eq_sum (g := varyOutcome) (fun h => lastBit_eq_zero_or_one (asFive h)) none 4 []
    hf, pairMean_succ_eq_sum five.fibres]
  -- the first bits of the two runs: a fair bit and `0`
  have law := (five.law [false] (by simp)).isCoupling (five.law [true] (by simp))
    (five.fibres _) (five.fibres _)
  have none (b : Bool) : Basic.Sampling.sharedNoiseTable (μ.prod uniformRank)
      (fiveSampler f [false]) (fiveSampler f [true]) b true = 0 := by
    refine law.eq_zero_of_right_eq_zero ?_ b
    have chance : fiveChance [true] = 0 := rfl
    rw [bitKernel, chance, bernoulliVec_apply_true, Rat.cast_zero]
  have fair (b : Bool) : Basic.Sampling.sharedNoiseTable (μ.prod uniformRank)
      (fiveSampler f [false]) (fiveSampler f [true]) b false = 1 / 2 := by
    have row := law.row b
    have chance : fiveChance [false] = 1 / 2 := rfl
    rw [Fintype.sum_bool, none, zero_add, bitKernel, chance] at row
    rw [row]
    cases b
    · rw [bernoulliVec_apply_false]
      norm_num
    · rw [bernoulliVec_apply_true]
      norm_num
  have erase : (Finset.univ.erase (Option.none : Option Bool)) = {some true, some false} := by
    decide
  rw [erase, Finset.sum_pair (by decide)]
  simp only [Fintype.sum_bool, none, fair, varyKernel_first, zero_mul, zero_add]
  have next (i : Bool) := pairMean_fiveSampler hf (rescues fun h => (lastBit h : ℝ)) 4 i [] []
    (by simp) (by simp)
  exact congrArg₂ (· + ·) (congrArg _ (next true).symm) (congrArg _ (next false).symm)

/-- **Three cannot be replaced by four.** The runs draw one of two tokens at the changed step, and
the change puts a third token there. Four more tokens follow. The recursion gives the lower bound
`0`, and every sampler with the kernel of the example saves a failed run with probability at least
`1/32`. -/
theorem rescueRateNeedsThreeSteps : RescueRateNeedsThreeSteps.{v} := by
  refine ⟨varyKernel, varyOutcome, isRowStochastic_varyKernel,
    fun h => lastBit_eq_zero_or_one (asFive h), varyKernel_first, rescueRateLow_varyKernel, ?_⟩
  intro U _ μ _ f hf
  rw [rescueRate_eq_pairMean_fiveSampler hf]
  exact (fiveSteps_mem_Icc (isSampler_fiveSampler hf)).1

end WhichStep.Replay.Examples
