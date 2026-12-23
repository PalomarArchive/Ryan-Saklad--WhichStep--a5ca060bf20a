module

public import WhichStep.Replay.Examples.FourStepsNotExact
public import WhichStep.Replay.OrderedChances

/-! # The order of the histories is needed from the third later token on

`OrderedChances.lean` shows that all values between the two ends of the recursion occur, for every
number of steps, if the chance of success orders the histories from the third later token on. The
fourth later token is too late.

The reason is that the condition is empty at the histories with one token left, because after them
an outcome with the values `0` and `1` takes two values only (`orderedChances_last`). So a condition
from the fourth later token on is also empty in these two examples, where no sampler attains the
lower end.

* Five later steps after one change (`FiveStepsNotExact.lean`): the recursion gives `0`, and every
  sampler at least `1/32`. This is `rescueRange_needs_third_level`.
* Four later steps after the first of two changes in one run (`FourStepsNotExact.lean`): the
  recursion gives `0`, and every sampler at least `1/8`. This is
  `twoChangesRange_needs_third_level`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

/-- **Three cannot be replaced by four for one change.** The statement
`WhichStep.Replay.RescueRangeOfOrderedChances` is false if the histories are ordered only
from the fourth later token on. -/
theorem rescueRange_needs_third_level :
    ¬ ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
      ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
      ∀ {m : ℕ} {h h' : List V}, h.length = h'.length → h ≠ h' →
      OrderedChances K g (h.length + m) {w | Reaches K h w} (h.length + 4) →
      OrderedChances K g (h.length + m) {w | Reaches K h' w} (h.length + 4) →
      ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) m h h')
          (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) m h h'),
        ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧
            pairMean μ f (rescues g) m h h' = r := by
  intro all
  have hK := isRowStochastic_bitKernel oneFreeBitEach_five.range
  obtain ⟨low, high⟩ := fiveSteps_recursion
  obtain ⟨U, _, μ, f, _, hf, eq⟩ := all hK lastBit_eq_zero_or_one (m := 5) (h := [false])
    (h' := [true]) rfl (by decide) (orderedChances_last hK lastBit_eq_zero_or_one le_rfl _)
    (orderedChances_last hK lastBit_eq_zero_or_one le_rfl _) 0 (by rw [low, high]; norm_num)
  have := (fiveSteps_mem_Icc hf).1
  rw [eq] at this
  norm_num at this

/-- **Three cannot be replaced by four for two changes in one run.** The statement
`WhichStep.Replay.TwoChangesRangeOfOrderedChances` is false if the histories are ordered
only from the fourth later token on. -/
theorem twoChangesRange_needs_third_level :
    ¬ ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
      ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
      ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
      ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
        OrderedChances K g T {w | Reaches K (before [] s t ++ [a]) w} (t.val + 4) →
        OrderedChances K g T {w | Reaches K (before [] s t' ++ [a']) w} (t.val + 4) →
      ∀ r ∈ Icc (pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] [])
          (pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] []),
        ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
            pairBlame μ f (rescues g) s t a t' a' = r := by
  intro all
  obtain ⟨low, high⟩ := fourSteps_recursion
  obtain ⟨U, _, μ, f, _, hf, eq⟩ := all fourKernel_stochastic lastBit_eq_zero_or_one fourRun
    fourRun_pos 0 1 true true (by decide) (by decide) (by decide) (by decide)
    (orderedChances_last fourKernel_stochastic lastBit_eq_zero_or_one le_rfl _)
    (orderedChances_last fourKernel_stochastic lastBit_eq_zero_or_one le_rfl _) 0
    (by rw [low, high]; norm_num)
  have := (fourSteps_mem_Icc hf).1
  rw [eq] at this
  norm_num at this

end WhichStep.Replay.Examples
