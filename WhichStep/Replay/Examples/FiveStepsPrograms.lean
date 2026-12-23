module

public import WhichStep.Replay.Examples.FiveStepsNotExact
public import WhichStep.Replay.RescueFewTokens

/-! # Five later steps: small linear programs find the range

In the example of `FiveStepsNotExact` the recursion over pairs of histories gives `0` and `3/8`, and
the samplers give exactly the numbers between `1/32` and `11/32`. All tokens are bits, so at most
two tokens are possible at each step, and `RescueFewTokens` applies with two and two. Groups of at
most three histories are enough, and the linear programs on them find `1/32` and `11/32`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open Set
open scoped Finset

/-- **Groups of three histories are enough.** For every extreme choice of the first two later steps
at most six groups of at most three histories fit. For all groups that fit, the least value of the
linear programs is `1/32` and the greatest is `11/32`, which are the ends of the range over all
samplers. The recursion alone gives `0` and `3/8` (`fiveSteps_recursion`). -/
theorem fiveSteps_programs :
    (∀ P ∈ extremeLaws (bitKernel fiveChance) [false] [true], ∃ G : HistoryGroups Bool,
      G.Fits P ∧ G.count ≤ 6 ∧ ∀ k < G.count, #(G.group k) ≤ 3) ∧
    ∀ G : TwoStepLaws Bool → HistoryGroups Bool,
      (∀ P ∈ extremeLaws (bitKernel fiveChance) [false] [true], (G P).Fits P) →
      IsLeast (⋃ P ∈ extremeLaws (bitKernel fiveChance) [false] [true],
        (thirdStepProgram (bitKernel fiveChance)
          (pairLow (fun g => {bitKernel fiveChance g}) (fun g => {bitKernel fiveChance g})
            (rescues fun h => (lastBit h : ℝ)) 2) [false] [true] P (G P)).values) (1 / 32) ∧
      IsGreatest (⋃ P ∈ extremeLaws (bitKernel fiveChance) [false] [true],
        (thirdStepProgram (bitKernel fiveChance)
          (pairHigh (fun g => {bitKernel fiveChance g}) (fun g => {bitKernel fiveChance g})
            (rescues fun h => (lastBit h : ℝ)) 2) [false] [true] P (G P)).values) (11 / 32) := by
  have two (p : Bool → ℝ) : #{b | 0 < p b} ≤ 2 := Finset.card_le_univ _
  obtain ⟨-, groups, low, high, le, values, ends⟩ := rescueFewTokens
    (isRowStochastic_bitKernel oneFreeBitEach_five.range) lastBit_eq_zero_or_one
    (h := [false]) (h' := [true]) rfl (by decide) (j := 2) (.inl le_rfl) (two _) (two _)
    (fun _ _ => two _) fun _ _ => two _
  have range : Icc low high = Icc (1 / 32 : ℝ) (11 / 32) := by
    rw [← values]
    exact Set.ext fun r => fiveSteps
  obtain ⟨rfl, rfl⟩ := (Icc_eq_Icc_iff le).mp range
  refine ⟨fun P hP => ?_, ends⟩
  obtain ⟨G, fits, count, width, -⟩ := groups P hP
  exact ⟨G, fits, count, width⟩

end WhichStep.Replay.Examples
