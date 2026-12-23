module

public import WhichStep.Replay.RescueIncompatibleKernel

/-! # A common pair of bit tables for all items and bins

The run chooses an item and then two bits. Its replay chooses a bin, a blank and one bit.
If the cost is nonnegative and has zero mean, one choice of the last noise gives compatible
answers simultaneously for both values of the second bit and almost every first draw.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open MeasureTheory
open Basic.Probability (pushMass uniformVec)
open Basic.Sequence (TokenKernel)

variable {V X Y U : Type*} [Fintype V] [DecidableEq V] [Countable X] [Countable Y]
  [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {K : TokenKernel V} {f : List V → U → V} {cost : List V → List V → ℝ}

/-- A single choice of the last bits works for all item and bin pairs that meet with
positive probability. The run has two answers per item and the replay has one per bin. -/
theorem exists_claim_bits {a b blank : V} {item : X → V} {bin : Y → V} {bit : Bool → V}
    (hf : IsSampler K 4 μ f)
    (coin : ∀ x, K [a, item x] = pushMass bit (uniformVec Bool))
    (fixed : ∀ y, K [b, bin y] = Pi.single blank 1)
    (run : ∀ x c, K [a, item x, bit c] = pushMass bit (uniformVec Bool))
    (replay : ∀ y, K [b, bin y, blank] = pushMass bit (uniformVec Bool))
    (nonneg : ∀ w w', 0 ≤ cost w w') (zero : pairMean μ f cost 3 [a] [b] = 0) :
    ∃ (i : X → Bool → Bool) (j : Y → Bool), ∀ᵐ z ∂μ, ∀ x y,
      f [a] z = item x → f [b] z = bin y → ∀ c,
        cost [a, item x, bit c, bit (i x c)] [b, bin y, blank, bit (j y)] = 0 := by
  let Good (x : X) (y : Y) := pairMean μ f cost 2 [a, item x] [b, bin y] = 0
  have step₁ : ∀ᵐ z ∂μ, pairMean μ f cost 2 [a, f [a] z] [b, f [b] z] = 0 :=
    ae_pairMean_eq_zero hf.fibres nonneg zero
  have step₂ {x : X} {y : Y} (good : Good x y) (c : Bool) :
      pairMean μ f cost 1 [a, item x, bit c] [b, bin y, blank] = 0 := by
    have right := hf.law [b, bin y] (by simp)
    have left := hf.law [a, item x] (by simp)
    rw [fixed] at right
    rw [coin] at left
    obtain ⟨z, hx, eq, hy⟩ := exists_mem_of_ae
      ((ae_pairMean_eq_zero hf.fibres nonneg good).and (ae_eq_of_single (hf.fibres _) right))
      (measureReal_draw_ne_zero left c)
    rw [show f [a, item x] z = bit c from hx, hy] at eq
    exact eq
  have step₃ : ∀ᵐ z ∂μ, ∀ x y c, Good x y →
      cost [a, item x, bit c, f [a, item x, bit c] z]
        [b, bin y, blank, f [b, bin y, blank] z] = 0 := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun y => ae_all_iff.mpr fun c => ?_
    by_cases good : Good x y
    · filter_upwards [ae_pairMean_eq_zero hf.fibres nonneg (step₂ good c)] with z hz _
      rw [pairMean_zero] at hz
      exact hz
    · exact .of_forall fun _ h => absurd h good
  have left : ∀ᵐ z ∂μ, ∀ x c, ∃ i, f [a, item x, bit c] z = bit i := by
    refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun c => ?_
    have law := hf.law [a, item x, bit c] (by simp)
    rw [run] at law
    exact ae_exists_draw law
  have right : ∀ᵐ z ∂μ, ∀ y, ∃ j, f [b, bin y, blank] z = bit j := by
    refine ae_all_iff.mpr fun y => ?_
    have law := hf.law [b, bin y, blank] (by simp)
    rw [replay] at law
    exact ae_exists_draw law
  obtain ⟨u, good, hi, hj⟩ := (step₃.and (left.and right)).exists
  choose i hi using hi
  choose j hj using hj
  refine ⟨i, j, ?_⟩
  filter_upwards [step₁] with z hz x y hx hy c
  rw [hx, hy] at hz
  rw [← hi, ← hj]
  exact good x y c hz

end WhichStep.Replay.LiteralBins
