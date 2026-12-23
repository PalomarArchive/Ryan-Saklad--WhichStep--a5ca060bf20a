module

public import WhichStep.Replay.LongAveragesStatement

/-! # The cost of excluding only a fraction `1 / T` of all runs -/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (eventMass fairCoin)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (traceMass)

/-- **The logarithm in the bound for one table is necessary.** For the coin agent there is a
single fixed table of answers with the following property for every `T ≥ 16`. Change the first
token to either given value. With probability strictly larger than `1 / T`, the blame exceeds
the long average by at least `√(log T / T) / 32`. -/
def LongAverageRate : Prop :=
  ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
    (F : Option Bool × Option Bool → U → Bool),
    (∀ z, MeasurableFibres (F z)) ∧ (∀ z, IsCalibrated μ (F z) fairCoin) ∧
      ∀ (T : ℕ) (a : Bool), 16 ≤ T →
        1 / T < eventMass (traceMass (fun _ => fairCoin) [] (T + 1)) {s |
          √(Real.log T / T) / 32 ≤
            blame μ (fun h => F (coinState h)) (averageScore coinState headsScore 2 T) s 0 a -
              1 / 2}

end WhichStep.Replay
