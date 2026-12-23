module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.CDF

/-! # Uniform ranks for a real-valued conditional law

These functions model one pair of matched draws. The lower quantile is
totalized at the endpoints of the unit interval, which are null for its
uniform law.
-/

@[expose] public section

namespace WhichStep.Replay.PartnerCDF

open MeasureTheory ProbabilityTheory unitInterval

/-- The cumulative probability at a real observation, as a unit-interval rank. -/
noncomputable def rank (μ : Measure ℝ) (x : ℝ) : I :=
  ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩

/-- The lower quantile at an interior rank. Use zero at the two endpoints. -/
noncomputable def quantile (μ : Measure ℝ) (u : I) : ℝ :=
  if 0 < (u : ℝ) ∧ (u : ℝ) < 1 then sInf {x : ℝ | (u : ℝ) ≤ cdf μ x} else 0

end WhichStep.Replay.PartnerCDF
