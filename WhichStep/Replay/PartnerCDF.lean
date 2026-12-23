module

public import WhichStep.Replay.PartnerKernelMeasurable

/-! # Inverting a real law by uniform ranks

The two endpoints of the uniform interval have zero mass. On its interior
the totalized inverse coincides with the lower quantile of `WhichStep.Basic.InverseCDF`.
An atomless law has a continuous CDF, so inversion recovers every interior rank.
Transport through the quantile then gives recovery of observations almost surely,
including for laws whose CDF has flat intervals.
-/

@[expose] public section

namespace WhichStep.Replay.PartnerCDF

open MeasureTheory ProbabilityTheory unitInterval Set Basic

variable (μ : Measure ℝ)

/-- At interior ranks the totalization agrees with the real lower quantile. -/
theorem quantile_eq (u : I) (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) :
    quantile μ u = InverseCDF.quantile μ u := by
  rw [quantile, ite_eq_left hu]
  rfl

/-- A real cumulative distribution is measurable as a unit-interval function. -/
theorem measurable_rank : Measurable (rank μ) :=
  (monotone_cdf μ).measurable.subtype_mk

private theorem uniform_coe_law :
    HasLaw ((↑) : I → ℝ) (volume.restrict (Ioo 0 1)) volume := by
  rw [restrict_Ioo_eq_restrict_Icc]
  exact unitInterval.measurePreserving_coe.hasLaw

private theorem interior_ae : ∀ᵐ u : I ∂volume, 0 < (u : ℝ) ∧ (u : ℝ) < 1 := by
  apply ae_of_ae_map uniform_coe_law.aemeasurable (p := fun u ↦ u ∈ Ioo (0 : ℝ) 1)
  rw [uniform_coe_law.map_eq]
  exact ae_restrict_mem measurableSet_Ioo

variable [IsProbabilityMeasure μ]

/-- Extending the lower quantile by zero at the endpoints is measurable. -/
theorem measurable_quantile : Measurable (quantile μ) :=
  (measurable_quantile_kernel (Kernel.const Unit μ)).comp
    ((measurable_const (a := ())).prodMk (measurable_id (α := I)))

/-- Sampling by the lower quantile works for every real probability law. -/
theorem map_quantile : volume.map (quantile μ) = μ := by
  have h := (InverseCDF.hasLaw_quantile μ).comp uniform_coe_law
  exact (h.congr (Y := quantile μ) (interior_ae.mono (quantile_eq μ))).map_eq

variable [NullSingletonClass μ]

/-- Atomlessness gives a right inverse to the CDF at every interior rank. -/
theorem rank_quantile (u : I) (hu : 0 < (u : ℝ) ∧ (u : ℝ) < 1) :
    rank μ (quantile μ u) = u := by
  rw [quantile_eq μ u hu]
  exact Subtype.ext (InverseCDF.cdf_quantile InverseCDF.continuous_cdf hu)

/-- Quantile sampling preserves the original uniform rank almost surely. -/
theorem rank_quantile_ae : ∀ᵐ u ∂volume, rank μ (quantile μ u) = u :=
  interior_ae.mono (rank_quantile μ)

/-- The rank of an observation under an atomless law is uniform. -/
theorem map_rank : μ.map (rank μ) = volume := by
  calc
    μ.map (rank μ) = (volume.map (quantile μ)).map (rank μ) := by rw [map_quantile]
    _ = volume.map (rank μ ∘ quantile μ) :=
      Measure.map_map (measurable_rank μ) (measurable_quantile μ)
    _ = volume.map id := Measure.map_congr (rank_quantile_ae μ)
    _ = volume := Measure.map_id

/-- Inverting a rank recovers the original observation almost surely. -/
theorem quantile_rank_ae : ∀ᵐ x ∂μ, quantile μ (rank μ x) = x := by
  have hm : MeasurableSet {x | quantile μ (rank μ x) = x} :=
    measurableSet_eq_fun ((measurable_quantile μ).comp (measurable_rank μ)) measurable_id
  have h := ae_map_iff (μ := (volume : Measure I)) (measurable_quantile μ).aemeasurable hm
  rw [map_quantile μ] at h
  exact h.mpr ((rank_quantile_ae μ).mono fun _ hu ↦ congrArg (quantile μ) hu)

end WhichStep.Replay.PartnerCDF
