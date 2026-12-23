module

public import WhichStep.Basic.InverseCDF
public import WhichStep.Replay.PartnerCDFStatement

/-! # Joint measurability of conditional ranks and quantiles

The history is an arbitrary measurable parameter. No atomlessness assumption
is needed for either direction of the coordinate change to be measurable.
-/

@[expose] public section

namespace WhichStep.Replay.PartnerCDF

open MeasureTheory ProbabilityTheory unitInterval Set

variable {H : Type*} [MeasurableSpace H] (κ : Kernel H ℝ) [IsMarkovKernel κ]

/-- The conditional CDF is measurable in both history and threshold, since
the ordering relation is a measurable set in the product space. -/
theorem measurable_cdf_kernel :
    Measurable (fun p : H × ℝ ↦ cdf (κ p.1) p.2) := by
  simp_rw [ProbabilityTheory.cdf_eq_real, measureReal_def]
  have hs : MeasurableSet {p : (H × ℝ) × ℝ | p.2 ≤ p.1.2} :=
    measurableSet_le measurable_snd measurable_fst.snd
  exact (Kernel.measurable_kernel_prodMk_left (κ := κ.prodMkRight ℝ) hs).ennreal_toReal

/-- The conditional rank is a jointly measurable function into the unit interval. -/
theorem measurable_rank_kernel :
    Measurable (fun p : H × ℝ ↦ rank (κ p.1) p.2) :=
  (measurable_cdf_kernel κ).subtype_mk

/-- The lower quantile of each conditional law, extended by zero at the
endpoints, is jointly measurable in the history and the uniform draw. -/
theorem measurable_quantile_kernel :
    Measurable (fun p : H × I ↦ quantile (κ p.1) p.2) := by
  apply measurable_of_Iic
  intro x
  have hu : Measurable (fun p : H × I ↦ (p.2 : ℝ)) := measurable_snd.subtype_coe
  have hx : Measurable (fun p : H × I ↦ cdf (κ p.1) x) :=
    (measurable_cdf_kernel κ).comp (measurable_fst.prodMk measurable_const)
  let S : Set (H × I) := {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1}
  have hs : MeasurableSet S :=
    (measurableSet_lt measurable_const hu).inter (measurableSet_lt hu measurable_const)
  have he :
      (fun p : H × I ↦ quantile (κ p.1) p.2) ⁻¹' Iic x =
      (S ∩ {p | (p.2 : ℝ) ≤ cdf (κ p.1) x}) ∪ (Sᶜ ∩ { _p | (0 : ℝ) ≤ x }) := by
    ext p
    change (if p ∈ S then sInf {z : ℝ | (p.2 : ℝ) ≤ cdf (κ p.1) z} else 0) ≤ x ↔
      (p ∈ S ∧ (p.2 : ℝ) ≤ cdf (κ p.1) x) ∨ (p ∉ S ∧ (0 : ℝ) ≤ x)
    by_cases hp : p ∈ S
    · simp only [hp, ite_true, true_and, not_true_eq_false, false_and, or_false]
      exact Basic.InverseCDF.quantile_le_iff hp
    · simp only [hp, ite_false, false_and, not_false_eq_true, true_and, false_or]
  rw [he]
  exact (hs.inter (measurableSet_le hu hx)).union
    (hs.compl.inter (measurableSet_le measurable_const measurable_const))

end WhichStep.Replay.PartnerCDF
