module

public import WhichStep.Basic.Coupling
public import WhichStep.Basic.Processes

/-! # The inverse distribution function as a sampler -/

@[expose] public section

section

/-! ## The generalized inverse of the cumulative distribution function

Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under the Apache License, Version 2.0. See LICENSE at the project root.

This section adapts Raphael Coelho's quantile and probability integral transform results
from MathFin. The selection of declarations, imports and namespace have been changed for
this project.
-/

namespace WhichStep.Basic.InverseCDF

open MeasureTheory ProbabilityTheory Set Filter Topology

/-- The generalized inverse is given by
`quantile μ p = inf {x | p ≤ cdf μ x}`. Its values are meaningful for `p ∈ (0, 1)`, where the set
is nonempty and bounded below. -/
noncomputable def quantile (μ : Measure ℝ) (p : ℝ) : ℝ :=
  sInf {x | p ≤ cdf μ x}

variable {μ : Measure ℝ} {p x : ℝ}

/-! ### The Galois connection with the CDF -/

/-- For `p < 1` some `x` has `p ≤ F x`, because `F → 1` at `+∞`. -/
lemma nonempty_setOf_le_cdf (hp : p < 1) : {x | p ≤ cdf μ x}.Nonempty :=
  (tendsto_cdf_atTop μ |>.eventually_const_lt hp).exists.imp fun _ ↦ le_of_lt

/-- For `0 < p` the set `{x | p ≤ F x}` is bounded below, because `F → 0` at `-∞`. -/
lemma bddBelow_setOf_le_cdf (hp : 0 < p) : BddBelow {x | p ≤ cdf μ x} := by
  obtain ⟨b, hb⟩ := (tendsto_cdf_atBot μ |>.eventually_lt_const hp).exists
  exact ⟨b, fun x hx ↦ le_of_not_gt fun hxb ↦ (hx.trans (monotone_cdf μ hxb.le)).not_gt hb⟩

/-- Right-continuity of `F` keeps the infimum inside the set: `p ≤ F (quantile μ p)`. -/
lemma le_cdf_quantile (hp : p ∈ Ioo 0 1) : p ≤ cdf μ (quantile μ p) := by
  refine ge_of_tendsto (((cdf μ).right_continuous _).mono Ioi_subset_Ici_self) ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  obtain ⟨x, hx, hxy⟩ := exists_lt_of_csInf_lt (nonempty_setOf_le_cdf hp.2) hy
  exact hx.trans (monotone_cdf μ hxy.le)

/-- **The Galois connection** between the quantile function and the CDF: for `p ∈ (0, 1)`,
`quantile μ p ≤ x ↔ p ≤ F x`. -/
theorem quantile_le_iff (hp : p ∈ Ioo 0 1) : quantile μ p ≤ x ↔ p ≤ cdf μ x :=
  ⟨fun h ↦ (le_cdf_quantile hp).trans (monotone_cdf μ h),
    fun h ↦ csInf_le (bddBelow_setOf_le_cdf hp.1) h⟩

/-- The Galois connection read contrapositively: `x < quantile μ p ↔ F x < p`. The quantile is
the threshold of the CDF against `p`. -/
theorem lt_quantile_iff (hp : p ∈ Ioo 0 1) : x < quantile μ p ↔ cdf μ x < p := by
  simpa only [not_le] using (quantile_le_iff hp).not

/-- The quantile function is monotone on `(0, 1)`. -/
lemma monotoneOn_quantile : MonotoneOn (quantile μ) (Ioo 0 1) := fun _ hp _ hq hpq ↦
  (quantile_le_iff hp).2 (hpq.trans (le_cdf_quantile hq))

/-- Monotone on `(0, 1)`, hence measurable for the uniform law there. -/
lemma aemeasurable_quantile : AEMeasurable (quantile μ) (volume.restrict (Ioo 0 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo monotoneOn_quantile

/-- The uniform law on `(0, 1)` gives `(-∞, c]` mass `c` for `c ∈ [0, 1]`. -/
theorem uniformIoo_Iic {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) :
    volume.restrict (Ioo (0 : ℝ) 1) (Iic c) = ENNReal.ofReal c := by
  rw [Measure.restrict_apply measurableSet_Iic]
  rcases h1.lt_or_eq with h1 | rfl
  · rw [show Iic c ∩ Ioo 0 1 = Ioc 0 c by
      ext p; exact ⟨fun h ↦ ⟨h.2.1, h.1⟩, fun h ↦ ⟨h.2, h.1, h.2.trans_lt h1⟩⟩]
    simp
  · rw [inter_eq_right.2 (Ioo_subset_Ioc_self.trans Ioc_subset_Iic_self)]
    simp

/-- **The quantile transform.** Under the uniform law on `(0, 1)`, the quantile function of a
probability measure `μ` has law `μ`: every law on `ℝ` is the image of the uniform law under its
own quantile function. -/
theorem hasLaw_quantile (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    HasLaw (quantile μ) μ (volume.restrict (Ioo 0 1)) where
  aemeasurable := aemeasurable_quantile
  map_eq := by
    refine Measure.ext_of_Iic _ _ fun a ↦ ?_
    have hset : quantile μ ⁻¹' Iic a ∩ Ioo 0 1 = Iic (cdf μ a) ∩ Ioo 0 1 := by
      ext p
      exact ⟨fun h ↦ ⟨(quantile_le_iff h.2).1 h.1, h.2⟩,
        fun h ↦ ⟨(quantile_le_iff h.2).2 h.1, h.2⟩⟩
    rw [Measure.map_apply_of_aemeasurable aemeasurable_quantile measurableSet_Iic,
      Measure.restrict_apply' measurableSet_Ioo, hset, ← Measure.restrict_apply measurableSet_Iic,
      uniformIoo_Iic (cdf_nonneg μ a) (cdf_le_one μ a), ofReal_cdf]

/-- A law without atoms has a continuous CDF: the jump of `F` at `x` is the mass of `{x}`. -/
theorem continuous_cdf [IsProbabilityMeasure μ] [NullSingletonClass μ] : Continuous (cdf μ) := by
  refine continuous_iff_continuousAt.2 fun x ↦ continuousAt_iff_continuous_left_right.2
    ⟨?_, (cdf μ).right_continuous x⟩
  rw [continuousWithinAt_Iio_iff_Iic.symm,
    (monotone_cdf μ).continuousWithinAt_Iio_iff_leftLim_eq]
  have hjump := (cdf μ).measure_singleton x
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at hjump
  exact le_antisymm ((monotone_cdf μ).leftLim_le le_rfl) hjump

/-- If `F` is continuous, `F ∘ quantile μ` is the identity on `(0, 1)`. -/
theorem cdf_quantile (hF : Continuous (cdf μ)) (hp : p ∈ Ioo 0 1) :
    cdf μ (quantile μ p) = p := by
  refine le_antisymm (le_of_tendsto ((hF.tendsto _).mono_left
    (nhdsWithin_le_nhds (s := Iio (quantile μ p)))) ?_) (le_cdf_quantile hp)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact ((lt_quantile_iff hp).1 hy).le

end WhichStep.Basic.InverseCDF

end

section

/-! ## Stochastic dominance and the inverse-CDF coupling -/

open MeasureTheory Set Finset Function
open scoped ENNReal

noncomputable section

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.InverseCDF

/-- Stochastic dominance means the edited cumulative mass is no larger at
every cut of the fixed order. -/
def Dominated {n : ℕ} (p q : Fin n → ℝ) : Prop :=
  ∀ k : ℕ, Sampling.cumulative q k ≤ Sampling.cumulative p k

/-- The inverse CDF of every draw in the half-open unit interval is
monotone exactly for the stochastic dominance order. -/
theorem inverse_cdf_monotone_iff {n : ℕ} (p q : Fin (n+1) → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    (∀ u ∈ Set.Ico (0 : ℝ) 1, Sampling.inverseCDF p u ≤ Sampling.inverseCDF q u) ↔ Dominated p q := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  constructor
  · intro monotone k
    by_contra! down
    have nonneg : 0 ≤ Sampling.cumulative p k := by
      unfold Sampling.cumulative
      exact Finset.sum_nonneg fun i _ => by split <;> simp [hp i]
    have bound : Sampling.cumulative q k ≤ 1 := by
      rw [← qm]; unfold Sampling.cumulative
      exact Finset.sum_le_sum fun i _ => by split <;> simp [hq i]
    have hu : Sampling.cumulative p k ∈ Set.Ico (0 : ℝ) 1 := ⟨nonneg, down.trans_le bound⟩
    have hq' := (Sampling.inverseCDF_val_lt_iff q ⟨hq, qm⟩ hu k).mpr down
    have hp' := (Sampling.inverseCDF_val_lt_iff p ⟨hp, pm⟩ hu k).mp
      ((Fin.val_le_of_le (monotone _ hu)).trans_lt hq')
    exact hp'.false
  · intro dominance u hu
    by_contra! down
    have hq' := (Sampling.inverseCDF_val_lt_iff q ⟨hq, qm⟩ hu _).mp
      (show (Sampling.inverseCDF q u).val < (Sampling.inverseCDF p u).val from down)
    have hp' := (Sampling.inverseCDF_val_lt_iff p ⟨hp, pm⟩ hu _).mpr (hq'.trans_le (dominance _))
    exact hp'.false

end WhichStep.Basic.InverseCDF

end

end

section

/-! ## Every dominance-monotone exact sampler uses one uniform rank -/

open MeasureTheory Set Finset
open scoped unitInterval ENNReal

noncomputable section

namespace WhichStep.Basic.InverseCDF

open Probability (toPMF ofPMF ofPMF_nonneg sum_ofPMF)

variable {Ω : Type*} [MeasurableSpace Ω]

private theorem cumulative_full {n : ℕ} (p : PMF (Fin n)) {k : ℕ} (hk : n ≤ k) :
    Sampling.cumulative (ofPMF p) k = 1 := by
  simp [Sampling.cumulative, show ∀ i : Fin n, i.val < k from fun i => i.isLt.trans_le hk, sum_ofPMF]

variable {n : ℕ}
local notation "Tok" => Fin (n + 2)
local notation "topToken" => (Fin.last (n + 1) : Tok)

private def anchorWeight (a : Tok) (s : I) (i : Tok) : ℝ :=
  (if i = a then (s : ℝ) else 0) + (if i = topToken then 1 - (s : ℝ) else 0)

private theorem anchorWeight_nonneg (a : Tok) (s : I) (i : Tok) : 0 ≤ anchorWeight a s i := by
  unfold anchorWeight
  apply add_nonneg <;> split
  · exact s.property.1
  · exact le_rfl
  · exact sub_nonneg.mpr s.property.2
  · exact le_rfl

private theorem anchorWeight_sum (a : Tok) (s : I) : ∑ i, anchorWeight a s i = 1 := by
  simp [anchorWeight, Finset.sum_add_distrib]

/-- The two-point test at a cut places the lower mass on the designated
token and all remaining mass on the final token. -/
private def anchor (a : Tok) (s : I) : PMF Tok :=
  toPMF (anchorWeight a s) (.mk (anchorWeight_nonneg a s) (anchorWeight_sum a s))

private theorem anchor_weight (a : Tok) (s : I) (i : Tok) : ofPMF (anchor a s) i = anchorWeight a s i :=
  Probability.toPMF_apply_toReal _ i

private theorem anchor_cumulative (a : Tok) (s : I) (k : ℕ) :
    Sampling.cumulative (ofPMF (anchor a s)) k =
      (if a.val < k then (s : ℝ) else 0) + (if n+1 < k then 1 - (s : ℝ) else 0) := by
  have term (i : Tok) :
      (if i.val < k then ofPMF (anchor a s) i else 0) =
      (if i = a then (if a.val < k then (s : ℝ) else 0) else 0) +
        (if i = topToken then (if n+1 < k then 1 - (s : ℝ) else 0) else 0) := by
    rw [anchor_weight]
    have masked (j : Tok) (v : ℝ) :
        (if i.val < k then (if i = j then v else 0) else 0) =
          (if i = j then (if j.val < k then v else 0) else 0) := by
      by_cases h : i = j <;> simp [h]
    unfold anchorWeight
    calc
      _ = (if i.val < k then (if i = a then (s : ℝ) else 0) else 0) +
        (if i.val < k then (if i = topToken then 1 - (s : ℝ) else 0) else 0) := by
        split <;> simp
      _ = _ := by rw [masked a, masked topToken]; rfl
  simp [Sampling.cumulative, term, Finset.sum_add_distrib]

/-- Every pair ordered by their finite CDFs is almost surely sampled in
the same token order. -/
def DominanceMonotone {n : ℕ} {ν : Measure Ω} (sampler : Coupling.ExactSampler (Fin n) Ω ν) : Prop :=
  ∀ p q : PMF (Fin n), Dominated (ofPMF p) (ofPMF q) →
    ∀ᵐ w ∂ν, sampler.draw p w ≤ sampler.draw q w

variable {ν : Measure Ω} [IsProbabilityMeasure ν] (sampler : Coupling.ExactSampler (Fin (n+2)) Ω ν)

private def cutEvent (p : PMF Tok) (k : ℕ) : Set Ω := {w | (sampler.draw p w).val < k}

omit [IsProbabilityMeasure ν] in
private theorem cutEvent_meas (p : PMF Tok) (k : ℕ) : MeasurableSet (cutEvent sampler p k) :=
  (sampler.exactLaw p).measurable (Set.toFinite {i : Tok | i.val < k}).measurableSet

private theorem cutEvent_mass (p : PMF Tok) (k : ℕ) :
    ν.real (cutEvent sampler p k) = Sampling.cumulative (ofPMF p) k := by
  classical
  let S := Finset.univ.filter (fun i : Tok => i.val < k)
  have event : cutEvent sampler p k = sampler.draw p ⁻¹' (S : Set Tok) := by ext w; simp [cutEvent, S]
  have atom (i : Tok) : ν.real (sampler.draw p ⁻¹' {i}) = ofPMF p i := by
    rw [(sampler.exactLaw p).measureReal_preimage (measurableSet_singleton i).nullMeasurableSet,
      measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _)]
    rfl
  rw [event, ← sum_measureReal_preimage_singleton]
  · simp [atom, S, Sampling.cumulative, Finset.sum_filter]
  · exact fun i _ => (sampler.exactLaw p).measurable (measurableSet_singleton i)

omit [IsProbabilityMeasure ν] in
private theorem cut_from_dominance (monotone : DominanceMonotone sampler)
    {p q : PMF Tok} (order : Dominated (ofPMF p) (ofPMF q)) (k : ℕ) :
    cutEvent sampler q k ≤ᵐ[ν] cutEvent sampler p k := by
  filter_upwards [monotone p q order] with w hw
  exact fun h => (Fin.val_le_of_le hw).trans_lt h

private theorem cut_eq_of_dominance (monotone : DominanceMonotone sampler)
    {p q : PMF Tok} (order : Dominated (ofPMF p) (ofPMF q)) (k : ℕ)
    (same : Sampling.cumulative (ofPMF p) k = Sampling.cumulative (ofPMF q) k) :
    cutEvent sampler p k =ᵐ[ν] cutEvent sampler q k := by
  have eq : ν (cutEvent sampler p k) = ν (cutEvent sampler q k) := by
    rw [← ofReal_measureReal (s := cutEvent sampler p k), ← ofReal_measureReal (s := cutEvent sampler q k),
      cutEvent_mass, cutEvent_mass, same]
  exact (ae_eq_of_ae_subset_of_measure_ge (cut_from_dominance sampler monotone order k) eq.le
    (cutEvent_meas sampler q k).nullMeasurableSet (measure_ne_top ν _)).symm

private theorem cut_anchor_match (monotone : DominanceMonotone sampler) (p : PMF Tok)
    (k : ℕ) (kpos : 0 < k) (kmax : k ≤ n+1) :
    let s : I := ⟨Sampling.cumulative (ofPMF p) k, ⟨Sampling.cumulative_nonneg _ (ofPMF_nonneg p) k,
      Sampling.cumulative_le_one _ (Probability.isProbVec_ofPMF p) k⟩⟩
    cutEvent sampler p k =ᵐ[ν] cutEvent sampler (anchor (0 : Tok) s) 1 := by
  intro s
  let a : Tok := ⟨k-1, by omega⟩
  have exactA : Sampling.cumulative (ofPMF (anchor a s)) k = (s : ℝ) := by
    rw [anchor_cumulative]
    have small : a.val < k := by dsimp [a]; omega
    simp [small, not_lt_of_ge kmax]
  have exact0 : Sampling.cumulative (ofPMF (anchor (0 : Tok) s)) k = (s : ℝ) := by
    rw [anchor_cumulative]
    simp [kpos, not_lt_of_ge kmax]
  have cut0 : Sampling.cumulative (ofPMF (anchor (0 : Tok) s)) 1 = (s : ℝ) := by
    rw [anchor_cumulative]
    simp
  have first : Dominated (ofPMF p) (ofPMF (anchor a s)) := by
    intro j
    by_cases beyond : n+1 < j
    · rw [cumulative_full _ (by omega), cumulative_full _ (by omega)]
    · rw [anchor_cumulative, ite_eq_right beyond, add_zero]
      by_cases reached : a.val < j
      · rw [ite_eq_left reached]
        exact Sampling.cumulative_mono _ (ofPMF_nonneg p) (show k ≤ j by dsimp [a] at reached; omega)
      · rw [ite_eq_right reached]
        exact Sampling.cumulative_nonneg _ (ofPMF_nonneg p) j
  have second : Dominated (ofPMF (anchor (0 : Tok) s)) (ofPMF (anchor a s)) := by
    intro j
    rw [anchor_cumulative, anchor_cumulative]
    refine add_le_add ?_ le_rfl
    by_cases h : a.val < j
    · have j0 : 0 < j := Nat.zero_lt_of_lt h
      simp [h, j0]
    · by_cases j0 : 0 < j <;> simp [h, j0, s.property.1]
  have same1 : cutEvent sampler p k =ᵐ[ν] cutEvent sampler (anchor a s) k :=
    cut_eq_of_dominance sampler monotone first k exactA.symm
  have same2 : cutEvent sampler (anchor (0 : Tok) s) k =ᵐ[ν] cutEvent sampler (anchor a s) k :=
    cut_eq_of_dominance sampler monotone second k (exact0.trans exactA.symm)
  have same3 : cutEvent sampler (anchor (0 : Tok) s) 1 =ᵐ[ν] cutEvent sampler (anchor (0 : Tok) s) k := by
    have masses : ν (cutEvent sampler (anchor (0 : Tok) s) 1) = ν (cutEvent sampler (anchor (0 : Tok) s) k) := by
      rw [← ofReal_measureReal (s := cutEvent sampler (anchor (0 : Tok) s) 1),
        ← ofReal_measureReal (s := cutEvent sampler (anchor (0 : Tok) s) k), cutEvent_mass, cutEvent_mass, cut0, exact0]
    have inc : cutEvent sampler (anchor (0 : Tok) s) 1 ⊆ cutEvent sampler (anchor (0 : Tok) s) k := by
      intro w hw
      exact (show (sampler.draw (anchor (0 : Tok) s) w).val < 1 from hw).trans_le (by omega)
    exact ae_eq_of_subset_of_measure_ge inc masses.ge
      (cutEvent_meas sampler _ 1).nullMeasurableSet (measure_ne_top ν _)
  exact same1.trans (same2.symm.trans same3.symm)

/-- A dominance-monotone exact sampler is an inverse CDF: there is one uniform
coordinate U on the noise space with draw p = inverseCDF p (U) almost surely for
each input law p. -/
theorem monotone_sampler_is_quantile (monotone : DominanceMonotone sampler) :
    ∃ U : Ω → I, MeasurePreserving U ν volume ∧ ∀ p : PMF Tok,
      ∀ᵐ w ∂ν, sampler.draw p w = Sampling.inverseCDF (ofPMF p) (U w : ℝ) := by
  let A (s : I) := cutEvent sampler (anchor (0 : Tok) s) 1
  have mass (s : I) : ν.real (A s) = (s : ℝ) := by
    rw [cutEvent_mass, anchor_cumulative]
    simp
  have nesting (s t : I) (order : s ≤ t) : A s ≤ᵐ[ν] A t := by
    apply cut_from_dominance sampler monotone
    intro j
    rw [anchor_cumulative, anchor_cumulative]
    by_cases last : n+1 < j
    · have jpos : 0 < j := by omega
      simp [last, jpos]
    · by_cases jpos : 0 < j
      · simpa [last, jpos] using order
      · simp [last, jpos]
  obtain ⟨U, law, cuts⟩ := Coupling.uniformizer_of_nested ν A (fun _ => cutEvent_meas sampler _ _) mass nesting
  refine ⟨U, law, fun p => ?_⟩
  have atCut (k : ℕ) (positive : 0 < k) (below : k ≤ n+1) :
      ∀ᵐ w ∂ν, (sampler.draw p w).val < k ↔ (U w : ℝ) < Sampling.cumulative (ofPMF p) k :=
    ((cut_anchor_match sampler monotone p k positive below).trans
      (cuts ⟨_, ⟨Sampling.cumulative_nonneg _ (ofPMF_nonneg p) k,
      Sampling.cumulative_le_one _ (Probability.isProbVec_ofPMF p) k⟩⟩))
  have allCuts : ∀ᵐ w ∂ν, ∀ k : ℕ, 0 < k → k ≤ n+1 →
      ((sampler.draw p w).val < k ↔ (U w : ℝ) < Sampling.cumulative (ofPMF p) k) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : 0 < k ∧ k ≤ n+1
    · exact (atCut k hk.1 hk.2).mono (fun _ h _ _ => h)
    · exact ae_of_all _ (fun _ a b => (hk ⟨a,b⟩).elim)
  have atMost : ∀ᵐ w ∂ν, (U w : ℝ) < 1 := by
    have unit : (volume : Measure I) (Iio 1) = 1 := by rw [unitInterval.volume_Iio]; norm_num
    exact law.quasiMeasurePreserving.ae ((mem_ae_iff_prob_eq_one measurableSet_Iio).mpr unit)
  filter_upwards [allCuts, atMost] with w all hu
  obtain ⟨a, inCell⟩ := Sampling.exists_inverseCell (ofPMF p) (sum_ofPMF p)
    (show (U w : ℝ) ∈ Set.Ico 0 1 from ⟨(U w).property.1, hu⟩)
  rw [Sampling.inverseCDF_of_cell (ofPMF_nonneg p) inCell]
  apply Fin.ext
  by_contra diff
  rcases lt_or_gt_of_ne diff with earlier | later
  · have kp : 0 < a.val := Nat.zero_lt_of_lt earlier
    have kb : a.val ≤ n+1 := by omega
    have below := (all a.val kp kb).mp earlier
    exact (lt_irrefl a.val) ((Sampling.inverse_initial_segment _ (ofPMF_nonneg p) inCell _).mpr below)
  · have kp : 0 < (sampler.draw p w).val := Nat.zero_lt_of_lt later
    have kb : (sampler.draw p w).val ≤ n+1 := by omega
    have below := (Sampling.inverse_initial_segment _ (ofPMF_nonneg p) inCell _).mp later
    exact (lt_irrefl _) ((all _ kp kb).mpr below)

end WhichStep.Basic.InverseCDF

end

end

section

/-! ## No crossed reversal for Gumbel-max

Under shared Gumbel clocks a token whose relative mass does not grow never takes the place of
another one (`no_crossed_reversal`).
-/

noncomputable section

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.InverseCDF

open MeasureTheory

/-- Includes masked weights via the cross-product form of the pair-gap hypothesis. -/
theorem no_crossed_reversal {V : Type*} [Fintype V] [Nonempty V] (p q : V → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q)
    {i j : V} (diff : i ≠ j) (gain : q i * p j ≤ q j * p i) : Sampling.raceTable p q j i = 0 := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  apply le_antisymm _ measureReal_nonneg
  apply le_of_not_gt
  intro h
  obtain ⟨_,_,same | strict⟩ := (Gumbel.cell_pos_iff p q ⟨hp, pm⟩ ⟨hq, qm⟩ j i).mp h
  · exact diff same.symm
  · exact gain.not_gt strict

end WhichStep.Basic.InverseCDF

end

end

section

/-! ## Sharp vocabulary-size loss for fixed-order inverse CDF -/

noncomputable section

namespace WhichStep.Basic.InverseCDF

open Finset
open Probability (disagreement disagreement_eq totalVariation)

theorem cut_le_tv (p q : Processes.Cuts n) {k : ℕ} (hk : k ≤ n) :
    |p.F k-q.F k| ≤ totalVariation p.mass q.mass := by
  have prefixMass (c : Processes.Cuts n) (m : ℕ) (hm : m ≤ n) :
      c.F m = ∑ i ∈ univ.filter (fun i : Fin n => i.val < m), c.mass i := by
    rw [sum_filter]
    simp only [Processes.Cuts.mass]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < m then c.F (j+1) - c.F j else 0) n,
      ← sum_filter, show (range n).filter (· < m) = range m by
        ext j; simp only [mem_filter, mem_range]; omega, sum_range_sub, c.start, sub_zero]
  have mass : ∑ i, p.mass i = ∑ i, q.mass i := by
    have hp := prefixMass p n le_rfl
    have hq := prefixMass q n le_rfl
    simp only [Fin.is_lt] at hp hq
    rw [filter_true_of_mem fun _ _ => trivial] at hp hq
    rw [← hp, ← hq, p.finish, q.finish]
  have h := Probability.abs_eventMass_sub_le_totalVariation mass
    (↑(univ.filter fun i : Fin n => i.val < k) : Set (Fin n))
  rwa [Probability.eventMass_coe_finset, Probability.eventMass_coe_finset,
    ← prefixMass p k hk, ← prefixMass q k hk] at h

/-- On n=m+2 tokens the factual cuts are 0, 1−(n−1)δ, …, 1. The edit
moves δ from the last token to the first, shifting every interior cut. -/
def sharpCuts (m : ℕ) (δ : ℝ) (pos : 0 ≤ δ) (size : (m+1:ℝ)*δ ≤ 1) (edit : Bool) : Processes.Cuts (m+2) where
  F k := if k=0 then 0 else 1 - ((m+2-(k+edit.toNat) : ℕ) : ℝ)*δ
  start := by simp
  finish := by cases edit <;> simp
  mono := by
    intro a b hab
    dsimp only
    split_ifs with ha hb hb
    · rfl
    · have bound : m+2-(b+edit.toNat) ≤ m+1 := by omega
      have le : ((m+2-(b+edit.toNat) : ℕ) : ℝ) ≤ m+1 := by exact_mod_cast bound
      linarith [mul_le_mul_of_nonneg_right le pos]
    · omega
    · have le : ((m+2-(b+edit.toNat) : ℕ) : ℝ) ≤ (m+2-(a+edit.toNat) : ℕ) := by
        exact_mod_cast (by omega : m+2-(b+edit.toNat) ≤ m+2-(a+edit.toNat))
      linarith [mul_le_mul_of_nonneg_right le pos]

theorem sharp_vocabulary (m : ℕ) (δ : ℝ) (pos : 0 ≤ δ) (size : (m+1:ℝ)*δ ≤ 1) :
    let p := sharpCuts m δ pos size false
    let q := sharpCuts m δ pos size true
    totalVariation p.mass q.mass = δ ∧ disagreement (Processes.uniformCell p q) = (m+1:ℝ)*δ := by
  intro p q
  have startP := p.start
  have startQ := q.start
  have pval (k : ℕ) (hk : k < m+2) : p.F (k+1) = 1 - ((m:ℝ)+1-k)*δ := by
    dsimp [p,sharpCuts]
    simp only [Nat.cast_sub (by omega : k+1 ≤ m+2)]
    push_cast
    ring
  have qval (k : ℕ) (hk : k < m+1) : q.F (k+1) = 1 - ((m:ℝ)-k)*δ := by
    dsimp [q,sharpCuts]
    simp only [Nat.cast_sub (by omega : k+1+1 ≤ m+2)]
    push_cast
    ring
  have tv0 : |p.mass 0 - q.mass 0| = δ := by
    change |(p.F (0+1)-p.F 0)-(q.F (0+1)-q.F 0)| = _
    rw [startP,startQ,pval 0 (by omega),qval 0 (by omega)]
    ring_nf
    simp [abs_of_nonneg pos]
  have massEnd : |p.mass (Fin.last (m+1)) - q.mass (Fin.last (m+1))| = δ := by
    change |(p.F (m+1+1)-p.F (m+1))-(q.F (m+1+1)-q.F (m+1))| = _
    rw [p.finish,q.finish,pval m (by omega),qval m (by omega)]
    ring_nf
    simp [abs_of_nonneg pos]
  have mid (i : Fin m) : |p.mass i.castSucc.succ - q.mass i.castSucc.succ| = 0 := by
    change |(p.F (i.val+1+1)-p.F (i.val+1))-(q.F (i.val+1+1)-q.F (i.val+1))| = _
    rw [pval (i.val+1) (by omega),pval i.val (by omega),qval (i.val+1) (by omega),qval i.val (by omega)]
    push_cast
    ring_nf
    simp
  constructor
  · unfold totalVariation
    rw [Fin.sum_univ_succ,tv0,Fin.sum_univ_castSucc]
    simp_rw [mid]
    change (δ + ((∑ _i : Fin m, (0:ℝ)) + |p.mass (Fin.last (m+1))-q.mass (Fin.last (m+1))|))/2 = δ
    rw [massEnd]
    simp
  · rw [disagreement_eq (Processes.uniform_coupling p q)]
    have pm : ∑ i, p.mass i = 1 := by
      change (∑ i : Fin (m+2), (p.F (i.val+1)-p.F i.val)) = _
      rw [Fin.sum_univ_eq_sum_range (fun i => p.F (i+1)-p.F i) _,sum_range_sub,p.finish,p.start,sub_zero]
    rw [pm,Fin.sum_univ_succ]
    have first : Processes.uniformCell p q 0 0 = 1-((m:ℝ)+1)*δ := by
      simp only [Processes.uniformCell,Set.Ico_inter_Ico,Real.volume_real_Ico,Fin.val_zero,startP,startQ,
        pval 0 (by omega),qval 0 (by omega)]
      simp only [Nat.cast_zero,sub_zero,max_self]
      grind
    have disjoint (i : Fin (m+1)) : Processes.uniformCell p q i.succ i.succ = 0 := by
      simp only [Processes.uniformCell,Set.Ico_inter_Ico,Real.volume_real_Ico,Fin.val_succ]
      rw [pval (i.val+1) (by omega),qval i.val i.isLt]
      push_cast
      grind
    simp [first,disjoint]

end WhichStep.Basic.InverseCDF

end

end
