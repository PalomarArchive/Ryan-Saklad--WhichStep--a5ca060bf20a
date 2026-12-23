module

public import WhichStep.Replay.PartnerRanksStatement

/-! # Conditional rows of absolutely continuous real paths

Positive point masses of a row form a countable set depending on the past.
The event that the next coordinate hits one of those points is measurable.
Fubini makes it null under volume and absolute continuity transfers this to
the path law. Disintegrating gives a single exceptional set of histories,
valid for all real answers simultaneously.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory

private theorem volume_after_prefix {m : ℕ} (i : Fin m)
    (P : (Fin m → ℝ) → ℝ → Prop)
    (meas : MeasurableSet {p : (Fin m → ℝ) × ℝ | P p.1 p.2})
    (good : ∀ h, ∀ᵐ t ∂volume, P h t) :
    ∀ᵐ x ∂volume, P (realPrefix i x) (x i) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i
    have split : MeasurePreserving e.symm :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
    have fixed (y : Fin n → ℝ) (t : ℝ) :
        realPrefix i (e.symm (t, y)) = realPrefix i (e.symm (0, y)) := by
      funext j
      revert j
      rw [i.forall_iff_succAbove]
      exact ⟨by simp [realPrefix], fun j => by simp [realPrefix, e]⟩
    have event : MeasurableSet {x : Fin (n + 1) → ℝ | P (realPrefix i x) (x i)} :=
      ((measurable_realPrefix _).prodMk (measurable_pi_apply i)) meas
    rw [← split.map_eq, ae_map_iff split.measurable.aemeasurable event]
    apply (Measure.ae_prod_iff_ae_ae (μ := (volume : Measure ℝ))
      (ν := (volume : Measure (Fin n → ℝ))) (p := fun z =>
        P (realPrefix i (e.symm z)) (e.symm z i)) (split.measurable event)).mpr
    apply (Measure.ae_ae_comm (p := fun t y =>
      P (realPrefix i (e.symm (t, y))) (e.symm (t, y) i)) (split.measurable event)).mpr
    refine Filter.Eventually.of_forall fun y => ?_
    filter_upwards [good (realPrefix i (e.symm (0, y)))] with t ht
    rw [fixed]
    simpa [e] using ht

/-- At almost every prefix of an absolutely continuous finite real path, the
conditional law of its next coordinate gives every singleton probability zero. -/
theorem conditional_atomless {m : ℕ} (μ : Measure (Fin m → ℝ)) [IsProbabilityMeasure μ]
    (K : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)) (ac : μ ≪ volume)
    (mk : ∀ i < m, IsMarkovKernel (K i)) (rows : PrefixRows m realPrefix μ K) :
    ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i),
      NullSingletonClass ((K i h).map (fun x => x i)) := by
  intro i
  have := mk i i.isLt
  let H := Fin m → ℝ
  let P := fun (h : H) (t : ℝ) => K i h {y | y i = t} = 0
  have eval : Measurable (fun y : H => y i) := measurable_pi_apply i
  have measurable : MeasurableSet {z : H × ℝ | P z.1 z.2} := by
    have same : MeasurableSet {z : (H × ℝ) × H | z.2 i = z.1.2} :=
      measurableSet_eq_fun (eval.comp measurable_snd) measurable_fst.snd
    exact measurableSet_eq_fun (Kernel.measurable_kernel_prodMk_left
      (κ := (K i).prodMkRight ℝ) same) measurable_const
  have good (h) : ∀ᵐ t ∂volume, P h t := by
    have count := Measure.countable_meas_level_set_pos (μ := K i h) eval
    filter_upwards [count.ae_notMem volume] with t ht
    exact nonpos_iff_eq_zero.mp (not_lt.mp ht)
  have joint : ∀ᵐ z ∂μ.map (realPrefix i) ⊗ₘ K i, P z.1 (z.2 i) := by
    have event : MeasurableSet {z : H × H | P z.1 (z.2 i)} :=
      (measurable_fst.prodMk (eval.comp measurable_snd)) measurable
    rw [← rows i i.isLt, ae_map_iff
      ((measurable_realPrefix _).prodMk (measurable_realPrefix _)).aemeasurable event]
    filter_upwards [ac.ae_le (volume_after_prefix i P measurable good)] with x hx
    simpa only [realPrefix, Nat.lt_succ_self, ↓reduceIte] using hx
  filter_upwards [Measure.ae_ae_of_ae_compProd joint] with h bound
  constructor
  intro t
  rw [Measure.map_apply eval (measurableSet_singleton t)]
  by_contra bad
  refine bad (measure_mono_null ?_ (ae_iff.mp bound))
  intro y hy
  change ¬ P h (y i)
  rw [show y i = t from hy]
  exact bad

end WhichStep.Replay.ContinuousPartners
