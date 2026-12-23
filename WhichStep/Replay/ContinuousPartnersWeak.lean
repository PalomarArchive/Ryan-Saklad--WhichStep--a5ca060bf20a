module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import WhichStep.Replay.PartnerShuffleBin

/-! # From finite rank partitions to weak approximation

At resolution N, all bin pairs have exactly the target masses. The rank laws therefore converge
weakly. The path decoders may be discontinuous. We keep their graphs as extra coordinates,
extract a subsequence by tightness, and recover the graphs in the limit from the fixed marginals.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory Filter Set Topology
open scoped unitInterval

variable {m : ℕ}

/-- Record the bin of each uniform innovation. -/
noncomputable def rankCells (N : ℕ) [NeZero N] (x : Fin m → I) (i : Fin m) : Fin N := bin N (x i)

private theorem cells_close {N : ℕ} [NeZero N] {x y : Fin m → I}
    (h : rankCells N x = rankCells N y) : dist x y ≤ (N : ℝ)⁻¹ :=
  (dist_pi_le_iff (by positivity)).mpr fun i => dist_le_of_bin_eq (congrFun h i)

/-- Agreement on rank cells at increasing resolutions forces weak convergence. No nesting
of partitions or regularity of the target coupling is needed. -/
theorem tendsto_of_rankCells {ρ : ProbabilityMeasure ((Fin m → I) × (Fin m → I))}
    {q : ℕ → ProbabilityMeasure ((Fin m → I) × (Fin m → I))}
    (agree : ∀ n,
      let P := Prod.map (rankCells (m := m) (n + 1)) (rankCells (m := m) (n + 1))
      (q n).map P = ρ.map P) :
    Tendsto q atTop (𝓝 ρ) := by
  refine tendsto_of_forall_isOpen_le_liminf_nat' fun G hg => ?_
  rw [hg.measure_eq_iSup_isCompact]
  refine iSup_le fun K => iSup_le fun sub => iSup_le fun hk => ?_
  obtain ⟨δ, hd, thick⟩ := hk.exists_thickening_subset_open hg sub
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hd)]
    with n hn
  let C := rankCells (m := m) (n + 1)
  have hc : Measurable C := Measurable.of_eval fun i =>
    (measurable_bin _).comp (measurable_pi_apply i)
  let P := Prod.map C C
  have hp : Measurable P := by unfold P; fun_prop
  have meas : MeasurableSet (P '' K) := (to_countable _).measurableSet
  refine (measure_mono (subset_preimage_image P K)).trans ?_
  rw [← Measure.map_apply hp meas, ← ProbabilityMeasure.toMeasure_map,
    show ρ.map P = (q n).map P from (agree n).symm, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply hp meas]
  apply measure_mono
  rintro x ⟨z, hz, eq⟩
  apply thick
  refine Metric.mem_thickening_iff.mpr ⟨z, hz,
    lt_of_le_of_lt (b := ((↑(n + 1 : ℕ)) : ℝ)⁻¹) ?_ ?_⟩
  · change max (dist x.1 z.1) (dist x.2 z.2) ≤ _
    exact max_le (cells_close (congrArg Prod.fst eq.symm))
      (cells_close (congrArg Prod.snd eq.symm))
  · simpa only [Nat.cast_add, Nat.cast_one, one_div] using hn

section Decode

variable {R H : Type*} [MeasurableSpace R] [MeasurableSpace H]
  [MetricSpace R] [MetricSpace H] [PolishSpace R] [PolishSpace H] [BorelSpace R] [BorelSpace H]

private theorem subseq_fixed_marginals {q : ℕ → ProbabilityMeasure (R × R)}
    (μ ν : ProbabilityMeasure R) (left : ∀ n, (q n).map Prod.fst = μ)
    (right : ∀ n, (q n).map Prod.snd = ν) :
    ∃ ρ ∈ closure (range q), ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (q ∘ φ) atTop (𝓝 ρ) ∧ ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν := by
  have hc : IsCompact (closure (range q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply (isTightMeasureSet_singleton (μ := (μ : Measure R))).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact congrArg ProbabilityMeasure.toMeasure (left n)
    · apply (isTightMeasureSet_singleton (μ := (ν : Measure R))).subset
      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact congrArg ProbabilityMeasure.toMeasure (right n)
  obtain ⟨ρ, hρ, φ, mono, lim⟩ := hc.isSeqCompact (fun n => subset_closure (mem_range_self n))
  refine ⟨ρ, hρ, φ, mono, lim, ?_, ?_⟩
  · apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_fst)
    simp only [Function.comp_apply, left]
    exact tendsto_const_nhds
  · apply tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ lim continuous_snd)
    simp only [Function.comp_apply, right]
    exact tendsto_const_nhds

omit [MetricSpace R] [PolishSpace R] [BorelSpace R] in
private theorem graph_ae {D : R → H} (hd : Measurable D)
    (μ : ProbabilityMeasure R) :
    ∀ᵐ p ∂((μ.map (fun x => (x, D x))) : Measure (R × H)), D p.1 = p.2 := by
  rw [ProbabilityMeasure.toMeasure_map, ae_map_iff (by fun_prop)
    (measurableSet_eq_fun (by fun_prop) (by fun_prop))]
  exact Filter.Eventually.of_forall fun _ => rfl

/-- Decoding each coordinate separately preserves approximation when the corresponding
marginal is fixed. This does not require continuity of either decoder. -/
theorem decoded_mem_closure {q : ℕ → ProbabilityMeasure (R × R)}
    {ρ : ProbabilityMeasure (R × R)} (lim : Tendsto q atTop (𝓝 ρ))
    (μ ν : ProbabilityMeasure R)
    (left : ∀ n, (q n).map Prod.fst = μ) (right : ∀ n, (q n).map Prod.snd = ν)
    {D G : R → H} (hd : Measurable D) (hg : Measurable G) :
    ρ.map (Prod.map D G) ∈ closure (range fun n => (q n).map (Prod.map D G)) := by
  let d := fun r => (r, D r)
  let g := fun r => (r, G r)
  have md : Measurable d := measurable_id.prodMk hd
  have mg : Measurable g := measurable_id.prodMk hg
  let b := Prod.map d g
  have mb : Measurable b := by unfold b; fun_prop
  let s := fun n => (q n).map b
  have fst (n) : (s n).map Prod.fst = μ.map d := by
    rw [← left n]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [s, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_fst mb, Measure.map_map md measurable_fst]
    rfl
  have snd (n) : (s n).map Prod.snd = ν.map g := by
    rw [← right n]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [s, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map measurable_snd mb, Measure.map_map mg measurable_snd]
    rfl
  obtain ⟨τ, _, φ, mono, sub, hfst, hsnd⟩ :=
    subseq_fixed_marginals (μ.map d) (ν.map g) fst snd
  let X := Prod.map (@Prod.fst R H) (@Prod.fst R H)
  let Y := Prod.map (@Prod.snd R H) (@Prod.snd R H)
  have cx : Continuous X := by unfold X; fun_prop
  have cy : Continuous Y := by unfold Y; fun_prop
  have x (n) : (s n).map X = q n := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [s, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map cx.measurable mb]
    exact Measure.map_id
  have y (n) : (s n).map Y = (q n).map (Prod.map D G) := by
    apply ProbabilityMeasure.toMeasure_injective
    simp only [s, ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map cy.measurable mb]
    rfl
  have eqx : τ.map X = ρ := by
    refine tendsto_nhds_unique
      (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ sub cx) ?_
    simp only [Function.comp_apply, x]
    exact lim.comp mono.tendsto_atTop
  have eqy : τ.map Y = ρ.map (Prod.map D G) := by
    rw [← eqx]
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.toMeasure_map]
    rw [Measure.map_map (by fun_prop) cx.measurable]
    have h1 := graph_ae hd μ
    have h2 := graph_ae hg ν
    rw [← hfst, ProbabilityMeasure.toMeasure_map] at h1
    rw [← hsnd, ProbabilityMeasure.toMeasure_map] at h2
    apply Measure.map_congr
    filter_upwards [ae_of_ae_map measurable_fst.aemeasurable h1,
      ae_of_ae_map measurable_snd.aemeasurable h2] with z hz hz'
    exact Prod.ext hz.symm hz'.symm
  rw [← eqy]
  apply mem_closure_of_tendsto
    (ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ sub cy)
  exact Filter.Eventually.of_forall fun n => ⟨φ n, (y _).symm⟩

end Decode

end WhichStep.Replay.ContinuousPartners
