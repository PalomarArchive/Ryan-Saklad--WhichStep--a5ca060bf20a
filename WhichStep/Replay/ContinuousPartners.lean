module

public import Mathlib.Probability.Kernel.CompProdEqIff
public import Mathlib.Probability.Kernel.Representation
public import WhichStep.Replay.ContinuousPartnersStatement

/-! # Implementing biadapted couplings with a single sampler

Realization requires no absolute continuity. Weak density of partner plans suffices for
approximating general bicausal couplings. ContinuousPartnersReal proves this density for
real paths with almost surely atomless conditional laws.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set
open scoped unitInterval

variable {H : Type*} [MeasurableSpace H] [StandardBorelSpace H]

omit [StandardBorelSpace H] in
/-- Feeding an independent uniform to a calibrated row realizes the kernel product. -/
theorem joint_row {J : Type*} [MeasurableSpace J] (μ : Measure J) [IsFiniteMeasure μ]
    {A : J × I → H} (hA : Measurable A) (K : Kernel J H) [IsMarkovKernel K]
    (law : ∀ x, volume.map (fun u => A (x, u)) = K x) :
    (μ.prod volume).map (fun z => (z.1, A z)) = μ ⊗ₘ K := by
  ext s hs
  rw [Measure.map_apply (by fun_prop) hs,
    Measure.prod_apply ((measurable_fst.prodMk hA) hs),
    Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  rw [← law x, Measure.map_apply (by fun_prop) (measurable_prodMk_left hs)]
  rfl

/-- Conditional rows of a candidate replay are right almost everywhere. A fresh representation
of the prescribed kernel fills a measurable null set of exceptions. -/
private theorem complete_rows [Nonempty H] (μ : Measure H) [IsFiniteMeasure μ] {B : H × I → H}
    (hB : Measurable B) (L : Kernel H H) [IsMarkovKernel L]
    (law : (μ.prod volume).map (fun z => (z.1, B z)) = μ ⊗ₘ L) :
    ∃ C : H × I → H, Measurable C ∧ (∀ y, volume.map (fun u => C (y, u)) = L y) ∧
      ∀ᵐ y ∂μ, ∀ u, C (y, u) = B (y, u) := by
  classical
  let J : Kernel H H := ⟨fun y => volume.map (fun u => B (y, u)), by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    have map (y : H) := Measure.map_apply (μ := (volume : Measure I))
      (by fun_prop : Measurable (fun u : I => B (y, u))) hs
    simp_rw [map]
    exact measurable_measure_prodMk_left (hB hs)⟩
  have : IsMarkovKernel J := by
    constructor
    intro y
    exact (Measure.isProbabilityMeasure_map_iff
      (by fun_prop : Measurable (fun u : I => B (y, u))).aemeasurable).mpr inferInstance
  have eq := Kernel.ae_eq_of_compProd_eq ((joint_row μ hB J (fun _ => rfl)).symm.trans law)
  obtain ⟨s, sub, hs, zero⟩ := exists_measurable_superset_of_null (ae_iff.mp eq)
  obtain ⟨f, hf, hl⟩ := L.exists_measurable_map_eq_unitInterval
  refine ⟨fun z => if z.1 ∈ s then f z.1 z.2 else B z,
    Measurable.ite (measurable_fst hs) hf hB, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ s
    · simpa only [ite_eq_left hy] using hl y
    · have e : J y = L y := Classical.byContradiction fun h => hy (sub h)
      simp only [ite_eq_right hy]
      exact e
  · have out : ∀ᵐ y ∂μ, y ∉ s := by simpa [ae_iff] using zero
    filter_upwards [out] with y hy u using ite_eq_right hy

/-- A measurable change of the past commutes with adjoining fresh randomness. -/
theorem push_seed {Ω : Type*} [MeasurableSpace Ω] {E : Type*} [MeasurableSpace E]
    {D : Type*} [MeasurableSpace D] (μ : Measure Ω) {X : Ω → E} (hX : Measurable X)
    {F : E × I → D} (hF : Measurable F) :
    ((μ.map X).prod volume).map F =
      (μ.prod volume).map (fun z => F (X z.1, z.2)) := by
  have h := Measure.map_prod_map μ (volume : Measure I) hX measurable_id
  rw [Measure.map_id] at h
  rw [h, Measure.map_map hF (by fun_prop)]
  rfl

private theorem partner_step [Nonempty H] (μ : Measure H) [IsProbabilityMeasure μ]
    {X Y U V T S D : H → H}
    (hX : Measurable X) (hY : Measurable Y) (hU : Measurable U)
    (hT : Measurable T) (hS : Measurable S) (hD : Measurable D)
    (ty : ∀ᵐ x ∂μ, T (X x) = Y x) (sx : ∀ᵐ x ∂μ, S (Y x) = X x)
    (dv : ∀ᵐ x ∂μ, D (U x) = V x)
    (K L : Kernel H H) [IsMarkovKernel K] [IsMarkovKernel L]
    (k : μ.map (fun x => (X x, U x)) = μ.map X ⊗ₘ K)
    (l : μ.map (fun x => (Y x, V x)) = μ.map Y ⊗ₘ L) :
    ∃ A B : H × I → H,
      (Measurable A ∧ ∀ x, volume.map (fun u => A (x, u)) = K x) ∧
      (Measurable B ∧ ∀ y, volume.map (fun u => B (y, u)) = L y) ∧
      ((μ.map (fun x => (X x, Y x))).prod volume).map
        (fun z => (A (z.1.1, z.2), B (z.1.2, z.2))) = μ.map (fun x => (U x, V x)) := by
  obtain ⟨a, ha, law⟩ := K.exists_measurable_map_eq_unitInterval
  let A := Function.uncurry a
  have hA : Measurable A := ha
  have first := (joint_row (μ.map X) hA K law).trans k.symm
  rw [push_seed μ hX (by fun_prop)] at first
  have transport (F : H × H → H × H) (hf : Measurable F) :
      (μ.prod volume).map (fun z => F (X z.1, A (X z.1, z.2))) =
        μ.map (fun x => F (X x, U x)) := by
    have aux := congrArg (Measure.map F) first
    rw [Measure.map_map hf (by fun_prop), Measure.map_map hf (by fun_prop)] at aux
    exact aux
  let B : H × I → H := fun z => D (A (S z.1, z.2))
  have hB : Measurable B := by unfold B; fun_prop
  have second : ((μ.map Y).prod volume).map (fun z => (z.1, B z)) = μ.map Y ⊗ₘ L := by
    rw [← l, push_seed μ hY (by fun_prop)]
    refine Eq.trans ?_ ((transport (fun z => (T z.1, D z.2)) (by fun_prop)).trans ?_)
    · apply Measure.map_congr
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae sx,
        Measure.quasiMeasurePreserving_fst.ae ty] with z hs ht
      simp only [B, hs, ht]
    · apply Measure.map_congr
      filter_upwards [ty, dv] with x ht hd
      simp only [ht, hd]
  obtain ⟨C, hC, lc, eq⟩ := complete_rows (μ.map Y) hB L second
  refine ⟨A, C, ⟨hA, law⟩, ⟨hC, lc⟩, ?_⟩
  rw [push_seed μ (hX.prodMk hY) (by fun_prop)]
  refine Eq.trans ?_ ((transport (fun z => (z.2, D z.2)) (by fun_prop)).trans ?_)
  · apply Measure.map_congr
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_of_ae_map hY.aemeasurable eq), Measure.quasiMeasurePreserving_fst.ae sx] with z hz hs
    simp only [hz z.2, B, hs]
  · apply Measure.map_congr
    filter_upwards [dv] with x hd
    simp only [hd]

variable {m : ℕ} {o : H} {p : ℕ → H → H} {μ ν : Measure H}
  {K L : ℕ → Kernel H H}

/-- A biadapted graph coupling is exactly realizable at any finite horizon. No assumptions
on the atoms of the path laws or continuity of the rows are needed. -/
theorem partnerRealization [IsProbabilityMeasure μ] (hp : ∀ i, Measurable (p i))
    (start : ∀ x, p 0 x = o) (finish : ∀ x, p m x = x)
    (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
    (k : PrefixRows m p μ K) (l : PrefixRows m p ν L) :
    PartnerRealization m o p μ ν K L := by
  have : Nonempty H := ⟨o⟩
  rintro ρ ⟨T, S, ht, hs, rfl, rfl, inv⟩
  let Y (i : ℕ) := p i ∘ T m
  have step (i : ℕ) (hi : i < m) := by
    have := mk i hi
    have := ml i hi
    have replay := l i hi
    rw [Measure.map_map (by fun_prop) (ht m), Measure.map_map (hp i) (ht m)] at replay
    exact partner_step (Y := Y i) (V := Y (i + 1)) μ
      (hp i) ((hp i).comp (ht m)) (hp (i + 1)) (ht i) (hs i) (ht (i + 1))
      ((inv i hi.le).mono fun _ h => h.1) ((inv i hi.le).mono fun _ h => h.2)
      ((inv (i + 1) hi).mono fun _ h => h.1) (K i) (L i) (k i hi) replay
  choose! A B h using step
  refine ⟨A, B, fun i hi => (h i hi).1, fun i hi => (h i hi).2.1, ?_⟩
  have law (i : ℕ) (hi : i ≤ m) :
      pairLaw o A B i = μ.map (fun x => (p i x, Y i x)) := by
    induction i with
    | zero => simp [Y, start, pairLaw, Measure.map_const]
    | succ i ih =>
      rw [pairLaw, ih (Nat.le_of_succ_le hi)]
      exact (h i hi).2.2
  simpa only [Y, Function.comp_apply, finish] using law m le_rfl

omit [StandardBorelSpace H] in
/-- Weak approximation of plans passes to simultaneous sampling and both cost extrema.
No optimizing plan or measurable selection of pointwise optimizers is required. -/
theorem samplerExtrema [TopologicalSpace H] [OpensMeasurableSpace (H × H)]
    (realize : PartnerRealization m o p μ ν K L)
    (dense : bicausalPlans m p μ ν K L ⊆
      closure {ρ : ProbabilityMeasure _ | PartnerPlan m p μ ν ρ})
    (ne : (bicausalPlans m p μ ν K L).Nonempty)
    (w : BoundedContinuousFunction (H × H) ℝ) :
    SamplerExtrema m o p μ ν K L w := by
  let f (ρ : ProbabilityMeasure (H × H)) := ∫ z, w z ∂(ρ : Measure (H × H))
  let values := f '' bicausalPlans m p μ ν K L
  have cont : Continuous f := ProbabilityMeasure.continuous_integral_boundedContinuousFunction w
  have bound : ∀ x ∈ values, -‖w‖ ≤ x ∧ x ≤ ‖w‖ := by
    rintro _ ⟨ρ, _, rfl⟩
    exact abs_le.mp (w.norm_integral_le_norm (ρ : Measure (H × H)))
  intro e he ε hε
  have clim : e ∈ closure values := by
    rcases he with rfl | he
    · exact csInf_mem_closure (ne.image f) ⟨-‖w‖, fun x h => (bound x h).1⟩
    · rw [Set.mem_singleton_iff.mp he]
      exact csSup_mem_closure (ne.image f) ⟨‖w‖, fun x h => (bound x h).2⟩
  have incl := (image_mono (f := f) dense).trans (image_closure_subset_closure_image cont)
  obtain ⟨_, ⟨ρ, plan, rfl⟩, close⟩ :=
    Metric.mem_closure_iff.mp (closure_minimal incl isClosed_closure clim) ε hε
  obtain ⟨A, B, ha, hb, law⟩ := realize ρ plan
  refine ⟨A, B, ha, hb, ?_⟩
  rw [law, ← Real.dist_eq]
  exact close

omit [StandardBorelSpace H] in
/-- Independent continuations give a feasible bicausal plan for any two path laws. -/
theorem bicausalPlans_nonempty [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hp : ∀ i, Measurable (p i))
    (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
    (k : PrefixRows m p μ K) (l : PrefixRows m p ν L) :
    (bicausalPlans m p μ ν K L).Nonempty := by
  refine ⟨⟨μ.prod ν, inferInstance⟩, ?_, ?_, ?_⟩
  · change (μ.prod ν).map Prod.fst = μ
    simp
  · change (μ.prod ν).map Prod.snd = ν
    simp
  intro i hi
  have := mk i hi
  have := ml i hi
  let X := p i
  let Z := p (i + 1)
  have hX : Measurable X := hp i
  have hXZ : Measurable (fun x => (X x, Z x)) := hX.prodMk (hp (i + 1))
  have joint := Measure.map_prod_map μ ν hX hX
  constructor
  · let F : (H × H) × H → (H × H) × H := fun z => ((z.1.1, z.2), z.1.2)
    have hF : Measurable F := by unfold F; fun_prop
    have eq := congrArg (Measure.map F) (Measure.map_prod_map μ ν hXZ hX)
    rw [Measure.map_map hF (by fun_prop), k i hi] at eq
    refine eq.symm.trans ?_
    change _ = (μ.prod ν).map (Prod.map X X) ⊗ₘ (K i).prodMkRight H
    rw [← joint]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply_symm (hF hs),
      Measure.compProd_apply hs, lintegral_prod_symm _
        (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
    refine lintegral_congr fun y => ?_
    rw [Measure.compProd_apply (measurable_prodMk_right (hF hs))]
    rfl
  · let F : H × (H × H) → (H × H) × H := fun z => ((z.1, z.2.1), z.2.2)
    have hF : Measurable F := by unfold F; fun_prop
    have eq := congrArg (Measure.map F) (Measure.map_prod_map μ ν hX hXZ)
    rw [Measure.map_map hF (by fun_prop), l i hi] at eq
    refine eq.symm.trans ?_
    change _ = (μ.prod ν).map (Prod.map X X) ⊗ₘ (L i).prodMkLeft H
    rw [← joint]
    ext s hs
    rw [Measure.map_apply hF hs, Measure.prod_apply (hF hs),
      Measure.compProd_apply hs, lintegral_prod _
        (Kernel.measurable_kernel_prodMk_left hs).aemeasurable]
    refine lintegral_congr fun x => ?_
    rw [Measure.compProd_apply (measurable_prodMk_left (hF hs))]
    rfl

end WhichStep.Replay.ContinuousPartners
