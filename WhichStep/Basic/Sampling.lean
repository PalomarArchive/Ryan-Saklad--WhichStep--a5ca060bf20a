module

public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Probability

/-! # Samplers: Gumbel-max and the inverse distribution function -/

@[expose] public section

section

/-! ## Noise laws of the shared samplers

* `uniformRank`, the uniform law on the half-open unit interval `[0, 1)`, read by the
  inverse-CDF sampler;
* `clocks V`, the product of independent `Exp(1)` clocks indexed by a finite type `V`,
  read by the Gumbel-max sampler (the standard Gumbel noise of token `i` is
  `-log (x i)`).
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory ProbabilityTheory Set Real

noncomputable section

/-- The uniform law on the half-open unit interval `[0, 1)`, the noise of the inverse-CDF
sampler. -/
def uniformRank : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure uniformRank := by
  constructor
  simp [uniformRank, Real.volume_Ico]

theorem uniformRank_apply (s : Set ℝ) (hs : MeasurableSet s) :
    uniformRank s = volume (s ∩ Ico 0 1) := by
  rw [uniformRank, Measure.restrict_apply hs]

/-- On a subinterval of `[0, 1)` the uniform rank law is Lebesgue measure. -/
theorem uniformRank_restrict_Ico {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformRank.restrict (Ico a b) = volume.restrict (Ico a b) := by
  rw [uniformRank, Measure.restrict_restrict measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico ha hb)]

/-- A half-open interval with endpoints in `[0, 1]` has mass `max (b - a) 0`; an empty
interval (`b ≤ a`) has mass zero. -/
theorem uniformRank_real_Ico_eq_max {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) :
    uniformRank.real (Ico a b) = max (b - a) 0 := by
  rw [uniformRank, measureReal_restrict_apply measurableSet_Ico,
    inter_eq_left.mpr (Ico_subset_Ico ha hb), Real.volume_real_Ico]

/-- An interval inside `[0, 1)` has its length as mass. -/
theorem uniformRank_real_Ico {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformRank.real (Ico a b) = b - a := by
  rw [uniformRank_real_Ico_eq_max ha hb, max_eq_left (sub_nonneg.mpr hab)]

/-- Under the uniform law on `[0, 1)`, the event `u < k` has mass `max 0 k` for `k ≤ 1`. -/
theorem uniformRank_Iio {k : ℝ} (h1 : k ≤ 1) : uniformRank (Iio k) = ENNReal.ofReal k := by
  rw [uniformRank_apply _ measurableSet_Iio,
    show Iio k ∩ Ico 0 1 = Ico 0 k by
      ext r; exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, h.2.trans_le h1⟩⟩,
    Real.volume_Ico, sub_zero]

/-- A threshold event `{u < a}` with `0 ≤ a ≤ 1` has probability `a`. -/
theorem uniformRank_real_Iio {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) :
    uniformRank.real (Iio a) = a := by
  rw [measureReal_def, uniformRank_Iio hi, ENNReal.toReal_ofReal lo]

/-- An upper event `{a ≤ u}` with `0 ≤ a ≤ 1` has probability `1 - a`. -/
theorem uniformRank_real_Ici {a : ℝ} (lo : 0 ≤ a) (hi : a ≤ 1) :
    uniformRank.real (Ici a) = 1 - a := by
  rw [← compl_Iio, measureReal_compl measurableSet_Iio, probReal_univ, uniformRank_real_Iio lo hi]

instance : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos

/-- Independent `Exp(1)` clocks, one for each element of the finite type `V`. -/
abbrev clocks (V : Type*) [Fintype V] := Measure.pi (fun _ : V => expMeasure 1)

theorem exp_tail {t : ℝ} (ht : 0 ≤ t) :
    expMeasure 1 (Ioi t) = ENNReal.ofReal (exp (-t)) := by
  rw [← ofReal_measureReal, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
    ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left ht]
  simp

theorem clock_positive : ∀ᵐ t ∂expMeasure 1, 0 < t := by
  change Ioi 0 ∈ ae (expMeasure 1)
  rw [mem_ae_iff_prob_eq_one measurableSet_Ioi, exp_tail (le_refl 0)]
  simp

/-- Every clock is positive almost surely. -/
theorem clocks_positive {V : Type*} [Fintype V] :
    ∀ᵐ x ∂Measure.pi (fun _ : V => expMeasure 1), ∀ j, 0 < x j :=
  Filter.eventually_all.mpr fun _ => Measure.tendsto_eval_ae_ae.eventually clock_positive

/-- Relabelling the clocks along an equivalence of index types preserves their law. -/
theorem clocks_relabel {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W) :
    MeasurePreserving (fun (x : V → ℝ) (w : W) => x (e.symm w))
      (Measure.pi fun _ : V => expMeasure 1) (Measure.pi fun _ : W => expMeasure 1) := by
  have h := measurePreserving_piCongrLeft (fun _ : W => expMeasure 1) e
  convert h using 1
  funext x w
  simp [MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft_apply]

end

end WhichStep.Basic.Sampling

end

section

/-! ## Samplers and calibration

* `IsCalibrated μ σ p`: the sampler realises the law `p`, i.e. `μ {σ = a} = p a` for every token `a`
  (in `Measure.real` form).
* `IsCalibratedOn F μ S`: a family of samplers `S p`, indexed by laws, is calibrated at every law of
  the family `F` (for instance all probability vectors, or the binary ones).
* `MeasurableFibres σ`: every fibre `{σ = a}` is measurable.
* `sharedNoiseTable μ σ τ`: the joint token table of two samplers reading the same noise,
  `(i, j) ↦ μ {σ = i ∧ τ = j}`, a coupling of their laws.

A family of samplers indexed by laws has type `(V → ℝ) → Ω → V`. The Gumbel sampler `draw` and the
inverse-CDF sampler `inverseCDF` are two instances.
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory Set Probability

variable {Ω V W : Type*} [MeasurableSpace Ω]

/-- The sampler `σ`, run on noise of law `μ`, outputs each token `a` with
probability `p a`. -/
def IsCalibrated (μ : Measure Ω) (σ : Ω → V) (p : V → ℝ) : Prop :=
  ∀ a, μ.real {u | σ u = a} = p a

/-- The family of samplers `S`, indexed by laws, is calibrated at every law in `F`. -/
def IsCalibratedOn (F : Set (V → ℝ)) (μ : Measure Ω) (S : (V → ℝ) → Ω → V) : Prop :=
  ∀ p ∈ F, IsCalibrated μ (S p) p

/-- Every fibre `{u | σ u = a}` of the sampler is a measurable set. -/
def MeasurableFibres (σ : Ω → V) : Prop :=
  ∀ a, MeasurableSet {u | σ u = a}

/-- The joint token table of two samplers reading the same noise. -/
noncomputable def sharedNoiseTable (μ : Measure Ω) (σ : Ω → V) (τ : Ω → W) (i : V) (j : W) : ℝ :=
  μ.real {u | σ u = i ∧ τ u = j}

section Calibration

variable {μ : Measure Ω} {σ τ : Ω → V} {p : V → ℝ}

theorem IsCalibrated.apply (h : IsCalibrated μ σ p) (a : V) : μ.real {u | σ u = a} = p a := h a

theorem IsCalibrated.nonneg (h : IsCalibrated μ σ p) (a : V) : 0 ≤ p a :=
  h a ▸ measureReal_nonneg

/-- Calibration only sees the sampler almost everywhere. -/
theorem IsCalibrated.congr_ae (h : IsCalibrated μ σ p) (e : σ =ᵐ[μ] τ) : IsCalibrated μ τ p := by
  intro a
  rw [← h a, measureReal_def, measureReal_def]
  congr 1
  apply measure_congr
  filter_upwards [e] with u hu
  rw [hu]

theorem IsCalibratedOn.mono {F G : Set (V → ℝ)} {S : (V → ℝ) → Ω → V}
    (h : IsCalibratedOn F μ S) (sub : G ⊆ F) : IsCalibratedOn G μ S :=
  fun p hp => h p (sub hp)

/-- Calibration transfers along a measure-preserving map of the noise. -/
theorem IsCalibrated.comp_measurePreserving {Ω' : Type*} [MeasurableSpace Ω'] {μ' : Measure Ω'}
    {f : Ω' → Ω} (hf : MeasurePreserving f μ' μ) (fib : MeasurableFibres σ)
    (h : IsCalibrated μ σ p) : IsCalibrated μ' (σ ∘ f) p := by
  intro a
  rw [← h a, ← hf.map_eq, map_measureReal_apply hf.measurable (fib a)]
  rfl

/-- On a finite alphabet with measurable fibres, the law a calibrated sampler realises
under a probability measure is a probability vector. -/
theorem IsCalibrated.isProbVec [Fintype V] [IsProbabilityMeasure μ] (fib : MeasurableFibres σ)
    (h : IsCalibrated μ σ p) : IsProbVec p := by
  classical
  refine ⟨h.nonneg, ?_⟩
  simp_rw [← h _]
  rw [← measureReal_iUnion_fintype (f := fun a => {u | σ u = a})
    (fun a b hab => Set.disjoint_left.mpr fun u hu hv => hab (hu.symm.trans hv)) fib]
  have : (⋃ a, {u | σ u = a}) = univ := by ext u; simp
  rw [this, probReal_univ]

end Calibration

section Fibres

variable {σ : Ω → V}

theorem measurableFibres_of_measurable [MeasurableSpace V] [MeasurableSingletonClass V]
    (h : Measurable σ) : MeasurableFibres σ :=
  fun a => h (measurableSet_singleton a)

/-- Into a countable alphabet, measurable fibres make the sampler measurable. -/
theorem MeasurableFibres.measurable [MeasurableSpace V] [Countable V] (h : MeasurableFibres σ) :
    Measurable σ :=
  measurable_to_countable' fun a => h a

theorem MeasurableFibres.measurableSet_preimage [Countable V] (h : MeasurableFibres σ)
    (s : Set V) : MeasurableSet (σ ⁻¹' s) := by
  have : σ ⁻¹' s = ⋃ a ∈ s, {u | σ u = a} := by ext u; simp
  rw [this]
  exact MeasurableSet.biUnion s.to_countable fun a _ => h a

/-- Pairing answers on the same noise preserves measurability of the fibres, even when the
two answer types have no measurable space. -/
theorem MeasurableFibres.prodMk {τ : Ω → W} (hσ : MeasurableFibres σ)
    (hτ : MeasurableFibres τ) : MeasurableFibres fun z => (σ z, τ z) := by
  rintro ⟨x, y⟩
  have eq : {z | (σ z, τ z) = (x, y)} = {z | σ z = x} ∩ {z | τ z = y} := by
    ext z
    simp [Prod.ext_iff]
  rw [eq]
  exact (hσ x).inter (hτ y)

end Fibres

section Table

variable [Fintype V] [Fintype W] {μ : Measure Ω} {σ : Ω → V} {τ : Ω → W}

omit [Fintype V] in
private theorem table_row [IsFiniteMeasure μ] (hσ : MeasurableFibres σ) (hτ : MeasurableFibres τ)
    (i : V) : ∑ j, sharedNoiseTable μ σ τ i j = μ.real {u | σ u = i} := by
  classical
  let E := fun j => {u | σ u = i ∧ τ u = j}
  have hd : Pairwise (fun j k => Disjoint (E j) (E k)) :=
    fun j k h => Set.disjoint_left.mpr fun x hx hy => h (hx.2.symm.trans hy.2)
  have he : {u | σ u = i} = ⋃ j, E j := by ext u; simp [E]
  rw [he, measureReal_iUnion_fintype hd fun j => (hσ i).inter (hτ j)]
  rfl

/-- Two samplers on the same noise induce a coupling of the laws they realise. -/
theorem isCoupling_sharedNoiseTable [IsFiniteMeasure μ] (hσ : MeasurableFibres σ)
    (hτ : MeasurableFibres τ) :
    IsCoupling (fun i => μ.real {u | σ u = i}) (fun j => μ.real {u | τ u = j})
      (sharedNoiseTable μ σ τ) := by
  refine ⟨fun _ _ => measureReal_nonneg, table_row hσ hτ, fun j => ?_⟩
  have he (i : V) : sharedNoiseTable μ σ τ i j = sharedNoiseTable μ τ σ j i := by
    simp [sharedNoiseTable, and_comm]
  simp_rw [he]
  exact table_row hτ hσ j

/-- Two calibrated samplers on the same noise couple the laws they realise. -/
theorem IsCalibrated.isCoupling [IsFiniteMeasure μ] {p : V → ℝ} {q : W → ℝ}
    (hp : IsCalibrated μ σ p) (hq : IsCalibrated μ τ q) (hσ : MeasurableFibres σ)
    (hτ : MeasurableFibres τ) : IsCoupling p q (sharedNoiseTable μ σ τ) := by
  have h := isCoupling_sharedNoiseTable hσ hτ (μ := μ)
  simp_rw [hp _, hq _] at h
  exact h

end Table

section Agreement

variable {σ τ : Ω → V}

/-- Two samplers into a countable alphabet with measurable fibres agree on a measurable
set. -/
theorem MeasurableFibres.measurableSet_eq [Countable V] (hσ : MeasurableFibres σ)
    (hτ : MeasurableFibres τ) : MeasurableSet {u | σ u = τ u} := by
  have : {u | σ u = τ u} = ⋃ a, {u | σ u = a} ∩ {u | τ u = a} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
    exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
  rw [this]
  exact MeasurableSet.iUnion fun a => (hσ a).inter (hτ a)

end Agreement

/-! ### Events of samplers into finite alphabets -/

section Events

variable [Fintype V] [Fintype W]

omit [Fintype V] in
/-- A sampler with measurable fibres into a finite alphabet lands in any set measurably. -/
theorem measurableSet_mem_of_fibres {σ : Ω → V} [Finite V] (hσ : MeasurableFibres σ)
    (A : Set V) : MeasurableSet {u | σ u ∈ A} := by
  have e : {u | σ u ∈ A} = ⋃ a ∈ A, {u | σ u = a} := by ext u; simp
  rw [e]
  exact MeasurableSet.biUnion (Set.to_countable A) fun a _ => hσ a

/-- The probability that a sampler lands in `A` is the mass of `A` under its fibre law. -/
theorem measureReal_mem_eq_eventMass (μ : Measure Ω) [IsFiniteMeasure μ] {σ : Ω → V}
    (hσ : MeasurableFibres σ) (A : Set V) :
    μ.real {u | σ u ∈ A} = eventMass (fun a => μ.real {u | σ u = a}) A := by
  classical
  have e : {u | σ u ∈ A} = ⋃ a ∈ Finset.univ.filter (· ∈ A), {u | σ u = a} := by
    ext u; simp
  rw [e, measureReal_biUnion_finset, eventMass_eq_sum_filter]
  · intro a _ b _ hab
    exact Set.disjoint_left.mpr fun u ha hb => hab (ha.symm.trans hb)
  · exact fun a _ => hσ a

/-- **Events of a pair of samplers.** For two samplers with measurable fibres into finite
alphabets reading one noise of finite law `μ`, the probability that the pair lands in `C` is
the mass of `C` under their shared-noise table. -/
theorem measureReal_pair_mem_eq_eventMass (μ : Measure Ω) [IsFiniteMeasure μ] {σ : Ω → V}
    {τ : Ω → W} (hσ : MeasurableFibres σ) (hτ : MeasurableFibres τ) (C : Set (V × W)) :
    μ.real {u | (σ u, τ u) ∈ C} = eventMass (Function.uncurry (sharedNoiseTable μ σ τ)) C := by
  classical
  have e : {u | (σ u, τ u) ∈ C} =
      ⋃ z ∈ Finset.univ.filter (· ∈ C), {u | σ u = z.1 ∧ τ u = z.2} := by
    ext u; simp
  rw [e, measureReal_biUnion_finset, eventMass_eq_sum_filter]
  · rfl
  · intro z _ w _ hzw
    exact Set.disjoint_left.mpr fun u hz hw =>
      hzw (Prod.ext (hz.1.symm.trans hw.1) (hz.2.symm.trans hw.2))
  · exact fun z _ => (hσ z.1).inter (hτ z.2)

end Events

end WhichStep.Basic.Sampling

end

section

/-! ## Calibration at the measure and PMF level

* `isCalibrated_iff_map_eq`: a measurable sampler is calibrated for `p` exactly when it
  pushes the noise law forward to `toMeasure p`;
* `isCalibrated_ofPMF_iff_measurePreserving`: for a measurable sampler, calibration for
  `P` is `MeasurePreserving σ μ P.toMeasure`.
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory Set Probability

variable {Ω V : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {σ : Ω → V}
variable [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

/-- A measurable sampler is calibrated for `p` exactly when it pushes the noise law
forward to the probability measure with atom masses `p`. -/
theorem isCalibrated_iff_map_eq [IsProbabilityMeasure μ] (hσ : Measurable σ) {p : V → ℝ}
    (hp : IsProbVec p) : IsCalibrated μ σ p ↔ μ.map σ = toMeasure p hp := by
  constructor
  · intro h
    refine Measure.ext_of_singleton fun a => ?_
    rw [Measure.map_apply hσ (measurableSet_singleton a), toMeasure_apply_singleton, ← h a,
      measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    rfl
  · intro h a
    have := congrArg (fun ν : Measure V => ν.real {a}) h
    simp only [map_measureReal_apply hσ (measurableSet_singleton a)] at this
    rw [show {u | σ u = a} = σ ⁻¹' {a} from rfl, this, measureReal_def, toMeasure_apply_singleton,
      ENNReal.toReal_ofReal (hp.nonneg a)]

/-- For a measurable sampler, calibration for a `PMF` is measure preservation onto it. -/
theorem isCalibrated_ofPMF_iff_measurePreserving [IsProbabilityMeasure μ] (hσ : Measurable σ)
    (P : PMF V) : IsCalibrated μ σ (ofPMF P) ↔ MeasurePreserving σ μ P.toMeasure := by
  rw [isCalibrated_iff_map_eq hσ (isProbVec_ofPMF P)]
  have e : toMeasure (ofPMF P) (isProbVec_ofPMF P) = P.toMeasure := by
    rw [toMeasure, toPMF_ofPMF]
  rw [e]
  exact ⟨fun h => ⟨hσ, h⟩, fun h => h.map_eq⟩

end WhichStep.Basic.Sampling

end

section

/-! ## Calibration of indexed families of samplers -/

namespace WhichStep.Basic.Sampling

open MeasureTheory

variable {Ω V R R' : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Every sampler `σ r` of the family, run on noise of law `μ`, realises the law
`p r`. -/
def IsCalibratedFamily (μ : Measure Ω) (σ : R → Ω → V) (p : R → V → ℝ) : Prop :=
  ∀ r, IsCalibrated μ (σ r) (p r)

end WhichStep.Basic.Sampling

end

section

/-! ## The Gumbel-max sampler on exponential clocks

Gumbel-max sampling from a weight vector `p : V → ℝ` on a finite vocabulary, realised on
independent `Exp(1)` clocks `x : V → ℝ` (law `clocks V`). The standard Gumbel noise of
token `j` is `-log (x j)`, so token `i` wins the Gumbel race when
`log (p i) - log (x i)` is the strict maximum over the support of `p`, which for positive
clocks is the exponential race `p j * x i < p i * x j`.

* `winner p i`: the set of clock vectors on which `i` strictly wins the exponential race
  (cross-multiplied, so zero weights never win and never matter);
* `agreementCell p q i`: the Moulton–Jiang closed form of the probability that both
  races are won by `i`; `shared_winner_mass` proves it;
* `ae_unique_winner`: for a probability vector the race has a unique winner almost surely;
* `draw p`: the Gumbel sampler, the winner when there is one and a fixed token otherwise;
  `draw_law` (calibration, `draw_isCalibrated`) and `draw_measurable`;
* `raceTable p q`: the joint token table of the two races on common clocks, a coupling of
  `p` and `q` (`raceTable_coupling`);
* `envelope d = 2d/(1+d)`: the Gumbel total-variation envelope.

Everything is stated for a finite type `V`; statements about `Fin (n+1)` are instances.
Reference for the agreement probability: Moulton and Jiang, arXiv:1809.04052.
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory ProbabilityTheory Set Real Probability
open scoped ENNReal

noncomputable section

section Race

private theorem exp_laplace {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ x, ENNReal.ofReal (exp (-(a*x))) ∂expMeasure 1 = ENNReal.ofReal (1/(1+a)) := by
  change (∫⁻ x, ENNReal.ofReal (exp (-(a*x))) ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) :=
    ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  rw [lintegral_withDensity_eq_lintegral_mul _ hm (by fun_prop)]
  have hr : 0 < 1+a := by linarith
  calc
    _ = ∫⁻ x, ENNReal.ofReal (1/(1+a)) * exponentialPDF (1+a) x := by
      apply lintegral_congr
      intro x
      simp only [Pi.mul_apply]
      by_cases hx : 0 ≤ x
      · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, ← ENNReal.ofReal_mul
          (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply congrArg ENNReal.ofReal
        rw [one_mul, one_mul, ← exp_add, ← mul_assoc, one_div_mul_cancel (ne_of_gt hr), one_mul]
        congr 1
        ring
      · simp [exponentialPDF_of_neg (lt_of_not_ge hx)]
    _ = _ := by rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                      lintegral_exponentialPDF_eq_one hr, mul_one]

private theorem product_tail {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j)
    {t : ℝ} (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin n => expMeasure 1) (univ.pi fun j => Ioi (a j*t)) =
      ENNReal.ofReal (exp (-((∑ j, a j)*t))) := by
  rw [Measure.pi_pi]
  simp_rw [exp_tail (mul_nonneg (ha _) ht)]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intros; positivity), ← Real.exp_sum]
  congr 2
  rw [Finset.sum_neg_distrib, Finset.sum_mul]

private theorem separated_measurable {n : ℕ} (a : Fin n → ℝ) :
    MeasurableSet {z : ℝ × (Fin n → ℝ) | 0 < z.1 ∧ ∀ j, a j*z.1 < z.2 j} := by
  rw [Set.ofPred_and]
  refine MeasurableSet.inter (measurableSet_lt measurable_const measurable_fst) ?_
  change MeasurableSet {z : ℝ × (Fin n → ℝ) | ∀ j, a j * z.1 < z.2 j}
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  apply measurableSet_lt <;> fun_prop

/-- An independent distinguished Exp(1) clock must beat every competing
clock by the indicated (possibly zero) factor. -/
theorem separated_race_mass {n : ℕ} (a : Fin n → ℝ) (ha : ∀ j, 0 ≤ a j) :
    ((expMeasure 1).prod (Measure.pi (fun _ : Fin n => expMeasure 1)))
      {z : ℝ × (Fin n → ℝ) | 0 < z.1 ∧ ∀ j, a j * z.1 < z.2 j} =
      ENNReal.ofReal (1/(1 + ∑ j, a j)) := by
  rw [Measure.prod_apply (separated_measurable a), ← exp_laplace (Finset.sum_nonneg (fun j _ => ha j))]
  apply lintegral_congr_ae
  filter_upwards [clock_positive] with t ht
  convert product_tail a ha ht.le using 2
  ext z
  simp [ht]

/-- A positive-weight token strictly wins the exponential race. Cross
multiplication makes competing zero weights harmless. -/
def winner {V : Type*} (p : V → ℝ) (i : V) : Set (V → ℝ) :=
  {x | 0 < p i ∧ 0 < x i ∧ ∀ j, j ≠ i → p j*x i < p i*x j}

theorem winner_measurable {V : Type*} [Fintype V] (p : V → ℝ) (i : V) :
    MeasurableSet (winner p i) := by
  classical
  by_cases hi : 0 < p i
  · simp only [winner, hi, true_and]
    rw [Set.ofPred_and]
    refine MeasurableSet.inter (measurableSet_lt measurable_const (measurable_pi_apply i)) ?_
    change MeasurableSet {x : V → ℝ | ∀ j, j ≠ i → p j*x i < p i*x j}
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hj : j ≠ i
    · convert (measurableSet_lt (measurable_const.mul (measurable_pi_apply i))
          (measurable_const.mul (measurable_pi_apply j)) :
          MeasurableSet {x : V → ℝ | p j*x i < p i*x j}) using 1
      ext x
      exact ⟨fun h => h hj, fun h _ => h⟩
    · simp [hj]
  · simp [winner, hi]

theorem winners_disjoint {V : Type*} (p : V → ℝ) {i j : V} (hij : i ≠ j) :
    Disjoint (winner p i) (winner p j) := by
  apply Set.disjoint_left.mpr
  intro x hi hj
  exact (hi.2.2 j hij.symm).not_gt (hj.2.2 i hij)

/-- The closed-form diagonal mass of the shared Gumbel race (Moulton–Jiang), with zero
assigned to a token outside either support. -/
def agreementCell {V : Type*} [Fintype V] (p q : V → ℝ) (i : V) : ℝ :=
  if p i = 0 ∨ q i = 0 then 0 else 1 / ∑ j, max (p j / p i) (q j / q i)

theorem agreementCell_nonneg {V : Type*} [Fintype V] {p q : V → ℝ} (hp : ∀ i, 0 ≤ p i)
    (i : V) : 0 ≤ agreementCell p q i := by
  unfold agreementCell
  split
  · rfl
  · exact div_nonneg zero_le_one (Finset.sum_nonneg fun j _ =>
      (div_nonneg (hp j) (hp i)).trans (le_max_left _ _))

theorem agreement_self {V : Type*} [Fintype V] (p : V → ℝ)
    (hm : ∑ j, p j = 1) (i : V) : agreementCell p p i = p i := by
  by_cases hz : p i = 0
  · simp [agreementCell, hz]
  · simp [agreementCell, hz, ← Finset.sum_div, hm]

private theorem shared_winner_mass_fin {n : ℕ} (p q : Fin (n+1) → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (i : Fin (n+1)) :
    Measure.pi (fun _ : Fin (n+1) => expMeasure 1) (winner p i ∩ winner q i) =
      ENNReal.ofReal (agreementCell p q i) := by
  by_cases h : p i = 0 ∨ q i = 0
  · rcases h with h | h <;> simp [winner, agreementCell, h]
  have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm fun hi => h (Or.inl hi))
  have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm fun hi => h (Or.inr hi))
  let r := fun j => max (p j / p i) (q j / q i)
  let s : Set (ℝ × (Fin n → ℝ)) := {z | 0 < z.1 ∧ ∀ j, r (i.succAbove j) * z.1 < z.2 j}
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  have heq : winner p i ∩ winner q i = e ⁻¹' s := by
    ext x
    change (0 < p i ∧ 0 < x i ∧ _) ∧ (0 < q i ∧ 0 < x i ∧ _) ↔
      0 < x i ∧ ∀ j, r (i.succAbove j)*x i < x (i.succAbove j)
    simp only [hpi, hqi, true_and, i.forall_iff_succAbove, ne_eq, not_true_eq_false,
      false_implies, Fin.succAbove_ne, not_false_eq_true, true_implies]
    constructor
    · rintro ⟨⟨hx, hp'⟩, _, hq'⟩
      refine ⟨hx, fun j => ?_⟩
      dsimp only [r]
      rw [max_mul_of_nonneg _ _ hx.le, max_lt_iff]
      constructor
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hpi, mul_comm (x _)]
        exact hp' j
      · rw [div_mul_eq_mul_div, div_lt_iff₀ hqi, mul_comm (x _)]
        exact hq' j
    · rintro ⟨hx, hv⟩
      have hbounds (j) := hv j
      simp only [r, max_mul_of_nonneg _ _ hx.le, max_lt_iff, div_mul_eq_mul_div,
        div_lt_iff₀ hpi, div_lt_iff₀ hqi] at hbounds
      exact ⟨⟨hx, fun j => by simpa [mul_comm] using (hbounds j).1⟩,
        hx, fun j => by simpa [mul_comm] using (hbounds j).2⟩
  have hn j : 0 ≤ r (i.succAbove j) :=
    (div_nonneg (hp _) hpi.le).trans (le_max_left _ _)
  have hsum : (∑ j, r j) = 1 + ∑ j, r (i.succAbove j) := by
    rw [i.sum_univ_succAbove]
    simp [r, hpi.ne', hqi.ne']
  rw [heq, (measurePreserving_piFinSuccAbove (fun _ => expMeasure 1) i).measure_preimage
    (separated_measurable _).nullMeasurableSet, separated_race_mass _ hn]
  simp only [agreementCell, h, ↓reduceIte]
  rw [← hsum]

private theorem winner_relabel {V W : Type*} (e : V ≃ W) (p : V → ℝ) (i : V) (x : V → ℝ) :
    x ∈ winner p i ↔
      (fun w => x (e.symm w)) ∈ winner (fun w => p (e.symm w)) (e i) := by
  simp only [winner, mem_ofPred_eq, Equiv.symm_apply_apply]
  refine and_congr Iff.rfl (and_congr Iff.rfl ?_)
  constructor
  · intro h w hw
    exact h _ (fun he => hw (by rw [← he, Equiv.apply_symm_apply]))
  · intro h j hj
    simpa using h (e j) (fun he => hj (e.injective he))

private theorem agreementCell_relabel {V W : Type*} [Fintype V] [Fintype W] (e : V ≃ W)
    (p q : V → ℝ) (i : V) :
    agreementCell (fun w => p (e.symm w)) (fun w => q (e.symm w)) (e i) = agreementCell p q i := by
  simp only [agreementCell, Equiv.symm_apply_apply]
  congr 2
  exact Equiv.sum_comp e.symm (fun j => max (p j / p i) (q j / q i))

/-- Per-token diagonal probability for an actual finite product of iid Exp(1)
clocks. Either vector may have zeros and neither needs to be normalized. -/
theorem shared_winner_mass {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (i : V) :
    Measure.pi (fun _ : V => expMeasure 1) (winner p i ∩ winner q i) =
      ENNReal.ofReal (agreementCell p q i) := by
  have : Nonempty V := ⟨i⟩
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card V = m + 1 :=
    ⟨Fintype.card V - 1, (Nat.succ_pred_eq_of_pos Fintype.card_pos).symm⟩
  let e : V ≃ Fin (m+1) := (Fintype.equivFin V).trans (finCongr hm)
  let f := fun (x : V → ℝ) (w : Fin (m+1)) => x (e.symm w)
  have hpre : winner p i ∩ winner q i =
      f ⁻¹' (winner (fun w => p (e.symm w)) (e i) ∩ winner (fun w => q (e.symm w)) (e i)) := by
    ext x
    simp only [mem_inter_iff, mem_preimage, f]
    rw [winner_relabel e p i x, winner_relabel e q i x]
  rw [hpre, (clocks_relabel e).measure_preimage
    ((winner_measurable _ _).inter (winner_measurable _ _)).nullMeasurableSet,
    shared_winner_mass_fin _ _ (fun _ => hp _) (fun _ => hq _), agreementCell_relabel]

/-- Probability of a common strict winning token, summed over all diagonal
cells of the shared race. -/
theorem agreement_mass {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    Measure.pi (fun _ : V => expMeasure 1) (⋃ i, winner p i ∩ winner q i) =
      ENNReal.ofReal (∑ i, agreementCell p q i) := by
  rw [measure_iUnion (fun i j hij => (winners_disjoint p hij).mono inter_subset_left inter_subset_left)
    (fun i => (winner_measurable p i).inter (winner_measurable q i)), tsum_fintype]
  simp_rw [shared_winner_mass p q hp hq]
  rw [ENNReal.ofReal_sum_of_nonneg]
  intro i _
  exact agreementCell_nonneg hp i

/-- A token of positive weight has log-weight plus independent standard
Gumbel noise; zero-weight tokens are masked. -/
def gumbelWinner {V : Type*} (p : V → ℝ) (i : V) : Set (V → ℝ) :=
  {x | 0 < p i ∧ ∀ j, j ≠ i → 0 < p j →
    Real.log (p j) - Real.log (x j) < Real.log (p i) - Real.log (x i)}

theorem gumbelWinner_measurable {V : Type*} [Countable V] (p : V → ℝ) (i : V) :
    MeasurableSet (gumbelWinner p i) := by
  classical
  by_cases hi : 0 < p i
  · simp only [gumbelWinner, hi, true_and, ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    by_cases hji : j ≠ i <;> by_cases hj : 0 < p j <;> simp [hji,hj]
    fun_prop
  · simp [gumbelWinner,hi]

/-- At most one token wins the Gumbel race. -/
theorem gumbelWinner_unique {V : Type*} (p : V → ℝ) {x : V → ℝ} {i j : V}
    (hi : x ∈ gumbelWinner p i) (hj : x ∈ gumbelWinner p j) : i = j := by
  by_contra h
  exact (hi.2 j (Ne.symm h) hj.1).not_gt (hj.2 i h hi.1)

theorem winner_iff_gumbel {V : Type*} (p : V → ℝ) (hp : ∀ j, 0 ≤ p j)
    (i : V) (x : V → ℝ) (hx : ∀ j, 0 < x j) :
    x ∈ winner p i ↔ x ∈ gumbelWinner p i := by
  have hlog j (hj : 0 < p j) (hi : 0 < p i) :
      Real.log (p j) - Real.log (x j) < Real.log (p i) - Real.log (x i) ↔
        p j * x i < p i * x j := by
    rw [← Real.log_div hj.ne' (hx j).ne', ← Real.log_div hi.ne' (hx i).ne',
      Real.log_lt_log_iff (div_pos hj (hx j)) (div_pos hi (hx i)), div_lt_div_iff₀ (hx j) (hx i)]
  constructor
  · rintro ⟨hi, _, hw⟩
    exact ⟨hi, fun j hj hjp => (hlog j hjp hi).mpr (hw j hj)⟩
  · rintro ⟨hi, hw⟩
    refine ⟨hi, hx i, fun j hj => ?_⟩
    rcases (hp j).eq_or_lt with hz | hpos
    · rw [← hz, zero_mul]
      exact mul_pos hi (hx j)
    · exact (hlog j hpos hi).mp (hw j hj hpos)

/-- The diagonal Gumbel coupling cell, including zero-weight support boundaries. -/
theorem gumbel_diagonal {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) (i : V) :
    Measure.pi (fun _ : V => expMeasure 1) (gumbelWinner p i ∩ gumbelWinner q i) =
      ENNReal.ofReal (agreementCell p q i) := by
  rw [← shared_winner_mass p q hp hq]
  apply measure_congr
  filter_upwards [clocks_positive (V := V)] with x hx
  simp only [mem_inter_iff, winner_iff_gumbel p hp i x hx, winner_iff_gumbel q hq i x hx]

/-- Moulton–Jiang's exact agreement probability for token-keyed Gumbel max
on the same tape, with arbitrary nonnegative weights and masked tokens. -/
theorem gumbel_agreement_mass {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ j, 0 ≤ p j) (hq : ∀ j, 0 ≤ q j) :
    Measure.pi (fun _ : V => expMeasure 1)
      (⋃ i, gumbelWinner p i ∩ gumbelWinner q i) =
      ENNReal.ofReal (∑ i, agreementCell p q i) := by
  rw [← agreement_mass p q hp hq]
  apply measure_congr
  filter_upwards [clocks_positive (V := V)] with x hx
  simp only [Set.mem_iUnion, Set.mem_inter_iff, winner_iff_gumbel p hp _ x hx,
    winner_iff_gumbel q hq _ x hx]

/-- For normalized weights a strict race winner exists almost surely, so the
tie rule has zero probability of being used. -/
theorem ae_unique_winner {V : Type*} [Fintype V] (p : V → ℝ) (hp : IsProbVec p) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => expMeasure 1), ∃! i, x ∈ winner p i := by
  obtain ⟨hp, hm⟩ := hp
  have h := agreement_mass p p hp hp
  simp only [inter_self, agreement_self p hm, hm, ENNReal.ofReal_one] at h
  have he : ∀ᵐ x ∂Measure.pi (fun _ : V => expMeasure 1), x ∈ ⋃ i, winner p i :=
    (mem_ae_iff_prob_eq_one (MeasurableSet.iUnion (winner_measurable p))).mpr h
  filter_upwards [he] with x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact ⟨i, hi, fun j hj => by
    by_contra hne
    exact (Set.disjoint_left.mp (winners_disjoint p hne)) hj hi⟩

/-- For a probability vector the Gumbel race has a winner almost surely. -/
theorem ae_exists_gumbelWinner {V : Type*} [Fintype V] (p : V → ℝ) (hp : IsProbVec p) :
    ∀ᵐ x ∂Measure.pi (fun _ : V => expMeasure 1), ∃ i, x ∈ gumbelWinner p i := by
  obtain ⟨hp, hm⟩ := hp
  filter_upwards [clocks_positive (V := V), ae_unique_winner p ⟨hp, hm⟩] with x hx h
  obtain ⟨i, hi, _⟩ := h
  exact ⟨i, (winner_iff_gumbel p hp i x hx).mp hi⟩

/-- The agreement probability of any two token-valued samplers selecting
their own Gumbel maximum whenever it is unique, including arbitrary tie rules. -/
theorem draw_agreement_mass {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q)
    (drawP drawQ : (V → ℝ) → V)
    (hP : ∀ x i, x ∈ gumbelWinner p i → drawP x = i)
    (hQ : ∀ x i, x ∈ gumbelWinner q i → drawQ x = i) :
    Measure.pi (fun _ : V => expMeasure 1) {x | drawP x = drawQ x} =
      ENNReal.ofReal (∑ i, agreementCell p q i) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  rw [← gumbel_agreement_mass p q hp hq]
  apply measure_congr
  filter_upwards [clocks_positive (V := V), ae_unique_winner p ⟨hp, pm⟩, ae_unique_winner q ⟨hq, qm⟩]
    with x hx xp xq
  obtain ⟨i, hi, _⟩ := xp
  obtain ⟨j, hj, _⟩ := xq
  have hw := (winner_iff_gumbel p hp i x hx).mp hi
  have hw' := (winner_iff_gumbel q hq j x hx).mp hj
  simp only [mem_iUnion, mem_inter_iff]
  constructor
  · intro heq
    rw [hP x i hw, hQ x j hw'] at heq
    exact ⟨i,hw, heq ▸ hw'⟩
  · rintro ⟨k, hk, hk'⟩
    exact (hP x k hk).trans (hQ x k hk').symm

/-- Any sampler that returns the Gumbel winner whenever there is one is equal almost
surely to the winner, so its fibre is the winning event up to a null set. -/
theorem fibre_ae_eq_gumbelWinner {V : Type*} [Fintype V] (p : V → ℝ) (hp : IsProbVec p)
    (σ : (V → ℝ) → V) (hσ : ∀ x i, x ∈ gumbelWinner p i → σ x = i)
    (i : V) :
    {x | σ x = i} =ᵐ[Measure.pi (fun _ : V => expMeasure 1)] gumbelWinner p i := by
  obtain ⟨hp, pm⟩ := hp
  filter_upwards [ae_exists_gumbelWinner p ⟨hp, pm⟩] with x hx
  obtain ⟨j, hj⟩ := hx
  change σ x = i ↔ x ∈ gumbelWinner p i
  rw [hσ x j hj]
  exact ⟨fun e => e ▸ hj, fun hi => gumbelWinner_unique p hj hi⟩

/-- Every sampler returning the Gumbel winner whenever there is one is calibrated. -/
theorem isCalibrated_of_gumbelWinner {V : Type*} [Fintype V] (p : V → ℝ) (hp : IsProbVec p)
    (σ : (V → ℝ) → V) (hσ : ∀ x i, x ∈ gumbelWinner p i → σ x = i) :
    IsCalibrated (clocks V) σ p := by
  obtain ⟨hp, pm⟩ := hp
  intro i
  rw [measureReal_def, measure_congr (fibre_ae_eq_gumbelWinner p ⟨hp, pm⟩ σ hσ i),
    ← inter_self (gumbelWinner p i), gumbel_diagonal p p hp hp, agreement_self p pm,
    ENNReal.toReal_ofReal (hp i)]

end Race

section Draw

variable {V : Type*}

/-- The Gumbel sampler: the token winning the Gumbel race on the clocks `x`, and the
default token on the null set of clock vectors without a strict winner. One common
deterministic sampling instruction for every weight vector. -/
def draw [Inhabited V] (p : V → ℝ) (x : V → ℝ) : V := by
  classical exact if h : ∃ i, x ∈ gumbelWinner p i then h.choose else default

theorem draw_respects [Inhabited V] (p : V → ℝ) (x : V → ℝ) (i : V) (hi : x ∈ gumbelWinner p i) :
    draw p x = i := by
  have h : ∃ j, x ∈ gumbelWinner p j := ⟨i,hi⟩
  simpa [draw,h] using gumbelWinner_unique p h.choose_spec hi

theorem draw_measurable [Countable V] [Inhabited V] [MeasurableSpace V] (p : V → ℝ) :
    Measurable (draw p) := by
  classical
  apply measurable_to_countable'
  intro i
  let U := ⋃ j, gumbelWinner p j
  have mu : MeasurableSet U := MeasurableSet.iUnion (gumbelWinner_measurable p)
  by_cases hd : default = i
  · have eq : draw p ⁻¹' {i} = gumbelWinner p i ∪ Uᶜ := by
      ext x
      change draw p x = i ↔ x ∈ gumbelWinner p i ∨ x ∉ U
      by_cases h : ∃ j, x ∈ gumbelWinner p j
      · obtain ⟨j,hj⟩ := h
        have hu : x ∈ U := mem_iUnion.mpr ⟨j,hj⟩
        rw [draw_respects p x j hj]
        simp only [hu,not_true_eq_false,or_false]
        exact ⟨fun e => e ▸ hj, fun hi => gumbelWinner_unique p hj hi⟩
      · exact ⟨fun _ => Or.inr (fun hu => h (mem_iUnion.mp hu)), fun _ => by simp [draw,h,hd]⟩
    exact eq ▸ (gumbelWinner_measurable p i).union mu.compl
  · have eq : draw p ⁻¹' {i} = gumbelWinner p i := by
      ext x
      change draw p x = i ↔ x ∈ gumbelWinner p i
      constructor
      · intro he
        by_cases h : ∃ j, x ∈ gumbelWinner p j
        · obtain ⟨j,hj⟩ := h
          rw [draw_respects p x j hj] at he
          exact he ▸ hj
        · simp [draw,h,hd] at he
      · exact draw_respects p x i
    exact eq ▸ gumbelWinner_measurable p i

theorem draw_measurableFibres [Countable V] [Inhabited V] (p : V → ℝ) :
    MeasurableFibres (draw p) := by
  let _ : MeasurableSpace V := ⊤
  exact measurableFibres_of_measurable (draw_measurable p)

/-- The Gumbel sampler realises its weight vector: token `i` is drawn with probability
`p i`. -/
theorem draw_law [Fintype V] [Inhabited V] (p : V → ℝ) (hp : IsProbVec p)
    (i : V) : (clocks V).real {x | draw p x = i} = p i := by
  obtain ⟨hp, pm⟩ := hp
  exact isCalibrated_of_gumbelWinner p ⟨hp, pm⟩ (draw p) (draw_respects p) i

theorem draw_isCalibrated [Fintype V] [Inhabited V] {p : V → ℝ} (hp : IsProbVec p) :
    IsCalibrated (clocks V) (draw p) p :=
  draw_law p hp

/-- The Gumbel sampler is calibrated at every probability vector. -/
theorem draw_isCalibratedOn [Fintype V] [Inhabited V] :
    IsCalibratedOn {p : V → ℝ | IsProbVec p} (clocks V) draw :=
  fun _ hp => draw_isCalibrated hp

section Table

variable [Fintype V]

/-- The joint token table of two Gumbel races on common clocks: the probability that
`p`'s race is won by `i` and `q`'s by `j`. -/
def raceTable (p q : V → ℝ) (i j : V) : ℝ :=
  (clocks V).real (gumbelWinner p i ∩ gumbelWinner q j)

/-- The diagonal cells of the shared exponential-race table are the agreement cells. -/
theorem raceTable_diag_eq (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) (i : V) :
    raceTable p q i i = agreementCell p q i := by
  rw [raceTable, Measure.real, clocks, gumbel_diagonal p q hp hq i,
    ENNReal.toReal_ofReal]
  exact agreementCell_nonneg hp i

theorem raceTable_eq_winner (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : ∀ j, 0 ≤ q j) (i j : V) :
    raceTable p q i j = (clocks V).real (winner p i ∩ winner q j) := by
  simp only [raceTable, measureReal_def, clocks]
  apply congrArg ENNReal.toReal
  apply measure_congr
  filter_upwards [clocks_positive (V := V)] with x hx
  exact and_congr (winner_iff_gumbel p hp i x hx).symm (winner_iff_gumbel q hq j x hx).symm

/-- The race table is the shared-noise table of any two samplers that return their Gumbel
winners, in particular of `draw p` and `draw q`. -/
theorem raceTable_eq_sharedNoiseTable (p q : V → ℝ) (hp : IsProbVec p) (hq : IsProbVec q)
    (a b : (V → ℝ) → V)
    (wa : ∀ x i, x ∈ gumbelWinner p i → a x = i) (wb : ∀ x j, x ∈ gumbelWinner q j → b x = j) :
    raceTable p q = sharedNoiseTable (clocks V) a b := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  funext i j
  simp only [raceTable, sharedNoiseTable, measureReal_def]
  apply congrArg ENNReal.toReal
  apply measure_congr
  have ha := fibre_ae_eq_gumbelWinner p ⟨hp, pm⟩ a wa i
  have hb := fibre_ae_eq_gumbelWinner q ⟨hq, qm⟩ b wb j
  exact (ha.inter hb).symm

private theorem race_row (p q : V → ℝ) (hp : ∀ i, 0 ≤ p i) (hq : IsProbVec q)
    (i : V) : ∑ j, raceTable p q i j = agreementCell p p i := by
  obtain ⟨hq, qm⟩ := hq
  simp_rw [raceTable_eq_winner p q hp hq]
  rw [← measureReal_iUnion_fintype (f := fun j => winner p i ∩ winner q j)
    (fun j k hjk => (winners_disjoint q hjk).mono inter_subset_right inter_subset_right)
    (fun j => (winner_measurable p i).inter (winner_measurable q j))]
  have he : (⋃ j, winner p i ∩ winner q j) =ᵐ[clocks V] winner p i := by
    filter_upwards [ae_unique_winner q ⟨hq, qm⟩] with x hx
    obtain ⟨j,hj,_⟩ := hx
    simp only [mem_iUnion,mem_inter_iff]
    exact ⟨fun ⟨_,hi,_⟩ => hi, fun hi => ⟨j,hi,hj⟩⟩
  rw [measureReal_def, measure_congr he, ← inter_self (winner p i), shared_winner_mass p p hp hp i,
    ENNReal.toReal_ofReal (agreementCell_nonneg hp i)]

/-- The Gumbel race table couples the two laws. -/
theorem raceTable_coupling (p q : V → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    IsCoupling p q (raceTable p q) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  refine ⟨fun _ _ => measureReal_nonneg, fun i => ?_, fun j => ?_⟩
  · rw [race_row p q hp ⟨hq, qm⟩ i, agreement_self p pm]
  · have h := race_row q p hq ⟨hp, pm⟩ j
    rw [agreement_self q qm] at h
    simpa only [raceTable, inter_comm] using h

end Table

/-- The Gumbel total-variation envelope `2d/(1+d)` at distance `d`. -/
def envelope (d : ℝ) : ℝ := 2*d/(1+d)

end Draw

end

end WhichStep.Basic.Sampling

end

section

/-! ## The inverse-CDF sampler

Inverse-CDF sampling from a weight vector on the ordered vocabulary `Fin n`: the tokens
cut `[0, 1)` into consecutive half-open cells, cell `i` having length `p i`, and a uniform
rank `u` (law `uniformRank`) selects the token whose cell contains it.

* `inverseCell p u i`: `u` lies in token `i`'s cell `[cumulative p i, cumulative p (i+1))`;
  `inverse_initial_segment`: for nonnegative masses, the token is among the first `k`
  exactly when `u < cumulative p k`;
* `inverseCDF p u : Fin (n+1)`: the token whose cell contains `u` (token `0` off
  `[0, 1)`, where the uniform rank never lands); `inverseCDF_of_cell`,
  `measurable_inverseCDF`;
* `inverseCDF_val_lt_iff`: on `[0, 1)` the sampled token is among the first `k` exactly when
  the rank lies below `cumulative p k`;
* calibration: `inverseCDF_law` (`uniformRank {inverseCDF p = a} = p a`),
  `inverseCDF_isCalibrated`, and `inverseCDF_atom` (the same for the pushforward measure).

An ordered finite vocabulary is order-isomorphic to some `Fin (n+1)`; the sampler is
stated on `Fin (n+1)` because every caller indexes tokens by their rank in the order.
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory Set Probability

noncomputable section

section Cumulative

variable {n : ℕ}

/-- The cumulative mass of the first `k` tokens in the vocabulary's fixed order. -/
def cumulative (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ i, if i.val < k then p i else 0

/-- The cumulative mass at the cut `k` is the mass of the event `{i | i < k}`. -/
theorem cumulative_eq_eventMass (p : Fin n → ℝ) (k : ℕ) :
    cumulative p k = eventMass p {i | i.val < k} := by
  classical
  simp only [cumulative, eventMass_def, Set.mem_ofPred_eq]

theorem cumulative_mono (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) : Monotone (cumulative p) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  by_cases h : i.val < a
  · simp [h, h.trans_le hab]
  · by_cases h' : i.val < b <;> simp [h, h', hp]

theorem cumulative_step (p : Fin n → ℝ) (k : Fin n) :
    cumulative p (k.val+1) - cumulative p k.val = p k := by
  unfold cumulative
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
  · simp
  · intro j _ ne
    have ij : j.val ≠ k.val := Fin.val_ne_of_ne ne
    by_cases h : j.val < k.val
    · simp [h, show j.val < k.val+1 by omega]
    · simp [h, show ¬ j.val < k.val+1 by omega]
  · simp

theorem cumulative_start (p : Fin n → ℝ) : cumulative p 0 = 0 := by simp [cumulative]

theorem cumulative_end (p : Fin n → ℝ) (norm : ∑ i, p i = 1) : cumulative p n = 1 := by
  simpa only [cumulative, Fin.is_lt, ite_true] using norm

theorem cumulative_nonneg (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ) : 0 ≤ cumulative p k :=
  Finset.sum_nonneg fun j _ => by split <;> simp [hp]

theorem cumulative_le_one (p : Fin n → ℝ) (hp : IsProbVec p) (k : ℕ) :
    cumulative p k ≤ 1 := by
  obtain ⟨hp, pm⟩ := hp
  rw [← pm]
  exact Finset.sum_le_sum fun j _ => by split <;> simp [hp]

/-- Selecting a token by inverse CDF means selecting its half-open cell. -/
def inverseCell (p : Fin n → ℝ) (u : ℝ) (i : Fin n) : Prop :=
  cumulative p i.val ≤ u ∧ u < cumulative p (i.val+1)

/-- All correct tokens forming an initial segment gives a single threshold,
even with zero-mass cells and boundary draws. -/
theorem inverse_initial_segment (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) {u : ℝ}
    {i : Fin n} (hs : inverseCell p u i) (k : ℕ) : i.val < k ↔ u < cumulative p k := by
  constructor
  · exact fun h ↦ hs.2.trans_le (cumulative_mono p hp (Nat.succ_le_of_lt h))
  · intro h
    by_contra! hn
    exact (not_lt_of_ge ((cumulative_mono p hp hn).trans hs.1)) h

/-- For nonnegative masses each rank lies in at most one cell. -/
theorem inverseCell_unique (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) {u : ℝ} {i j : Fin n}
    (hi : inverseCell p u i) (hj : inverseCell p u j) : i = j := by
  have cut (k : ℕ) : i.val < k ↔ j.val < k :=
    (inverse_initial_segment p hp hi k).trans (inverse_initial_segment p hp hj k).symm
  exact Fin.ext (by have := cut (i.val+1); have := cut (j.val+1); omega)

/-- For a probability vector every rank in `[0, 1)` lies in some cell. -/
theorem exists_inverseCell (p : Fin (n+1) → ℝ) (pm : ∑ a, p a = 1) {v : ℝ} (hv : v ∈ Ico 0 1) :
    ∃ a, inverseCell p v a := by
  have ex : ∃ k : ℕ, v < cumulative p k := ⟨n+1, by rw [cumulative_end p pm]; exact hv.2⟩
  have hk : 0 < Nat.find ex := by
    by_contra! hn
    have hit := Nat.find_spec ex
    rw [Nat.eq_zero_of_le_zero hn, cumulative_start] at hit
    exact hv.1.not_gt hit
  have stop : Nat.find ex ≤ n+1 := Nat.find_min' ex (by rw [cumulative_end p pm]; exact hv.2)
  refine ⟨⟨Nat.find ex - 1,by omega⟩,le_of_not_gt (Nat.find_min ex (m := Nat.find ex - 1) (by omega)),?_⟩
  change v < cumulative p (Nat.find ex-1+1)
  simpa only [Nat.sub_add_cancel hk] using Nat.find_spec ex

end Cumulative

section Sampler

variable {n : ℕ}

/-- The inverse-CDF sampler: the token whose cell contains the rank `v`. Disjoint
half-open cells handle distributions with zero masses; the value `0` off `[0, 1)` is
never used under the uniform rank. -/
def inverseCDF (p : Fin (n+1) → ℝ) (v : ℝ) : Fin (n+1) := by
  classical exact if h : ∃ a, inverseCell p v a then h.choose else 0

theorem inverseCDF_of_cell {p : Fin (n+1) → ℝ} (hp : ∀ a, 0 ≤ p a) {v : ℝ}
    {a : Fin (n+1)} (ha : inverseCell p v a) : inverseCDF p v = a := by
  have ex : ∃ b, inverseCell p v b := ⟨a,ha⟩
  rw [inverseCDF, dite_eq_left ex]
  exact inverseCell_unique p hp ex.choose_spec ha

/-- On `[0, 1)` the inverse-CDF sampler returns one of the first `k` tokens exactly when
the rank lies below the cumulative mass at the cut `k`. -/
theorem inverseCDF_val_lt_iff (p : Fin (n+1) → ℝ) (hp : IsProbVec p) {v : ℝ}
    (hv : v ∈ Ico 0 1) (k : ℕ) : (inverseCDF p v).val < k ↔ v < cumulative p k := by
  obtain ⟨i, hi⟩ := exists_inverseCell p hp.sum_eq_one hv
  rw [inverseCDF_of_cell hp.nonneg hi]
  exact inverse_initial_segment p hp.nonneg hi k

/-- On `[0, 1)` the inverse-CDF sampler selects token `a` exactly on `a`'s cell. -/
theorem inverseCDF_eq_iff (p : Fin (n+1) → ℝ) (hp : IsProbVec p)
    {v : ℝ} (hv : v ∈ Ico 0 1) (a : Fin (n+1)) : inverseCDF p v = a ↔ inverseCell p v a := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨b, hb⟩ := exists_inverseCell p pm hv
  rw [inverseCDF_of_cell hp hb]
  exact ⟨fun e => e ▸ hb, fun ha => inverseCell_unique p hp hb ha⟩

/-- Measurability of the inverse CDF includes boundary and zero-mass entries. -/
theorem measurable_inverseCDF (p : Fin (n+1) → ℝ) (hp : ∀ a, 0 ≤ p a) :
    Measurable (inverseCDF p) := by
  classical
  let cell (a : Fin (n+1)) := Ico (cumulative p a.val) (cumulative p (a.val+1))
  apply measurable_to_countable'
  intro a
  have e : inverseCDF p ⁻¹' {a} = cell a ∪ (if a = 0 then (⋃ b, cell b)ᶜ else ∅) := by
    ext v
    by_cases h : ∃ b, inverseCell p v b
    · obtain ⟨b,hb⟩ := h
      have out : v ∉ (⋃ b, cell b)ᶜ := fun hc => hc (mem_iUnion.mpr ⟨b,hb⟩)
      have e : inverseCDF p v = a ↔ v ∈ cell a := by
        constructor
        · intro ha
          exact (inverseCDF_of_cell hp hb).symm.trans ha ▸ hb
        · exact inverseCDF_of_cell hp
      by_cases ha : a = 0
      · rw [ite_eq_left ha]
        simpa only [mem_preimage,mem_singleton_iff,mem_union,out,or_false] using e
      · rw [ite_eq_right ha,union_empty]; exact e
    · have outside : v ∈ (⋃ b, cell b)ᶜ := fun hit => h (mem_iUnion.mp hit)
      have none : v ∉ cell a := fun hit => h ⟨a,hit⟩
      by_cases ha : a = 0
      · rw [ite_eq_left ha]
        simp only [mem_preimage,mem_singleton_iff,inverseCDF,dite_eq_right h,ha,mem_union,outside,or_true]
      · rw [ite_eq_right ha,union_empty]
        simp only [mem_preimage,mem_singleton_iff,inverseCDF,dite_eq_right h,Ne.symm ha,none]
  rw [e]
  split <;> exact measurableSet_Ico.union (by first | exact (MeasurableSet.iUnion fun _ => measurableSet_Ico).compl | exact MeasurableSet.empty)

theorem inverseCDF_measurableFibres (p : Fin (n+1) → ℝ) (hp : ∀ a, 0 ≤ p a) :
    MeasurableFibres (inverseCDF p) :=
  measurableFibres_of_measurable (measurable_inverseCDF p hp)

/-- The inverse-CDF sampler realises its weight vector: rank-uniform noise selects token
`a` with probability `p a`, including when `a`'s cell is empty. -/
theorem inverseCDF_law (p : Fin (n+1) → ℝ) (hp : IsProbVec p)
    (a : Fin (n+1)) : uniformRank.real {v | inverseCDF p v = a} = p a := by
  obtain ⟨hp, pm⟩ := hp
  let cell := Ico (cumulative p a.val) (cumulative p (a.val+1))
  have e : {v | inverseCDF p v = a} ∩ Ico 0 1 = cell := by
    ext v
    constructor
    · rintro ⟨h,hv⟩
      exact (inverseCDF_eq_iff p ⟨hp, pm⟩ hv a).mp h
    · intro h
      exact ⟨inverseCDF_of_cell hp h, (cumulative_nonneg p hp _).trans h.1,
        h.2.trans_le (cumulative_le_one p ⟨hp, pm⟩ _)⟩
  rw [uniformRank, measureReal_restrict_apply
    (show MeasurableSet {v | inverseCDF p v = a} from measurable_inverseCDF p hp (measurableSet_singleton a)), e]
  have step := cumulative_step p a
  rw [Real.volume_real_Ico_of_le (by linarith [hp a] : cumulative p a.val ≤ cumulative p (a.val+1))]
  exact step

/-- Each atom of the pushforward law has the prescribed mass. -/
theorem inverseCDF_atom (p : Fin (n+1) → ℝ) (hp : IsProbVec p) (a : Fin (n+1)) :
    (uniformRank.map (inverseCDF p)).real {a} = p a := by
  obtain ⟨hp, pm⟩ := hp
  rw [map_measureReal_apply (measurable_inverseCDF p hp) (measurableSet_singleton _)]
  exact inverseCDF_law p ⟨hp, pm⟩ a

theorem inverseCDF_isCalibrated {p : Fin (n+1) → ℝ} (hp : IsProbVec p) :
    IsCalibrated uniformRank (inverseCDF p) p :=
  inverseCDF_law p hp

/-- The inverse-CDF sampler is calibrated at every probability vector. -/
theorem inverseCDF_isCalibratedOn :
    IsCalibratedOn {p : Fin (n+1) → ℝ | IsProbVec p} uniformRank inverseCDF :=
  fun _ hp => inverseCDF_isCalibrated hp

/-- On `[0, 1)` the inverse-CDF sampler is monotone in the rank. -/
theorem inverseCDF_monotoneOn (p : Fin (n+1) → ℝ) (hp : IsProbVec p) :
    MonotoneOn (inverseCDF p) (Ico 0 1) := by
  intro v hv v' hv' le
  by_contra hlt
  have lt : (inverseCDF p v').val < (inverseCDF p v).val := not_le.mp hlt
  have h1 := (inverseCDF_val_lt_iff p hp hv' (inverseCDF p v).val).mp lt
  have h2 := not_lt.mp ((inverseCDF_val_lt_iff p hp hv (inverseCDF p v).val).not.mp (lt_irrefl _))
  linarith

end Sampler

end

end WhichStep.Basic.Sampling

end

section

/-! ## Inverse-CDF sampling on a finite linear order

The shared inverse-CDF sampler `inverseCDF` is stated on `Fin (n+1)`. A nonempty finite
linearly ordered vocabulary `V` is order-isomorphic to `Fin (|V| - 1 + 1)` by `rankOrder V`
(Mathlib's `Fintype.orderIsoFinOfCardEq`), and `orderInverseCDF p` runs `inverseCDF` on the
ranks: the tokens cut `[0, 1)` into consecutive half-open cells in the order of `V`, token
`a` getting a cell of length `p a`. It is calibrated for every probability vector
(`orderInverseCDF_isCalibrated`).
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory Set Probability

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]

/-- The ranks of a nonempty finite linear order: its order isomorphism with
`Fin (|V| - 1 + 1)`. -/
def rankOrder (V : Type*) [Fintype V] [LinearOrder V] [Nonempty V] :
    V ≃o Fin (Fintype.card V - 1 + 1) :=
  (Fintype.orderIsoFinOfCardEq V (Nat.sub_add_cancel Fintype.card_pos).symm).symm

/-- Inverse-CDF sampling along the order of `V`: `inverseCDF` of the weights read in rank
order, mapped back to `V`. -/
def orderInverseCDF (p : V → ℝ) (v : ℝ) : V :=
  (rankOrder V).symm (inverseCDF (p ∘ (rankOrder V).symm) v)

private theorem inverseCDF_castOrderIso {m n : ℕ} (h : m = n)
    (p : Fin (n + 1) → ℝ) (v : ℝ) :
    Fin.castOrderIso (congrArg (· + 1) h)
        (inverseCDF (p ∘ Fin.castOrderIso (congrArg (· + 1) h)) v) = inverseCDF p v := by
  subst m
  rfl

/-- Any order isomorphism from the ranks computes the same ordered inverse CDF. -/
theorem orderInverseCDF_eq_of_orderIso {n : ℕ} (e : Fin (n + 1) ≃o V)
    (p : V → ℝ) (v : ℝ) :
    orderInverseCDF p v = e (inverseCDF (p ∘ e) v) := by
  have hcard : Fintype.card V = n + 1 :=
    (Fintype.card_congr e.toEquiv).symm.trans (Fintype.card_fin (n + 1))
  have hr : Fintype.card V - 1 = n := by rw [hcard, Nat.add_sub_cancel]
  let c := Fin.castOrderIso (congrArg (· + 1) hr)
  have he : (rankOrder V).symm = c.trans e := Subsingleton.elim _ _
  rw [orderInverseCDF, he, OrderIso.trans_apply]
  exact congrArg e (inverseCDF_castOrderIso hr (p ∘ e) v)

theorem orderInverseCDF_eq_iff (p : V → ℝ) (v : ℝ) (a : V) :
    orderInverseCDF p v = a ↔ inverseCDF (p ∘ (rankOrder V).symm) v = rankOrder V a := by
  rw [orderInverseCDF, OrderIso.symm_apply_eq]

theorem orderInverseCDF_measurableFibres (p : V → ℝ) (hp : ∀ a, 0 ≤ p a) :
    MeasurableFibres (orderInverseCDF p) := by
  intro a
  simp_rw [orderInverseCDF_eq_iff]
  exact measurable_inverseCDF _ (fun i => hp _) (measurableSet_singleton _)

/-- The order inverse-CDF sampler realises its weight vector. -/
theorem orderInverseCDF_law (p : V → ℝ) (hp : IsProbVec p) (a : V) :
    uniformRank.real {v | orderInverseCDF p v = a} = p a := by
  obtain ⟨hp, pm⟩ := hp
  simp_rw [orderInverseCDF_eq_iff]
  have sum : ∑ i, (p ∘ (rankOrder V).symm) i = 1 :=
    (Equiv.sum_comp (rankOrder V).symm.toEquiv p).trans pm
  rw [inverseCDF_law (p ∘ (rankOrder V).symm) ⟨fun i => hp ((rankOrder V).symm i), sum⟩
    (rankOrder V a)]
  simp

theorem orderInverseCDF_isCalibrated {p : V → ℝ} (hp : IsProbVec p) :
    IsCalibrated uniformRank (orderInverseCDF p) p :=
  orderInverseCDF_law p hp

/-- The order inverse-CDF sampler is calibrated at every probability vector. -/
theorem orderInverseCDF_isCalibratedOn :
    IsCalibratedOn {p : V → ℝ | IsProbVec p} uniformRank orderInverseCDF :=
  fun _ hp => orderInverseCDF_isCalibrated hp

end

end WhichStep.Basic.Sampling

end

section

/-! ## The agreement probability of the shared Gumbel race

Two weight vectors `p` and `q` drive Gumbel-max samplers on one row of exponential clocks. Their
tokens agree with probability `raceAgreement p q = ∑ i, agreementCell p q i`.
-/

namespace WhichStep.Basic.Sampling

noncomputable section

variable {V : Type*} [Fintype V]

/-- The agreement probability of two Gumbel races on common clocks driven by `p` and `q`:
the sum of the Moulton–Jiang agreement cells. -/
def raceAgreement (p q : V → ℝ) : ℝ :=
  ∑ i, agreementCell p q i

theorem raceAgreement_def (p q : V → ℝ) : raceAgreement p q = ∑ i, agreementCell p q i := rfl

/-- The agreement cell is symmetric in the two laws. -/
theorem agreementCell_comm (p q : V → ℝ) (i : V) : agreementCell p q i = agreementCell q p i := by
  simp only [agreementCell, @or_comm (p i = 0), max_comm (p _ / p i)]

theorem raceAgreement_comm (p q : V → ℝ) : raceAgreement p q = raceAgreement q p := by
  simp_rw [raceAgreement, agreementCell_comm p q]

end

end WhichStep.Basic.Sampling

end

section

/-! ## The uniform rank as Lebesgue measure on any unit interval

`uniformRank` is Lebesgue measure restricted to `[0, 1)`. Lebesgue measure has no atoms, so
the restriction to the open, closed or half-open unit interval is the same measure:
`volume_restrict_Ioo_eq_uniformRank`, `volume_restrict_Icc_eq_uniformRank`,
`volume_restrict_Ioc_eq_uniformRank`. A uniform law written on any of these intervals is
`uniformRank`.
-/

namespace WhichStep.Basic.Sampling

open MeasureTheory Set

theorem volume_restrict_Ioo_eq_uniformRank : (volume : Measure ℝ).restrict (Ioo 0 1) = uniformRank :=
  restrict_Ioo_eq_restrict_Ico

theorem volume_restrict_Icc_eq_uniformRank : (volume : Measure ℝ).restrict (Icc 0 1) = uniformRank :=
  restrict_Ico_eq_restrict_Icc.symm

theorem volume_restrict_Ioc_eq_uniformRank : (volume : Measure ℝ).restrict (Ioc 0 1) = uniformRank :=
  restrict_Ico_eq_restrict_Ioc.symm

/-- Almost every uniform rank lies in `[0, 1)`. -/
theorem ae_mem_Ico_uniformRank : ∀ᵐ u ∂uniformRank, u ∈ Ico (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ico

end WhichStep.Basic.Sampling

end
