module

public import WhichStep.Replay.ContinuousPartnersBounds
public import WhichStep.Replay.ContinuousPartnersDensity
public import WhichStep.Replay.PartnerAtomless
public import WhichStep.Replay.PartnerPath
public import WhichStep.Replay.PartnerRanks

/-! # The two extrema for real tokens

For real paths with almost surely atomless conditional laws, partner plans are weakly dense
in the bicausal laws. This gives the approximation needed from Beiglböck, Pammer and Schrott,
*Denseness of biadapted Monge mappings*, Theorem 1.4, with the adapted inverse required only
almost surely. The proof matches finite tables of conditional ranks before decoding.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open MeasureTheory ProbabilityTheory Set

variable {m : ℕ}

local notation "H" => (Fin m → ℝ)

variable {μ ν : Measure (Fin m → ℝ)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {K L : ℕ → Kernel (Fin m → ℝ) (Fin m → ℝ)}
  (mk : ∀ i < m, IsMarkovKernel (K i)) (ml : ∀ i < m, IsMarkovKernel (L i))
  (k : PrefixRows m realPrefix μ K) (l : PrefixRows m realPrefix ν L)

include mk ml k l

/-- The weak density needed for the sampler theorem, assuming only that each next coordinate
has an atomless conditional distribution at almost every prefix of the corresponding path. -/
theorem partnerDense_of_atomless
    (ak : ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i),
      NullSingletonClass ((K i h).map (fun x => x i)))
    (al : ∀ i : Fin m, ∀ᵐ h ∂ν.map (realPrefix i),
      NullSingletonClass ((L i h).map (fun x => x i))) :
    bicausalPlans m realPrefix μ ν K L ⊆
      closure {γ : ProbabilityMeasure _ | PartnerPlan m realPrefix μ ν γ} := by
  apply partner_dense_of_rank_tables mk ml (pathRanks μ K mk k ak) (pathRanks ν L ml l al)
  intro N _ η _ fresh
  exact partnerPath (N := N) η fresh

omit mk ml k l in
/-- Absolutely continuous path laws satisfy the weak density conclusion at every horizon. -/
theorem realPartnerDensity : RealPartnerDensity := by
  intro m μ ν _ _ K L ac ac' mk ml k l
  exact partnerDense_of_atomless mk ml k l
    (conditional_atomless μ K ac mk k) (conditional_atomless ν L ac' ml l)

omit mk ml k l in
private theorem empty_real (x : H) : realPrefix 0 x = 0 := by
  ext j
  simp [realPrefix]

omit mk ml k l in
private theorem full_real (x : H) : realPrefix m x = x := by
  ext j
  simp [realPrefix, j.isLt]

/-- No sampler can go beyond the bicausal range, including when the real path laws have atoms. -/
theorem realSamplerBounds (w : BoundedContinuousFunction (H × H) ℝ)
    {A B : ℕ → H × unitInterval → H}
    (ha : CalibratedRows m K A) (hb : CalibratedRows m L B) :
    let values := (fun ρ : ProbabilityMeasure (H × H) => ∫ z, w z ∂(ρ : Measure (H × H))) ''
      bicausalPlans m realPrefix μ ν K L
    (∫ z, w z ∂pairLaw 0 A B m) ∈ Icc (sInf values) (sSup values) := by
  intro values
  have plan := pairLaw_bicausal measurable_realPrefix empty_real full_real
    (fun _ _ ij => realPrefix_nested ij) mk ml k l ha hb
  have mem : (∫ z, w z ∂pairLaw 0 A B m) ∈ values := ⟨_, plan, rfl⟩
  have bound : ∀ x ∈ values, -‖w‖ ≤ x ∧ x ≤ ‖w‖ := by
    rintro _ ⟨ρ, _, rfl⟩
    exact abs_le.mp (w.norm_integral_le_norm (ρ : Measure (H × H)))
  exact ⟨csInf_le ⟨-‖w‖, fun x h => (bound x h).1⟩ mem,
    le_csSup ⟨‖w‖, fun x h => (bound x h).2⟩ mem⟩

/-- The bicausal lower and upper expectations are limits of values achieved by common
samplers for atomless conditional laws. Kernels need no continuity in the prefix. -/
theorem atomlessSamplerExtrema
    (ak : ∀ i : Fin m, ∀ᵐ h ∂μ.map (realPrefix i),
      NullSingletonClass ((K i h).map (fun x => x i)))
    (al : ∀ i : Fin m, ∀ᵐ h ∂ν.map (realPrefix i),
      NullSingletonClass ((L i h).map (fun x => x i)))
    (w : BoundedContinuousFunction (H × H) ℝ) :
    SamplerExtrema m 0 realPrefix μ ν K L w :=
  samplerExtrema (partnerRealization measurable_realPrefix empty_real full_real mk ml k l)
    (partnerDense_of_atomless mk ml k l ak al)
    (bicausalPlans_nonempty measurable_realPrefix mk ml k l) w

/-- For absolutely continuous path laws both bicausal extrema of every bounded continuous
question can be approached by samplers calibrated at every prefix. -/
theorem realSamplerExtrema (ac : μ ≪ volume) (ac' : ν ≪ volume)
    (w : BoundedContinuousFunction (H × H) ℝ) :
    SamplerExtrema m 0 realPrefix μ ν K L w :=
  atomlessSamplerExtrema mk ml k l
    (conditional_atomless μ K ac mk k) (conditional_atomless ν L ac' ml l) w

end WhichStep.Replay.ContinuousPartners
