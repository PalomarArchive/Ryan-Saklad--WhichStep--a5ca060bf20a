module

public import WhichStep.Basic.InverseCDF
public import WhichStep.Replay.WhichPairingStatement

/-! # Which pairing of reruns

One exact sampler serves every next-token law on at least three tokens. `whichPairing` relates four
properties that one could ask of the way it pairs its answers to different laws.

* Removal, stability and the joint law of Gumbel-max are equivalent. This is
  `ban_stability_response_equivalence`.
* Maximal agreement is impossible. This is `no_pairwise_maximal_shared_noise`.
* Removal and the order property exclude each other (`not_banInvariant_and_hasOrderProperty`). On
  three uniform laws the probabilities of their failures add up to at least `1 / 6`
  (`one_sixth_le_removal_add_order`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsProbVec isProbVec_ofPMF ofPMF ofPMF_toPMF restrictLaw_restrictLaw toPMF)
open Basic.Sampling (ae_mem_Ico_uniformRank cumulative cumulative_end cumulative_le_one
  cumulative_mono inverseCDF isCalibrated_ofPMF_iff_measurePreserving measurableFibres_of_measurable
  uniformRank volume_restrict_Icc_eq_uniformRank)
open Basic.Coupling (ExactSampler no_pairwise_maximal_shared_noise)
open Basic.BanInvariance (BanInvariant Exact ban_of_stable ban_stability_response_equivalence
  restrictLaw supported)
open Basic.Gumbel (uniform uniform_eq_restrictLaw uniform_nonneg uniform_sum)
open Basic.InverseCDF (Dominated DominanceMonotone inverse_cdf_monotone_iff
  monotone_sampler_is_quantile)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {n : ℕ}

/-! ### The order property -/

/-- The mass of the tokens from `k` on is one minus the mass of the tokens before `k`. -/
private theorem sum_from {p : Fin n → ℝ} (hp : IsProbVec p) (k : Fin n) :
    ∑ i with k ≤ i, p i = 1 - cumulative p k := by
  rw [eq_sub_iff_add_eq, Finset.sum_filter, cumulative, ← Finset.sum_add_distrib, ← hp.sum_eq_one]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : k ≤ i
  · simp [h, not_lt.mpr (Fin.le_def.mp h)]
  · simp [h, Fin.lt_def.mp (not_le.mp h)]

/-- For probability vectors, the comparison in `HasOrderProperty`, which reads the mass from every
token on, is the stochastic dominance `Dominated`, which reads the mass before every cut. -/
theorem upper_mass_le_iff_dominated {p q : Fin n → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    (∀ k, ∑ i with k ≤ i, p i ≤ ∑ i with k ≤ i, q i) ↔ Dominated p q := by
  simp only [sum_from hp, sum_from hq, sub_le_sub_iff_left]
  refine ⟨fun h k => ?_, fun h k => h k⟩
  by_cases hk : k < n
  · exact h ⟨k, hk⟩
  · have full {r : Fin n → ℝ} (hr : IsProbVec r) : cumulative r k = 1 := by
      refine le_antisymm (cumulative_le_one r hr k) ?_
      rw [← cumulative_end r hr.sum_eq_one]
      exact cumulative_mono r hr.nonneg (not_lt.mp hk)
    rw [full hp, full hq]

/-- The sampler `S` as an `ExactSampler`, which reads its laws as `PMF`s. -/
noncomputable def asExactSampler [IsProbabilityMeasure μ] {S : (Fin n → ℝ) → Ω → Fin n}
    (meas : ∀ p, Measurable (S p)) (cal : Exact μ S) : ExactSampler (Fin n) Ω μ where
  draw P := S (ofPMF P)
  exactLaw P :=
    (isCalibrated_ofPMF_iff_measurePreserving (meas _) P).mp (cal _ (isProbVec_ofPMF P))

/-- The order property of `S` is the dominance monotonicity of the same sampler on `PMF`s. -/
theorem hasOrderProperty_iff_dominanceMonotone [IsProbabilityMeasure μ]
    {S : (Fin n → ℝ) → Ω → Fin n} (meas : ∀ p, Measurable (S p)) (cal : Exact μ S) :
    HasOrderProperty μ S ↔ DominanceMonotone (asExactSampler meas cal) := by
  constructor
  · intro order P Q h
    exact order _ _ (isProbVec_ofPMF P) (isProbVec_ofPMF Q)
      ((upper_mass_le_iff_dominated (isProbVec_ofPMF P) (isProbVec_ofPMF Q)).mpr h)
  · intro mono p q hp hq h
    have below := mono (toPMF p hp) (toPMF q hq)
      (by simpa only [ofPMF_toPMF] using (upper_mass_le_iff_dominated hp hq).mp h)
    simpa only [asExactSampler, ofPMF_toPMF] using below

/-- A sampler that is almost surely the inverse CDF of one uniform number `W`, for every law, has
the order property. One token is allowed here. -/
theorem hasOrderProperty_of_inverseCDF {S : (Fin (n + 1) → ℝ) → Ω → Fin (n + 1)} {W : Ω → ℝ}
    (hW : Measurable W) (law : μ.map W = uniformRank)
    (draws : ∀ p, IsProbVec p → ∀ᵐ ω ∂μ, S p ω = inverseCDF p (W ω)) : HasOrderProperty μ S := by
  intro p q hp hq h
  have unit : ∀ᵐ ω ∂μ, W ω ∈ Ico (0 : ℝ) 1 :=
    (MeasurePreserving.mk hW law).quasiMeasurePreserving.ae ae_mem_Ico_uniformRank
  filter_upwards [unit, draws p hp, draws q hq] with ω hω h₁ h₂
  rw [h₁, h₂]
  exact (inverse_cdf_monotone_iff p q hp hq).mpr ((upper_mass_le_iff_dominated hp hq).mp h) _ hω

/-- **The order property is the inverse CDF.** An exact measurable sampler on at least two tokens
has the order property exactly when there is one uniform number `W`, a measurable function of the
noise, such that for every law `p` the token is almost surely the inverse CDF of `p` at `W`. With
one token such a `W` need not exist. -/
theorem hasOrderProperty_iff_inverseCDF [IsProbabilityMeasure μ]
    {S : (Fin (n + 2) → ℝ) → Ω → Fin (n + 2)} (meas : ∀ p, Measurable (S p)) (cal : Exact μ S) :
    HasOrderProperty μ S ↔ ∃ W : Ω → ℝ, Measurable W ∧ μ.map W = uniformRank ∧
      ∀ p, IsProbVec p → ∀ᵐ ω ∂μ, S p ω = inverseCDF p (W ω) := by
  refine ⟨fun order => ?_, fun ⟨W, hW, law, draws⟩ => hasOrderProperty_of_inverseCDF hW law draws⟩
  obtain ⟨U, hU, draws⟩ := monotone_sampler_is_quantile (asExactSampler meas cal)
    ((hasOrderProperty_iff_dominanceMonotone meas cal).mp order)
  have hW : MeasurePreserving (fun ω => (U ω : ℝ)) μ uniformRank := by
    rw [← volume_restrict_Icc_eq_uniformRank]
    exact unitInterval.measurePreserving_coe.comp hU
  refine ⟨fun ω => (U ω : ℝ), hW.measurable, hW.map_eq, fun p hp => ?_⟩
  simpa only [asExactSampler, ofPMF_toPMF] using draws (toPMF p hp)

/-! ### Removal against order -/

private theorem isProbVec_uniformOn {M : Finset (Fin n)} (hM : M.Nonempty) :
    IsProbVec (uniform M) :=
  ⟨uniform_nonneg M, uniform_sum hM⟩

/-- **The failures of removal and of order add up to at least `1 / 6`.** Let `i < j < k` be three
tokens and let `S` be exact. Take the uniform laws on `{i, j, k}`, on `{i, k}` and on `{j, k}`.
Removal fails when `S` picks `i` from the first law and not from the second, or `j` from the first
law and not from the third. Order fails when `S` picks a lower token from the third law than from
the second. The probabilities of these three events add up to at least `1 / 6`. -/
theorem one_sixth_le_removal_add_order [IsProbabilityMeasure μ] {S : (Fin n → ℝ) → Ω → Fin n}
    (cal : Exact μ S) {i j k : Fin n} (hij : i < j) (hjk : j < k) :
    1 / 6 ≤ μ.real {ω | S (uniform {i, j, k}) ω = i ∧ S (uniform {i, k}) ω ≠ i} +
      μ.real {ω | S (uniform {i, j, k}) ω = j ∧ S (uniform {j, k}) ω ≠ j} +
      μ.real {ω | S (uniform {j, k}) ω < S (uniform {i, k}) ω} := by
  have hik := hij.trans hjk
  have three : IsProbVec (uniform ({i, j, k} : Finset (Fin n))) := isProbVec_uniformOn (by simp)
  have two : IsProbVec (uniform ({i, k} : Finset (Fin n))) := isProbVec_uniformOn (by simp)
  have third : μ.real {ω | S (uniform {i, j, k}) ω = k} = 1 / 3 := by
    rw [cal _ three k]
    simp [uniform, hij.ne, hik.ne, hjk.ne]
  have half : μ.real {ω | S (uniform {i, k}) ω = k} = 1 / 2 := by
    rw [cal _ two k]
    simp [uniform, hik.ne]
  set A := {ω | S (uniform {i, j, k}) ω = i ∧ S (uniform {i, k}) ω ≠ i}
  set B := {ω | S (uniform {i, j, k}) ω = j ∧ S (uniform {j, k}) ω ≠ j}
  set C := {ω | S (uniform {j, k}) ω < S (uniform {i, k}) ω}
  have cover : {ω | S (uniform {i, k}) ω = k} ≤ᵐ[μ]
      ({ω | S (uniform {i, j, k}) ω = k} ∪ (A ∪ B ∪ C) : Set Ω) := by
    filter_upwards [supported cal three] with ω pos hk
    have mem : S (uniform {i, j, k}) ω ∈ ({i, j, k} : Finset (Fin n)) := by
      by_contra h
      simp [uniform, h] at pos
    simp only [Finset.mem_insert, Finset.mem_singleton] at mem
    rcases mem with h | h | h
    · exact Or.inr (Or.inl (Or.inl ⟨h, fun h' => hik.ne (h'.symm.trans hk)⟩))
    · by_cases h' : S (uniform {j, k}) ω = j
      · exact Or.inr (Or.inr (h'.trans_lt (hjk.trans_eq hk.symm)))
      · exact Or.inr (Or.inl (Or.inr ⟨h, h'⟩))
    · exact Or.inl h
  have bound : μ.real {ω | S (uniform {i, k}) ω = k} ≤
      μ.real ({ω | S (uniform {i, j, k}) ω = k} ∪ (A ∪ B ∪ C)) :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae cover)
  have h₁ := measureReal_union_le (μ := μ) {ω | S (uniform {i, j, k}) ω = k} (A ∪ B ∪ C)
  have h₂ := measureReal_union_le (μ := μ) (A ∪ B) C
  have h₃ := measureReal_union_le (μ := μ) A B
  linarith

/-- Removal, read on uniform laws for `M ⊆ T`: when `S` picks a token of `M` from the uniform law on
`T`, it almost surely picks the same token from the uniform law on `M`. -/
private theorem removal_uniform {S : (Fin n → ℝ) → Ω → Fin n} (ban : BanInvariant μ S)
    {T M : Finset (Fin n)} (hMT : M ⊆ T) (hM : M.Nonempty) :
    ∀ᵐ ω ∂μ, S (uniform T) ω ∈ M → S (uniform M) ω = S (uniform T) ω := by
  have hT : T.Nonempty := hM.mono hMT
  have card : (0 : ℝ) < T.card := by exact_mod_cast hT.card_pos
  have pos : 0 < ∑ a ∈ M, uniform T a :=
    Finset.sum_pos (fun a ha => by simpa [uniform, hMT ha] using card) hM
  have cond : restrictLaw (uniform T) M = uniform M := by
    rw [uniform_eq_restrictLaw T, uniform_eq_restrictLaw M]
    exact restrictLaw_restrictLaw _ hMT (by simpa using card.ne')
  have h := ban _ (isProbVec_uniformOn hT) M pos
  rwa [cond] at h

/-- For `i ≤ j`, the tokens from `l` on have at most as much mass under the uniform law on `{i, k}`
as under the uniform law on `{j, k}`. -/
private theorem uniform_pair_le {i j k : Fin n} (hij : i ≤ j) (hik : i ≠ k) (hjk : j ≠ k)
    (l : Fin n) : ∑ m with l ≤ m, uniform {i, k} m ≤ ∑ m with l ≤ m, uniform {j, k} m := by
  have pair {a : Fin n} (ha : a ≠ k) : ∑ m with l ≤ m, uniform {a, k} m =
      (if l ≤ a then 1 / 2 else 0) + if l ≤ k then 1 / 2 else 0 := by
    have split (m : Fin n) : uniform {a, k} m =
        (if m = a then 1 / 2 else 0) + if m = k then 1 / 2 else 0 := by
      by_cases h₁ : m = a
      · simp [uniform, h₁, ha]
      · by_cases h₂ : m = k <;> simp [uniform, h₁, h₂, ha, ha.symm]
    simp [split, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [pair hik, pair hjk]
  gcongr
  split_ifs with h₁ h₂
  · exact le_rfl
  · exact absurd (h₁.trans hij) h₂
  · positivity
  · exact le_rfl

/-- **Removal and order exclude each other.** No exact sampler on at least three tokens has both
the removal property and the order property. -/
theorem not_banInvariant_and_hasOrderProperty [IsProbabilityMeasure μ]
    {S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)} (cal : Exact μ S) :
    ¬ (BanInvariant μ S ∧ HasOrderProperty μ S) := by
  rintro ⟨ban, order⟩
  let i : Fin (n + 3) := ⟨0, by omega⟩
  let j : Fin (n + 3) := ⟨1, by omega⟩
  let k : Fin (n + 3) := ⟨2, by omega⟩
  have hij : i < j := Fin.mk_lt_mk.mpr one_pos
  have hjk : j < k := Fin.mk_lt_mk.mpr one_lt_two
  have first : μ.real {ω | S (uniform {i, j, k}) ω = i ∧ S (uniform {i, k}) ω ≠ i} = 0 := by
    refine (measureReal_eq_zero_iff (μ := μ)).mpr (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [removal_uniform ban (T := {i, j, k}) (M := {i, k})
      (by intro a; simp; tauto) (by simp)] with ω h ⟨h₁, h₂⟩
    exact h₂ ((h (by simp [h₁])).trans h₁)
  have second : μ.real {ω | S (uniform {i, j, k}) ω = j ∧ S (uniform {j, k}) ω ≠ j} = 0 := by
    refine (measureReal_eq_zero_iff (μ := μ)).mpr (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [removal_uniform ban (T := {i, j, k}) (M := {j, k})
      (by intro a; simp; tauto) (by simp)] with ω h ⟨h₁, h₂⟩
    exact h₂ ((h (by simp [h₁])).trans h₁)
  have last : μ.real {ω | S (uniform {j, k}) ω < S (uniform {i, k}) ω} = 0 := by
    refine (measureReal_eq_zero_iff (μ := μ)).mpr (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [order _ _ (isProbVec_uniformOn (M := {i, k}) (by simp))
      (isProbVec_uniformOn (M := {j, k}) (by simp))
      (uniform_pair_le hij.le (hij.trans hjk).ne hjk.ne)] with ω h
    exact not_lt.mpr h
  have total := one_sixth_le_removal_add_order cal hij hjk
  rw [first, second, last] at total
  norm_num at total

/-- **Which pairing.** For an exact measurable sampler on at least three tokens, removal, stability
and the joint law of Gumbel-max are equivalent. The order property holds exactly for the inverse
CDF of one uniform number. Maximal agreement fails, and stability excludes the order property. -/
theorem whichPairing : WhichPairing.{u} := by
  intro Ω _ μ _ n S meas cal
  refine ⟨ban_stability_response_equivalence meas cal, hasOrderProperty_iff_inverseCDF meas cal,
    ?_, fun h => not_banInvariant_and_hasOrderProperty cal ⟨ban_of_stable h.1, h.2⟩⟩
  exact no_pairwise_maximal_shared_noise μ S (by simp) cal
    fun p _ => measurableFibres_of_measurable (meas p)

end WhichStep.Replay
