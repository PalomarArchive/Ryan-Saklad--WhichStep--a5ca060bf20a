module

public import WhichStep.Basic.BanInvariance
public import WhichStep.Basic.Probability2

/-! # Agreement on close laws determines the Gumbel-max response law

Two exact samplers on an alphabet of at least three tokens share a source of noise. Fix
`δ > 0`. Suppose the samplers agree at least as often as Gumbel-max whenever the two input
laws are within total variation distance `δ`. Then for each fixed law the samplers agree
almost surely. On every finite list of laws their responses have the joint distribution
of Gumbel-max (`onlyGumbelNearby`).

Moving probability into a set of tokens while preserving the proportions within each part
forces the sampler to keep its answer almost surely if that answer was in the set
(`ae_eq_of_agree`). A sequence of small moves gives the same conclusion when conditioning
the law on a set of positive probability.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsProbVec eventMass isProbVec_restrictLaw restrictLaw restrictLaw_of_mem
  restrictLaw_of_not_mem totalVariation totalVariation_le_one totalVariation_self)
open Basic.Sampling (IsCalibrated MeasurableFibres clocks draw draw_isCalibrated
  draw_measurableFibres measurableFibres_of_measurable measurableSet_mem_of_fibres
  measureReal_mem_eq_eventMass)
open Basic.BanInvariance (Exact GumbelResponseLaw response_law_of_ban)

universe u

/-- **Gumbel-max is singled out by close laws.** Let `δ > 0`. Two parties read the same noise and
draw a token from the laws `p` and `q`, each with an exact sampler. If for every two laws at total
variation distance at most `δ` they agree at least as often as they would with Gumbel-max, then the
two samplers are equal almost surely for each law, and they have the joint law of Gumbel-max. -/
def OnlyGumbelNearby : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {n : ℕ}
    {S S' : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)}, (∀ p, Measurable (S p)) →
    (∀ p, Measurable (S' p)) → Exact μ S → Exact μ S' → ∀ {δ : ℝ}, 0 < δ →
    (∀ p q, IsProbVec p → IsProbVec q → totalVariation p q ≤ δ →
      clocks (Fin (n + 3)) {z | draw p z = draw q z} ≤ μ {ω | S p ω = S' q ω}) →
    GumbelResponseLaw μ S ∧ ∀ p, IsProbVec p → S p =ᵐ[μ] S' p

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A calibrated answer lies in a set of tokens with the probability of this set. -/
private theorem measureReal_mem {V : Type*} [Fintype V] [IsFiniteMeasure μ] {τ : Ω → V}
    (fib : MeasurableFibres τ) {r : V → ℝ} (law : IsCalibrated μ τ r) (A : Set V) :
    μ.real {ω | τ ω ∈ A} = eventMass r A := by
  rw [measureReal_mem_eq_eventMass μ fib, funext law]

/-- **What best agreement keeps.** Let `σ` be an answer with the law `p` and `σ'` one with the law
`q`. Between `p` and `q` the odds of a token `b` against a token `a` rise only if `b` lies in `M`
and `a` does not. If the two answers agree at least as often as those of Gumbel-max, then `σ'`
keeps every answer of `σ` in `M`. -/
theorem ae_eq_of_agree [IsProbabilityMeasure μ] {V : Type*} [Fintype V] [DecidableEq V]
    [Inhabited V] {σ σ' : Ω → V} (fib : MeasurableFibres σ) (fib' : MeasurableFibres σ')
    {p q : V → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) (law : IsCalibrated μ σ p)
    (law' : IsCalibrated μ σ' q) {M : Set V}
    (rise : ∀ a b, (b ∈ M → a ∈ M) → q b * p a ≤ q a * p b)
    (agree : clocks V {z | draw p z = draw q z} ≤ μ {ω | σ ω = σ' ω}) :
    ∀ᵐ ω ∂μ, σ ω ∈ M → σ' ω = σ ω := by
  -- Gumbel-max keeps the answers in `M`, and it has no new answer outside `M`
  have keep : ∀ᵐ z ∂clocks V, (draw p z ∈ M → draw p z = draw q z) ∧
      (draw q z ∉ M → draw p z = draw q z) := by
    filter_upwards [Basic.Gumbel.stability p q hp hq] with z hz
    refine ⟨fun hM => ?_, fun hM => ?_⟩ <;> by_contra ne
    · exact hz _ _ ne rfl (rise _ _ fun _ => hM) rfl
    · exact hz _ _ ne rfl (rise _ _ fun h => absurd h hM) rfl
  have eqs := (draw_measurableFibres p).measurableSet_eq (draw_measurableFibres q)
  have gumbel : (clocks V).real {z | draw p z = draw q z} =
      (clocks V).real {z | draw p z ∈ M} + (clocks V).real {z | draw q z ∈ Mᶜ} := by
    have split : {z | draw p z = draw q z} = {z | draw p z = draw q z} ∩ {z | draw p z ∈ M} ∪
        {z | draw p z = draw q z} ∩ {z | draw q z ∈ Mᶜ} := by
      refine Set.Subset.antisymm (fun z hz => ?_) (Set.union_subset Set.inter_subset_left
        Set.inter_subset_left)
      by_cases h : draw p z ∈ M
      · exact .inl ⟨hz, h⟩
      · exact .inr ⟨hz, fun h' => h ((congrArg (· ∈ M) hz).mpr h')⟩
    have apart : Disjoint ({z | draw p z = draw q z} ∩ {z | draw p z ∈ M})
        ({z | draw p z = draw q z} ∩ {z | draw q z ∈ Mᶜ}) :=
      Set.disjoint_left.mpr fun z h h' => h'.2 ((congrArg (· ∈ M) h.1).mp h.2)
    rw [split, measureReal_union apart
      (eqs.inter (measurableSet_mem_of_fibres (draw_measurableFibres q) _))]
    congr 1 <;> refine measureReal_congr (Filter.eventuallyEqSet_iff.mpr ?_) <;>
      filter_upwards [keep] with z hz
    · exact ⟨And.right, fun h => ⟨hz.1 h, h⟩⟩
    · exact ⟨And.right, fun h => ⟨hz.2 h, h⟩⟩
  rw [measureReal_mem (draw_measurableFibres p) (draw_isCalibrated hp), ← measureReal_mem fib law,
    measureReal_mem (draw_measurableFibres q) (draw_isCalibrated hq),
    ← measureReal_mem fib' law'] at gumbel
  -- the two answers agree in `M`, or the second lies outside `M`
  have cover : {ω | σ ω = σ' ω} ⊆ {ω | σ ω = σ' ω} ∩ {ω | σ ω ∈ M} ∪ {ω | σ' ω ∈ Mᶜ} := by
    intro ω (h : σ ω = σ' ω)
    by_cases hM : σ ω ∈ M
    · exact .inl ⟨h, hM⟩
    · exact .inr fun h' => hM ((congrArg (· ∈ M) h).mpr h')
  have le := ((ENNReal.toReal_mono (measure_ne_top _ _) agree).trans
    (measureReal_mono (μ := μ) cover)).trans (measureReal_union_le _ _)
  have most : μ.real {ω | σ ω ∈ M} ≤ μ.real ({ω | σ ω = σ' ω} ∩ {ω | σ ω ∈ M}) := by
    change (clocks V).real {z | draw p z = draw q z} ≤ _ at le
    linarith
  have full := ae_eq_of_subset_of_measure_ge Set.inter_subset_right
    ((ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp most)
    ((fib.measurableSet_eq fib').inter (measurableSet_mem_of_fibres fib M)).nullMeasurableSet
    (measure_ne_top _ _)
  filter_upwards [full.mem_iff] with ω h hM
  exact (h.mpr hM).1.symm

/-- **Gumbel-max is singled out by close laws.** Two exact samplers on at least three tokens that
read the same noise and agree at least as often as Gumbel-max for every two laws at total variation
distance at most `δ > 0` are equal almost surely for each law and have the joint law of
Gumbel-max. -/
theorem onlyGumbelNearby : OnlyGumbelNearby.{u} := by
  intro Ω _ μ _ n S S' meas meas' cal cal' δ pos agree
  have fib (p : Fin (n + 3) → ℝ) := measurableFibres_of_measurable (meas p)
  have fib' (p : Fin (n + 3) → ℝ) := measurableFibres_of_measurable (meas' p)
  have same (p : Fin (n + 3) → ℝ) (hp : IsProbVec p) : S p =ᵐ[μ] S' p := by
    have h := ae_eq_of_agree (fib p) (fib' p) hp hp (cal p hp) (cal' p hp) (M := Set.univ)
      (fun a b _ => (mul_comm _ _).le) (agree p p hp hp (by rw [totalVariation_self]; exact pos.le))
    filter_upwards [h] with ω hω
    exact (hω (Set.mem_univ _)).symm
  refine ⟨response_law_of_ban meas cal fun p hp M hM => ?_, same⟩
  have hr := isProbVec_restrictLaw hp.1 hM
  have small : ∑ a ∈ M, p a ≤ 1 := by
    rw [← hp.2]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun a _ _ => hp.1 a
  -- the way from `p` to `p` restricted to `M`
  let mix (s : ℝ) (a : Fin (n + 3)) : ℝ := s * restrictLaw p M a + (1 - s) * p a
  have valid {s : ℝ} (h₀ : 0 ≤ s) (h₁ : s ≤ 1) : IsProbVec (mix s) := hr.mix hp h₀ h₁
  have dist {s s' : ℝ} (le : s ≤ s') : totalVariation (mix s) (mix s') ≤ s' - s := by
    have eq : totalVariation (mix s) (mix s') = (s' - s) * totalVariation p (restrictLaw p M) := by
      have scale (a : Fin (n + 3)) : mix s a - mix s' a = (s' - s) * (p a - restrictLaw p M a) := by
        simp only [mix]
        ring
      simp only [totalVariation, scale, abs_mul, abs_of_nonneg (sub_nonneg.mpr le)]
      rw [← Finset.mul_sum]
      ring
    rw [eq]
    exact mul_le_of_le_one_right (sub_nonneg.mpr le) (totalVariation_le_one hp hr)
  -- on this way only tokens of `M` gain odds, and only against tokens outside `M`
  have rise {s s' : ℝ} (le : s ≤ s') (a b : Fin (n + 3))
      (h : b ∈ (M : Set (Fin (n + 3))) → a ∈ (M : Set (Fin (n + 3)))) :
      mix s' b * mix s a ≤ mix s' a * mix s b := by
    simp only [mix]
    by_cases hb : b ∈ M
    · rw [restrictLaw_of_mem p hb, restrictLaw_of_mem p (h hb)]
      exact le_of_eq (by ring)
    · rw [restrictLaw_of_not_mem p hb]
      by_cases ha : a ∈ M
      · rw [restrictLaw_of_mem p ha]
        have gain := mul_nonneg (mul_nonneg (div_nonneg (hp.1 a) hM.le) (hp.1 b))
          (sub_nonneg.mpr le)
        linarith
      · rw [restrictLaw_of_not_mem p ha]
        exact le_of_eq (by ring)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN₀ : (0 : ℝ) < N := (one_div_pos.mpr pos).trans hN
  have steps (k : ℕ) (hk : k ≤ N) : ∀ᵐ ω ∂μ, S p ω ∈ M → S (mix (k / N)) ω = S p ω := by
    induction k with
    | zero =>
      have start : mix ((0 : ℕ) / N) = p := by
        funext a
        simp [mix]
      rw [start]
      exact Filter.Eventually.of_forall fun _ _ => rfl
    | succ k ih =>
      have le : (k / N : ℝ) ≤ ((k + 1 : ℕ) : ℝ) / N :=
        div_le_div_of_nonneg_right (by push_cast; linarith) hN₀.le
      have next : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := (div_le_one hN₀).mpr (by exact_mod_cast hk)
      have first := valid (div_nonneg k.cast_nonneg hN₀.le) (le.trans next)
      have second := valid ((div_nonneg k.cast_nonneg hN₀.le).trans le) next
      have close : totalVariation (mix (k / N)) (mix ((k + 1 : ℕ) / N)) ≤ δ := by
        refine (dist le).trans ?_
        rw [← sub_div, show ((k + 1 : ℕ) : ℝ) - k = 1 by push_cast; ring]
        exact (one_div_le hN₀ pos).mpr hN.le
      filter_upwards [ih (by omega), same _ second, ae_eq_of_agree (fib _) (fib' _) first second
        (cal _ first) (cal' _ second) (rise le) (agree _ _ first second close)]
        with ω h₁ h₂ h₃ hω
      rw [h₂, h₃ (by rw [h₁ hω]; exact hω), h₁ hω]
  have last : mix ((N : ℝ) / N) = restrictLaw p M := by
    funext a
    simp [mix, div_self hN₀.ne']
  have done := steps N le_rfl
  rw [last] at done
  exact done

end WhichStep.Replay
