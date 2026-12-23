module

public import WhichStep.Replay.ReplayKernel
public import WhichStep.Replay.RevivalStatement

/-! # Bringing back a run whose random numbers are lost

In a stream of independent noises the first one with a given property has the law of a noise given
this property (`map_first_eq_cond`), and it comes after `1 / p` noises on average, where `p` is the
probability of the property (`integral_firstIndex`). Given a run, the noises of its steps are
independent, and the noise of step `r` is conditioned on giving the run its token. So the first
fitting noises of all steps together have the law of the noises of the run (`keptNoiseLaw`), and the
replays on them have the law of the lost replays (`revivedBlame`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (lintegral_retryCost_eq lintegral_retryCount_eq measurableSet_retryRuns
  measureReal_abs_mean_sub_ge_le retryRuns)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before measurableFibres_rollout measurePreserving_tape_eval rollout
  rolloutList rolloutList_append rolloutList_cons rolloutList_ofFn tapeLaw tapeLaw_iIndepFun
  tapeLaw_map_eval)
open scoped ENNReal

universe u v

/-! ### The first noise with a property -/

section First

variable {U : Type v}

private theorem sInf_eq_iff {C : Set U} {w : ℕ → U} (hit : ∃ n, w n ∈ C) (n : ℕ) :
    sInf {n | w n ∈ C} = n ↔ w ∈ retryRuns C n ∧ w n ∈ C := by
  constructor
  · rintro rfl
    have now := Nat.sInf_mem (s := {n | w n ∈ C}) hit
    exact ⟨fun j hj => Nat.notMem_of_lt_sInf hj, now⟩
  · rintro ⟨early, now⟩
    refine le_antisymm (Nat.sInf_le now) (le_csInf ⟨n, now⟩ fun j hj => ?_)
    by_contra hlt
    exact early j (not_le.mp hlt) hj

variable [MeasurableSpace U]

/-- The number of the first noise in `C` is measurable. -/
theorem measurable_firstIndex {C : Set U} (hC : MeasurableSet C) :
    Measurable fun w : ℕ → U => sInf {n | w n ∈ C} := by
  refine measurable_to_countable' fun n => ?_
  have eq : (fun w : ℕ → U => sInf {n | w n ∈ C}) ⁻¹' {n} =
      retryRuns C n ∩ (fun w => w n) ⁻¹' C ∪
        {_w | n = 0} ∩ ⋂ j : ℕ, (fun w : ℕ → U => w j) ⁻¹' Cᶜ := by
    ext w
    by_cases hit : ∃ n, w n ∈ C
    · have some : ¬ ∀ j, w j ∉ C := by push Not; exact hit
      simpa [some] using sInf_eq_iff hit n
    · push Not at hit
      simp [hit, eq_comm]
  rw [eq]
  exact ((measurableSet_retryRuns hC n).inter (measurable_pi_apply n hC)).union
    ((MeasurableSet.const _).inter
      (MeasurableSet.iInter fun j => measurable_pi_apply j hC.compl))

/-- The first noise in `C` is a measurable function of the stream. -/
theorem measurable_first {C : Set U} (hC : MeasurableSet C) :
    Measurable fun w : ℕ → U => w (sInf {n | w n ∈ C}) :=
  (measurable_from_prod_countable_left (f := fun p : (ℕ → U) × ℕ => p.1 p.2)
    fun n => measurable_pi_apply n).comp (measurable_id.prodMk (measurable_firstIndex hC))

variable (μ : Measure U) [IsProbabilityMeasure μ] {C : Set U}

/-- Almost surely some noise of the stream lies in `C`, if `C` has positive probability. -/
theorem ae_exists_mem (hC : MeasurableSet C) (pos : μ C ≠ 0) :
    ∀ᵐ w ∂freshNoise μ, ∃ n, w n ∈ C := by
  have fin : ∫⁻ w, ∑' i, (retryRuns C i).indicator (1 : (ℕ → U) → ℝ≥0∞) w ∂freshNoise μ ≠ ∞ := by
    rw [lintegral_retryCount_eq μ hC]
    exact ENNReal.inv_ne_top.mpr pos
  have meas : Measurable fun w : ℕ → U =>
      ∑' i, (retryRuns C i).indicator (1 : (ℕ → U) → ℝ≥0∞) w :=
    Measurable.tsum fun i => measurable_one.indicator (measurableSet_retryRuns hC i)
  filter_upwards [ae_lt_top meas fin] with w hw
  by_contra none
  push Not at none
  have one (i : ℕ) : (retryRuns C i).indicator (1 : (ℕ → U) → ℝ≥0∞) w = 1 :=
    Set.indicator_of_mem (show w ∈ retryRuns C i from fun j _ => none j) _
  exact hw.ne (by simp only [one]; exact ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero)

/-- **The first fit has the conditional law.** In a stream of independent noises of law `μ`, the
first one in `C` has the law of a noise given that it lies in `C`. -/
theorem map_first_eq_cond (hC : MeasurableSet C) (pos : μ C ≠ 0) :
    (freshNoise μ).map (fun w => w (sInf {n | w n ∈ C})) = ProbabilityTheory.cond μ C := by
  ext B hB
  have key := lintegral_retryCost_eq μ hC (ℓ := (C ∩ B).indicator 1)
    (measurable_one.indicator (hC.inter hB))
  rw [lintegral_indicator_one (hC.inter hB)] at key
  rw [Measure.map_apply (measurable_first hC) hB, cond_apply hC,
    ← lintegral_indicator_one (measurable_first hC hB), ← ENNReal.div_eq_inv_mul, ← key]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_exists_mem μ hC pos] with w hit
  obtain ⟨early, now⟩ := (sInf_eq_iff hit _).mp rfl
  rw [tsum_eq_single (sInf {n | w n ∈ C}), Set.indicator_of_mem early]
  · by_cases hb : w (sInf {n | w n ∈ C}) ∈ B
    · rw [Set.indicator_of_mem
          (show w ∈ (fun w : ℕ → U => w (sInf {n | w n ∈ C})) ⁻¹' B from hb),
        Set.indicator_of_mem (show w (sInf {n | w n ∈ C}) ∈ C ∩ B from ⟨now, hb⟩)]
      rfl
    · rw [Set.indicator_of_notMem
          (show w ∉ (fun w : ℕ → U => w (sInf {n | w n ∈ C})) ⁻¹' B from hb),
        Set.indicator_of_notMem (show w (sInf {n | w n ∈ C}) ∉ C ∩ B from fun h => hb h.2)]
  · intro i hi
    by_cases hr : w ∈ retryRuns C i
    · rw [Set.indicator_of_mem hr]
      exact Set.indicator_of_notMem
        (show w i ∉ C ∩ B from fun h => hi ((sInf_eq_iff hit i).mpr ⟨hr, h.1⟩).symm) _
    · exact Set.indicator_of_notMem hr _

private theorem lintegral_firstIndex (hC : MeasurableSet C) (pos : μ C ≠ 0) :
    ∫⁻ w, ((sInf {n | w n ∈ C} + 1 : ℕ) : ℝ≥0∞) ∂freshNoise μ = (μ C)⁻¹ := by
  rw [← lintegral_retryCount_eq μ hC]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_exists_mem μ hC pos] with w hit
  obtain ⟨early, now⟩ := (sInf_eq_iff hit _).mp rfl
  rw [tsum_eq_sum (s := Finset.range (sInf {n | w n ∈ C} + 1))]
  · rw [Finset.sum_congr rfl fun i hi => Set.indicator_of_mem
      (show w ∈ retryRuns C i from fun j hj =>
        early j (hj.trans_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))) _]
    simp
  · intro i hi
    have late : sInf {n | w n ∈ C} < i := by
      simpa only [Finset.mem_range, not_lt, Nat.add_one_le_iff] using hi
    exact Set.indicator_of_notMem (show w ∉ retryRuns C i from fun hr => hr _ late now) _

private theorem measurable_drawsOfFirst (hC : MeasurableSet C) :
    Measurable fun w : ℕ → U => ((sInf {n | w n ∈ C} + 1 : ℕ) : ℝ≥0∞) :=
  (measurable_from_top (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞))).comp (measurable_firstIndex hC)

omit [MeasurableSpace U] in
private theorem toReal_drawsOfFirst (C : Set U) (w : ℕ → U) :
    ((sInf {n | w n ∈ C} + 1 : ℕ) : ℝ≥0∞).toReal = ((sInf {n | w n ∈ C} : ℕ) : ℝ) + 1 := by
  rw [ENNReal.toReal_natCast, Nat.cast_add_one]

/-- The number of draws until the first noise in `C` has a finite mean. -/
theorem integrable_firstIndex (hC : MeasurableSet C) (pos : μ C ≠ 0) :
    Integrable (fun w => ((sInf {n | w n ∈ C} : ℕ) : ℝ) + 1) (freshNoise μ) := by
  have key := integrable_toReal_of_lintegral_ne_top (measurable_drawsOfFirst hC).aemeasurable
    (μ := freshNoise μ) (by rw [lintegral_firstIndex μ hC pos]; exact ENNReal.inv_ne_top.mpr pos)
  simpa only [toReal_drawsOfFirst] using key

/-- **The mean number of draws.** The first noise in `C`, together with those before it, takes
`1 / μ C` draws on average. -/
theorem integral_firstIndex (hC : MeasurableSet C) (pos : μ C ≠ 0) :
    ∫ w, (((sInf {n | w n ∈ C} : ℕ) : ℝ) + 1) ∂freshNoise μ = 1 / μ.real C := by
  have key := integral_toReal (μ := freshNoise μ) (measurable_drawsOfFirst hC).aemeasurable
    (Filter.Eventually.of_forall fun _ => ENNReal.natCast_lt_top _)
  rw [lintegral_firstIndex μ hC pos, ENNReal.toReal_inv, ← measureReal_def] at key
  simpa only [toReal_drawsOfFirst, one_div] using key

end First

/-! ### Where a replay starts -/

section Paths

variable {V : Type u} {U : Type v}

private theorem rolloutList_congr {f f' : List V → U → V} (h : List V) (l : List U)
    (agree : ∀ h' : List V, h.length ≤ h'.length → h'.length < h.length + l.length →
      ∀ z, f h' z = f' h' z) : rolloutList f h l = rolloutList f' h l := by
  induction l generalizing h with
  | nil => rfl
  | cons z l ih =>
    rw [rolloutList_cons, rolloutList_cons, agree h le_rfl (by simp) z, ih]
    intro h' low high
    simp only [List.length_append, List.length_singleton] at low high
    exact agree h' (by omega) (by simp only [List.length_cons]; omega)

/-- **Where a replay starts.** On a tape that draws the run `s`, the replay with `a` at step `t` has
the tokens of `s` before step `t`, then `a`, and then the answers to the later noises. -/
theorem ofFn_rollout_changed {f : List V → U → V} {T : ℕ} {s : Fin T → V} {u : Fin T → U}
    (hu : rollout f [] T u = s) (t : Fin T) (a : V) :
    List.ofFn (rollout (changed f t a) [] T u) =
      before [] s t ++ [a] ++ List.ofFn (rollout f (before [] s t ++ [a]) (T - (t + 1))
        fun i => u ⟨t + 1 + i, by omega⟩) := by
  have ht := t.isLt
  have len : (before [] s t).length = t := length_before_nil s t
  have cut : List.ofFn u = (List.ofFn u).take t ++ u t ::
      List.ofFn fun i : Fin (T - (t + 1)) => u ⟨t + 1 + i, by omega⟩ := by
    apply List.ext_getElem
    · simp only [List.length_ofFn, List.length_append, List.length_take, List.length_cons]
      omega
    · intro i h₁ h₂
      simp only [List.length_ofFn] at h₁
      simp only [List.getElem_ofFn, List.getElem_append, List.length_take, List.length_ofFn,
        List.getElem_take, List.getElem_cons, min_eq_left ht.le]
      split_ifs with early now
      · rfl
      · congr 1
        exact Fin.ext (by simp only []; omega)
      · congr 1
        exact Fin.ext (by simp only []; omega)
  have early : rolloutList (changed f t a) [] ((List.ofFn u).take t) = before [] s t := by
    rw [rolloutList_congr (f := changed f t a) (f' := f) [] _ fun h' _ hl z => ite_eq_right (by
      simp only [List.length_nil, List.length_take, List.length_ofFn] at hl; omega)]
    have key := congrArg (List.take t)
      (rolloutList_append f [] ((List.ofFn u).take t) ((List.ofFn u).drop t))
    rw [List.take_append_drop, rolloutList_ofFn, hu,
      List.take_append_of_le_length (by simp),
      List.take_of_length_le (l := rolloutList f [] ((List.ofFn u).take t)) (by simp)] at key
    exact key.symm
  have now : changed f t a (before [] s t) (u t) = a := ite_eq_left len
  rw [← rolloutList_ofFn, cut, rolloutList_append, List.nil_append, early, rolloutList_cons, now,
    rolloutList_congr (f := changed f t a) (f' := f) (before [] s t ++ [a]) _
      fun h' hl _ z => ite_eq_right (by
      simp only [List.length_append, List.length_singleton, len] at hl; omega),
    rolloutList_ofFn, List.append_assoc]
  rfl

end Paths

/-! ### The kept noises -/

section Kept

variable {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {U : Type v} [MeasurableSpace U]
  {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

omit [IsProbabilityMeasure μ] in
/-- The probability that one noise of step `r` fits the run is the probability of its token. -/
theorem measureReal_fits (hf : IsSampler K T μ f) (s : Fin T → V) (r : Fin T) :
    μ.real {z | f (before [] s r) z = s r} = K (before [] s r) (s r) :=
  hf.law _ (by rw [length_before_nil]; exact r.isLt) _

omit [IsProbabilityMeasure μ] in
private theorem measure_fits_ne_zero (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (r : Fin T) :
    μ {z | f (before [] s r) z = s r} ≠ 0 := by
  intro zero
  have mass := measureReal_fits hf s r
  rw [measureReal_def, zero, ENNReal.toReal_zero] at mass
  exact (pos r).ne mass

/-- The kept noises are a measurable function of all draws. -/
theorem measurable_kept {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h))
    (s : Fin T → V) : Measurable (kept f s) :=
  measurable_pi_iff.mpr fun r =>
    (measurable_first (fibres (before [] s r) (s r))).comp (measurable_pi_apply r)

/-- The kept noises have exactly the law of the noises of the run, given that the run was `s`. -/
theorem map_kept (pos : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f) :
    (tapeLaw (freshNoise μ) T).map (kept f s) =
      ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s} := by
  have law (r : Fin T) : (freshNoise μ).map
      (fun w => w (sInf {n | w n ∈ {z | f (before [] s r) z = s r}})) = noiseGiven μ f s r := by
    rw [map_first_eq_cond μ (hf.fibres _ _) (measure_fits_ne_zero hf pos r), noiseGiven,
      dite_eq_left r.isLt]
  have key := Measure.pi_map_pi (μ := fun _ : Fin T => freshNoise μ)
    (f := fun r w => w (sInf {n | w n ∈ {z | f (before [] s r) z = s r}}))
    fun r => (measurable_first (hf.fibres _ _)).aemeasurable
  simp only [law] at key
  rw [cond_tapeLaw_eq_pi μ hf.fibres s]
  exact key

/-- **The kept noises replace the lost ones.** -/
theorem keptNoiseLaw : KeptNoiseLaw.{u, v} := fun pos _ _ _ _ _ hf => map_kept pos hf

/-- What holds for almost every noise that gives the run holds for almost all kept noises. -/
theorem ae_kept (pos : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f)
    {P : (Fin T → U) → Prop} (sure : ∀ᵐ u ∂tapeLaw μ T, rollout f [] T u = s → P u) :
    ∀ᵐ ω ∂tapeLaw (freshNoise μ) T, P (kept f s ω) := by
  refine ae_of_ae_map (measurable_kept hf.fibres s).aemeasurable ?_
  rw [map_kept pos hf]
  filter_upwards [ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f hf.fibres [] T s),
    ProbabilityTheory.cond_absolutelyContinuous.ae_le sure] with u run h
  exact h run

/-- The mean of a function of the kept noises is its mean over the noises of the run, given the
run. -/
theorem integral_kept (pos : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f)
    {F : (Fin T → U) → ℝ} (hF : AEStronglyMeasurable F
      (ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s})) :
    ∫ ω, F (kept f s ω) ∂tapeLaw (freshNoise μ) T =
      ∫ u, F u ∂ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s} := by
  rw [← map_kept pos hf] at hF ⊢
  exact (integral_map (measurable_kept hf.fibres s).aemeasurable hF).symm

/-- The outcome of a replay is a measurable function of the noises. -/
theorem measurable_replayOutcome [Countable V] (fibres : ∀ h, MeasurableFibres (f h))
    (g : List V → ℝ) (t : Fin T) (a : V) :
    Measurable fun u : Fin T → U => g (List.ofFn (rollout (changed f t a) [] T u)) :=
  fun B _ => (measurableFibres_rollout _ (measurableFibres_changed fibres t a)
    [] T).measurableSet_preimage ((fun x => g (List.ofFn x)) ⁻¹' B)

/-- **Every blame comes back**, first part: the blame is the mean outcome of the replay on the kept
noises. -/
theorem integral_replay_kept [Countable V] (pos : ∀ r, 0 < K (before [] s r) (s r))
    (hf : IsSampler K T μ f) (g : List V → ℝ) (t : Fin T) (a : V) :
    ∫ ω, g (List.ofFn (rollout (changed f t a) [] T (kept f s ω))) ∂tapeLaw (freshNoise μ) T =
      blame μ f g s t a :=
  integral_kept pos hf (measurable_replayOutcome hf.fibres g t a).aestronglyMeasurable

/-- **Every blame comes back.** -/
theorem revivedBlame : RevivedBlame.{u, v} := by
  intro V _ K T s pos U _ μ _ f hf g t a
  refine ⟨integral_replay_kept pos hf g t a, fun u later => ?_⟩
  have read (ω : Fin T → ℕ → U) :
      lateReplay f g s t a (u ω) = lateReplay f g s t a (kept f s ω) := by
    unfold lateReplay
    congr 4
    funext i
    exact later ω _ (Fin.lt_def.mpr (by simp only []; omega))
  have hs : MeasurableSet {w : Fin T → U | rollout f [] T w = s} :=
    measurableFibres_rollout f hf.fibres [] T s
  have same : (fun w => g (List.ofFn (rollout (changed f t a) [] T w))) =ᵐ[
      ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}]
      lateReplay f g s t a := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hs] with w hw
    rw [lateReplay, ← ofFn_rollout_changed hw]
  simp only [read]
  rw [integral_kept pos hf
    ((measurable_replayOutcome hf.fibres g t a).aestronglyMeasurable.congr same),
    ← integral_congr_ae same, blame]

/-- **The price of one copy.** -/
theorem meanDraws : MeanDraws.{u, v} := by
  intro V K T s pos U _ μ _ f hf S
  have int (r : Fin T) := integrable_firstIndex μ (hf.fibres (before [] s r) (s r))
    (measure_fits_ne_zero hf pos r)
  have mean (r : Fin T) := integral_firstIndex μ (hf.fibres (before [] s r) (s r))
    (measure_fits_ne_zero hf pos r)
  have int' (r : Fin T) : Integrable (fun ω : Fin T → ℕ → U => (firstFit f s ω r : ℝ) + 1)
      (tapeLaw (freshNoise μ) T) :=
    (measurePreserving_tape_eval (freshNoise μ) r).integrable_comp_of_integrable (int r)
  rw [integral_finsetSum S fun r _ => int' r]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← measureReal_fits hf s r, ← mean r]
  have key := integral_map (μ := tapeLaw (freshNoise μ) T) (φ := fun ω => ω r)
    (measurable_pi_apply r).aemeasurable
    (by rw [tapeLaw_map_eval]; exact (int r).aestronglyMeasurable)
  rw [tapeLaw_map_eval] at key
  exact key.symm

/-- **The error of `N` copies.** -/
theorem revivalError : RevivalError.{u, v} := by
  intro V _ K T s pos U _ μ _ f hf g hg t a N ε hε
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine measureReal_le_one.trans ?_
    simp
  let X (i : Fin N) (ω : Fin N → Fin T → ℕ → U) : ℝ :=
    g (List.ofFn (rollout (changed f t a) [] T (kept f s (ω i))))
  have meas : Measurable fun ω : Fin T → ℕ → U =>
      g (List.ofFn (rollout (changed f t a) [] T (kept f s ω))) :=
    (measurable_replayOutcome hf.fibres g t a).comp (measurable_kept hf.fibres s)
  have ind : iIndepFun X (tapeLaw (tapeLaw (freshNoise μ) T) N) :=
    (tapeLaw_iIndepFun (tapeLaw (freshNoise μ) T) N).comp
      (fun _ ω => g (List.ofFn (rollout (changed f t a) [] T (kept f s ω)))) fun _ => meas
  have mean (i : Fin N) : ∫ ω, X i ω ∂tapeLaw (tapeLaw (freshNoise μ) T) N = blame μ f g s t a := by
    have key := integral_map (μ := tapeLaw (tapeLaw (freshNoise μ) T) N) (φ := fun ω => ω i)
      (measurable_pi_apply i).aemeasurable (by exact meas.aestronglyMeasurable)
    rw [tapeLaw_map_eval] at key
    rw [← integral_replay_kept pos hf g t a, key]
  have bound := measureReal_abs_mean_sub_ge_le (t := ε) ind
    (fun i => (meas.comp (measurable_pi_apply i)).aemeasurable) (lo := 0) (hi := 1)
    (fun i => Filter.Eventually.of_forall fun ω => hg _) hε
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [mean, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN', sub_zero, one_pow, div_one] at bound
  exact bound

end Kept

/-- **Averaged over runs.** If the token of a step is drawn from the law `p`, then bringing it back
takes on average as many draws as there are possible tokens. -/
theorem sum_mul_one_div_eq_card {V : Type u} [Fintype V] {p : V → ℝ}
    [DecidablePred fun b => p b ≠ 0] :
    ∑ b, p b * (1 / p b) = Finset.card {b | p b ≠ 0} := by
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : p b = 0 <;> simp [hb]

end WhichStep.Replay
