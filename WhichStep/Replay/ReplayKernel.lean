module

public import WhichStep.Replay.BlameCases
public import WhichStep.Replay.OneNoise

/-! # The law of a replay, given the run

Given that the run was `s`, the noises of the steps stay independent, and the noise of step `r`
is conditioned on giving the run its token (`cond_tapeLaw_eq_pi`). So any other run on the same
tape is drawn step by step, from the laws that its answers have given the token of `s` at the
same step (`posteriorKernel`, `cond_tapeLaw_real_rollout`).

A replay with the token `a` at step `t` repeats the run before step `t`. After it, the answer to
a history has a law that is at most the law of the kernel divided by the probability of the token
that the run took at this step (`posteriorKernel_mem_rowEnvelope`,
`posteriorKernel_mem_replayRows`). The blame is the expected outcome of a run that starts after
the change and draws its tokens from these laws (`blame_eq_value`). Two replays of one run are
drawn from couplings of such laws (`pairBlame_eq_sum`, `isCoupling_posteriorPair`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsCoupling IsRowStochastic cond_pi_univ_pi measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres isCoupling_sharedNoiseTable sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel before before_congr coupledTrace coupledTrace_prod
  measurableFibres_rollout rollout rollout_apply rollout_congr rollout_eq_iff tapeLaw traceMass
  traceMass_prod)

universe u v

section Value

variable {V : Type u} [Fintype V]

/-- The expected outcome after `h` reads the kernel only at the incomplete histories that start
with `h`. -/
theorem value_congr {K K' : TokenKernel V} (g : List V → ℝ) (n : ℕ) (h : List V)
    (same : ∀ h', h <+: h' → h'.length < h.length + n → K h' = K' h') :
    value K g n h = value K' g n h := by
  induction n generalizing h with
  | zero => rw [value_at_end, value_at_end]
  | succ n ih =>
    rw [value_one_step, value_one_step, same h (List.prefix_refl h) (by omega)]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ih (h ++ [b]) fun h' hp hl => same h' ((List.prefix_append h [b]).trans hp) (by
      simp only [List.length_append, List.length_singleton] at hl
      omega)]

end Value

/-! ### The noises given the run -/

section Noise

variable {V : Type u} {U : Type v} [MeasurableSpace U]

/-- The law of the noise of step `r`, given that this noise gives the run `s` its token under the
steps `f`. After the last step of `s` it is the law `μ` of fresh noise. -/
noncomputable def noiseGiven (μ : Measure U) (f : List V → U → V) {T : ℕ} (s : Fin T → V)
    (r : ℕ) : Measure U :=
  if hr : r < T then ProbabilityTheory.cond μ {z | f (before [] s ⟨r, hr⟩) z = s ⟨r, hr⟩} else μ

/-- **Given the run, the noises stay independent.** Given that the run is `s`, the tape is a
tuple of independent noises, and the noise of step `r` has the law `noiseGiven μ f s r`. -/
theorem cond_tapeLaw_eq_pi (μ : Measure U) [IsProbabilityMeasure μ] {f : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) {T : ℕ} (s : Fin T → V) :
    ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} =
      Measure.pi fun r : Fin T => noiseGiven μ f s r := by
  have box : {w : Fin T → U | rollout f [] T w = s} =
      Set.univ.pi fun r => {z | f (before [] s r) z = s r} := by
    ext w
    simp [rollout_eq_iff]
  rw [box, tapeLaw, cond_pi_univ_pi _ _ fun r => fibres _ _]
  congr 1
  funext r
  simp [noiseGiven]

/-- On independent noises, the chance that several runs on one tape are the paths `x i` is the
product over the steps of the chance that the noise of this step gives every run its token. The
noises of different steps may have different laws. -/
theorem pi_real_rollouts {ι : Type*} {n : ℕ} (ν : Fin n → Measure U) [∀ r, SigmaFinite (ν r)]
    (f : ι → List V → U → V) (h : ι → List V) (x : ι → Fin n → V) :
    (Measure.pi ν).real {w | ∀ i, rollout (f i) (h i) n w = x i} =
      ∏ r, (ν r).real {z | ∀ i, f i (before (h i) (x i) r) z = x i r} := by
  have box : {w : Fin n → U | ∀ i, rollout (f i) (h i) n w = x i} =
      Set.univ.pi fun r => {z | ∀ i, f i (before (h i) (x i) r) z = x i r} := by
    ext w
    simp only [rollout_eq_iff, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    exact forall_comm
  rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  rfl

/-- The law of the answer of `f'` to a history, given that the same noise gives the run `s` its
token under the steps `f`. -/
noncomputable def posteriorKernel (μ : Measure U) (f : List V → U → V) {T : ℕ} (s : Fin T → V)
    (f' : List V → U → V) : TokenKernel V :=
  fun h b => (noiseGiven μ f s h.length).real {z | f' h z = b}

/-- The joint law of the answer of `f₁` to `h` and the answer of `f₂` to `h'`, given that the same
noise gives the run `s` its token under the steps `f`. It is meant for two histories of the same
length. -/
noncomputable def posteriorPair (μ : Measure U) (f : List V → U → V) {T : ℕ} (s : Fin T → V)
    (f₁ f₂ : List V → U → V) : JointPolicy V :=
  fun h h' => sharedNoiseTable (noiseGiven μ f s h.length) (f₁ h) (f₂ h')

/-- The noise of a step given the run has finite mass, also when the run has probability zero. -/
instance isFiniteMeasure_noiseGiven (μ : Measure U) [IsProbabilityMeasure μ] (f : List V → U → V)
    {T : ℕ} (s : Fin T → V) (r : ℕ) : IsFiniteMeasure (noiseGiven μ f s r) := by
  unfold noiseGiven
  split <;> infer_instance

/-- The history before step `r` has length `r`. -/
theorem length_before_nil {T : ℕ} (x : Fin T → V) (r : Fin T) : (before [] x r).length = r := by
  simp [before]

/-- Given that the run is `s`, another run on the same tape is drawn step by step from the rows
`posteriorKernel μ f s f'`. -/
theorem cond_tapeLaw_real_rollout (μ : Measure U) [IsProbabilityMeasure μ] {f : List V → U → V}
    (fibres : ∀ h, MeasurableFibres (f h)) {T : ℕ} (s : Fin T → V) (f' : List V → U → V)
    (x : Fin T → V) :
    (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).real
        {w | rollout f' [] T w = x} =
      traceMass (posteriorKernel μ f s f') [] T x := by
  have key := pi_real_rollouts (fun r : Fin T => noiseGiven μ f s r) (fun _ : Unit => f')
    (fun _ => []) fun _ => x
  simp only [forall_const] at key
  rw [cond_tapeLaw_eq_pi μ fibres s, key, traceMass_prod]
  simp only [posteriorKernel, length_before_nil]

/-- Given that the run is `s`, a pair of runs on the same tape is drawn step by step from the
joint laws `posteriorPair μ f s f₁ f₂`. -/
theorem cond_tapeLaw_real_rollout_pair (μ : Measure U) [IsProbabilityMeasure μ]
    {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h)) {T : ℕ} (s : Fin T → V)
    (f₁ f₂ : List V → U → V) (x y : Fin T → V) :
    (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).real
        {w | rollout f₁ [] T w = x ∧ rollout f₂ [] T w = y} =
      coupledTrace (posteriorPair μ f s f₁ f₂) [] [] T x y := by
  have key := pi_real_rollouts (fun r : Fin T => noiseGiven μ f s r)
    (fun i : Bool => bif i then f₁ else f₂) (fun _ => []) fun i => bif i then x else y
  simp only [Bool.forall_bool, Bool.cond_true, Bool.cond_false, and_comm (a := _ = y),
    and_comm (b := _ = x _)] at key
  rw [cond_tapeLaw_eq_pi μ fibres s, key, coupledTrace_prod]
  simp only [posteriorPair, sharedNoiseTable, length_before_nil]

/-- At two histories of the same length, the joint law `posteriorPair` is a coupling of the two
rows of `posteriorKernel`. -/
theorem isCoupling_posteriorPair [Fintype V] (μ : Measure U) [IsProbabilityMeasure μ]
    (f : List V → U → V) {T : ℕ} (s : Fin T → V) {f₁ f₂ : List V → U → V} {h h' : List V}
    (fibres₁ : MeasurableFibres (f₁ h)) (fibres₂ : MeasurableFibres (f₂ h'))
    (len : h.length = h'.length) :
    IsCoupling (posteriorKernel μ f s f₁ h) (posteriorKernel μ f s f₂ h')
      (posteriorPair μ f s f₁ f₂ h h') := by
  have key := isCoupling_sharedNoiseTable (μ := noiseGiven μ f s h.length) fibres₁ fibres₂
  unfold posteriorKernel posteriorPair
  rwa [← len]

end Noise

/-! ### Replays given the run -/

section Replay

variable {V : Type u} {U : Type v}

/-- The steps of the replay with `a` at step `t` when the noise draws the run `s`: before step `t`
the replay repeats the run, at step `t` it has the token `a`, and later it answers as `f`. -/
def replayed (f : List V → U → V) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V) :
    List V → U → V :=
  fun h z => if hr : h.length < t then s ⟨h.length, hr.trans t.isLt⟩
    else if h.length = t then a else f h z

/-- On a tape that draws the run `s`, the replay with `a` at step `t` is the run of the steps
`replayed f s t a`. -/
theorem rollout_changed_eq_replayed {f : List V → U → V} {T : ℕ} {s : Fin T → V}
    {w : Fin T → U} (hw : rollout f [] T w = s) (t : Fin T) (a : V) :
    rollout (changed f t a) [] T w = rollout (replayed f s t a) [] T w := by
  apply rollout_congr
  intro i
  set x := rollout (replayed f s t a) [] T w with hx
  by_cases hi : i < t
  · have early (j : Fin T) (hj : j < t) : x j = s j := by
      have hj' : j.val < t.val := hj
      rw [hx, rollout_apply]
      simp [replayed, length_before_nil, hj']
    have hi' : i.val < t.val := hi
    have same : before [] x i = before [] s i :=
      before_congr [] x s i fun k hk => early k (hk.trans hi)
    have left : changed f t a (before [] x i) (w i) = s i := by
      rw [changed, ite_eq_right (by rw [length_before_nil]; exact hi'.ne), same]
      exact (rollout_eq_iff f [] T w s).mp hw i
    rw [left, ← early i hi, hx]
    exact rollout_apply _ _ _ _ _
  · have hi' : ¬ i.val < t.val := hi
    simp [changed, replayed, length_before_nil, hi']

variable [MeasurableSpace U]

/-- The steps of a replay are measurable in the noise when the steps of the sampler are. -/
theorem measurableFibres_replayed {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h))
    {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V) (h : List V) :
    MeasurableFibres (replayed f s t a h) := by
  intro b
  by_cases hr : h.length < t
  · simp only [replayed, dite_eq_left hr]
    exact MeasurableSet.const _
  · by_cases ht : h.length = t
    · simp only [replayed, dite_eq_right hr, ite_eq_left ht]
      exact MeasurableSet.const _
    · simp only [replayed, dite_eq_right hr, ite_eq_right ht]
      exact fibres h b

/-- Given that the run is `s`, the expected outcome of the replay with `a` at step `t` is the
expected outcome of a run that is drawn from the rows `posteriorKernel μ f s (replayed f s t a)`. -/
theorem blame_eq_value_replayed [Fintype V] (μ : Measure U) [IsProbabilityMeasure μ]
    {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h)) (g : List V → ℝ) {T : ℕ}
    (s : Fin T → V) (t : Fin T) (a : V) :
    blame μ f g s t a = value (posteriorKernel μ f s (replayed f s t a)) g T [] := by
  have hs : MeasurableSet {w : Fin T → U | rollout f [] T w = s} :=
    measurableFibres_rollout f fibres [] T s
  have same : ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s},
      g (List.ofFn (rollout (changed f t a) [] T w)) =
        g (List.ofFn (rollout (replayed f s t a) [] T w)) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hs] with w hw
    rw [rollout_changed_eq_replayed hw]
  rw [blame, integral_congr_ae same, integral_comp_eq_sum _
    (measurableFibres_rollout _ (measurableFibres_replayed fibres s t a) [] T)
    fun x => g (List.ofFn x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cond_tapeLaw_real_rollout μ fibres, mul_comm]
  rfl

/-- **Two replays of one run.** The mean of a question about the two replays is a finite sum over
pairs of paths, which are drawn step by step from the joint laws `posteriorPair`. -/
theorem pairBlame_eq_sum [Fintype V] (μ : Measure U) [IsProbabilityMeasure μ]
    {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h)) (c : List V → List V → ℝ) {T : ℕ}
    (s : Fin T → V) (t : Fin T) (a : V) (t' : Fin T) (a' : V) :
    pairBlame μ f c s t a t' a' = ∑ x : Fin T → V, ∑ y : Fin T → V,
      coupledTrace (posteriorPair μ f s (replayed f s t a) (replayed f s t' a')) [] [] T x y *
        c (List.ofFn x) (List.ofFn y) := by
  have hs : MeasurableSet {w : Fin T → U | rollout f [] T w = s} :=
    measurableFibres_rollout f fibres [] T s
  have same : ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s},
      c (List.ofFn (rollout (changed f t a) [] T w))
          (List.ofFn (rollout (changed f t' a') [] T w)) =
        c (List.ofFn (rollout (replayed f s t a) [] T w))
          (List.ofFn (rollout (replayed f s t' a') [] T w)) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem hs] with w hw
    rw [rollout_changed_eq_replayed hw, rollout_changed_eq_replayed hw]
  have hφ : MeasurableFibres fun w : Fin T → U =>
      (rollout (replayed f s t a) [] T w, rollout (replayed f s t' a') [] T w) := by
    rintro ⟨x, y⟩
    simp only [Prod.mk.injEq]
    exact (measurableFibres_rollout _ (measurableFibres_replayed fibres s t a) [] T x).inter
      (measurableFibres_rollout _ (measurableFibres_replayed fibres s t' a') [] T y)
  have key := integral_comp_eq_sum
    (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}) hφ
    fun xy => c (List.ofFn xy.1) (List.ofFn xy.2)
  rw [pairBlame, integral_congr_ae same, key, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  simp only [Prod.mk.injEq]
  rw [cond_tapeLaw_real_rollout_pair μ fibres, mul_comm]

/-! ### The rows of a replay -/

variable [Fintype V] {K : TokenKernel V} {T : ℕ} {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

omit [Fintype V] in
/-- If the run has positive probability, the noise of a step given the run is a probability law. -/
theorem isProbabilityMeasure_noiseGiven (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (r : ℕ) :
    IsProbabilityMeasure (noiseGiven μ f s r) := by
  unfold noiseGiven
  split
  · rename_i hr
    refine ProbabilityTheory.cond_isProbabilityMeasure fun zero => ?_
    have mass := hf.law (before [] s ⟨r, hr⟩) (by rw [length_before_nil]; exact hr) (s ⟨r, hr⟩)
    rw [measureReal_def, zero, ENNReal.toReal_zero] at mass
    exact (pos ⟨r, hr⟩).ne mass
  · infer_instance

omit [Fintype V] [IsProbabilityMeasure μ] in
/-- The chance that the answer of `f'` to `h` is `b`, given the token of the run at the same step,
is the chance that both occur together divided by the probability of the token of the run. -/
theorem posteriorKernel_eq_div (hf : IsSampler K T μ f) (s : Fin T → V) (f' : List V → U → V)
    {h : List V} (hh : h.length < T) (b : V) :
    posteriorKernel μ f s f' h b =
      sharedNoiseTable μ (f (before [] s ⟨h.length, hh⟩)) (f' h) (s ⟨h.length, hh⟩) b /
        K (before [] s ⟨h.length, hh⟩) (s ⟨h.length, hh⟩) := by
  rw [posteriorKernel, noiseGiven, dite_eq_left hh, measureReal_cond_eq_div _ (hf.fibres _ _),
    hf.law _ (by rw [length_before_nil]; exact hh)]
  rfl

/-- **The rows after the change.** Given the token of the run at step `r`, the answer to a history
of length `r` has a law that is at most the law of the kernel divided by the probability that the
run gave to its token. -/
theorem posteriorKernel_mem_rowEnvelope (hK : IsRowStochastic K) (hf : IsSampler K T μ f)
    {s : Fin T → V} (pos : ∀ r, 0 < K (before [] s r) (s r)) {h : List V} (hh : h.length < T) :
    posteriorKernel μ f s f h ∈ rowEnvelope (K h) (taken K s h.length) := by
  rw [taken, dite_eq_left hh]
  exact (Basic.Coupling.sharp_conditional_law (hK _).nonneg
    ((hK _).sum_eq_one.trans (hK h).sum_eq_one.symm) _ (pos _)).mp
    ⟨_, (hf.law _ (by rw [length_before_nil]; exact hh)).isCoupling (hf.law h hh) (hf.fibres _)
      (hf.fibres h), fun b => (posteriorKernel_eq_div hf s f hh b).symm⟩

omit [Fintype V] in
/-- A step that gives the same token on every noise has a point mass as its row. -/
private theorem posteriorKernel_of_const [DecidableEq V] (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {f' : List V → U → V} {h : List V} {b : V}
    (const : ∀ z, f' h z = b) : posteriorKernel μ f s f' h = Pi.single b 1 := by
  have _ := isProbabilityMeasure_noiseGiven hf pos h.length
  funext b'
  by_cases hb : b = b'
  · subst hb
    simp [posteriorKernel, const]
  · simp [posteriorKernel, const, hb, Ne.symm hb]

omit [Fintype V] [IsProbabilityMeasure μ] in
/-- After the change the rows of the replay are the rows of the sampler. -/
private theorem posteriorKernel_replayed_of_gt (s : Fin T → V) (t : Fin T) (a : V) {h : List V}
    (ht : t.val < h.length) :
    posteriorKernel μ f s (replayed f s t a) h = posteriorKernel μ f s f h := by
  funext b
  simp only [posteriorKernel, replayed, dite_eq_right ht.not_gt, ite_eq_right ht.ne']

/-- The rows of a replay are among the laws `replayRows`. -/
theorem posteriorKernel_mem_replayRows [DecidableEq V] (hK : IsRowStochastic K)
    (hf : IsSampler K T μ f) {s : Fin T → V} (pos : ∀ r, 0 < K (before [] s r) (s r))
    (t : Fin T) (a : V) {h : List V} (hh : h.length < T) :
    posteriorKernel μ f s (replayed f s t a) h ∈ replayRows K s t a h := by
  by_cases hr : h.length < t
  · rw [replayRows, dite_eq_left hr, Set.mem_singleton_iff]
    exact posteriorKernel_of_const hf pos fun z => dite_eq_left hr
  · by_cases ht : h.length = t
    · rw [replayRows, dite_eq_right hr, ite_eq_left ht, Set.mem_singleton_iff]
      exact posteriorKernel_of_const hf pos fun z => (dite_eq_right hr).trans (ite_eq_left ht)
    · rw [replayRows, dite_eq_right hr, ite_eq_right ht,
        posteriorKernel_replayed_of_gt s t a (by omega)]
      exact posteriorKernel_mem_rowEnvelope hK hf pos hh

private theorem value_succ_of_single [DecidableEq V] {c : TokenKernel V} {h : List V} {b : V}
    (hc : c h = Pi.single b 1) (g : List V → ℝ) (n : ℕ) :
    value c g (n + 1) h = value c g n (h ++ [b]) := by
  rw [value_one_step, hc, Finset.sum_eq_single b (fun b' _ hb' => by simp [hb']) (by simp)]
  simp

/-- **The law of a replay.** The blame of step `t` against `a` is the expected outcome of a run
that starts after the first `t` tokens of `s` and the token `a` and draws each later token from
the row `posteriorKernel μ f s f`: the law of the answer of the sampler, given that the same noise
gave the run its token. -/
theorem blame_eq_value (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) (t : Fin T) (a : V) :
    blame μ f g s t a =
      value (posteriorKernel μ f s f) g (T - (t + 1)) (before [] s t ++ [a]) := by
  classical
  have len (r : ℕ) (hr : r ≤ t) : ((List.ofFn s).take r).length = r := by
    have := t.isLt
    simp only [List.length_take, List.length_ofFn]
    omega
  have start (r n : ℕ) (hr : r ≤ t) (hn : r + n = T) :
      value (posteriorKernel μ f s (replayed f s t a)) g T [] =
        value (posteriorKernel μ f s (replayed f s t a)) g n ((List.ofFn s).take r) := by
    induction r generalizing n with
    | zero => rw [List.take_zero, show n = T by omega]
    | succ r ih =>
      have hr' : r < T := by omega
      rw [ih (n + 1) (by omega) (by omega), value_succ_of_single (b := s ⟨r, hr'⟩),
        List.take_succ_eq_append_getElem (by simpa using hr'), List.getElem_ofFn]
      refine posteriorKernel_of_const hf pos fun z => ?_
      simp only [replayed, len r (by omega)]
      exact dite_eq_left (by omega)
  have hl : (before [] s t).length = t := length_before_nil s t
  rw [blame_eq_value_replayed μ hf.fibres,
    start t (T - (t + 1) + 1) le_rfl (by have := t.isLt; omega)]
  change value _ g (T - (t + 1) + 1) (before [] s t) = _
  rw [value_succ_of_single (b := a) (posteriorKernel_of_const hf pos fun z => by
    simp [replayed, hl])]
  refine value_congr g _ _ fun h' hp _ => posteriorKernel_replayed_of_gt s t a ?_
  have := hp.length_le
  simp only [List.length_append, List.length_singleton, hl] at this
  omega

end Replay

end WhichStep.Replay
