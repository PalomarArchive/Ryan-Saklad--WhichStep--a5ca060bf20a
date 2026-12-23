module

public import WhichStep.Replay.TwoWorldsRanking

/-! # Two changes in one run: the bounds occur for at most three later steps

A run is replayed twice on its own noise, with the token `a` at step `t` and with the token `a'` at
step `t'`, where `t ≤ t'`. The question is that the first replay fails and the second succeeds. If
at most three steps follow step `t`, the two ends of the recursion and all values between them occur
for samplers with the given kernel (`twoChangesRangeAttained`).

Given the run, the answers of one step can have every joint law whose marginals the rows of the
replays allow and that gives the run its own token (`exists_sampler_of_posterior_tables`). The step
after `t` has only one pair of histories. If in the later steps one way to rank the tokens is best
for all pairs of histories at once, then some sampler attains the recursion, for any number of
steps (`exists_sampler_of_ranked_steps`). For the last two steps there is always such a way. The
values between the ends come from samplers that use one of two samplers at each step, with the same
chance at every step (`exists_sampler_between_replays`). With four later steps the claim fails, by
`WhichStep.Replay.Examples.twoChangesRange_needs_three_steps`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (rowEnvelope nominal_mem_envelope)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic measureReal_cond_eq_div pushMass)
open Basic.Sampling (IsCalibrated MeasurableFibres isCoupling_sharedNoiseTable sharedNoiseTable
  uniformRank)
open Basic.Sequence (TokenKernel before coupledTrace)
open Basic.Compatibility (complete_star pairMass pair_coupled tablePolytope tablePolytope_nonempty)

universe u v w

/-! ### From the laws given the run to a sampler -/

section Posterior

variable {I W : Type*} [Fintype I] [DecidableEq I] [Fintype W] [DecidableEq W]

/-- **Tables with a given law given one token.** Let the entry `i₀` have the token `b₀` with
positive probability. Take a law of tables whose entry `i₀` is `b₀` and whose other entries have
laws that are at most the laws `p i` divided by this probability. Some law of tables has the
marginals `p i` and is the given law, given that the entry `i₀` is `b₀`. -/
private theorem exists_table_of_posterior {p c : I → W → ℝ} (hp : IsRowStochastic p) {i₀ : I}
    {b₀ : W} (pos : 0 < p i₀ b₀) (center : c i₀ = Pi.single b₀ 1)
    (rows : ∀ i, c i ∈ rowEnvelope (p i) (p i₀ b₀)) {D : (I → W) → ℝ} (hD : D ∈ tablePolytope c) :
    ∃ M ∈ tablePolytope p, ∀ (P : (I → W) → Prop) [DecidablePred P],
      ∑ w, (if w i₀ = b₀ ∧ P w then M w else 0) = p i₀ b₀ * ∑ w, if P w then D w else 0 := by
  have le : p i₀ b₀ ≤ 1 := (hp i₀).le_one b₀
  have rest : 0 ≤ 1 - p i₀ b₀ := sub_nonneg.mpr le
  have cap (i : I) (b : W) : p i₀ b₀ * c i b ≤ p i b := by
    have h := ((rows i).1 b).2
    rwa [le_div_iff₀ pos, mul_comm] at h
  -- the laws of the entries when the token `b₀` is not drawn
  obtain ⟨n, hn, split⟩ : ∃ n : I → W → ℝ, IsRowStochastic n ∧
      ∀ i b, p i₀ b₀ * c i b + (1 - p i₀ b₀) * n i b = p i b := by
    by_cases one : p i₀ b₀ = 1
    · refine ⟨p, hp, fun i b => ?_⟩
      have total : ∑ b, c i b = ∑ b, p i b := (rows i).2.trans (hp i).sum_eq_one.symm
      have eq := (Finset.sum_eq_sum_iff_of_le fun b _ => by
        simpa only [one, one_mul] using cap i b).mp total b (Finset.mem_univ b)
      rw [one, eq]
      ring
    · have lt : 0 < 1 - p i₀ b₀ := sub_pos.mpr (lt_of_le_of_ne le one)
      refine ⟨fun i b => (p i b - p i₀ b₀ * c i b) / (1 - p i₀ b₀),
        fun i => ⟨fun b => div_nonneg (sub_nonneg.mpr (cap i b)) rest, ?_⟩, fun i b => ?_⟩
      · rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, (hp i).sum_eq_one,
          (rows i).2, mul_one, div_self lt.ne']
      · rw [mul_div_cancel₀ _ lt.ne']
        ring
  obtain ⟨N, hN⟩ := tablePolytope_nonempty n hn
  have atom {m : (I → W) → ℝ} {k : I → W → ℝ} (hm : m ∈ tablePolytope k) (w : I → W) :
      m w ≤ k i₀ (w i₀) := by
    rw [← hm.2.2 i₀ (w i₀)]
    have h := Finset.single_le_sum (f := fun w' => if w' i₀ = w i₀ then m w' else 0)
      (fun w' _ => by split <;> simp [hm.1 w']) (Finset.mem_univ w)
    simpa [pushMass] using h
  have none (w : I → W) (hw : w i₀ = b₀) : (1 - p i₀ b₀) * N w = 0 := by
    have zero := split i₀ b₀
    rw [center, Pi.single_eq_same] at zero
    have small := mul_le_mul_of_nonneg_left (atom hN w) rest
    rw [hw] at small
    exact le_antisymm (by linarith) (mul_nonneg rest (hN.1 w))
  have only (w : I → W) (hw : w i₀ ≠ b₀) : D w = 0 := by
    have small := atom hD w
    rw [center, Pi.single_eq_of_ne hw] at small
    exact le_antisymm small (hD.1 w)
  refine ⟨fun w => p i₀ b₀ * D w + (1 - p i₀ b₀) * N w,
    ⟨fun w => add_nonneg (mul_nonneg pos.le (hD.1 w)) (mul_nonneg rest (hN.1 w)), ?_,
      fun i b => ?_⟩, fun P _ => ?_⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hD.2.1, hN.2.1]
    ring
  · rw [← split i b, ← hD.2.2 i b, ← hN.2.2 i b]
    simp only [pushMass, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    split <;> simp
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases hw : w i₀ = b₀
    · by_cases h : P w
      · simp [hw, h, none w hw]
      · simp [h]
    · simp [hw, only w hw]

end Posterior

variable {V : Type u} {T : ℕ} {s : Fin T → V}

/-- The history of the run before step `r`, as a history of length `r`. -/
def runBefore (s : Fin T → V) (r : Fin T) : List.Vector V r :=
  ⟨before [] s r, length_before_nil s r⟩

section Sampler

variable [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- **Laws given the run give a sampler.** For every step let `D r` be a law of tables of answers
in which the answer to the history of the run is the token of the run, and every other answer has a
law that is at most the law of the kernel divided by the probability of this token. Then some
sampler with the kernel `K` has, given the run, these joint laws of answers at every step. -/
theorem exists_sampler_of_posterior_tables (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {C : (r : Fin T) → List.Vector V r → V → ℝ}
    (center : ∀ r, C r (runBefore s r) = Pi.single (s r) 1)
    (rows : ∀ r g, C r g ∈ rowEnvelope (K g.1) (K (before [] s r) (s r)))
    {D : (r : Fin T) → (List.Vector V r → V) → ℝ} (hD : ∀ r, D r ∈ tablePolytope (C r)) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ ∀ (r : Fin T) (g g' : List.Vector V r),
        sharedNoiseTable (noiseGiven μ f s r) (f g.1) (f g'.1) = pairMass (D r) g g' := by
  choose M hM law using fun r : Fin T => exists_table_of_posterior
    (p := fun g : List.Vector V r => K g.1) (fun g => hK g.1) (i₀ := runBefore s r) (pos r)
    (center r) (rows r) (hD r)
  obtain ⟨U, _, μ, f, prob, sampler, read⟩ := exists_sampler_of_tables hK T M hM
  refine ⟨U, _, μ, f, prob, sampler, fun r g g' => ?_⟩
  funext b b'
  have both := read r fun w => w (runBefore s r) = s r ∧ (w g = b ∧ w g' = b')
  have given : noiseGiven μ f s r = ProbabilityTheory.cond μ {z | f (before [] s r) z = s r} := by
    simp [noiseGiven]
  rw [law r] at both
  rw [sharedNoiseTable, given, measureReal_cond_eq_div _ (sampler.fibres _ _),
    sampler.law _ (by rw [length_before_nil]; exact r.isLt)]
  refine (congrArg (· / K (before [] s r) (s r)) both).trans ?_
  refine (mul_div_cancel_left₀ _ (pos r).ne').trans ?_
  simp only [pairMass, pushMass, Prod.mk.injEq]

end Sampler

/-! ### Values between two samplers -/

section Between

variable {U₀ U₁ : Type*} [MeasurableSpace U₀] [MeasurableSpace U₁]

/-- The noise that comes from `μ₁` with probability `θ` and from `μ₀` otherwise. -/
private noncomputable def mixedNoise (μ₀ : Measure U₀) (μ₁ : Measure U₁) (θ : ℝ) :
    Measure (U₀ ⊕ U₁) :=
  (1 - θ).toNNReal • μ₀.map Sum.inl + θ.toNNReal • μ₁.map Sum.inr

private theorem mixedNoise_real (μ₀ : Measure U₀) (μ₁ : Measure U₁) [IsProbabilityMeasure μ₀]
    [IsProbabilityMeasure μ₁] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {A : Set (U₀ ⊕ U₁)}
    (hA : MeasurableSet A) : (mixedNoise μ₀ μ₁ θ).real A =
      (1 - θ) * μ₀.real (Sum.inl ⁻¹' A) + θ * μ₁.real (Sum.inr ⁻¹' A) := by
  rw [mixedNoise, measureReal_add_apply, measureReal_nnreal_smul_apply,
    measureReal_nnreal_smul_apply, map_measureReal_apply measurable_inl hA,
    map_measureReal_apply measurable_inr hA, Real.coe_toNNReal _ (sub_nonneg.mpr hθ.2),
    Real.coe_toNNReal _ hθ.1]

private theorem isProbabilityMeasure_mixedNoise (μ₀ : Measure U₀) (μ₁ : Measure U₁)
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) :
    IsProbabilityMeasure (mixedNoise μ₀ μ₁ θ) := by
  constructor
  have _ : IsFiniteMeasure (mixedNoise μ₀ μ₁ θ) := by
    unfold mixedNoise
    infer_instance
  have total := mixedNoise_real μ₀ μ₁ hθ MeasurableSet.univ
  simp only [preimage_univ, probReal_univ, mul_one, sub_add_cancel] at total
  rw [← ENNReal.toReal_eq_one_iff]
  exact total

/-- The steps that answer with `f₀` or with `f₁`, depending on where the noise comes from. -/
private def mixedSteps (f₀ : List V → U₀ → V) (f₁ : List V → U₁ → V) (h : List V) :
    U₀ ⊕ U₁ → V := Sum.elim (f₀ h) (f₁ h)

private theorem measurableFibres_mixedSteps {f₀ : List V → U₀ → V} {f₁ : List V → U₁ → V}
    (fibres₀ : ∀ h, MeasurableFibres (f₀ h)) (fibres₁ : ∀ h, MeasurableFibres (f₁ h))
    (h : List V) : MeasurableFibres (mixedSteps f₀ f₁ h) :=
  fun b => measurableSet_sum_iff.mpr ⟨fibres₀ h b, fibres₁ h b⟩

private theorem isSampler_mixed {K : TokenKernel V} {μ₀ : Measure U₀}
    {μ₁ : Measure U₁} [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {f₀ : List V → U₀ → V}
    {f₁ : List V → U₁ → V} (h₀ : IsSampler K T μ₀ f₀) (h₁ : IsSampler K T μ₁ f₁) {θ : ℝ}
    (hθ : θ ∈ Icc (0 : ℝ) 1) : IsSampler K T (mixedNoise μ₀ μ₁ θ) (mixedSteps f₀ f₁) where
  fibres := measurableFibres_mixedSteps h₀.fibres h₁.fibres
  law h hh b := by
    rw [mixedNoise_real μ₀ μ₁ hθ (measurableFibres_mixedSteps h₀.fibres h₁.fibres h b)]
    have left := h₀.law h hh b
    have right := h₁.law h hh b
    change (1 - θ) * μ₀.real {z | f₀ h z = b} + θ * μ₁.real {z | f₁ h z = b} = K h b
    rw [left, right]
    ring

end Between

/-- At each step the sampler gives the token of the run with the probability that the kernel gives
it. So the products over all steps agree. -/
private theorem prod_run {K : TokenKernel V} {U : Type*} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} (hf : IsSampler K T μ f) :
    ∏ i, μ.real {z | f (before [] s i) z = s i} = ∏ i, K (before [] s i) (s i) :=
  Finset.prod_congr rfl fun i _ => hf.law _ (by rw [length_before_nil]; exact i.isLt) _

/-- **Every value between two samplers is the value of a sampler.** Take two samplers with one
kernel, a run and any question about two replays of it. Every number between the means under the
two samplers is the mean under some sampler with this kernel. -/
theorem exists_sampler_between_replays [Fintype V] {K : TokenKernel V} {U₀ : Type v} {U₁ : Type w}
    [MeasurableSpace U₀] [MeasurableSpace U₁] {μ₀ : Measure U₀} {μ₁ : Measure U₁}
    [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁] {f₀ : List V → U₀ → V}
    {f₁ : List V → U₁ → V}
    (h₀ : IsSampler K T μ₀ f₀) (h₁ : IsSampler K T μ₁ f₁) (c : List V → List V → ℝ) (t : Fin T)
    (a : V) (t' : Fin T) (a' : V) {r : ℝ}
    (hr : r ∈ Icc (pairBlame μ₀ f₀ c s t a t' a') (pairBlame μ₁ f₁ c s t a t' a')) :
    ∃ (U : Type max v w) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ pairBlame μ f c s t a t' a' = r := by
  let mass₀ (x y : Fin T → V) (i : Fin T) : ℝ := μ₀.real {z | f₀ (before [] s i) z = s i ∧
    changed f₀ t a (before [] x i) z = x i ∧ changed f₀ t' a' (before [] y i) z = y i}
  let mass₁ (x y : Fin T → V) (i : Fin T) : ℝ := μ₁.real {z | f₁ (before [] s i) z = s i ∧
    changed f₁ t a (before [] x i) z = x i ∧ changed f₁ t' a' (before [] y i) z = y i}
  let G (θ : ℝ) : ℝ := (∑ x : Fin T → V, ∑ y : Fin T → V, c (List.ofFn x) (List.ofFn y) *
    ∏ i, ((1 - θ) * mass₀ x y i + θ * mass₁ x y i)) / ∏ i, K (before [] s i) (s i)
  have value₀ : pairBlame μ₀ f₀ c s t a t' a' = G 0 := by
    simp only [G, sub_zero, one_mul, zero_mul, add_zero]
    rw [← prod_run h₀]
    exact replay_mean_eq_sum μ₀ h₀.fibres (measurableFibres_changed h₀.fibres t a)
      (measurableFibres_changed h₀.fibres t' a') s fun x y => c (List.ofFn x) (List.ofFn y)
  have value₁ : pairBlame μ₁ f₁ c s t a t' a' = G 1 := by
    simp only [G, sub_self, one_mul, zero_mul, zero_add]
    rw [← prod_run h₁]
    exact replay_mean_eq_sum μ₁ h₁.fibres (measurableFibres_changed h₁.fibres t a)
      (measurableFibres_changed h₁.fibres t' a') s fun x y => c (List.ofFn x) (List.ofFn y)
  have cont : Continuous G := by fun_prop
  obtain ⟨θ, hθ, eq⟩ := intermediate_value_Icc zero_le_one cont.continuousOn
    (show r ∈ Icc (G 0) (G 1) by rwa [← value₀, ← value₁])
  have _ := isProbabilityMeasure_mixedNoise μ₀ μ₁ hθ
  have sampler := isSampler_mixed h₀ h₁ hθ
  refine ⟨U₀ ⊕ U₁, inferInstance, mixedNoise μ₀ μ₁ θ, mixedSteps f₀ f₁, inferInstance, sampler, ?_⟩
  rw [← eq]
  refine (replay_mean_eq_sum (mixedNoise μ₀ μ₁ θ) sampler.fibres
    (measurableFibres_changed sampler.fibres t a) (measurableFibres_changed sampler.fibres t' a') s
    fun x y => c (List.ofFn x) (List.ofFn y)).trans ?_
  rw [prod_run sampler]
  congr 1
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  exact mixedNoise_real μ₀ μ₁ hθ ((sampler.fibres _ _).inter
    ((measurableFibres_changed sampler.fibres t a _ _).inter
      (measurableFibres_changed sampler.fibres t' a' _ _)))

/-! ### Histories that occur in a replay -/

/-- The history `g` can occur in the replay with `a` at step `t`: the run before step `t` starts
with `g`, or `g` starts with the run before step `t` followed by the token `a`. -/
def OnReplay (s : Fin T → V) (t : Fin T) (a : V) (g : List V) : Prop :=
  g <+: before [] s t ∨ before [] s t ++ [a] <+: g

section OnReplay

variable {t t' : Fin T} {a a' : V} {g : List V}

private theorem before_nil (s : Fin T → V) (r : Fin T) : before [] s r = (List.ofFn s).take r :=
  List.nil_append _

/-- The run before a later step starts with the run before an earlier one. -/
private theorem before_prefix_before (s : Fin T → V) {i j : Fin T} (le : i.val ≤ j.val) :
    before [] s i <+: before [] s j := by
  rw [before_nil, before_nil]
  exact List.take_prefix_take_left le

/-- Up to step `t` the replay is the run. -/
theorem OnReplay.eq_before (hg : OnReplay s t a g) (r : Fin T) (len : g.length = r)
    (le : r ≤ t) : g = before [] s r := by
  have le' : r.val ≤ t.val := le
  rcases hg with hg | hg
  · rw [List.prefix_iff_eq_take.mp hg, before_nil, before_nil, List.take_take, len,
      min_eq_left le']
  · have := hg.length_le
    simp only [List.length_append, List.length_singleton, length_before_nil] at this
    omega

/-- A history of the replay that is longer than `t` starts with the run before step `t` followed by
the token `a`. -/
theorem OnReplay.changed_prefix (hg : OnReplay s t a g) (lt : t.val < g.length) :
    before [] s t ++ [a] <+: g := by
  refine hg.resolve_left fun h => ?_
  have := h.length_le
  rw [length_before_nil] at this
  omega

/-- After step `t` every next token leads to a history of the replay. -/
private theorem changed_prefix_append (hg : before [] s t ++ [a] <+: g) (b : V) :
    OnReplay s t a (g ++ [b]) :=
  .inr (hg.trans (List.prefix_append _ _))

/-- A history with the changed token at step `t` is not a history of the run. -/
private theorem ne_before_of_changed (ha : a ≠ s t) (hg : before [] s t ++ [a] <+: g) (r : Fin T) :
    g ≠ before [] s r := by
  rintro rfl
  have len := hg.length_le
  simp only [List.length_append, List.length_singleton, length_before_nil] at len
  have read := hg.getElem (i := t.val) (by simp [length_before_nil])
  rw [List.getElem_append_right (by rw [length_before_nil])] at read
  simp only [before_nil, List.getElem_take, List.getElem_ofFn, List.getElem_singleton] at read
  exact ha read

/-- No history lies after both changes. -/
private theorem not_changed_twice (ha : a ≠ s t) (ne : (t, a) ≠ (t', a')) (le : t ≤ t')
    (hg : before [] s t ++ [a] <+: g) : ¬ before [] s t' ++ [a'] <+: g := by
  intro hg'
  have le' : t.val ≤ t'.val := le
  have both := List.prefix_of_prefix_length_le hg hg' (by
    simp only [List.length_append, List.length_singleton, length_before_nil]
    omega)
  rcases List.prefix_concat_iff.mp both with eq | before'
  · have len := congrArg List.length eq
    simp only [List.length_append, List.length_singleton, length_before_nil] at len
    obtain rfl : t = t' := Fin.ext (by omega)
    exact ne (by simpa using eq)
  · exact ne_before_of_changed ha before' t' rfl

variable [Fintype V] [DecidableEq V] {K : TokenKernel V}

/-- The rows of a replay after the change. -/
private theorem replayRows_after (lt : t.val < g.length) (r : Fin T) (len : g.length = r) :
    replayRows K s t a g = rowEnvelope (K g) (K (before [] s r) (s r)) := by
  have hr : g.length < T := len ▸ r.isLt
  rw [replayRows, dite_eq_right (by omega), ite_eq_right (by omega), taken, dite_eq_left hr]
  obtain rfl : (⟨g.length, hr⟩ : Fin T) = r := Fin.ext len
  rfl

/-- The row of a replay up to the change is one token. -/
private theorem replayRows_until (le : g.length ≤ t) :
    ∃ y, replayRows K s t a g = {Pi.single y 1} := by
  rw [replayRows]
  split
  · exact ⟨_, rfl⟩
  · rw [ite_eq_left (by omega)]
    exact ⟨_, rfl⟩

/-- A token that the rows of the replay allow leads to a history of the replay. -/
theorem OnReplay.next (hg : OnReplay s t a g) {p : V → ℝ} (hp : p ∈ replayRows K s t a g)
    {b : V} (hb : p b ≠ 0) : OnReplay s t a (g ++ [b]) := by
  rcases lt_trichotomy g.length t with lt | eq | gt
  · have hr : g.length < T := lt.trans t.isLt
    rw [replayRows, dite_eq_left lt, mem_singleton_iff] at hp
    have token : b = s ⟨g.length, hr⟩ := by
      by_contra other
      exact hb (by rw [hp, Pi.single_eq_of_ne other])
    left
    have here := hg.eq_before ⟨g.length, hr⟩ rfl lt.le
    rw [before_nil] at here
    have next : g ++ [b] = (List.ofFn s).take (g.length + 1) := by
      rw [List.take_succ_eq_append_getElem (by simpa using hr), List.getElem_ofFn, token]
      exact congrArg (· ++ _) here
    rw [next, before_nil]
    exact List.take_prefix_take_left (by omega)
  · rw [replayRows, dite_eq_right (by omega), ite_eq_left eq, mem_singleton_iff] at hp
    have token : b = a := by
      by_contra other
      exact hb (by rw [hp, Pi.single_eq_of_ne other])
    right
    rw [token, hg.eq_before t eq le_rfl]
  · exact changed_prefix_append (hg.changed_prefix gt) b

end OnReplay

/-! ### The laws of answers at one step -/

section OneStep

variable [Fintype V]

/-- A joint law with a point mass as its second marginal is determined by its first marginal. -/
private theorem coupling_point_unique [DecidableEq V] {p : V → ℝ} {y : V} {J J' : V → V → ℝ}
    (hJ : IsCoupling p (Pi.single y 1) J) (hJ' : IsCoupling p (Pi.single y 1) J') : J = J' := by
  have form {L : V → V → ℝ} (hL : IsCoupling p (Pi.single y 1) L) (b b' : V) :
      L b b' = if b' = y then p b else 0 := by
    have zero (c : V) (hc : c ≠ y) : L b c = 0 :=
      hL.eq_zero_of_right_eq_zero (Pi.single_eq_of_ne hc 1) b
    split
    · rename_i eq
      rw [eq, ← hL.row b, Finset.sum_eq_single y (fun c _ hc => zero c hc) (by simp)]
    · rename_i other
      exact zero b' other
  funext b b'
  rw [form hJ, form hJ']

variable [DecidableEq V] {K : TokenKernel V} {t t' : Fin T} {a a' : V} {W W' : Set (List V)}
  {v : ℕ → List V → List V → ℝ}

/-- The laws `C` and `D` describe the answers of step `r` given the run. The answer to the history
of the run is the token of the run, the other answers have allowed laws, and `D` is a law of tables
with these laws. After step `t`, at every pair of a history in `W` and a history in `W'`, the pair
of next tokens has a joint law that attains `v`. The table gives this joint law when step `r` is
after both changes. -/
private structure Fits (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V) (t' : Fin T)
    (a' : V) (W W' : Set (List V)) (v : ℕ → List V → List V → ℝ) (r : Fin T)
    (C : List.Vector V r → V → ℝ) (D : (List.Vector V r → V) → ℝ) : Prop where
  center : C (runBefore s r) = Pi.single (s r) 1
  rows : ∀ g, C g ∈ rowEnvelope (K g.1) (K (before [] s r) (s r))
  table : D ∈ tablePolytope C
  attains : t < r → ∀ g g' : List.Vector V r, g.1 ∈ W → g'.1 ∈ W' →
    ∃ q ∈ replayRows K s t' a' g'.1, ∃ J, IsCoupling (C g) q J ∧
      v (T - r) g.1 g'.1 = ∑ b, ∑ b', J b b' * v (T - (r + 1)) (g.1 ++ [b]) (g'.1 ++ [b']) ∧
      (t' < r → J = pairMass D g g')

/-- The token of the run is an allowed law of the answer to the history of the run. -/
private theorem single_mem_rowEnvelope {q : V → ℝ} (nonneg : ∀ b, 0 ≤ q b) {b : V}
    (pos : 0 < q b) : Pi.single b 1 ∈ rowEnvelope q (q b) := by
  refine ⟨fun b' => ?_, by simp⟩
  by_cases h : b' = b
  · subst h
    simp [div_self pos.ne']
  · simp only [Pi.single_eq_of_ne h, le_refl, true_and]
    exact div_nonneg (nonneg b') pos.le

omit [DecidableEq V] in
/-- The members of an envelope are probability vectors. -/
private theorem isProbVec_of_mem {q p : V → ℝ} {α : ℝ} (hp : p ∈ rowEnvelope q α) : IsProbVec p :=
  ⟨fun b => (hp.1 b).1, hp.2⟩

/-- Up to step `t` some laws fit: the token of the run after the history of the run, and the rows of
the kernel after the other histories. -/
private theorem exists_fits_until (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    {r : Fin T} (le : r ≤ t) : ∃ C D, Fits K s t a t' a' W W' v r C D := by
  classical
  let C (g : List.Vector V r) : V → ℝ := if g = runBefore s r then Pi.single (s r) 1 else K g.1
  have rows (g : List.Vector V r) : C g ∈ rowEnvelope (K g.1) (K (before [] s r) (s r)) := by
    by_cases h : g = runBefore s r
    · simp only [C, h, ite_true]
      exact single_mem_rowEnvelope (hK _).nonneg (pos r)
    · simp only [C, h, ite_false]
      exact nominal_mem_envelope _ (hK _) (pos r) ((hK _).le_one _)
  obtain ⟨D, hD⟩ := tablePolytope_nonempty C fun g => isProbVec_of_mem (rows g)
  exact ⟨C, D, by simp [C], rows, hD, fun lt => absurd lt le.not_gt⟩

/-- **A ranked step.** Ranked answers for the two replays, with the token of the run at the history
of the run, fit at step `r` if they attain `v` at all pairs of histories of this length. -/
private theorem exists_fits_of_ranking (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t')
    (ne : (t, a) ≠ (t', a')) (le : t ≤ t') (on : ∀ g ∈ W, OnReplay s t a g)
    (on' : ∀ g ∈ W', OnReplay s t' a' g) {r : Fin T} (lt : t < r)
    {e e' : List V → ℝ → V} (he : AnswersFrom (replayRows K s t a) e)
    (he' : AnswersFrom (replayRows K s t' a') e')
    (step : ∀ g ∈ W, ∀ g' ∈ W', g.length = r → g'.length = r →
      v (T - r) g g' = ∑ b, ∑ b', sharedNoiseTable uniformRank (e g) (e' g') b b' *
        v (T - (r + 1)) (g ++ [b]) (g' ++ [b'])) : ∃ C D, Fits K s t a t' a' W W' v r C D := by
  classical
  have hr := r.isLt
  have lt' : t.val < r.val := lt
  let d (g : List.Vector V r) (z : ℝ) : V := if g = runBefore s r then s r
    else if t' < r ∧ before [] s t' ++ [a'] <+: g.1 then e' g.1 z else e g.1 z
  have run (g : List.Vector V r) (h : g = runBefore s r) : d g = fun _ => s r := by
    funext z
    simp only [d, h, ite_true]
  have second (g : List.Vector V r) (late' : t' < r) (hg : before [] s t' ++ [a'] <+: g.1) :
      d g = e' g.1 := by
    have h : g ≠ runBefore s r := fun h =>
      ne_before_of_changed ha' hg r (congrArg Subtype.val h)
    funext z
    simp only [d, h, late', hg, and_self, ite_true, ite_false]
  have first (g : List.Vector V r) (h : g ≠ runBefore s r)
      (hg : ¬ (t' < r ∧ before [] s t' ++ [a'] <+: g.1)) : d g = e g.1 := by
    funext z
    simp only [d, h, hg, ite_false]
  have fibres (g : List.Vector V r) : MeasurableFibres (d g) := by
    by_cases h : g = runBefore s r
    · rw [run g h]
      exact fun b => MeasurableSet.const _
    · by_cases hg : t' < r ∧ before [] s t' ++ [a'] <+: g.1
      · rw [second g hg.1 hg.2]
        exact (he' _).1
      · rw [first g h hg]
        exact (he _).1
  let C (g : List.Vector V r) (b : V) : ℝ := uniformRank.real {z | d g z = b}
  obtain ⟨D, hD, pair⟩ := exists_table_of_answers uniformRank fibres (p := C) fun g b => rfl
  refine ⟨C, D, ?_, fun g => ?_, hD, fun _ g g' hg hg' => ?_⟩
  · funext b
    simp only [C, run _ rfl]
    by_cases h : s r = b
    · subst h
      simp
    · simp [h, Ne.symm h]
  · by_cases h : g = runBefore s r
    · have eq : C g = Pi.single (s r) 1 := by
        funext b
        simp only [C, run g h]
        by_cases hb : s r = b
        · subst hb
          simp
        · simp [hb, Ne.symm hb]
      rw [eq, h]
      exact single_mem_rowEnvelope (hK _).nonneg (pos r)
    · by_cases hg : t' < r ∧ before [] s t' ++ [a'] <+: g.1
      · obtain ⟨-, p, hp, law⟩ := he' g.1
        have after : t'.val < g.1.length := by rw [g.2]; exact hg.1
        rw [replayRows_after after r g.2] at hp
        have eq : C g = p := by
          funext b
          simp only [C, second g hg.1 hg.2]
          exact law b
        rwa [eq]
      · obtain ⟨-, p, hp, law⟩ := he g.1
        rw [replayRows_after (by rw [g.2]; exact lt') r g.2] at hp
        have eq : C g = p := by
          funext b
          simp only [C, first g h hg]
          exact law b
        rwa [eq]
  · have changed := (on _ hg).changed_prefix (by rw [g.2]; exact lt')
    have mine : d g = e g.1 := first g
      (fun h => ne_before_of_changed ha changed r (congrArg Subtype.val h))
      fun h => not_changed_twice ha ne le changed h.2
    obtain ⟨-, q, hq, law⟩ := he' g'.1
    refine ⟨q, hq, sharedNoiseTable uniformRank (e g.1) (e' g'.1), ?_, step _ hg _ hg' g.2 g'.2,
      fun late' => ?_⟩
    · have own : IsCalibrated uniformRank (e g.1) (C g) := fun b => by simp only [C, mine]
      exact own.isCoupling law (he _).1 (he' _).1
    · have changed' := (on' _ hg').changed_prefix (by rw [g'.2]; exact late')
      rw [pair, mine, second g' late' changed']

/-- **The step after the change.** At step `t + 1` only one pair of histories occurs in the two
replays, so any joint law of its next tokens fits. -/
private theorem exists_fits_after (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (ha : a ≠ s t) (ha' : a' ≠ s t') (ne : (t, a) ≠ (t', a')) (le : t ≤ t')
    (on : ∀ g ∈ W, OnReplay s t a g) (on' : ∀ g ∈ W', OnReplay s t' a' g) {r : Fin T}
    (next : r.val = t.val + 1)
    (attained : ∀ n g g', ∃ p ∈ replayRows K s t a g, ∃ q ∈ replayRows K s t' a' g', ∃ J,
      IsCoupling p q J ∧ v (n + 1) g g' =
        ∑ b, ∑ b', J b b' * v n (g ++ [b]) (g' ++ [b'])) :
    ∃ C D, Fits K s t a t' a' W W' v r C D := by
  classical
  have hr := r.isLt
  let g₁ : List.Vector V r := ⟨before [] s t ++ [a], by simp [length_before_nil, next]⟩
  have only₁ (g : List.Vector V r) (hg : OnReplay s t a g.1) : g = g₁ := by
    have changed := hg.changed_prefix (by rw [g.2]; omega)
    exact Subtype.ext (changed.eq_of_length (by simp [length_before_nil, g.2, next])).symm
  have run₁ : g₁ ≠ runBefore s r := fun h =>
    ne_before_of_changed ha (List.prefix_refl _) r (congrArg Subtype.val h)
  -- the only history of the second replay
  obtain ⟨g₂, only₂, off, own⟩ : ∃ g₂ : List.Vector V r,
      (∀ g', OnReplay s t' a' g'.1 → g' = g₂) ∧ g₁ ≠ g₂ ∧ (t' < r → g₂ ≠ runBefore s r) := by
    by_cases late' : t' < r
    · have late'' : t'.val < r.val := late'
      have le' : t.val ≤ t'.val := le
      obtain rfl : t = t' := Fin.ext (by omega)
      refine ⟨⟨before [] s t ++ [a'], by simp [length_before_nil, next]⟩, fun g' hg' => ?_,
        fun h => ?_, fun _ h => ?_⟩
      · have changed := hg'.changed_prefix (by rw [g'.2]; omega)
        exact Subtype.ext (changed.eq_of_length (by simp [length_before_nil, g'.2, next])).symm
      · have eq := congrArg Subtype.val h
        exact ne (by simpa [g₁] using eq)
      · exact ne_before_of_changed ha' (List.prefix_refl _) r (congrArg Subtype.val h)
    · exact ⟨runBefore s r, fun g' hg' =>
        Subtype.ext (hg'.eq_before r g'.2 (not_lt.mp late')), run₁, fun h => absurd h late'⟩
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := attained (T - (r + 1)) g₁.1 g₂.1
  rw [replayRows_after (by rw [g₁.2]; omega) r g₁.2] at hp
  let C (g : List.Vector V r) : V → ℝ := if g = runBefore s r then Pi.single (s r) 1
    else if g = g₁ then p else if g = g₂ then q else K g.1
  have rows (g : List.Vector V r) : C g ∈ rowEnvelope (K g.1) (K (before [] s r) (s r)) := by
    by_cases h : g = runBefore s r
    · simp only [C, h, ite_true]
      exact single_mem_rowEnvelope (hK _).nonneg (pos r)
    · by_cases h₁ : g = g₁
      · simp only [C, h₁, run₁, ite_true, ite_false]
        exact hp
      · by_cases h₂ : g = g₂
        · simp only [C, h, h₁, ite_false, ite_eq_left h₂]
          have late' : t'.val < g₂.1.length := by
            rw [g₂.2]
            by_contra early
            refine h (h₂.trans ?_)
            exact (only₂ (runBefore s r) (.inl (before_prefix_before s (by omega)))).symm
          rw [replayRows_after late' r g₂.2] at hq
          rwa [h₂]
        · simp only [C, h, h₁, h₂, ite_false]
          exact nominal_mem_envelope _ (hK _) (pos r) ((hK _).le_one _)
  have value₁ : C g₁ = p := by simp only [C, run₁, ite_true, ite_false]
  have value₂ (late' : t' < r) : C g₂ = q := by
    simp only [C, own late', off.symm, ite_true, ite_false]
  obtain ⟨D, hD, pair⟩ := complete_star C (fun g => isProbVec_of_mem (rows g)) g₁
    (if t' < r then {g₂} else ∅) (by split <;> simp [off]) (fun _ => J) fun g hg => by
      split at hg
      · rename_i late'
        rw [Finset.mem_singleton.mp hg, value₁, value₂ late']
        exact hJ
      · simp at hg
  refine ⟨C, D, by simp [C], rows, hD, fun _ g g' hg hg' => ?_⟩
  rw [only₁ g (on _ hg), only₂ g' (on' _ hg'), value₁]
  refine ⟨q, hq, J, hJ, ?_, fun late' => (pair g₂ (by simp [late'])).symm⟩
  rw [show T - r = T - (r + 1) + 1 by omega]
  exact eq

end OneStep

/-! ### One sampler for each end -/

section Ends

variable [Fintype V] [DecidableEq V] {K : TokenKernel V} {t t' : Fin T} {a a' : V}
  {W W' : Set (List V)} {v : ℕ → List V → List V → ℝ}

/-- **A sampler that attains one end, any number of steps.** Let `v n` be one end of the recursion
for the two replays with `n` tokens left. The set `W` contains the empty history and consists of
histories of the first replay, and it contains every history that an allowed next token gives.
Let `W'` be such a set for the second replay. Suppose that at every pair of histories some allowed
joint law of the next tokens attains `v`, and that, from the second step after step `t` on, ranked
answers attain it at all pairs in `W` and `W'` at once. Then some sampler gives the question the
mean `v T [] []`. -/
theorem exists_sampler_of_ranked_steps (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t')
    (ne : (t, a) ≠ (t', a')) (le : t ≤ t') (start : [] ∈ W) (start' : [] ∈ W')
    (on : ∀ g ∈ W, OnReplay s t a g) (on' : ∀ g ∈ W', OnReplay s t' a' g)
    (closed : ∀ g ∈ W, ∀ p ∈ replayRows K s t a g, ∀ b, p b ≠ 0 → g ++ [b] ∈ W)
    (closed' : ∀ g ∈ W', ∀ p ∈ replayRows K s t' a' g, ∀ b, p b ≠ 0 → g ++ [b] ∈ W')
    (attained : ∀ n g g', ∃ p ∈ replayRows K s t a g, ∃ q ∈ replayRows K s t' a' g', ∃ J,
      IsCoupling p q J ∧ v (n + 1) g g' = ∑ b, ∑ b', J b b' * v n (g ++ [b]) (g' ++ [b']))
    (ranked : ∃ e e' : List V → ℝ → V, AnswersFrom (replayRows K s t a) e ∧
      AnswersFrom (replayRows K s t' a') e' ∧ ∀ n, ∀ g ∈ W, ∀ g' ∈ W', t.val + 2 ≤ g.length →
        g.length + (n + 1) = T → g'.length + (n + 1) = T → v (n + 1) g g' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e g) (e' g') b b' *
            v n (g ++ [b]) (g' ++ [b'])) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ pairBlame μ f (v 0) s t a t' a' = v T [] [] := by
  obtain ⟨e, e', he, he', step⟩ := ranked
  have fits (r : Fin T) : ∃ C D, Fits K s t a t' a' W W' v r C D := by
    have hr := r.isLt
    rcases le_or_gt r t with early | late
    · exact exists_fits_until hK pos early
    · have late' : t.val < r.val := late
      by_cases next : r.val = t.val + 1
      · exact exists_fits_after hK pos ha ha' ne le on on' next attained
      · refine exists_fits_of_ranking hK pos ha ha' ne le on on' late he he'
          fun g hg g' hg' l l' => ?_
        rw [show T - r = T - (r + 1) + 1 by omega]
        exact step _ g hg g' hg' (by omega) (by omega) (by omega)
  choose C D fit using fits
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ := exists_sampler_of_posterior_tables hK pos
    (fun r => (fit r).center) (fun r => (fit r).rows) fun r => (fit r).table
  refine ⟨U, _, μ, f, prob, sampler, ?_⟩
  have later {t : Fin T} {a : V} {g : List V} (lt : t.val < g.length) :
      replayed f s t a g = f g := by
    funext z
    simp only [replayed, dite_eq_right lt.not_gt, ite_eq_right lt.ne']
  -- given the run, the pair of next tokens attains `v` at every pair of histories that occurs
  have best (r : Fin T) (g g' : List.Vector V r) (hg : g.1 ∈ W) (hg' : g'.1 ∈ W') :
      v (T - r) g.1 g'.1 =
        ∑ b, ∑ b', posteriorPair μ f s (replayed f s t a) (replayed f s t' a') g.1 g'.1 b b' *
          v (T - (r + 1)) (g.1 ++ [b]) (g'.1 ++ [b']) := by
    have hr := r.isLt
    have coupled := isCoupling_posteriorPair μ f s
      (measurableFibres_replayed sampler.fibres s t a g.1)
      (measurableFibres_replayed sampler.fibres s t' a' g'.1) (g.2.trans g'.2.symm)
    have rows' := posteriorKernel_mem_replayRows hK sampler pos t' a'
      (h := g'.1) (by rw [g'.2]; exact hr)
    rcases le_or_gt r t with early | late
    · have early' : r.val ≤ t.val := early
      have le' : t.val ≤ t'.val := le
      have rows := posteriorKernel_mem_replayRows hK sampler pos t a
        (h := g.1) (by rw [g.2]; exact hr)
      obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := attained (T - (r + 1)) g.1 g'.1
      obtain ⟨y, hy⟩ := replayRows_until (K := K) (s := s) (t := t) (a := a) (g := g.1)
        (by rw [g.2]; exact early')
      obtain ⟨y', hy'⟩ := replayRows_until (K := K) (s := s) (t := t') (a := a') (g := g'.1)
        (by rw [g'.2]; omega)
      rw [hy, mem_singleton_iff] at rows hp
      rw [hy', mem_singleton_iff] at rows' hq
      rw [rows, rows'] at coupled
      rw [hp, hq] at hJ
      rw [coupling_point_unique coupled hJ, show T - r = T - (r + 1) + 1 by omega]
      exact eq
    · have late' : t.val < r.val := late
      obtain ⟨q, hq, J, hJ, eq, table⟩ := (fit r).attains late g g' hg hg'
      rw [eq]
      by_cases both : t' < r
      · have same : posteriorPair μ f s (replayed f s t a) (replayed f s t' a') g.1 g'.1 = J := by
          rw [table both, ← law r g g', posteriorPair, later (by rw [g.2]; exact late'),
            later (by rw [g'.2]; exact both), g.2]
        rw [same]
      · have before' : r.val ≤ t'.val := not_lt.mp both
        obtain ⟨y', hy'⟩ := replayRows_until (K := K) (s := s) (t := t') (a := a') (g := g'.1)
          (by rw [g'.2]; exact before')
        rw [hy', mem_singleton_iff] at rows' hq
        have own : posteriorKernel μ f s (replayed f s t a) g.1 = C r g := by
          have _ : IsFiniteMeasure (noiseGiven μ f s r) := inferInstance
          funext b
          have left := (isCoupling_sharedNoiseTable (μ := noiseGiven μ f s r)
            (sampler.fibres g.1) (sampler.fibres g.1)).row b
          rw [law r g g, (pair_coupled (fit r).table g g).row b] at left
          rw [left, posteriorKernel, later (by rw [g.2]; exact late'), g.2]
        rw [own, rows'] at coupled
        rw [hq] at hJ
        rw [coupling_point_unique coupled hJ]
  have run : ∀ n g g', g.length + n = T → g'.length + n = T → g ∈ W → g' ∈ W' →
      ∑ x, ∑ y, coupledTrace
        (posteriorPair μ f s (replayed f s t a) (replayed f s t' a')) g g' n x y *
          v 0 (g ++ List.ofFn x) (g' ++ List.ofFn y) = v n g g' := by
    intro n
    induction n with
    | zero => intro g g' _ _ _ _; simp
    | succ n ih =>
      intro g g' len len' hg hg'
      have hr : g.length < T := by omega
      have eq := best ⟨g.length, hr⟩ ⟨g, rfl⟩ ⟨g', by simp; omega⟩ hg hg'
      rw [show T - g.length = n + 1 by omega, show T - (g.length + 1) = n by omega] at eq
      rw [coupledTrace_mean_succ, eq]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases zero : posteriorPair μ f s (replayed f s t a) (replayed f s t' a') g g' b b' = 0
      · rw [zero, zero_mul, zero_mul]
      · have coupled := isCoupling_posteriorPair μ f s
          (measurableFibres_replayed sampler.fibres s t a g)
          (measurableFibres_replayed sampler.fibres s t' a' g') (show g.length = g'.length by omega)
        rw [ih _ _ (by simp; omega) (by simp; omega)
          (closed g hg _ (posteriorKernel_mem_replayRows hK sampler pos t a hr) b
            fun h => zero (coupled.eq_zero_of_left_eq_zero h b'))
          (closed' g' hg' _ (posteriorKernel_mem_replayRows hK sampler pos t' a' (by omega)) b'
            fun h => zero (coupled.eq_zero_of_right_eq_zero h b))]
  rw [pairBlame_eq_sum μ sampler.fibres]
  simpa only [List.nil_append] using run T [] [] (by simp) (by simp) start start'

/-- The rows of a replay have best laws. -/
theorem hasBestLaws_replayRows (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (t : Fin T) (a : V) (g : List V) : HasBestLaws (replayRows K s t a g) := by
  have point (b : V) : IsProbVec (Pi.single b 1 : V → ℝ) :=
    isProbVec_of_mem_replayRows (K := fun _ => Pi.single b 1) (s := fun _ : Fin 1 => b) (t := 0)
      (a := b) (h := []) (by simp [replayRows])
  rw [replayRows]
  split
  · exact hasBestLaws_singleton (point _)
  · split
    · exact hasBestLaws_singleton (point _)
    · rw [taken]
      split
      · exact hasBestLaws_rowEnvelope (hK g) (pos _) ((hK _).le_one _)
      · exact hasBestLaws_rowEnvelope (hK g) one_pos le_rfl

end Ends

/-- **Two changes in one run, at most three later steps.** Fix a row-stochastic kernel, a run of
positive probability and an outcome with values `0` and `1`. Take two different changes, each to a
token that the run does not have, the first at step `t` and the second at the same step or later.
The question is that the first replay fails and the second succeeds. If at most three steps follow
step `t`, every number between `pairLow` and `pairHigh` is the chance of this, given the run, under
some sampler with this kernel. -/
theorem twoChangesRangeAttained : TwoChangesRangeAttained.{u} := by
  intro V _ _ K hK g hg T s pos t t' a a' ha ha' ne le short r hr
  have rows := hasBestLaws_replayRows hK pos t a
  have rows' := hasBestLaws_replayRows hK pos t' a'
  obtain ⟨e, e', he, he', step⟩ := exists_ranking_pairLow rows rows' hg T
  obtain ⟨U₀, _, μ₀, f₀, _, sampler₀, low⟩ := exists_sampler_of_ranked_steps hK pos ha ha' ne le
    (W := {g | OnReplay s t a g}) (W' := {g | OnReplay s t' a' g})
    (v := pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g))
    (.inl List.nil_prefix) (.inl List.nil_prefix) (fun _ hg => hg) (fun _ hg => hg)
    (fun _ hg _ hp _ hb => hg.next hp hb) (fun _ hg _ hp _ hb => hg.next hp hb)
    (fun n g₁ g₂ => exists_coupling_pairLow (isCompact_replayRows K s t a g₁)
      (isCompact_replayRows K s t' a' g₂) (replayRows_nonempty hK pos t a g₁)
      (replayRows_nonempty hK pos t' a' g₂) (rows g₁).prob (rows' g₂).prob _ n)
    ⟨e, e', he, he', fun n g₁ _ g₂ _ late l l' => step n (by omega) g₁ g₂ l l'⟩
  obtain ⟨d, d', hd, hd', step'⟩ := exists_ranking_pairHigh rows rows' hg T
  obtain ⟨U₁, _, μ₁, f₁, _, sampler₁, high⟩ := exists_sampler_of_ranked_steps hK pos ha ha' ne le
    (W := {g | OnReplay s t a g}) (W' := {g | OnReplay s t' a' g})
    (v := pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g))
    (.inl List.nil_prefix) (.inl List.nil_prefix) (fun _ hg => hg) (fun _ hg => hg)
    (fun _ hg _ hp _ hb => hg.next hp hb) (fun _ hg _ hp _ hb => hg.next hp hb)
    (fun n g₁ g₂ => exists_coupling_pairHigh (isCompact_replayRows K s t a g₁)
      (isCompact_replayRows K s t' a' g₂) (replayRows_nonempty hK pos t a g₁)
      (replayRows_nonempty hK pos t' a' g₂) (rows g₁).prob (rows' g₂).prob _ n)
    ⟨d, d', hd, hd', fun n g₁ _ g₂ _ late l l' => step' n (by omega) g₁ g₂ l l'⟩
  exact exists_sampler_between_replays sampler₀ sampler₁ (rescues g) t a t' a' (by
    rwa [show pairBlame μ₀ f₀ (rescues g) s t a t' a' = _ from low,
      show pairBlame μ₁ f₁ (rescues g) s t a t' a' = _ from high])

end WhichStep.Replay
