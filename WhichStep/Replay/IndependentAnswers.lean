module

public import WhichStep.Replay.BlameRangeAttained
public import WhichStep.Replay.OneRunRemarksStatement

/-! # Independent answers

A replay asks a step what it would have answered to another history. If the answers of a sampler
to different histories are independent, the run says nothing about this. Then the blame is the
expected outcome of plain reruns (`independentAnswersGiveReruns`). It is enough that every token of
the run is independent of each single answer (`blame_eq_rerunBlame_of_independent`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sampling (cumulative_start cumulative_step inverseCDF inverseCDF_eq_iff
  inverseCDF_isCalibrated inverseCDF_law inverseCDF_measurableFibres inverseCell sharedNoiseTable
  uniformRank uniformRank_real_Iio)
open Basic.Sequence (TokenKernel before)

universe u v

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V}
  {T : ℕ}

/-- If the answers are independent, two of them have the product table. -/
theorem HasIndependentAnswers.sharedNoiseTable_eq (ind : HasIndependentAnswers μ f T)
    {h h' : List V} (len : h.length < T) (same : h'.length = h.length) (ne : h ≠ h') (a b : V) :
    sharedNoiseTable μ (f h) (f h') a b = μ.real {z | f h z = a} * μ.real {z | f h' z = b} := by
  have pair := (ind h.length len).indepFun (i := ⟨h, rfl⟩) (j := ⟨h', same⟩)
    fun eq => ne (congrArg Subtype.val eq)
  have eq := pair.measure_inter_preimage_eq_mul {a} {b} trivial trivial
  exact (congrArg ENNReal.toReal eq).trans ENNReal.toReal_mul

section Blame

variable {K : TokenKernel V} {s : Fin T → V}

/-- At every step, the event that the run gets its token is independent of every single answer to
another history. Nothing is asked about several answers at once. -/
def TokensAreIndependent (μ : Measure U) (f : List V → U → V) (s : Fin T → V) : Prop :=
  ∀ (r : Fin T) (h : List V), h.length = r → h ≠ before [] s r → ∀ b,
    sharedNoiseTable μ (f (before [] s r)) (f h) (s r) b =
      μ.real {z | f (before [] s r) z = s r} * μ.real {z | f h z = b}

/-- If all answers are independent, then so are the tokens of a run and the other answers. -/
theorem HasIndependentAnswers.tokens (ind : HasIndependentAnswers μ f T) (s : Fin T → V) :
    TokensAreIndependent μ f s := fun r h hr ne b => by
  have len := length_before_nil s r
  exact ind.sharedNoiseTable_eq (by rw [len]; exact r.isLt) (by rw [len, hr]) ne.symm _ b

/-- **The run says nothing.** If the tokens of the run are independent of the answers to other
histories, then the answer to a history that is not a history of the run has the law of the kernel,
also given the run. -/
theorem posteriorKernel_eq_of_independent (hf : IsSampler K T μ f)
    (ind : TokensAreIndependent μ f s) (pos : ∀ r, 0 < K (before [] s r) (s r))
    {h : List V} (hh : h.length < T) (off : ¬ h <+: List.ofFn s) :
    posteriorKernel μ f s f h = K h := by
  funext b
  have ne : h ≠ before [] s ⟨h.length, hh⟩ := fun eq =>
    off (List.prefix_iff_eq_take.mpr eq)
  rw [posteriorKernel_eq_div hf s f hh, ind ⟨h.length, hh⟩ h rfl ne,
    hf.law _ (by rw [length_before_nil]; exact hh), hf.law h hh]
  exact mul_div_cancel_left₀ _ (pos ⟨h.length, hh⟩).ne'

/-- **Independence in pairs is enough.** If every token of the run is independent of every single
answer to another history of this step, then the blame of every step against every other token is
the expected outcome of plain reruns. -/
theorem blame_eq_rerunBlame_of_independent [Fintype V] [IsProbabilityMeasure μ]
    (hf : IsSampler K T μ f) (ind : TokensAreIndependent μ f s)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {t : Fin T} {a : V} (ha : a ≠ s t) :
    blame μ f g s t a = rerunBlame K g s t a :=
  blame_eq_value_of_rows hf pos
    (fun _ hh off => posteriorKernel_eq_of_independent hf ind pos hh off) g ha

end Blame

/-- **Independent answers.** If the answers of a sampler to different histories are independent,
then a run says nothing about the answers that a replay asks for. The blame of every step against
every other token is the expected outcome of plain reruns. -/
theorem independentAnswersGiveReruns : IndependentAnswersGiveReruns.{u, v} := by
  intro V _ K T U _ μ _ f hf ind g s pos t a ha
  exact blame_eq_rerunBlame_of_independent hf (ind.tokens s) pos g ha

/-- **Own noise for every history.** Take any sampler, and let every history read its own
independent copy of the noise. This is a sampler for the same kernel, and its answers to different
histories are independent. -/
theorem ownNoiseGivesIndependence : OwnNoiseGivesIndependence.{u, v} := by
  intro V _ K T U _ μ _ f hf
  have eval (h : List V) := measurePreserving_eval_infinitePi (fun _ : List V => μ) h
  refine ⟨⟨fun h a => (eval h).measurable (hf.fibres h a), fun h hh =>
    (hf.law h hh).comp_measurePreserving (eval h) (hf.fibres h)⟩, fun r _ => ?_⟩
  let _ : MeasurableSpace V := ⊤
  exact (ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : List V => μ) (X := f)
    fun h => (hf.fibres h).measurable).precomp
      (g := fun h : List.Vector V r => h.1) Subtype.val_injective

/-- **One number for all histories of a step.** The inverse CDF reads one uniform number at every
history of a step. It is a sampler for every kernel. If after two different histories of the same
length the first token of its list is neither certain nor impossible, then its answers to
different histories are not independent. -/
theorem sharedNumberDepends : SharedNumberDepends := by
  intro n K hK T
  refine ⟨⟨fun h => inverseCDF_measurableFibres _ (hK h).nonneg, fun h _ =>
    inverseCDF_isCalibrated (hK h)⟩, fun h h' hh same ne p p' ind => ?_⟩
  have first (h : List (Fin (n + 1))) (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) :
      inverseCDF (K h) z = 0 ↔ z < K h 0 := by
    have step := cumulative_step (K h) 0
    simp only [Fin.val_zero, cumulative_start, zero_add, sub_zero] at step
    simp [inverseCDF_eq_iff _ (hK h) hz, inverseCell, cumulative_start, step, hz.1]
  have joint : sharedNoiseTable uniformRank (inverseCDF (K h)) (inverseCDF (K h')) 0 0 =
      min (K h 0) (K h' 0) := by
    rw [← uniformRank_real_Iio (le_min p.1.le p'.1.le) ((min_le_left _ _).trans p.2.le)]
    refine measureReal_congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ico] with z hz
    exact (and_congr (first h z hz) (first h' z hz)).trans lt_min_iff.symm
  have eq := joint.symm.trans (ind.sharedNoiseTable_eq hh same ne 0 0)
  rw [inverseCDF_law _ (hK h), inverseCDF_law _ (hK h')] at eq
  have less : K h 0 * K h' 0 < min (K h 0) (K h' 0) :=
    lt_min (mul_lt_of_lt_one_right p.1 p'.2) (mul_lt_of_lt_one_left p'.1 p.2)
  exact less.ne' eq

end WhichStep.Replay
