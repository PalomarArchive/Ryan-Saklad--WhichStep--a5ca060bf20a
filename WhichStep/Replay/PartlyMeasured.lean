module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.RevivalStatement

/-! # The blame of a run that is brought back in part

Rare tokens are expensive to bring back. Suppose that the draws of some steps have been measured, so
that the joint laws of the answers to one noise are known at the steps in a set `M`, and that the
other steps stay unknown. The backward pass then uses the measured law of the answer at the steps in
`M`, and any part of the law of the kernel of mass `α r` at every other step `r`.

* `partlyMeasuredRange`: the two ends of this pass are the exact range of the blame. The sampler
  that attains a number has the measured laws at the steps in `M` and freely chosen rows at the
  others.
* `partlyMeasuredRange_of_recorded`: the same range, if one knows only what the answers after the
  change are when the noise gives the run its token.
* `partlyMeasuredError`: with plain reruns at the steps that are not measured, the error is at most
  one minus the product of their probabilities `α r`. So the steps with likely tokens can be left
  out.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsProbVec IsRowStochastic eventMass_def)
open Basic.Sampling (IsCalibrated MeasurableFibres measureReal_mem_eq_eventMass sharedNoiseTable)
open Basic.Sequence (TokenKernel before)
open Basic.Compatibility (pairMass star_posterior_iff tablePolytope)

universe u v w

/-! ### The law of the answers of one step -/

/-- What one noise shows at step `r`, written from the table of its answers. -/
private def spread {V : Type u} (r : ℕ) (w : List.Vector V r → V) : List V → Option V := fun h =>
  if hr : h.length = r then some (w ⟨h, hr⟩) else none

private theorem answersAt_eq_spread {V : Type u} {U : Type v} (f : List V → U → V) (r : ℕ) (z : U) :
    answersAt f r z = spread r fun h => f h.1 z := by
  funext h
  by_cases hr : h.length = r <;> simp [answersAt, spread, hr]

variable {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {M : Finset ℕ}

/-- The table of the answers of one step has a law with the rows of the kernel. -/
private theorem exists_table_law [DecidableEq V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f) (r : Fin T) :
    ∃ m ∈ tablePolytope fun h : List.Vector V r => K h.1,
      ∀ (P : (List.Vector V r → V) → Prop) [DecidablePred P],
        μ.real {z | P fun h => f h.1 z} = ∑ w, if P w then m w else 0 := by
  let table (z : U) : List.Vector V r → V := fun h => f h.1 z
  have fibres : MeasurableFibres table := fun w => by
    have eq : {z | table z = w} = ⋂ h, {z | f h.1 z = w h} := by
      ext z
      simp [table, funext_iff]
    rw [eq]
    exact MeasurableSet.iInter fun h => hf.fibres h.1 (w h)
  have law (P : (List.Vector V r → V) → Prop) [DecidablePred P] :
      μ.real {z | P fun h => f h.1 z} = ∑ w, if P w then μ.real {z | table z = w} else 0 := by
    have key := measureReal_mem_eq_eventMass μ fibres {w | P w}
    rw [eventMass_def] at key
    exact key
  have prob : IsProbVec fun w => μ.real {z | table z = w} :=
    IsCalibrated.isProbVec fibres fun _ => rfl
  exact ⟨_, ⟨prob.nonneg, prob.sum_eq_one, fun h a => (law fun w => w h = a).symm.trans
    (hf.law h.1 (by rw [h.2]; exact r.2) a)⟩, law⟩

/-! ### The measured rows -/

section Measured

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} {f : List V → U → V}

omit [Fintype V] in
/-- At a measured step the row is the law of the answer, given the token of the run. -/
theorem measuredKernel_of_mem (hf : IsSampler K T μ f) {h : List V} (hh : h.length < T)
    (hM : h.length ∈ M) : measuredKernel K μ f s M h = posteriorKernel μ f s f h := by
  funext b
  rw [posteriorKernel_eq_div hf s f hh, measuredKernel, dite_eq_left ⟨hM, hh⟩, taken,
    dite_eq_left hh]
  rfl

omit [Fintype V] in
/-- At the other steps the row is the row of the kernel. -/
theorem measuredKernel_of_notMem {h : List V} (hM : ¬ (h.length ∈ M ∧ h.length < T)) :
    measuredKernel K μ f s M h = K h := by
  funext b
  rw [measuredKernel, dite_eq_right hM]

variable [IsProbabilityMeasure μ]

/-- The measured rows are laws. -/
theorem isRowStochastic_measuredKernel (hK : IsRowStochastic K) (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) : IsRowStochastic (measuredKernel K μ f s M) := by
  intro h
  by_cases hM : h.length ∈ M ∧ h.length < T
  · rw [measuredKernel_of_mem hf hM.2 hM.1]
    have row := posteriorKernel_mem_rowEnvelope hK hf pos hM.2
    exact ⟨fun b => (row.1 b).1, row.2⟩
  · rw [measuredKernel_of_notMem hM]
    exact hK h

end Measured

omit [Fintype V] in
/-- If the run has positive probability, the backward pass may draw from a part of positive mass at
every step. -/
theorem openMass_pos (pos : ∀ r, 0 < K (before [] s r) (s r)) (r : ℕ) : 0 < openMass K s M r := by
  unfold openMass
  split_ifs
  · exact one_pos
  · exact taken_pos pos r

/-- The part from which the backward pass may draw has mass at most one. -/
theorem openMass_le_one (hK : IsRowStochastic K) (r : ℕ) : openMass K s M r ≤ 1 := by
  unfold openMass
  split_ifs
  · exact le_rfl
  · exact taken_le_one hK s r

/-- A law that is a part of mass one of another law is that law. -/
private theorem eq_of_mem_rowEnvelope_one {q c : V → ℝ} (hq : IsProbVec q)
    (hc : c ∈ rowEnvelope q 1) : c = q := by
  have le (b : V) : c b ≤ q b := by simpa using (hc.1 b).2
  exact funext fun b => (Finset.sum_eq_sum_iff_of_le fun b _ => le b).mp
    (hc.2.trans hq.sum_eq_one.symm) b (Finset.mem_univ b)

section Rows

variable {U₀ : Type v} [MeasurableSpace U₀] {μ₀ : Measure U₀} [IsProbabilityMeasure μ₀]
  {f₀ : List V → U₀ → V} {U : Type w} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

omit [Fintype V] [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ] in
/-- Equal laws of the pairs of answers give equal rows, given the token of the run. -/
private theorem posteriorKernel_congr (hf₀ : IsSampler K T μ₀ f₀) (hf : IsSampler K T μ f)
    {h : List V} (hh : h.length < T)
    (same : ∀ b, μ.real {z | f (before [] s ⟨h.length, hh⟩) z = s ⟨h.length, hh⟩ ∧ f h z = b} =
      μ₀.real {z | f₀ (before [] s ⟨h.length, hh⟩) z = s ⟨h.length, hh⟩ ∧ f₀ h z = b}) :
    posteriorKernel μ f s f h = posteriorKernel μ₀ f₀ s f₀ h := by
  funext b
  rw [posteriorKernel_eq_div hf s f hh, posteriorKernel_eq_div hf₀ s f₀ hh]
  exact congrArg (· / _) (same b)

/-- Every sampler that agrees with the measured rows has rows that the backward pass allows. -/
private theorem posteriorKernel_mem_measured (hK : IsRowStochastic K)
    (hf₀ : IsSampler K T μ₀ f₀) (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {h : List V} (hh : h.length < T)
    (same : h.length ∈ M → posteriorKernel μ f s f h = posteriorKernel μ₀ f₀ s f₀ h) :
    posteriorKernel μ f s f h ∈
      rowEnvelope (measuredKernel K μ₀ f₀ s M h) (openMass K s M h.length) := by
  by_cases hM : h.length ∈ M
  · have prob := isRowStochastic_measuredKernel (M := M) hK hf₀ pos h
    rw [same hM, ← measuredKernel_of_mem hf₀ hh hM]
    exact nominal_mem_envelope _ prob (openMass_pos pos _) (openMass_le_one hK _)
  · rw [measuredKernel_of_notMem fun both => hM both.1, openMass, ite_eq_right hM]
    exact posteriorKernel_mem_rowEnvelope hK hf pos hh

/-- The blame of a sampler that agrees with the measured rows lies between the two ends. -/
private theorem blame_mem_measured (hK : IsRowStochastic K) (hf₀ : IsSampler K T μ₀ f₀)
    (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) (t : Fin T)
    (a : V) (same : ∀ h : List V, h.length ∈ M → h.length < T → before [] s t ++ [a] <+: h →
      posteriorKernel μ f s f h = posteriorKernel μ₀ f₀ s f₀ h) :
    blame μ f g s t a ∈
      Icc (worst (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
          (before [] s t ++ [a]))
        (best (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
          (before [] s t ++ [a])) := by
  rw [blame_eq_value hf pos]
  refine value_mem_Icc g _ _ fun h hp hl => ?_
  have hh : h.length < T := by
    have := t.isLt
    simp only [List.length_append, List.length_singleton, length_before_nil] at hl
    omega
  exact posteriorKernel_mem_measured hK hf₀ hf pos hh fun hM => same h hM hh hp

/-- **A sampler with measured steps and free steps.** Take the laws of the answers of the sampler
`f₀` at the steps in `M`. At the other steps choose for every history a law that is at most the law
of the kernel divided by the probability that the run gave to its token. Some sampler has all of
them at once. -/
theorem exists_sampler_of_measured [DecidableEq V] (hK : IsRowStochastic K)
    (hf₀ : IsSampler K T μ₀ f₀) (pos : ∀ r, 0 < K (before [] s r) (s r)) (M : Finset ℕ)
    {c : TokenKernel V}
    (rows : ∀ h : List V, h.length < T → h.length ∉ M →
      c h ∈ rowEnvelope (K h) (taken K s h.length)) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        (∀ r : Fin T, r.val ∈ M → ∀ P : (List V → Option V) → Prop,
          μ.real {z | P (answersAt f r z)} = μ₀.real {z | P (answersAt f₀ r z)}) ∧
        ∀ h : List V, h.length < T → h.length ∉ M → ¬ h <+: List.ofFn s →
          posteriorKernel μ f s f h = c h := by
  let center (r : Fin T) : List.Vector V r := ⟨before [] s r, length_before_nil s r⟩
  have pick (r : Fin T) : ∃ m ∈ tablePolytope fun h : List.Vector V r => K h.1,
      (r.val ∈ M → ∀ (P : (List.Vector V r → V) → Prop) [DecidablePred P],
        μ₀.real {z | P fun h => f₀ h.1 z} = ∑ w, if P w then m w else 0) ∧
      (r.val ∉ M → ∀ j ∈ Finset.univ.erase (center r), ∀ b,
        pairMass m (center r) j (s r) b / K (center r).1 (s r) = c j.1 b) := by
    by_cases hM : r.val ∈ M
    · obtain ⟨m, hm, law⟩ := exists_table_law hf₀ r
      exact ⟨m, hm, fun _ => law, fun no => absurd hM no⟩
    · obtain ⟨m, hm, hit⟩ := (star_posterior_iff (fun h : List.Vector V r => K h.1)
        (fun h => hK h.1) (center r) _ (Finset.notMem_erase _ _) (s r) (pos r)
          fun h => c h.1).mpr fun j _ => by
            have row := rows j.1 (by rw [j.2]; exact r.2) (by rwa [j.2])
            rw [j.2, taken, dite_eq_left r.2] at row
            exact row
      exact ⟨m, hm, fun yes => absurd yes hM, fun _ => hit⟩
  choose m table measured hit using pick
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ := exists_sampler_of_tables hK T m table
  refine ⟨U, _, μ, f, prob, sampler, fun r hM P => ?_, fun h hh hM run => funext fun b => ?_⟩
  · classical
    simp only [answersAt_eq_spread]
    exact (law r fun w => P (spread r w)).trans (measured r hM fun w => P (spread r w)).symm
  · have other : (⟨h, rfl⟩ : List.Vector V h.length) ≠ center ⟨h.length, hh⟩ := fun eq => by
      have same : h = (List.ofFn s).take h.length := congrArg Subtype.val eq
      exact run (List.prefix_iff_eq_take.mpr same)
    have pair : sharedNoiseTable μ (f (before [] s ⟨h.length, hh⟩)) (f h) (s ⟨h.length, hh⟩) b =
        pairMass (m ⟨h.length, hh⟩) (center ⟨h.length, hh⟩) ⟨h, rfl⟩ (s ⟨h.length, hh⟩) b := by
      refine Eq.trans ?_ (law ⟨h.length, hh⟩ fun w =>
        (w (center ⟨h.length, hh⟩), w ⟨h, rfl⟩) = (s ⟨h.length, hh⟩, b))
      simp only [sharedNoiseTable, Prod.mk.injEq]
      rfl
    rw [posteriorKernel_eq_div sampler s f hh, pair]
    exact hit _ hM ⟨h, rfl⟩ (Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩) b

end Rows

/-- **Only the noises that fit the record matter.** Suppose that for the steps `r` in `M` one knows
the laws `c b h = P (f h z = b | f (s before r) z = s r)` of the answers to the histories `h` after
the change, given that the same noise gives the run its token (`posteriorKernel`), and that
otherwise only the kernel is known. The blame can be every number between the two ends of the
backward pass that uses `c` at the steps in `M`, and no other. The sampler that attains a number
agrees with the measured one on everything that the noises of the steps in `M` can show. This is
stronger than `partlyMeasuredRange`, which asks for the joint laws of the pairs of answers, also for
noises that do not fit the record. -/
theorem partlyMeasuredRange_of_recorded [DecidableEq V] {U₀ : Type v} [MeasurableSpace U₀]
    {μ₀ : Measure U₀} [IsProbabilityMeasure μ₀] {f₀ : List V → U₀ → V} (hK : IsRowStochastic K)
    (hf₀ : IsSampler K T μ₀ f₀) (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ)
    (M : Finset ℕ) (t : Fin T) {a : V} (ha : a ≠ s t) :
    (∀ {U : Type w} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f →
      (∀ h : List V, h.length ∈ M → h.length < T → before [] s t ++ [a] <+: h →
        posteriorKernel μ f s f h = posteriorKernel μ₀ f₀ s f₀ h) →
      blame μ f g s t a ∈
        Icc (worst (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
            (before [] s t ++ [a]))
          (best (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
            (before [] s t ++ [a]))) ∧
    ∀ v ∈ Icc (worst (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
            (before [] s t ++ [a]))
          (best (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
            (before [] s t ++ [a])),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        (∀ r : Fin T, r.val ∈ M → ∀ P : (List V → Option V) → Prop,
          μ.real {z | P (answersAt f r z)} = μ₀.real {z | P (answersAt f₀ r z)}) ∧
        blame μ f g s t a = v := by
  refine ⟨fun {U} _ {μ} _ {f} hf same => blame_mem_measured hK hf₀ hf pos g t a same,
    fun v hv => ?_⟩
  have hK' := isRowStochastic_measuredKernel (M := M) hK hf₀ pos
  obtain ⟨c, rows, rfl⟩ :=
    exists_rows_of_mem_Icc hK' (openMass_pos pos) (openMass_le_one hK) g _ _ hv
  obtain ⟨U, _, μ, f, _, sampler, agree, hit⟩ := exists_sampler_of_measured hK hf₀ pos M (c := c)
    fun h _ hM => by
      have row := rows h
      rwa [measuredKernel_of_notMem fun both => hM both.1, openMass, ite_eq_right hM] at row
  refine ⟨U, _, μ, f, inferInstance, sampler, agree,
    blame_eq_value_of_rows sampler pos (fun h hh run => ?_) g ha⟩
  by_cases hM : h.length ∈ M
  · have row := rows h
    rw [openMass, ite_eq_left hM] at row
    rw [eq_of_mem_rowEnvelope_one (hK' h) row, measuredKernel_of_mem hf₀ hh hM]
    refine posteriorKernel_congr hf₀ sampler hh fun b => ?_
    have len := length_before_nil s ⟨h.length, hh⟩
    have both := agree ⟨h.length, hh⟩ hM fun l =>
      l (before [] s ⟨h.length, hh⟩) = some (s ⟨h.length, hh⟩) ∧ l h = some b
    simpa [answersAt, len] using both
  · exact hit h hh hM run

/-- **The range that is left.** -/
theorem partlyMeasuredRange : PartlyMeasuredRange.{u, v, w} := by
  intro V _ _ K hK g T s pos U₀ _ μ₀ _ f₀ hf₀ M t a ha
  obtain ⟨no_other, every⟩ := partlyMeasuredRange_of_recorded.{u, v, w} hK hf₀ pos g M t ha
  exact ⟨fun {U} _ {μ} _ {f} hf same => no_other hf fun h hM hh hp =>
    posteriorKernel_congr hf₀ hf hh fun b => same ⟨h.length, hh⟩ hM h rfl hp _ b, every⟩

/-- **What a step that is not brought back costs.** -/
theorem partlyMeasuredError : PartlyMeasuredError.{u, v} := by
  intro V _ _ K hK g hg T s pos U _ μ _ f hf M t a _
  have hK' := isRowStochastic_measuredKernel (M := M) hK hf pos
  have p0 := openMass_pos (M := M) pos
  have p1 := openMass_le_one (s := s) (M := M) hK
  obtain ⟨low, high⟩ := blame_mem_measured (M := M) hK hf hf pos g t a fun _ _ _ _ => rfl
  have above := prod_mul_best_le_value hK' p0 p1 (fun h => (hg h).1) (T - (t + 1))
    (before [] s t ++ [a])
  have below := prod_mul_one_sub_worst_le hK' p0 p1 (fun h => (hg h).2) (T - (t + 1))
    (before [] s t ++ [a])
  have nonneg := (le_worst hK' p0 p1 (fun h => (hg h).1) (T - (t + 1))
    (before [] s t ++ [a])).trans low
  have le_one := high.trans (best_le hK' p0 p1 (fun h => (hg h).2) (T - (t + 1))
    (before [] s t ++ [a]))
  have len : (before [] s t ++ [a]).length = t + 1 := by simp [length_before_nil]
  have mass : ∏ k ∈ Finset.range (T - (t + 1)), openMass K s M ((before [] s t ++ [a]).length + k) =
      ∏ r ∈ Finset.Ico (t.val + 1) T \ M, taken K s r := by
    rw [len, ← Finset.prod_Ico_eq_prod_range, Finset.sdiff_eq_filter, Finset.prod_filter]
    refine Finset.prod_congr rfl fun r _ => ?_
    by_cases hr : r ∈ M <;> simp [openMass, hr]
  rw [mass] at above below
  set Q := ∏ r ∈ Finset.Ico (t.val + 1) T \ M, taken K s r
  have Q0 : 0 ≤ Q := Finset.prod_nonneg fun r _ => (taken_pos pos r).le
  have Q1 : Q ≤ 1 := Finset.prod_le_one₀ (fun r _ => (taken_pos pos r).le) fun r _ =>
    taken_le_one hK s r
  have up := (mul_le_mul_of_nonneg_left high Q0).trans above
  have down := (mul_le_mul_of_nonneg_left (sub_le_sub_left low 1) Q0).trans below
  rw [abs_le]
  constructor <;> nlinarith

end WhichStep.Replay
