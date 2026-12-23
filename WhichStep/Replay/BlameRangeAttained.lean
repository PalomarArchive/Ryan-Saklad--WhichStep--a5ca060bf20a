module

public import WhichStep.Replay.BlameRange

/-! # One sampler that attains every blame

The laws that the later tokens of a replay can have are free. Choose for every history that is not
a history of the run any law that is at most the law of the kernel divided by the probability that
the run gave to its token at this step. One sampler has all these laws at once
(`exists_sampler_of_rows`). At each step it draws the answer to the history of the run first. If
this is the token of the run, every other history gets an answer from its chosen law. If not, it
gets an answer from what is left of the law of the kernel.

Replays of different changes never meet, because their histories differ from the run at different
places. So the laws can be chosen for each change on its own, and one sampler gives every step and
every token any blame from its interval (`blameRangeAttained`).

A sampler that gives equal answers to histories with equal next-token laws is a single function of
the next-token law and the noise, and this function can be chosen to be exact for every law
(`exists_law_extension`). If different histories have different next-token laws, this is so for
every sampler (`exists_exact_extension`, `blameRangeAttainedByLaw`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sampling (IsCalibratedOn MeasurableFibres clocks draw draw_isCalibrated
  draw_measurableFibres sharedNoiseTable)
open Basic.Sequence (TokenKernel before)
open Basic.Compatibility (pairMass star_posterior_iff tablePolytope)

universe u v

variable {V : Type u} {T : ℕ}

/-! ### Histories after a change -/

private theorem before_nil_eq_take (s : Fin T → V) (r : Fin T) :
    before [] s r = (List.ofFn s).take r := rfl

/-- What a history says when it starts with the first `t` tokens of `s` and the token `a`. -/
private theorem reads_of_prefix {s : Fin T → V} {t : Fin T} {a : V} {h : List V}
    (hp : before [] s t ++ [a] <+: h) :
    h[t.val]? = some a ∧ ∀ r : Fin T, r < t → h[r.val]? = some (s r) := by
  obtain ⟨l, rfl⟩ := hp
  have len : (before [] s t).length = t := length_before_nil s t
  constructor
  · simp [len]
  · intro r hr
    have hr' : r.val < t.val := hr
    simp [List.getElem?_append, hr', before_nil_eq_take]

/-- Different changes lead to different histories. -/
theorem change_unique {s : Fin T → V} {t t' : Fin T} {a a' : V} (ha : a ≠ s t)
    (ha' : a' ≠ s t') {h : List V} (hp : before [] s t ++ [a] <+: h)
    (hp' : before [] s t' ++ [a'] <+: h) : (t, a) = (t', a') := by
  obtain ⟨here, past⟩ := reads_of_prefix hp
  obtain ⟨here', past'⟩ := reads_of_prefix hp'
  rcases lt_trichotomy t t' with lt | rfl | lt
  · exact (ha (Option.some.inj (here.symm.trans (past' t lt)))).elim
  · rw [Option.some.inj (here.symm.trans here')]
  · exact (ha' (Option.some.inj (here'.symm.trans (past t' lt)))).elim

/-- A history after a change is not a history of the run. -/
private theorem not_prefix_run {s : Fin T → V} {t : Fin T} {a : V} (ha : a ≠ s t) {h : List V}
    (hp : before [] s t ++ [a] <+: h) : ¬ h <+: List.ofFn s := by
  intro run
  have here := (reads_of_prefix (hp.trans run)).1
  simp only [List.getElem?_ofFn, t.isLt, dite_true, Fin.eta, Option.some.injEq] at here
  exact ha here.symm

/-! ### One sampler with any choice of rows -/

variable [Fintype V] {K : TokenKernel V}

/-- **One sampler with any choice of rows.** Choose for every history a law that is at most the
law of the kernel divided by the probability that the run `s` gave to its token at this step. Some
sampler for the kernel has all these laws at once: given that its answer to the history of the run
is the token of the run, its answer to any other history of the same length has the chosen law. -/
theorem exists_sampler_of_rows [DecidableEq V] (hK : IsRowStochastic K) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {c : TokenKernel V}
    (rows : ∀ h : List V, h.length < T → c h ∈ rowEnvelope (K h) (taken K s h.length)) :
    ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
        ∀ h : List V, h.length < T → ¬ h <+: List.ofFn s → posteriorKernel μ f s f h = c h := by
  let center (r : Fin T) : List.Vector V r := ⟨before [] s r, length_before_nil s r⟩
  have pick (r : Fin T) : ∃ m ∈ tablePolytope fun h : List.Vector V r => K h.1,
      ∀ j ∈ Finset.univ.erase (center r), ∀ b,
        pairMass m (center r) j (s r) b / K (center r).1 (s r) = c j.1 b := by
    refine (star_posterior_iff (fun h : List.Vector V r => K h.1) (fun h => hK h.1) (center r) _
      (Finset.notMem_erase _ _) (s r) (pos r) fun h => c h.1).mpr fun j _ => ?_
    have row := rows j.1 (by rw [j.2]; exact r.2)
    rw [j.2, taken, dite_eq_left r.2] at row
    exact row
  choose m table hit using pick
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ := exists_sampler_of_tables hK T m table
  refine ⟨U, _, μ, f, prob, sampler, fun h hh run => funext fun b => ?_⟩
  have other : (⟨h, rfl⟩ : List.Vector V h.length) ≠ center ⟨h.length, hh⟩ := fun eq => by
    have same : h = (List.ofFn s).take h.length := congrArg Subtype.val eq
    exact run (List.prefix_iff_eq_take.mpr same)
  have pair : sharedNoiseTable μ (f (before [] s ⟨h.length, hh⟩)) (f h) (s ⟨h.length, hh⟩) b =
      pairMass (m ⟨h.length, hh⟩) (center ⟨h.length, hh⟩) ⟨h, rfl⟩ (s ⟨h.length, hh⟩) b := by
    refine Eq.trans ?_ (law ⟨h.length, hh⟩ fun w =>
      (w (center ⟨h.length, hh⟩), w ⟨h, rfl⟩) = (s ⟨h.length, hh⟩, b))
    simp only [sharedNoiseTable, Prod.mk.injEq]
    rfl
  rw [posteriorKernel_eq_div sampler s f hh, pair]
  exact hit _ ⟨h, rfl⟩ (Finset.mem_erase.mpr ⟨other, Finset.mem_univ _⟩) b

/-- If the answers of a sampler to all histories that leave the run `s` have the rows `c`, given
the tokens of the run, then its blame of step `t` against another token `a` is the expected outcome
of a run that starts after the change and draws its tokens from `c`. -/
theorem blame_eq_value_of_rows {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {c : TokenKernel V}
    (rows : ∀ h : List V, h.length < T → ¬ h <+: List.ofFn s → posteriorKernel μ f s f h = c h)
    (g : List V → ℝ) {t : Fin T} {a : V} (ha : a ≠ s t) :
    blame μ f g s t a = value c g (T - (t + 1)) (before [] s t ++ [a]) := by
  rw [blame_eq_value hf pos]
  refine value_congr g _ _ fun h hp hl => rows h ?_ (not_prefix_run ha hp)
  have := t.isLt
  simp only [List.length_append, List.length_singleton, length_before_nil] at hl
  omega

/-- For every choice of one blame from each interval there are rows that give these blames. One
kernel holds the rows for all changes, because different changes lead to different histories. -/
private theorem exists_rows_of_blames (hK : IsRowStochastic K) (g : List V → ℝ) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {β : Fin T → V → ℝ}
    (hβ : ∀ t a, a ≠ s t → β t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a)) :
    ∃ c : TokenKernel V, (∀ h, c h ∈ rowEnvelope (K h) (taken K s h.length)) ∧
      ∀ t a, a ≠ s t → value c g (T - (t + 1)) (before [] s t ++ [a]) = β t a := by
  classical
  have taken_pos (r : ℕ) : 0 < taken K s r := by
    unfold taken
    split
    · exact pos _
    · exact one_pos
  have taken_le (r : ℕ) : taken K s r ≤ 1 := by
    unfold taken
    split
    · exact (hK _).le_one _
    · exact le_rfl
  have pick (t : Fin T) (a : V) : ∃ c : TokenKernel V,
      (∀ h, c h ∈ rowEnvelope (K h) (taken K s h.length)) ∧
        (a ≠ s t → value c g (T - (t + 1)) (before [] s t ++ [a]) = β t a) := by
    by_cases ha : a = s t
    · exact ⟨K, fun h => nominal_mem_envelope _ (hK h) (taken_pos _) (taken_le _),
        fun ne => (ne ha).elim⟩
    · obtain ⟨c, rows, eq⟩ := exists_rows_of_mem_Icc hK taken_pos taken_le g _ _ (hβ t a ha)
      exact ⟨c, rows, fun _ => eq⟩
  choose C rows eq using pick
  let IsChange (h : List V) (p : Fin T × V) : Prop :=
    p.2 ≠ s p.1 ∧ before [] s p.1 ++ [p.2] <+: h
  let c (h : List V) : V → ℝ :=
    if H : ∃ p, IsChange h p then C H.choose.1 H.choose.2 h else K h
  refine ⟨c, fun h => ?_, fun t a ha => ?_⟩
  · by_cases H : ∃ p, IsChange h p
    · simp only [c, dite_eq_left H]
      exact rows _ _ _
    · simp only [c, dite_eq_right H]
      exact nominal_mem_envelope _ (hK h) (taken_pos _) (taken_le _)
  · rw [← eq t a ha]
    refine value_congr g _ _ fun h hp _ => ?_
    have H : ∃ p, IsChange h p := ⟨(t, a), ha, hp⟩
    have same : H.choose = (t, a) := change_unique H.choose_spec.1 ha H.choose_spec.2 hp
    simp only [c, dite_eq_left H, same]

/-- **The whole box is attained.** Take a run of positive probability. Choose for every step and
every token other than the token of the run a number between `worstBlame` and `bestBlame`. One
sampler for the kernel has all these numbers as its blames. -/
theorem blameRangeAttained : BlameRangeAttained.{u} := by
  intro V _ _ K hK g T s pos β hβ
  obtain ⟨c, rows, eq⟩ := exists_rows_of_blames hK g pos hβ
  obtain ⟨U, _, μ, f, _, sampler, hit⟩ := exists_sampler_of_rows hK pos fun h _ => rows h
  exact ⟨U, _, μ, f, inferInstance, sampler, fun t a ha =>
    (blame_eq_value_of_rows sampler pos hit g ha).trans (eq t a ha)⟩

/-! ### One function of the next-token law -/

/-- **A sampler as a function of the next-token law.** Let a sampler for the kernel give the same
answers to any two histories shorter than `T` that have the same next-token law. Then it extends to
a function `S` of the next-token law and the noise that is exact for every law. The noise of the
sampler is a part of the noise of `S`, and `S (K h)` is the answer of the sampler to `h` for every
history `h` shorter than `T`. -/
theorem exists_law_extension (hK : IsRowStochastic K)
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List V → U → V} (hf : IsSampler K T μ f)
    (same : ∀ h h' : List V, h.length < T → h'.length < T → K h = K h' → f h = f h') :
    ∃ (U' : Type (max u v)) (_ : MeasurableSpace U') (μ' : Measure U') (S : (V → ℝ) → U' → V)
      (noise : U' → U), IsProbabilityMeasure μ' ∧ (∀ p, MeasurableFibres (S p)) ∧
        IsCalibratedOn {p | IsProbVec p} μ' S ∧ MeasurePreserving noise μ' μ ∧
        ∀ h : List V, h.length < T → S (K h) = f h ∘ noise := by
  classical
  let _ : Inhabited V := Classical.inhabited_of_nonempty (hK []).nonempty
  let S (p : V → ℝ) : U × (V → ℝ) → V :=
    if H : ∃ h : List V, h.length < T ∧ K h = p then f H.choose ∘ Prod.fst else draw p ∘ Prod.snd
  refine ⟨U × (V → ℝ), inferInstance, μ.prod (clocks V), S, Prod.fst, inferInstance,
    fun p b => ?_, fun p hp => ?_, measurePreserving_fst, fun h hh => ?_⟩
  · by_cases H : ∃ h : List V, h.length < T ∧ K h = p
    · simp only [S, dite_eq_left H]
      exact measurable_fst (hf.fibres H.choose b)
    · simp only [S, dite_eq_right H]
      exact measurable_snd (draw_measurableFibres p b)
  · by_cases H : ∃ h : List V, h.length < T ∧ K h = p
    · simp only [S, dite_eq_left H]
      have law := (hf.law H.choose H.choose_spec.1).comp_measurePreserving
        (measurePreserving_fst (μ := μ) (ν := clocks V)) (hf.fibres _)
      rwa [H.choose_spec.2] at law
    · simp only [S, dite_eq_right H]
      exact (draw_isCalibrated hp).comp_measurePreserving
        (measurePreserving_snd (μ := μ) (ν := clocks V)) (draw_measurableFibres p)
  · have H : ∃ h' : List V, h'.length < T ∧ K h' = K h := ⟨h, hh, rfl⟩
    simp only [S, dite_eq_left H, same _ _ H.choose_spec.1 hh H.choose_spec.2]

/-- **Different laws for different histories.** Let different histories shorter than `T` have
different next-token laws. Then every sampler for the kernel extends to a function `S` of the
next-token law and the noise that is exact for every law. The noise of the sampler is a part of the
noise of `S`, and `S (K h)` is the answer of the sampler to `h` for every history `h` shorter than
`T`. -/
theorem exists_exact_extension (hK : IsRowStochastic K)
    (separate : ∀ h h' : List V, h.length < T → h'.length < T → K h = K h' → h = h')
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List V → U → V} (hf : IsSampler K T μ f) :
    ∃ (U' : Type (max u v)) (_ : MeasurableSpace U') (μ' : Measure U') (S : (V → ℝ) → U' → V)
      (noise : U' → U), IsProbabilityMeasure μ' ∧ (∀ p, MeasurableFibres (S p)) ∧
        IsCalibratedOn {p | IsProbVec p} μ' S ∧ MeasurePreserving noise μ' μ ∧
        ∀ h : List V, h.length < T → S (K h) = f h ∘ noise :=
  exists_law_extension hK hf fun h h' hh hh' eq => congrArg f (separate h h' hh hh' eq)

/-- **The box for samplers that read only the next-token law.** Let different histories shorter than
`T` have different next-token laws. Then for every choice of numbers as in `blameRangeAttained`
some function of the next-token law and the noise has these numbers as its blames, and it is exact
for every law. -/
theorem blameRangeAttainedByLaw : BlameRangeAttainedByLaw.{u} := by
  intro V _ _ K hK g T s pos separate β hβ
  obtain ⟨c, rows, eq⟩ := exists_rows_of_blames hK g pos hβ
  obtain ⟨U, _, μ, f, _, sampler, hit⟩ := exists_sampler_of_rows hK pos fun h _ => rows h
  obtain ⟨U', _, μ', S, noise, _, fibres, exact, preserve, read⟩ :=
    exists_exact_extension hK separate sampler
  have sampler' : IsSampler K T μ' fun h => S (K h) :=
    ⟨fun h => fibres _, fun h _ => exact _ (hK h)⟩
  refine ⟨U', _, μ', S, inferInstance, fibres, exact, fun t a ha =>
    (blame_eq_value_of_rows sampler' pos (fun h hh run => ?_) g ha).trans (eq t a ha)⟩
  rw [← hit h hh run]
  funext b
  rw [posteriorKernel_eq_div sampler' s _ hh, posteriorKernel_eq_div sampler s _ hh]
  congr 1
  simp only [sharedNoiseTable, read h hh,
    read (before [] s ⟨h.length, hh⟩) (by rw [length_before_nil]; exact hh)]
  exact preserve.measureReal_preimage
    ((sampler.fibres _ _).inter (sampler.fibres _ _)).nullMeasurableSet

end WhichStep.Replay
