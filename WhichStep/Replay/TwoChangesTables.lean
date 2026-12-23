module

public import WhichStep.Replay.RescuePlansSampler
public import WhichStep.Replay.TwoChangesAttained
public import WhichStep.Replay.TwoChangesPlansStatement

/-! # Two changes in one run: samplers and laws of answer tables

A run is replayed twice on its own noise, with the token `a` at step `t` and with the token `a'` at
the same or a later step `t'`. After step `t` the two replays have different histories. From then on
the answers of one step are read from one table. Given the run, the law of this table can be every
law whose answers stay below the bounds `replayBounds`.

* `twoReplayBounds`: the bounds of the first replay at the histories that start with its first
  `t + 1` tokens, and the bounds of the second replay at all other histories.
* `pairBlame_eq_pathMean`: up to step `t` the two replays are fixed by the run and the changes.
* `exists_isBelow_of_sampler`: every sampler gives laws of tables below these bounds, with the same
  mean for a question about the two replays.
* `exists_sampler_of_isBelow`: laws of tables below these bounds give a sampler with the same mean.
* `pairBlameValues_eq_tableValues`: so the values that occur are the means under these laws.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic eventMass_def isProbVec_pushMass
  pushMass pushMass_comp)
open Basic.Sampling (IsCalibrated MeasurableFibres isCoupling_sharedNoiseTable
  measureReal_mem_eq_eventMass sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel before coupledTrace)
open Basic.Compatibility (pairMass pair_coupled tablePolytope)

universe u v

/-! ### Means over pairs of paths -/

section Paths

variable {V : Type u} [Fintype V]

/-- The mean of the question `c` about two runs that are drawn step by step from the joint laws `J`,
with `n` steps left after the histories `h` and `h'`. -/
noncomputable def pathMean (J : JointPolicy V) (c : List V → List V → ℝ) (n : ℕ)
    (h h' : List V) : ℝ :=
  ∑ x, ∑ y, coupledTrace J h h' n x y * c (h ++ List.ofFn x) (h' ++ List.ofFn y)

/-- The mean is computed backward, one step at a time. -/
theorem pathMean_succ (J : JointPolicy V) (c : List V → List V → ℝ) (n : ℕ) (h h' : List V) :
    pathMean J c (n + 1) h h' =
      ∑ b, ∑ b', J h h' b b' * pathMean J c n (h ++ [b]) (h' ++ [b']) :=
  coupledTrace_mean_succ J c n h h'

/-- If the next pair of tokens is certain, one step of the mean is an evaluation. -/
theorem pathMean_of_certain [DecidableEq V] {J : JointPolicy V} {h h' : List V} {b b' : V}
    (certain : ∀ x y, J h h' x y = if x = b ∧ y = b' then 1 else 0) (c : List V → List V → ℝ)
    (n : ℕ) : pathMean J c (n + 1) h h' = pathMean J c n (h ++ [b]) (h' ++ [b']) := by
  rw [pathMean_succ]
  simp [certain, ite_and]

/-- Two families of joint laws give the same mean if they agree at all pairs of histories that can
be reached. The relation `S` contains the first pair and every pair that follows with positive
probability. -/
theorem pathMean_congr {J J' : JointPolicy V} {S : List V → List V → Prop} {n : ℕ} {h h' : List V}
    (start : S h h') (same : ∀ g g', S g g' → g.length < h.length + n → J g g' = J' g g')
    (closed : ∀ g g' b b', S g g' → g.length < h.length + n → J g g' b b' ≠ 0 →
      S (g ++ [b]) (g' ++ [b'])) (c : List V → List V → ℝ) :
    pathMean J c n h h' = pathMean J' c n h h' := by
  induction n generalizing h h' with
  | zero => simp [pathMean]
  | succ n ih =>
    rw [pathMean_succ, pathMean_succ, ← same h h' start (by omega)]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases zero : J h h' b b' = 0
    · rw [zero, zero_mul, zero_mul]
    · have shorter {g : List V} (lt : g.length < (h ++ [b]).length + n) :
          g.length < h.length + (n + 1) := by
        simp only [List.length_append, List.length_singleton] at lt
        omega
      rw [ih (closed h h' b b' start (by omega) zero) (fun g g' hg lt => same g g' hg (shorter lt))
        fun g g' x y hg lt => closed g g' x y hg (shorter lt)]

/-- A joint law whose second marginal allows only the token `y` is determined by its first
marginal. -/
theorem isCoupling_apply_of_certain [DecidableEq V] {p q : V → ℝ} {J : V → V → ℝ}
    (hJ : IsCoupling p q J) {y : V} (certain : ∀ b, b ≠ y → q b ≤ 0) (b b' : V) :
    J b b' = if b' = y then p b else 0 := by
  have zero (x : V) {x' : V} (ne : x' ≠ y) : J x x' = 0 := by
    refine le_antisymm ?_ (hJ.nonneg x x')
    calc J x x' ≤ ∑ z, J z x' :=
          Finset.single_le_sum (fun z _ => hJ.nonneg z x') (Finset.mem_univ x)
      _ = q x' := hJ.col x'
      _ ≤ 0 := certain x' ne
  split
  · rename_i eq
    rw [eq, ← hJ.row b, Finset.sum_eq_single y (fun x' _ ne => zero b ne) (by simp)]
  · rename_i ne
    exact zero b ne

end Paths

/-! ### The bounds -/

section Bounds

variable {V : Type u} [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {t t' : Fin T} {a a' : V} {h : List V}

/-- Up to step `t` the bounds of the replay allow one token. -/
theorem replayBounds_until (le : h.length ≤ t) :
    ∃ y, ∀ b, replayBounds K s t a h b = if b = y then 1 else 0 := by
  by_cases lt : h.length < t
  · exact ⟨_, fun b => dite_eq_left lt⟩
  · exact ⟨a, fun b => (dite_eq_right lt).trans (ite_eq_left (by omega))⟩

/-- After step `t` the bounds are the probabilities of the kernel divided by the probability of the
token that the run took, and at most `1`. -/
theorem replayBounds_after (lt : t.val < h.length) (hh : h.length < T) (b : V) :
    replayBounds K s t a h b = min 1 (K h b / taken K s h.length) := by
  rw [replayBounds, dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_left hh, taken,
    dite_eq_left hh]

/-- A complete history keeps the numbers of the kernel. -/
theorem replayBounds_complete (hh : T ≤ h.length) : replayBounds K s t a h = K h := by
  have ht := t.isLt
  funext b
  rw [replayBounds, dite_eq_right (by omega), ite_eq_right (by omega), dite_eq_right (by omega)]

/-- If the numbers of the kernel are at most `1`, then so are the bounds. -/
theorem replayBounds_le_one (le : ∀ h b, K h b ≤ 1) (h : List V) (b : V) :
    replayBounds K s t a h b ≤ 1 := by
  unfold replayBounds
  split
  · split <;> simp
  · split
    · split <;> simp
    · split
      · exact min_le_left _ _
      · exact le h b

/-- The bounds are not negative. -/
theorem replayBounds_nonneg (nonneg : ∀ h b, 0 ≤ K h b) (h : List V) (b : V) :
    0 ≤ replayBounds K s t a h b := by
  unfold replayBounds
  split
  · split <;> simp
  · split
    · split <;> simp
    · split
      · exact le_min zero_le_one (div_nonneg (nonneg _ _) (nonneg _ _))
      · exact nonneg h b

variable [Fintype V]

/-- The laws that a step of the replay can have are below the bounds. -/
theorem le_replayBounds {p : V → ℝ} (hp : p ∈ replayRows K s t a h) (hh : h.length < T) (b : V) :
    p b ≤ replayBounds K s t a h b := by
  have law := isProbVec_of_mem_replayRows hp
  by_cases lt : h.length < t
  · rw [replayRows, dite_eq_left lt, mem_singleton_iff] at hp
    rw [hp, replayBounds, dite_eq_left lt, Pi.single_apply]
  · by_cases eq : h.length = t
    · rw [replayRows, dite_eq_right lt, ite_eq_left eq, mem_singleton_iff] at hp
      rw [hp, replayBounds, dite_eq_right lt, ite_eq_left eq, Pi.single_apply]
    · rw [replayRows, dite_eq_right lt, ite_eq_right eq] at hp
      rw [replayBounds_after (by omega) hh]
      exact le_min (law.le_one b) (hp.1 b).2

/-- The bounds of a replay leave room for a law. -/
theorem one_le_sum_replayBounds (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (h : List V) : 1 ≤ ∑ b, replayBounds K s t a h b := by
  by_cases hh : h.length < T
  · obtain ⟨p, hp⟩ := replayRows_nonempty hK pos t a h
    rw [← (isProbVec_of_mem_replayRows hp).sum_eq_one]
    exact Finset.sum_le_sum fun b _ => le_replayBounds hp hh b
  · rw [replayBounds_complete (not_lt.mp hh), (hK h).sum_eq_one]

omit [Fintype V] in
/-- The bounds for both replays together. A history that starts with the first `t + 1` tokens of the
first replay has the bounds of the first replay. All other histories have those of the second. -/
noncomputable def twoReplayBounds (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V)
    (t' : Fin T) (a' : V) : TokenKernel V :=
  fun h b => if replayStart s t t a <+: h then replayBounds K s t a h b
    else replayBounds K s t' a' h b

omit [Fintype V] in
/-- The bounds for both replays together are not negative. -/
theorem twoReplayBounds_nonneg (nonneg : ∀ h b, 0 ≤ K h b) (h : List V) (b : V) :
    0 ≤ twoReplayBounds K s t a t' a' h b := by
  unfold twoReplayBounds
  split <;> exact replayBounds_nonneg nonneg _ _

/-- The bounds for both replays together leave room for a law. -/
theorem one_le_sum_twoReplayBounds (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (h : List V) :
    1 ≤ ∑ b, twoReplayBounds K s t a t' a' h b := by
  unfold twoReplayBounds
  split <;> exact one_le_sum_replayBounds hK pos _

end Bounds

/-! ### The histories of the two replays -/

section Histories

variable {V : Type u} {T : ℕ} {s : Fin T → V} {t t' : Fin T} {a a' : V}

/-- The history of a replay after step `t` has `t + 1` tokens. -/
@[simp] theorem length_replayStart (s : Fin T → V) (t t' : Fin T) (a' : V) :
    (replayStart s t t' a').length = t + 1 := by
  simp [replayStart, length_before_nil]

/-- After step `t` the two replays have different histories. -/
theorem replayStart_ne (ha : a ≠ s t) (ne : (t, a) ≠ (t', a')) :
    replayStart s t t a ≠ replayStart s t t' a' := by
  intro eq
  have last : a = if t' = t then a' else s t := by simpa [replayStart] using eq
  split at last
  · rename_i same
    exact ne (by rw [same, last])
  · exact ha last

/-- A history of the run does not contain a change. -/
theorem not_changed_prefix_before (ha : a ≠ s t) (r : Fin T) :
    ¬before [] s t ++ [a] <+: before [] s r := by
  intro hg
  have len := hg.length_le
  simp only [List.length_append, List.length_singleton, length_before_nil] at len
  have read := hg.getElem (i := t.val) (by simp [length_before_nil])
  rw [List.getElem_append_right (by rw [length_before_nil])] at read
  simp only [before, List.nil_append, List.getElem_take, List.getElem_ofFn,
    List.getElem_singleton] at read
  exact ha read

/-- The history of the second replay after step `t` occurs in this replay. -/
theorem onReplay_replayStart (le : t ≤ t') : OnReplay s t' a' (replayStart s t t' a') := by
  rcases eq_or_ne t' t with rfl | other
  · exact .inr (by simp [replayStart])
  · left
    have lt : t.val < t'.val := lt_of_le_of_ne le fun eq => other (Fin.ext eq).symm
    have next : replayStart s t t' a' = (List.ofFn s).take (t + 1) := by
      rw [List.take_succ_eq_append_getElem (by simp), List.getElem_ofFn]
      simp [replayStart, before, other]
    rw [next, before, List.nil_append]
    exact List.take_prefix_take_left (by omega)

end Histories

/-! ### Up to the first change -/

section Start

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {t t' : Fin T} {a a' : V} {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {f : List V → U → V}

/-- **Two replays after the first change.** Up to step `t` the two replays are fixed by the run and
the changes. So the mean of a question about them is a mean over the `m` steps after step `t`. -/
theorem pairBlame_eq_pathMean (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (le : t ≤ t') {m : ℕ} (hm : t + 1 + m = T) (c : List V → List V → ℝ) :
    pairBlame μ f c s t a t' a' =
      pathMean (posteriorPair μ f s (replayed f s t a) (replayed f s t' a')) c m
        (replayStart s t t a) (replayStart s t t' a') := by
  have le' : t.val ≤ t'.val := le
  set J := posteriorPair μ f s (replayed f s t a) (replayed f s t' a') with hJ
  have certain {g g' : List V} {b b' : V} (one : ∀ z, replayed f s t a g z = b)
      (two : ∀ z, replayed f s t' a' g' z = b') (x y : V) :
      J g g' x y = if x = b ∧ y = b' then 1 else 0 := by
    have _ := isProbabilityMeasure_noiseGiven hf pos g.length
    by_cases e : x = b ∧ y = b'
    · obtain ⟨rfl, rfl⟩ := e
      simp [hJ, posteriorPair, sharedNoiseTable, one, two]
    · have e' : ¬(b = x ∧ b' = y) := fun h => e ⟨h.1.symm, h.2.symm⟩
      simp [hJ, posteriorPair, sharedNoiseTable, one, two, e, e']
  have start : pairBlame μ f c s t a t' a' = pathMean J c T [] [] := by
    rw [pairBlame_eq_sum μ hf.fibres]
    simp only [pathMean, List.nil_append, hJ]
  have hT := t.isLt
  have length {j : ℕ} (hj : j ≤ t) : ((List.ofFn s).take j).length = j := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have along : ∀ j ≤ t.val, pathMean J c T [] [] =
      pathMean J c (T - j) ((List.ofFn s).take j) ((List.ofFn s).take j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      have hjT : j < T := by omega
      have early : ((List.ofFn s).take j).length < t := by rw [length (by omega)]; omega
      have token : s ⟨((List.ofFn s).take j).length, early.trans hT⟩ = s ⟨j, hjT⟩ :=
        congrArg s (Fin.ext (length (by omega)))
      rw [ih (by omega), show T - j = T - (j + 1) + 1 by omega,
        pathMean_of_certain (certain (fun z => (dite_eq_left early).trans token)
          fun z => (dite_eq_left (early.trans_le le')).trans token),
        List.take_succ_eq_append_getElem (by simpa using hjT), List.getElem_ofFn]
  have len := length le_rfl
  rw [start, along t le_rfl, show T - t = m + 1 by omega,
    pathMean_of_certain (b := a) (b' := if t' = t then a' else s t) (certain (fun z => ?_)
      fun z => ?_)]
  · simp only [replayStart, before, List.nil_append, ite_true]
  · exact (dite_eq_right (by omega)).trans (ite_eq_left len)
  · split
    · rename_i same
      exact (dite_eq_right (by omega)).trans (ite_eq_left (by rw [len, same]))
    · rename_i other
      have lt : t.val < t'.val := lt_of_le_of_ne le' fun eq => other (Fin.ext eq).symm
      exact (dite_eq_left (by omega)).trans (congrArg s (Fin.ext len))

end Start

/-! ### Samplers and laws of tables -/

section Tables

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {t t' : Fin T} {a a' : V}

/-- **A sampler gives laws of tables for the two replays.** Under every sampler the mean of a
question about the two replays of a run is the mean under some laws of answer tables below the
bounds of the two replays. -/
theorem exists_isBelow_of_sampler (hK : IsRowStochastic K) {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ne : (t, a) ≠ (t', a')) (le : t ≤ t')
    {m : ℕ} (hm : t + 1 + m = T) (c : List V → List V → ℝ) :
    ∃ N : AnswerTables V, IsBelow (twoReplayBounds K s t a t' a') N ∧
      tableMean N c m (replayStart s t t a) (replayStart s t t' a') =
        pairBlame μ f c s t a t' a' := by
  obtain ⟨N₀, hN₀⟩ := exists_isBelow (twoReplayBounds_nonneg (s := s) (t := t) (a := a) (t' := t')
    (a' := a') fun h => (hK h).nonneg) (one_le_sum_twoReplayBounds hK pos)
  let both : List V → U → V := fun g =>
    if replayStart s t t a <+: g then replayed f s t a g else replayed f s t' a' g
  have fibres (g : List V) : MeasurableFibres (both g) := by
    simp only [both]
    split <;> exact measurableFibres_replayed hf.fibres s _ _ g
  let table (r : ℕ) (z : U) : List.Vector V r → V := fun g => both g.1 z
  have fibres' (r : ℕ) : MeasurableFibres (table r) := fun w => by
    have eq : {z | table r z = w} = ⋂ g, {z | both g.1 z = w g} := by
      ext z
      simp [table, funext_iff]
    rw [eq]
    exact MeasurableSet.iInter fun g => fibres g.1 (w g)
  let N : AnswerTables V := fun r =>
    if r < T then fun w => (noiseGiven μ f s r).real {z | table r z = w} else N₀ r
  have law (r : ℕ) (hr : r < T) (P : (List.Vector V r → V) → Prop) [DecidablePred P] :
      (noiseGiven μ f s r).real {z | P fun g => both g.1 z} = ∑ w, if P w then N r w else 0 := by
    have key := measureReal_mem_eq_eventMass (noiseGiven μ f s r) (fibres' r) {w | P w}
    rw [eventMass_def] at key
    simp only [N, ite_eq_left hr]
    exact key
  refine ⟨N, fun r => ?_, ?_⟩
  · by_cases hr : r < T
    · have _ := isProbabilityMeasure_noiseGiven hf pos r
      refine ⟨?_, fun g b => ?_⟩
      · simp only [N, ite_eq_left hr]
        exact IsCalibrated.isProbVec (fibres' r) fun _ => rfl
      · refine (law r hr fun w => w g = b).symm.trans_le ?_
        have hg : g.1.length < T := by rw [g.2]; exact hr
        by_cases first : replayStart s t t a <+: g.1
        · have key := le_replayBounds (posteriorKernel_mem_replayRows hK hf pos t a hg) hg b
          rw [posteriorKernel, g.2] at key
          simpa only [both, ite_eq_left first, twoReplayBounds] using key
        · have key := le_replayBounds (posteriorKernel_mem_replayRows hK hf pos t' a' hg) hg b
          rw [posteriorKernel, g.2] at key
          simpa only [both, ite_eq_right first, twoReplayBounds] using key
    · simp only [N, ite_eq_right hr]
      exact hN₀ r
  · rw [pairBlame_eq_pathMean hf pos le hm c]
    refine pathMean_congr (J := tablePair N) (S := fun g g' => replayStart s t t a <+: g ∧
      replayStart s t t' a' <+: g' ∧ g'.length = g.length)
      ⟨List.prefix_refl _, List.prefix_refl _, by simp⟩ (fun g g' ⟨hg, hg', len⟩ lt => ?_)
      (fun g g' b b' ⟨hg, hg', len⟩ _ _ => ⟨hg.trans (List.prefix_append _ _),
        hg'.trans (List.prefix_append _ _), by simp [len]⟩) c
    have hr : g.length < T := by
      rw [length_replayStart] at lt
      omega
    have second : ¬replayStart s t t a <+: g' := fun h => replayStart_ne ha ne
      ((List.prefix_of_prefix_length_le h hg' (by simp)).eq_of_length (by simp))
    funext b b'
    rw [tablePair_apply N ⟨g, rfl⟩ ⟨g', len⟩]
    refine (law g.length hr fun w => (w ⟨g, rfl⟩, w ⟨g', len⟩) = (b, b')).symm.trans ?_
    simp only [posteriorPair, sharedNoiseTable, both, ite_eq_left hg, ite_eq_right second,
      Prod.mk.injEq]

/-- **Laws of tables below the bounds give a sampler.** The mean of a question about the two replays
under laws of answer tables below the bounds is its mean, given the run, under some sampler for the
kernel. -/
theorem exists_sampler_of_isBelow (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t') (le : t ≤ t') {m : ℕ}
    (hm : t + 1 + m = T) (c : List V → List V → ℝ) {N : AnswerTables V}
    (hN : IsBelow (twoReplayBounds K s t a t' a') N) :
    tableMean N c m (replayStart s t t a) (replayStart s t t' a') ∈
      pairBlameValues K c s t a t' a' := by
  classical
  have le' : t.val ≤ t'.val := le
  -- the histories of the two replays after the changes
  let changedAt (g : List V) : Prop := replayStart s t t a <+: g ∨ before [] s t' ++ [a'] <+: g
  have first {g : List V} (hg : replayStart s t t a <+: g) : t.val < g.length := by
    have := hg.length_le
    rw [length_replayStart] at this
    omega
  have second {g : List V} (hg : before [] s t' ++ [a'] <+: g) : t'.val < g.length := by
    have := hg.length_le
    simp only [List.length_append, List.length_singleton, length_before_nil] at this
    omega
  have offRun (r : Fin T) : ¬changedAt (before [] s r) := by
    rintro (h | h)
    · exact not_changed_prefix_before ha r (by simpa [replayStart] using h)
    · exact not_changed_prefix_before ha' r h
  -- given the run, the answers after the changes come from `N`, and the others from the kernel
  let C (r : Fin T) (g : List.Vector V r) : V → ℝ :=
    if changedAt g.1 then pushMass (fun w : List.Vector V r → V => w g) (N r)
    else if g = runBefore s r then Pi.single (s r) 1 else K g.1
  have rows (r : Fin T) (g : List.Vector V r) :
      C r g ∈ rowEnvelope (K g.1) (K (before [] s r) (s r)) := by
    have hg : g.1.length < T := by rw [g.2]; exact r.isLt
    have run : taken K s g.1.length = K (before [] s r) (s r) := by
      rw [g.2]
      simp [taken]
    by_cases change : changedAt g.1
    · have law : IsProbVec (pushMass (fun w : List.Vector V r → V => w g) (N r)) :=
        isProbVec_pushMass _ (hN r).1
      simp only [C, ite_eq_left change]
      refine ⟨fun b => ⟨law.nonneg b, ((hN r).2 g b).trans ?_⟩, law.sum_eq_one⟩
      by_cases one : replayStart s t t a <+: g.1
      · simp only [twoReplayBounds, ite_eq_left one]
        rw [replayBounds_after (first one) hg, run]
        exact min_le_right _ _
      · simp only [twoReplayBounds, ite_eq_right one]
        rw [replayBounds_after (second (change.resolve_left one)) hg, run]
        exact min_le_right _ _
    · simp only [C, ite_eq_right change]
      split
      · rename_i eq
        rw [eq]
        refine ⟨fun b => ?_, by simp⟩
        by_cases hb : b = s r
        · subst hb
          simp [runBefore, div_self (pos r).ne']
        · simp only [Pi.single_eq_of_ne hb, le_refl, true_and]
          exact div_nonneg ((hK _).nonneg b) (pos r).le
      · exact nominal_mem_envelope _ (hK _) (pos r) ((hK _).le_one _)
  have center (r : Fin T) : C r (runBefore s r) = Pi.single (s r) 1 := by
    simp only [C, ite_eq_right (show ¬changedAt (runBefore s r).1 from offRun r), ite_true]
  have extend (r : Fin T) : ∃ D ∈ tablePolytope (C r),
      pushMass (fun w (x : {g : List.Vector V r // changedAt g.1}) => w x.1) D =
        pushMass (fun w (x : {g : List.Vector V r // changedAt g.1}) => w x.1) (N r) := by
    have law := isProbVec_pushMass
      (fun w (x : {g : List.Vector V r // changedAt g.1}) => w x.1) (hN r).1
    refine exists_table_extension (fun g => ⟨fun b => ((rows r g).1 b).1, (rows r g).2⟩)
      Subtype.val_injective ⟨law.nonneg, law.sum_eq_one, fun x b => ?_⟩
    rw [pushMass_comp]
    simp only [C, ite_eq_left x.2]
    rfl
  choose D hD restrict using extend
  obtain ⟨U, _, μ, f, prob, sampler, law⟩ :=
    exists_sampler_of_posterior_tables hK pos center rows hD
  refine ⟨U, _, μ, f, prob, sampler, ?_⟩
  have pair (r : Fin T) {g g' : List.Vector V r} (hg : changedAt g.1) (hg' : changedAt g'.1) :
      sharedNoiseTable (noiseGiven μ f s r) (f g.1) (f g'.1) = pairMass (N r) g g' := by
    rw [law r g g']
    funext b b'
    have read (p : (List.Vector V r → V) → ℝ) : pairMass p g g' b b' =
        pushMass (fun v => (v ⟨g, hg⟩, v ⟨g', hg'⟩))
          (pushMass (fun w (x : {g : List.Vector V r // changedAt g.1}) => w x.1) p) (b, b') := by
      rw [pushMass_comp]
      rfl
    rw [read, read, restrict]
  have later {t : Fin T} {a : V} {g : List V} (lt : t.val < g.length) :
      replayed f s t a g = f g := by
    funext z
    simp only [replayed, dite_eq_right lt.not_gt, ite_eq_right lt.ne']
  have coupled {g g' : List V} (len : g'.length = g.length) :=
    isCoupling_posteriorPair μ f s (measurableFibres_replayed sampler.fibres s t a g)
      (measurableFibres_replayed sampler.fibres s t' a' g') len.symm
  rw [pairBlame_eq_pathMean sampler pos le hm c]
  refine pathMean_congr (J' := tablePair N) (S := fun g g' => replayStart s t t a <+: g ∧
    g'.length = g.length ∧ OnReplay s t' a' g')
    ⟨List.prefix_refl _, by simp, onReplay_replayStart le⟩ (fun g g' ⟨hg, len, hg'⟩ lt => ?_)
    (fun g g' b b' ⟨hg, len, hg'⟩ lt nonzero => ⟨hg.trans (List.prefix_append _ _), by simp [len],
      ?_⟩) c <;>
    have hr : g.length < T := by
      rw [length_replayStart] at lt
      omega
  · have lt' := first hg
    by_cases after : t'.val < g'.length
    · rw [posteriorPair, later lt', later after, tablePair_apply N ⟨g, rfl⟩ ⟨g', len⟩]
      exact pair ⟨g.length, hr⟩ (g := ⟨g, rfl⟩) (g' := ⟨g', len⟩) (.inl hg)
        (.inr (hg'.changed_prefix after))
    · -- the second replay still repeats the run or has its change at this step
      obtain ⟨y, hy⟩ := replayBounds_until (K := K) (s := s) (a := a') (not_lt.mp after)
      have hr' : g'.length < T := by omega
      have table : N g.length ∈ tablePolytope fun w : List.Vector V g.length =>
          pushMass (fun v : List.Vector V g.length → V => v w) (N g.length) :=
        ⟨(hN _).1.nonneg, (hN _).1.sum_eq_one, fun _ _ => rfl⟩
      have own : posteriorKernel μ f s (replayed f s t a) g =
          pushMass (fun v : List.Vector V g.length → V => v ⟨g, rfl⟩) (N g.length) := by
        funext b
        have row := (isCoupling_sharedNoiseTable (μ := noiseGiven μ f s g.length)
          (sampler.fibres g) (sampler.fibres g)).row b
        have same := pair ⟨g.length, hr⟩ (g := ⟨g, rfl⟩) (g' := ⟨g, rfl⟩) (.inl hg) (.inl hg)
        simp only at same
        rw [same, (pair_coupled table ⟨g, rfl⟩ ⟨g, rfl⟩).row b] at row
        rw [row, posteriorKernel, later lt']
      have onRun : ¬replayStart s t t a <+: g' := by
        rw [hg'.eq_before ⟨g'.length, hr'⟩ rfl (not_lt.mp after)]
        exact fun h => offRun _ (.inl h)
      funext b b'
      rw [isCoupling_apply_of_certain (coupled len) (y := y) (fun x hx => (le_replayBounds
          (posteriorKernel_mem_replayRows hK sampler pos t' a' hr') hr' x).trans_eq
            ((hy x).trans (ite_eq_right hx))),
        tablePair_apply N ⟨g, rfl⟩ ⟨g', len⟩,
        isCoupling_apply_of_certain (pair_coupled table ⟨g, rfl⟩ ⟨g', len⟩) (y := y)
          (fun x hx => ((hN _).2 ⟨g', len⟩ x).trans_eq (by
            simp only [twoReplayBounds, ite_eq_right onRun]
            exact (hy x).trans (ite_eq_right hx))), own]
  · exact hg'.next (posteriorKernel_mem_replayRows hK sampler pos t' a' (by omega))
      fun zero => nonzero ((coupled len).eq_zero_of_right_eq_zero zero b)

/-- **The values for two changes are the means under laws of tables.** Take a run of positive
probability and two different changes, each to a token that the run does not have. The values that a
question about the two replays can have, given the run, are its means under all laws of answer
tables below the bounds of the two replays. -/
theorem pairBlameValues_eq_tableValues (hK : IsRowStochastic K)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (ha : a ≠ s t) (ha' : a' ≠ s t')
    (ne : (t, a) ≠ (t', a')) (le : t ≤ t') {m : ℕ} (hm : t + 1 + m = T)
    (c : List V → List V → ℝ) :
    pairBlameValues K c s t a t' a' = tableValues (twoReplayBounds K s t a t' a') c m
      (replayStart s t t a) (replayStart s t t' a') := by
  ext r
  constructor
  · rintro ⟨U, _, μ, f, _, sampler, rfl⟩
    obtain ⟨N, hN, eq⟩ := exists_isBelow_of_sampler hK sampler pos ha ne le hm c
    exact ⟨N, hN, eq⟩
  · rintro ⟨N, hN, rfl⟩
    exact exists_sampler_of_isBelow hK pos ha ha' le hm c hN

end Tables

end WhichStep.Replay
