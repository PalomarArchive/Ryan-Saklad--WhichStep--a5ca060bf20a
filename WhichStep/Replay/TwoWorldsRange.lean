module

public import WhichStep.Replay.ReplayKernel

/-! # Two worlds on one noise: the recursion bounds every sampler

Two runs of an agent use the same noise. At each step the pair of next tokens has a joint law, and
its two marginals are the next-token laws of the two runs. The backward pass (`pairLow`,
`pairHigh`) takes the worst and the best joint law with such marginals at every pair of histories.

* `exists_coupling_pairLow`, `exists_coupling_pairHigh`: for compact nonempty sets of laws each end
  is attained at every step by two allowed laws and one joint law of them.
* `le_of_couplings`: a function that is computed backward with some allowed joint law at every pair
  of histories lies between the two ends.
* `coupledTrace_mean_mem_Icc`: so does the mean of a question about two runs that are drawn step
  by step from allowed joint laws.
* `pairRange`: the mean of a question about two continuations on one noise lies between the two
  ends, for every sampler with the given kernel.
* `twoChangesRange`: the mean of a question about two replays of one run lies between the two ends
  for these laws, for every sampler with the given kernel.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (envelope_compact nominal_mem_envelope)
open Basic.Decision (isProbVec_single)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic isCoupling_mul)
open Basic.Sampling (MeasurableFibres sharedNoiseTable)
open Basic.Sequence (JointPolicy TokenKernel before coupledTrace coupledTrace_cons coupledTrace_prod
  sum_cons)

universe u v

variable {V : Type u} [Fintype V]

/-! ### One step of the backward pass -/

section Step

/-- The joint laws of two next tokens whose marginals lie in compact sets of laws form a compact
set. -/
private theorem isCompact_couplings {P P' : Set (V → ℝ)} (compact : IsCompact P)
    (compact' : IsCompact P') (prob : ∀ p ∈ P, IsProbVec p) :
    IsCompact {J : V → V → ℝ | ∃ p ∈ P, ∃ q ∈ P', IsCoupling p q J} := by
  have eq : {J : V → V → ℝ | ∃ p ∈ P, ∃ q ∈ P', IsCoupling p q J} =
      Ici (fun _ _ => 0) ∩ ((fun J b => ∑ b', J b b') ⁻¹' P ∩
        (fun J b' => ∑ b, J b b') ⁻¹' P') := by
    ext J
    constructor
    · rintro ⟨p, hp, q, hq, hJ⟩
      refine ⟨hJ.nonneg, ?_, ?_⟩
      · rwa [mem_preimage, funext hJ.row]
      · rwa [mem_preimage, funext hJ.col]
    · rintro ⟨nonneg, row, col⟩
      exact ⟨_, row, _, col, nonneg, fun _ => rfl, fun _ => rfl⟩
  have closed : IsClosed {J : V → V → ℝ | ∃ p ∈ P, ∃ q ∈ P', IsCoupling p q J} := by
    rw [eq]
    exact isClosed_Ici.inter ((compact.isClosed.preimage (by fun_prop)).inter
      (compact'.isClosed.preimage (by fun_prop)))
  refine isCompact_Icc.of_isClosed_subset closed (s := Icc (fun _ _ => 0) (fun _ _ => 1)) ?_
  rintro J ⟨p, hp, q, -, hJ⟩
  exact ⟨hJ.nonneg, fun b b' => (hJ.le_left b b').trans ((prob p hp).le_one b)⟩

/-- The infimum of the means over the allowed joint laws is the mean under one of them. -/
private theorem exists_coupling_eq_sInf {P P' : Set (V → ℝ)} (compact : IsCompact P)
    (compact' : IsCompact P') (nonempty : P.Nonempty) (nonempty' : P'.Nonempty)
    (prob : ∀ p ∈ P, IsProbVec p) (prob' : ∀ q ∈ P', IsProbVec q) (w : V → V → ℝ) :
    ∃ p ∈ P, ∃ q ∈ P', ∃ J, IsCoupling p q J ∧
      sInf {r | ∃ p ∈ P, ∃ q ∈ P', ∃ J, IsCoupling p q J ∧ r = ∑ b, ∑ b', J b b' * w b b'} =
        ∑ b, ∑ b', J b b' * w b b' := by
  obtain ⟨p, hp⟩ := nonempty
  obtain ⟨q, hq⟩ := nonempty'
  have cont : Continuous fun J : V → V → ℝ => ∑ b, ∑ b', J b b' * w b b' := by fun_prop
  have image : {r | ∃ p ∈ P, ∃ q ∈ P', ∃ J, IsCoupling p q J ∧ r = ∑ b, ∑ b', J b b' * w b b'} =
      (fun J : V → V → ℝ => ∑ b, ∑ b', J b b' * w b b') ''
        {J | ∃ p ∈ P, ∃ q ∈ P', IsCoupling p q J} := by
    ext r
    constructor
    · rintro ⟨p, hp, q, hq, J, hJ, rfl⟩
      exact ⟨J, ⟨p, hp, q, hq, hJ⟩, rfl⟩
    · rintro ⟨J, ⟨p, hp, q, hq, hJ⟩, rfl⟩
      exact ⟨p, hp, q, hq, J, hJ, rfl⟩
  have mem := ((isCompact_couplings compact compact' prob).image cont).sInf_mem
    (Nonempty.image _ ⟨_, p, hp, q, hq, isCoupling_mul (prob p hp) (prob' q hq)⟩)
  rw [← image] at mem
  exact mem

/-- The means over the allowed joint laws are bounded below. -/
private theorem bddBelow_means {P P' : Set (V → ℝ)} (prob : ∀ p ∈ P, IsProbVec p)
    (w : V → V → ℝ) :
    BddBelow {r | ∃ p ∈ P, ∃ q ∈ P', ∃ J, IsCoupling p q J ∧ r = ∑ b, ∑ b', J b b' * w b b'} := by
  refine ⟨∑ b, ∑ b', -|w b b'|, ?_⟩
  rintro _ ⟨p, hp, q, -, J, hJ, rfl⟩
  refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ => ?_
  have h0 := hJ.nonneg b b'
  have h1 := (hJ.le_left b b').trans ((prob p hp).le_one b)
  have habs := neg_abs_le (w b b')
  nlinarith [abs_nonneg (w b b'), mul_le_mul_of_nonneg_left habs h0]

end Step

/-! ### The two ends of the recursion -/

variable {Q Q' : List V → Set (V → ℝ)}

/-- The greatest mean of a question is the negative of the least mean of its negative. -/
theorem pairHigh_eq_neg_pairLow (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) (n : ℕ)
    (h h' : List V) : pairHigh Q Q' c n h h' = -pairLow Q Q' (fun g g' => -c g g') n h h' := by
  induction n generalizing h h' with
  | zero => simp only [pairHigh, pairLow, neg_neg]
  | succ n ih =>
    rw [pairHigh, pairLow, ← Real.sSup_neg]
    congr 1
    ext r
    simp only [mem_neg, mem_ofPred_eq, ih, mul_neg, Finset.sum_neg_distrib, neg_eq_iff_eq_neg]

/-- The lower end with `m + n` tokens left is the lower end with `m` tokens left for the question
that asks for the lower end with `n` tokens left. -/
theorem pairLow_add (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) (m n : ℕ)
    (h h' : List V) : pairLow Q Q' c (m + n) h h' = pairLow Q Q' (pairLow Q Q' c n) m h h' := by
  induction m generalizing h h' with
  | zero => rw [Nat.zero_add, pairLow]
  | succ m ih => simp only [Nat.succ_add, pairLow, ih]

/-- The upper end with `m + n` tokens left is the upper end with `m` tokens left for the question
that asks for the upper end with `n` tokens left. -/
theorem pairHigh_add (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) (m n : ℕ)
    (h h' : List V) : pairHigh Q Q' c (m + n) h h' = pairHigh Q Q' (pairHigh Q Q' c n) m h h' := by
  induction m generalizing h h' with
  | zero => rw [Nat.zero_add, pairHigh]
  | succ m ih => simp only [Nat.succ_add, pairHigh, ih]

/-- **The lower end is attained.** Let the rows at `h` and at `h'` be compact nonempty sets of
laws. With `n + 1` tokens left the lower end is the mean of the next lower end under some joint law
of an allowed law at `h` and an allowed law at `h'`. -/
theorem exists_coupling_pairLow {h h' : List V} (compact : IsCompact (Q h))
    (compact' : IsCompact (Q' h')) (nonempty : (Q h).Nonempty) (nonempty' : (Q' h').Nonempty)
    (prob : ∀ p ∈ Q h, IsProbVec p) (prob' : ∀ q ∈ Q' h', IsProbVec q)
    (c : List V → List V → ℝ) (n : ℕ) :
    ∃ p ∈ Q h, ∃ q ∈ Q' h', ∃ J, IsCoupling p q J ∧
      pairLow Q Q' c (n + 1) h h' =
        ∑ b, ∑ b', J b b' * pairLow Q Q' c n (h ++ [b]) (h' ++ [b']) :=
  exists_coupling_eq_sInf compact compact' nonempty nonempty' prob prob' _

/-- **The upper end is attained.** Let the rows at `h` and at `h'` be compact nonempty sets of
laws. With `n + 1` tokens left the upper end is the mean of the next upper end under some joint law
of an allowed law at `h` and an allowed law at `h'`. -/
theorem exists_coupling_pairHigh {h h' : List V} (compact : IsCompact (Q h))
    (compact' : IsCompact (Q' h')) (nonempty : (Q h).Nonempty) (nonempty' : (Q' h').Nonempty)
    (prob : ∀ p ∈ Q h, IsProbVec p) (prob' : ∀ q ∈ Q' h', IsProbVec q)
    (c : List V → List V → ℝ) (n : ℕ) :
    ∃ p ∈ Q h, ∃ q ∈ Q' h', ∃ J, IsCoupling p q J ∧
      pairHigh Q Q' c (n + 1) h h' =
        ∑ b, ∑ b', J b b' * pairHigh Q Q' c n (h ++ [b]) (h' ++ [b']) := by
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := exists_coupling_pairLow compact compact' nonempty nonempty'
    prob prob' (fun g g' => -c g g') n
  refine ⟨p, hp, q, hq, J, hJ, ?_⟩
  simp only [pairHigh_eq_neg_pairLow, eq, mul_neg, Finset.sum_neg_distrib]

/-- The lower end is at most the mean of the next lower end under every allowed joint law. -/
theorem pairLow_succ_le {h h' : List V} (prob : ∀ p ∈ Q h, IsProbVec p) {p q : V → ℝ}
    {J : V → V → ℝ} (hp : p ∈ Q h) (hq : q ∈ Q' h') (hJ : IsCoupling p q J)
    (c : List V → List V → ℝ) (n : ℕ) :
    pairLow Q Q' c (n + 1) h h' ≤
      ∑ b, ∑ b', J b b' * pairLow Q Q' c n (h ++ [b]) (h' ++ [b']) :=
  csInf_le (bddBelow_means prob _) ⟨p, hp, q, hq, J, hJ, rfl⟩

/-- The upper end is at least the mean of the next upper end under every allowed joint law. -/
theorem le_pairHigh_succ {h h' : List V} (prob : ∀ p ∈ Q h, IsProbVec p) {p q : V → ℝ}
    {J : V → V → ℝ} (hp : p ∈ Q h) (hq : q ∈ Q' h') (hJ : IsCoupling p q J)
    (c : List V → List V → ℝ) (n : ℕ) :
    ∑ b, ∑ b', J b b' * pairHigh Q Q' c n (h ++ [b]) (h' ++ [b']) ≤
      pairHigh Q Q' c (n + 1) h h' := by
  have low := pairLow_succ_le (Q' := Q') prob hp hq hJ (fun g g' => -c g g') n
  simp only [pairHigh_eq_neg_pairLow, mul_neg, Finset.sum_neg_distrib]
  exact neg_le_neg low

private theorem pairLow_le_of_couplings {n : ℕ} {h h' : List V}
    (prob : ∀ g, h <+: g → g.length < h.length + n → ∀ p ∈ Q g, IsProbVec p)
    {c : List V → List V → ℝ} {v : ℕ → List V → List V → ℝ} (last : ∀ g g', v 0 g g' = c g g')
    (step : ∀ k g g', h <+: g → h' <+: g' → g.length + (k + 1) = h.length + n →
      g'.length + (k + 1) = h'.length + n → ∃ p ∈ Q g, ∃ q ∈ Q' g', ∃ J, IsCoupling p q J ∧
        v (k + 1) g g' = ∑ b, ∑ b', J b b' * v k (g ++ [b]) (g' ++ [b'])) :
    pairLow Q Q' c n h h' ≤ v n h h' := by
  induction n generalizing h h' with
  | zero => exact (last h h').ge
  | succ n ih =>
    obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := step n h h' (List.prefix_refl h) (List.prefix_refl h')
      rfl rfl
    rw [eq]
    refine (pairLow_succ_le (prob h (List.prefix_refl h) (by omega)) hp hq hJ c n).trans
      (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
        mul_le_mul_of_nonneg_left (ih (fun g hg hl => ?_) fun k g g' hg hg' hl hl' => ?_)
          (hJ.nonneg b b'))
    · refine prob g ((List.prefix_append h [b]).trans hg) ?_
      simp only [List.length_append, List.length_singleton] at hl
      omega
    · refine step k g g' ((List.prefix_append h [b]).trans hg)
        ((List.prefix_append h' [b']).trans hg') ?_ ?_
      · simp only [List.length_append, List.length_singleton] at hl
        omega
      · simp only [List.length_append, List.length_singleton] at hl'
        omega

/-- **Every choice of couplings stays between the two ends.** Let `v` be computed backward from the
question `c`: with no token left it is `c`, and with `k + 1` tokens left after `g` and `g'` it is
the mean of the next `v` under some joint law of an allowed law at `g` and an allowed law at `g'`.
This is only needed at the histories that start with `h` and `h'` and are reached within `n` steps.
Then `v` lies between `pairLow` and `pairHigh`. -/
theorem le_of_couplings {n : ℕ} {h h' : List V}
    (prob : ∀ g, h <+: g → g.length < h.length + n → ∀ p ∈ Q g, IsProbVec p)
    {c : List V → List V → ℝ} {v : ℕ → List V → List V → ℝ} (last : ∀ g g', v 0 g g' = c g g')
    (step : ∀ k g g', h <+: g → h' <+: g' → g.length + (k + 1) = h.length + n →
      g'.length + (k + 1) = h'.length + n → ∃ p ∈ Q g, ∃ q ∈ Q' g', ∃ J, IsCoupling p q J ∧
        v (k + 1) g g' = ∑ b, ∑ b', J b b' * v k (g ++ [b]) (g' ++ [b'])) :
    v n h h' ∈ Icc (pairLow Q Q' c n h h') (pairHigh Q Q' c n h h') := by
  refine ⟨pairLow_le_of_couplings prob last step, ?_⟩
  rw [pairHigh_eq_neg_pairLow, le_neg]
  refine pairLow_le_of_couplings (v := fun k g g' => -v k g g') prob
    (fun g g' => congrArg Neg.neg (last g g')) fun k g g' hg hg' hl hl' => ?_
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := step k g g' hg hg' hl hl'
  exact ⟨p, hp, q, hq, J, hJ, by simp only [eq, mul_neg, Finset.sum_neg_distrib]⟩

/-! ### Runs drawn step by step from joint laws -/

/-- The mean of a question about two runs that are drawn step by step from joint laws is computed
backward, one step at a time. -/
theorem coupledTrace_mean_succ (J : JointPolicy V) (c : List V → List V → ℝ) (n : ℕ)
    (h h' : List V) :
    ∑ x, ∑ y, coupledTrace J h h' (n + 1) x y * c (h ++ List.ofFn x) (h' ++ List.ofFn y) =
      ∑ b, ∑ b', J h h' b b' * ∑ x, ∑ y, coupledTrace J (h ++ [b]) (h' ++ [b']) n x y *
        c (h ++ [b] ++ List.ofFn x) (h' ++ [b'] ++ List.ofFn y) := by
  simp only [sum_cons (V := V), coupledTrace_cons, List.ofFn_cons, List.append_assoc,
    List.singleton_append, Finset.mul_sum, mul_assoc]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_comm

/-- **Two runs drawn from allowed joint laws.** Suppose that at every pair of incomplete histories
of the two runs the pair of next tokens has a joint law of an allowed law at the first history and
an allowed law at the second. Then the mean of the question lies between `pairLow` and
`pairHigh`. -/
theorem coupledTrace_mean_mem_Icc {J : JointPolicy V} {n : ℕ} {h h' : List V}
    (prob : ∀ g, h <+: g → g.length < h.length + n → ∀ p ∈ Q g, IsProbVec p)
    (rows : ∀ g g', h <+: g → h' <+: g' → g.length < h.length + n →
      g.length + h'.length = g'.length + h.length → ∃ p ∈ Q g, ∃ q ∈ Q' g', IsCoupling p q (J g g'))
    (c : List V → List V → ℝ) :
    ∑ x, ∑ y, coupledTrace J h h' n x y * c (h ++ List.ofFn x) (h' ++ List.ofFn y) ∈
      Icc (pairLow Q Q' c n h h') (pairHigh Q Q' c n h h') := by
  refine le_of_couplings (v := fun k g g' => ∑ x, ∑ y, coupledTrace J g g' k x y *
    c (g ++ List.ofFn x) (g' ++ List.ofFn y)) prob (fun g g' => by simp)
    fun k g g' hg hg' hl hl' => ?_
  obtain ⟨p, hp, q, hq, hJ⟩ := rows g g' hg hg' (by omega) (by omega)
  exact ⟨p, hp, q, hq, J g g', hJ, coupledTrace_mean_succ J c k g g'⟩

/-! ### Two continuations on the same noise -/

section Sampler

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {K : TokenKernel V}

/-- The mean of a question about two continuations on the same noise is the mean over two runs that
are drawn step by step from the joint laws of the two answers of the sampler. -/
theorem pairMean_eq_coupledTrace_mean (fibres : ∀ g, MeasurableFibres (f g))
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) :
    pairMean μ f c m h h' = ∑ x, ∑ y,
      coupledTrace (fun g g' => sharedNoiseTable μ (f g) (f g')) h h' m x y *
        c (h ++ List.ofFn x) (h' ++ List.ofFn y) := by
  rw [pairMean_eq_sum μ fibres]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  rw [coupledTrace_prod, mul_comm]
  rfl

/-- **The recursion bounds one sampler.** The mean of a question about the continuations of two
histories of equal length on the same noise lies between `pairLow` and `pairHigh`. -/
theorem pairMean_mem_Icc (hK : IsRowStochastic K) (c : List V → List V → ℝ) {m : ℕ}
    {h h' : List V} (len : h.length = h'.length) (hf : IsSampler K (h.length + m) μ f) :
    pairMean μ f c m h h' ∈
      Icc (pairLow (fun g => {K g}) (fun g => {K g}) c m h h')
        (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h') := by
  rw [pairMean_eq_coupledTrace_mean hf.fibres]
  refine coupledTrace_mean_mem_Icc (fun g _ _ p hp => ?_) (fun g g' _ _ hg hl => ?_) c
  · rw [mem_singleton_iff.mp hp]
    exact hK g
  · exact ⟨K g, rfl, K g', rfl, (hf.law g hg).isCoupling (hf.law g' (by omega)) (hf.fibres g)
      (hf.fibres g')⟩

end Sampler

/-- **The recursion bounds every sampler.** Fix a row-stochastic kernel and two histories of equal
length. For every question about the pair of complete runs and every sampler with this kernel, the
mean of the question on one noise lies between `pairLow` and `pairHigh`. -/
theorem pairRange : PairRange.{u, v} :=
  fun hK c _ _ _ len _ _ _ _ _ hf => pairMean_mem_Icc hK c len hf

/-! ### Two replays of one run -/

section Rows

variable [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {t : Fin T} {a : V}
  {h : List V}

/-- The laws that a step of a replay can have are probability vectors. -/
theorem isProbVec_of_mem_replayRows {p : V → ℝ} (hp : p ∈ replayRows K s t a h) :
    IsProbVec p := by
  unfold replayRows at hp
  split at hp
  · rw [mem_singleton_iff.mp hp]
    exact isProbVec_single _
  · split at hp
    · rw [mem_singleton_iff.mp hp]
      exact isProbVec_single _
    · exact ⟨fun b => (hp.1 b).1, hp.2⟩

/-- The laws that a step of a replay can have form a compact set. -/
theorem isCompact_replayRows (K : TokenKernel V) (s : Fin T → V) (t : Fin T) (a : V)
    (h : List V) : IsCompact (replayRows K s t a h) := by
  unfold replayRows
  split
  · exact isCompact_singleton
  · split
    · exact isCompact_singleton
    · exact envelope_compact _ _

/-- For a run of positive probability the set of laws that a step of a replay can have is not
empty. -/
theorem replayRows_nonempty (hK : IsRowStochastic K) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (t : Fin T) (a : V) (h : List V) : (replayRows K s t a h).Nonempty := by
  unfold replayRows
  split
  · exact singleton_nonempty _
  · split
    · exact singleton_nonempty _
    · refine ⟨K h, nominal_mem_envelope _ (hK h) ?_ ?_⟩
      · unfold taken
        split
        · exact pos _
        · exact one_pos
      · unfold taken
        split
        · exact (hK _).le_one _
        · exact le_rfl

end Rows

/-- **Two changes in one run.** Fix a row-stochastic kernel and a run of positive probability. For
every question about two replays of the run and every sampler with this kernel, the mean of the
question given the run lies between `pairLow` and `pairHigh` for the rows of the two replays. -/
theorem twoChangesRange : TwoChangesRange.{u, v} := by
  intro V _ _ K hK c T s pos U _ μ _ f hf t t' a a' _ _
  rw [pairBlame_eq_sum μ hf.fibres]
  have key := coupledTrace_mean_mem_Icc (Q := replayRows K s t a) (Q' := replayRows K s t' a')
    (J := posteriorPair μ f s (replayed f s t a) (replayed f s t' a')) (n := T) (h := [])
    (h' := []) (fun g _ _ p hp => isProbVec_of_mem_replayRows hp) (fun g g' _ _ hg hl => ?_) c
  · simpa only [List.nil_append] using key
  · simp only [List.length_nil, zero_add, add_zero] at hg hl
    exact ⟨_, posteriorKernel_mem_replayRows hK hf pos t a hg, _,
      posteriorKernel_mem_replayRows hK hf pos t' a' (by omega),
      isCoupling_posteriorPair μ f s (measurableFibres_replayed hf.fibres s t a g)
        (measurableFibres_replayed hf.fibres s t' a' g') hl⟩

end WhichStep.Replay
