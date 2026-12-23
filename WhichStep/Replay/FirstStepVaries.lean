module

public import WhichStep.Replay.RescueAttained
public import WhichStep.Replay.RunsThatDifferStatement

/-! # Runs that differ at the changed step: the bounds occur for at most three later steps

The runs of an agent draw a token at some step, and the change replaces it by `a`. How often does
this save a failed run? The chance is the mean, over the token `b` that the run draws, of the chance
for one pair of histories, one ending in `b` and one in `a` (`rescueRate_eq_sum`). So it lies
between the means of the two ends of the recursion (`rescueRate_mem_Icc`).

One noise has to serve all these pairs at once, and all of them contain the history with `a`. At the
next step this does no harm, because joint laws on the edges of a star have a common table. From the
second later step on, one way to list the tokens is best for all pairs of histories at once if the
chance of success orders the histories (`exists_rankings_of_orderedChances`). So all values between
the bounds occur, for every number of steps (`rescueRateRangeOfOrderedChances`). For at most three
later steps the condition is empty (`rescueRateRange`), and with four the claim fails, by
`WhichStep.Replay.Examples.rescueRateNeedsThreeSteps`. If the runs can draw only one token
other than `a`, there is only one pair, and four later steps are allowed
(`rescueRateRange_of_one_other`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (rowEnvelope)
open Basic.Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Probability (IsCoupling IsRowStochastic pushMass)
open Basic.Sampling (IsCalibrated MeasurableFibres sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_congr rollout_succ
  tapeLaw_succ)
open Basic.Compatibility (complete_star pairMass)

universe u v

/-! ### The mean over the token that the run draws -/

section Mean

variable {V : Type u} {U : Type v}

/-- The replay starts with the token `a`, and then it answers as the sampler does. -/
theorem rollout_changed_first (f : List V → U → V) (a : V) (m : ℕ) (w : List V)
    (u : Fin (m + 1) → U) : rollout (changed f w.length a) w (m + 1) u =
      Fin.cons a (rollout f (w ++ [a]) m (Fin.tail u)) := by
  have first (z : U) : changed f w.length a w z = a := ite_eq_left rfl
  rw [rollout_succ, first]
  congr 1
  refine rollout_congr _ _ _ fun i => ite_eq_right ?_
  simp only [before, List.length_append, List.length_singleton]
  omega

variable [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] [Fintype V]
  {f : List V → U → V}

/-- The chance that the change saves a failed run is an average over the noise of the changed step.
The run goes on after the token that it draws there, and the replay goes on after `a`. -/
theorem rescueRate_eq_integral (fibres : ∀ h, MeasurableFibres (f h)) (g : List V → ℝ) (a : V)
    (m : ℕ) (w : List V) : rescueRate μ f g a m w =
      ∫ z, pairMean μ f (rescues g) m (w ++ [f w z]) (w ++ [a]) ∂μ := by
  classical
  -- what the two runs read from the noise of the changed step and from the later noises
  let φ (p : U × (Fin m → U)) : V × (V → Fin m → V) :=
    (f w p.1, fun b => rollout f (w ++ [b]) m p.2)
  have hφ : MeasurableFibres φ := by
    rintro ⟨b, t⟩
    have eq : {p | φ p = (b, t)} = (Prod.fst ⁻¹' {z | f w z = b}) ∩
        ⋂ b', Prod.snd ⁻¹' {v | rollout f (w ++ [b']) m v = t b'} := by
      ext p
      simp [φ, funext_iff]
    rw [eq]
    exact (measurable_fst (fibres w b)).inter (MeasurableSet.iInter fun b' =>
      measurable_snd (measurableFibres_rollout f fibres (w ++ [b']) m (t b')))
  let F (x : V × (V → Fin m → V)) : ℝ :=
    rescues g (w ++ [x.1] ++ List.ofFn (x.2 x.1)) (w ++ [a] ++ List.ofFn (x.2 a))
  have read (u : Fin (m + 1) → U) : rescues g (w ++ List.ofFn (rollout f w (m + 1) u))
      (w ++ List.ofFn (rollout (changed f w.length a) w (m + 1) u)) =
        F (φ (MeasurableEquiv.piFinSuccAbove (fun _ => U) 0 u)) := by
    rw [rollout_changed_first, rollout_succ]
    simp only [F, φ, List.ofFn_cons, List.append_assoc, List.singleton_append]
    rfl
  rw [rescueRate]
  simp_rw [read]
  rw [(tapeLaw_succ μ m).integral_comp' fun p => F (φ p),
    integral_prod _ (integrable_comp_of_measurableFibres hφ F)]
  rfl

variable [DecidableEq V] {K : TokenKernel V} {g : List V → ℝ}

/-- **The mean over the token of the run.** For an outcome with the values `0` and `1` the chance
that the change saves a failed run is a mean over the token `b` that the run draws. The token `a`
itself adds nothing, because then the run is its own replay. -/
theorem rescueRate_eq_sum (hg : ∀ h, g h = 0 ∨ g h = 1) (a : V) (m : ℕ) (w : List V)
    (hf : IsSampler K (w.length + (m + 1)) μ f) :
    rescueRate μ f g a m w = ∑ b ∈ Finset.univ.erase a,
      K w b * pairMean μ f (rescues g) m (w ++ [b]) (w ++ [a]) := by
  have same (h : List V) : pairMean μ f (rescues g) m h h = 0 := by
    have zero (h : List V) : rescues g h h = 0 := by
      rcases hg h with e | e <;> simp [rescues, e]
    simp [pairMean, zero]
  rw [rescueRate_eq_integral hf.fibres, integral_comp_eq_sum_fibres (hf.fibres w)
    fun b => pairMean μ f (rescues g) m (w ++ [b]) (w ++ [a]),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ a), same, mul_zero, zero_add]
  exact Finset.sum_congr rfl fun b _ => by rw [hf.law w (by omega) b]

/-- **The bounds hold for every sampler.** For every number of later steps the chance that the
change saves a failed run lies between `rescueRateLow` and `rescueRateHigh`. -/
theorem rescueRate_mem_Icc (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) (a : V) (m : ℕ)
    (w : List V) (hf : IsSampler K (w.length + (m + 1)) μ f) :
    rescueRate μ f g a m w ∈ Icc (rescueRateLow K g a m w) (rescueRateHigh K g a m w) := by
  have ends (b : V) := pairMean_mem_Icc hK (rescues g) (m := m) (h := w ++ [b]) (h' := w ++ [a])
    (by simp) (μ := μ) (f := f) (by
      rwa [show (w ++ [b]).length + m = w.length + (m + 1) by simp; omega])
  rw [rescueRate_eq_sum hg a m w hf]
  exact ⟨Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ends b).1 (hK.nonneg w b),
    Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (ends b).2 (hK.nonneg w b)⟩

end Mean

/-! ### One way to list the tokens for all runs -/

section Rankings

variable {V : Type u} [Fintype V] {K : TokenKernel V} {g : List V → ℝ} {N q : ℕ}

/-- **One rule for the replay against many runs.** Let `W i` be sets of histories, one for each kind
of run, and let `W'` be a set of histories of the replay. Every possible token keeps a history in
its set. Suppose that the chance of success orders the histories in each of these sets, from length
`q` on. Then for each end of the recursion there are answers `e i` for the runs of kind `i` and
answers `e'` for the replay, which read one uniform number and attain this end at every pair of
histories from `W i` and `W'` of equal length at least `q - 1`. The answers of the replay do not
depend on `i`. -/
theorem exists_rankings_of_orderedChances {ι : Type*} {W : ι → Set (List V)} {W' : Set (List V)}
    (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (closed : ∀ i, ∀ h ∈ W i, ∀ b, K h b ≠ 0 → h ++ [b] ∈ W i)
    (closed' : ∀ h ∈ W', ∀ b, K h b ≠ 0 → h ++ [b] ∈ W')
    (order : ∀ i, OrderedChances K g N (W i) q) (order' : OrderedChances K g N W' q) :
    (∃ (e : ι → List V → ℝ → V) (e' : List V → ℝ → V),
      (∀ i, AnswersFrom (fun h => {K h}) (e i)) ∧ AnswersFrom (fun h => {K h}) e' ∧
      ∀ i n, ∀ h ∈ W i, ∀ h' ∈ W', h.length + (n + 1) = N → h'.length + (n + 1) = N →
        q ≤ h.length + 1 → pairLow (fun h => {K h}) (fun h => {K h}) (rescues g) (n + 1) h h' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e i h) (e' h') b b' *
            pairLow (fun h => {K h}) (fun h => {K h}) (rescues g) n (h ++ [b]) (h' ++ [b'])) ∧
    ∃ (e : ι → List V → ℝ → V) (e' : List V → ℝ → V),
      (∀ i, AnswersFrom (fun h => {K h}) (e i)) ∧ AnswersFrom (fun h => {K h}) e' ∧
      ∀ i n, ∀ h ∈ W i, ∀ h' ∈ W', h.length + (n + 1) = N → h'.length + (n + 1) = N →
        q ≤ h.length + 1 → pairHigh (fun h => {K h}) (fun h => {K h}) (rescues g) (n + 1) h h' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e i h) (e' h') b b' *
            pairHigh (fun h => {K h}) (fun h => {K h}) (rescues g) n (h ++ [b]) (h' ++ [b']) := by
  have rows : (fun h : List V => rowEnvelope (K h) 1) = fun h => {K h} :=
    funext fun h => rowEnvelope_one (hK h)
  have unit (h : List V) : g h ∈ Icc (0 : ℝ) 1 := by
    rcases hg h with e | e <;> rw [e] <;> norm_num
  have last {h : List V} (len : h.length = N) : chance K g N h = g h := chance_of_length_eq len
  -- the best answers for a set of histories, and the worst ones
  have best {W : Set (List V)} (closed : ∀ h ∈ W, ∀ b, K h b ≠ 0 → h ++ [b] ∈ W)
      (order : OrderedChances K g N W q) :
      ∃ e, RankedRun (fun h => {K h}) W q N (chance K g N) (chance K g N) e := by
    rw [← rows]
    exact exists_rankedRun_best (α := fun _ => 1) hK (fun _ => one_pos) (fun _ => le_rfl) closed
      (orderedChances_iff.mp order)
  have worst {W : Set (List V)} (closed : ∀ h ∈ W, ∀ b, K h b ≠ 0 → h ++ [b] ∈ W)
      (order : OrderedChances K g N W q) :
      ∃ e, RankedRun (fun h => {K h}) W q N (chance K g N) (fun h => -chance K g N h) e := by
    rw [← rows]
    exact exists_rankedRun_worst (α := fun _ => 1) hK (fun _ => one_pos) (fun _ => le_rfl) closed
      (orderedChances_iff.mp order)
  have least {W : Set (List V)} (closed : ∀ h ∈ W, ∀ b, K h b ≠ 0 → h ++ [b] ∈ W)
      (order : OrderedChances K g N W q) : ∃ e, RankedRun (fun h => {K h}) W q N
        (fun h => -chance K g N h) (fun h => -chance K g N h) e := by
    rw [← rows]
    exact exists_rankedRun_best (α := fun _ => 1) hK (fun _ => one_pos) (fun _ => le_rfl) closed
      ((orderedChances_iff.mp order).neg hK)
  constructor
  · choose e he using fun i => best (closed i) (order i)
    obtain ⟨e', he'⟩ := worst closed' order'
    have cost (i : ι) : RankCost (W i) W' (chance K g N) (chance K g N) (chance K g N)
        (fun h => -chance K g N h) N (rescues g) := by
      refine ⟨fun h _ k _ h' _ l₁ l₂ _ le => ?_, fun h _ h' _ k' _ _ l₂ l₃ le => ?_,
        fun h _ k _ h' _ k' _ l₁ l₂ l₃ l₄ le le' => ?_⟩
      · rw [last l₁, last l₂] at le
        exact mul_le_mul_of_nonneg_right (by linarith) (unit _).1
      · rw [neg_le_neg_iff, last l₂, last l₃] at le
        exact mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (unit _).2)
      · rw [last l₁, last l₂] at le
        rw [last l₃, last l₄] at le'
        simp only [rescues]
        nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr le')]
    exact ⟨e, e', fun i => (he i).answers, he'.answers, fun i n h hh h' hh' len len' hq =>
      (he i).pairLow_eq he' (cost i) hh hh' len len' hq⟩
  · choose e he using fun i => least (closed i) (order i)
    obtain ⟨e', he'⟩ := best closed' order'
    have cost (i : ι) : RankCost (W i) W' (fun h => -chance K g N h) (chance K g N)
        (fun h => -chance K g N h) (chance K g N) N fun h h' => -rescues g h h' := by
      refine ⟨fun h _ k _ h' _ l₁ l₂ _ le => ?_, fun h _ h' _ k' _ _ l₂ l₃ le => ?_,
        fun h _ k _ h' _ k' _ l₁ l₂ l₃ l₄ le le' => ?_⟩
      · rw [neg_le_neg_iff, last l₁, last l₂] at le
        exact neg_le_neg (mul_le_mul_of_nonneg_right (by linarith) (unit _).1)
      · rw [last l₂, last l₃] at le
        exact neg_le_neg (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr (unit _).2))
      · rw [neg_le_neg_iff, last l₁, last l₂] at le
        rw [last l₃, last l₄] at le'
        simp only [rescues]
        nlinarith [mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr le')]
    refine ⟨e, e', fun i => (he i).answers, he'.answers, fun i n h hh h' hh' len len' hq => ?_⟩
    simp only [pairHigh_eq_neg_pairLow, (he i).pairLow_eq he' (cost i) hh hh' len len' hq, mul_neg,
      Finset.sum_neg_distrib]

end Rankings

/-! ### Tables that serve every token of the run -/

section Tables

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}

omit [Fintype V] [DecidableEq V] in
/-- The first token of `h` after `w`, or `a` if there is none. -/
private def drawn (w : List V) (a : V) (h : List V) : V := (h.drop w.length).headD a

omit [Fintype V] [DecidableEq V] in
/-- In a history that starts with `w ++ [b]` the first token after `w` is `b`. -/
private theorem drawn_of_prefix {w h : List V} {b : V} (hh : w ++ [b] <+: h) (a : V) :
    drawn w a h = b := by
  obtain ⟨t, rfl⟩ := hh
  simp [drawn]

/-- Answers for the histories after `w ++ [b]`, one rule for each token `b`, are entries of common
tables, if all of them read one uniform number. -/
private theorem exists_tables_of_answers {E : V → List V → ℝ → V}
    (hE : ∀ b, AnswersFrom (fun h => {K h}) (E b)) (w : List V) (a : V) :
    ∃ M : AnswerTables V, HasKernel K M ∧ ∀ b b' h h', w ++ [b] <+: h → w ++ [b'] <+: h' →
      h.length = h'.length →
        tablePair M h h' = sharedNoiseTable uniformRank (E b h) (E b' h') := by
  let d (h : List V) : ℝ → V := E (drawn w a h) h
  have law (h : List V) : IsCalibrated uniformRank (d h) (K h) := by
    obtain ⟨-, p, hp, law⟩ := hE (drawn w a h) h
    rwa [mem_singleton_iff.mp hp] at law
  choose M hM pair using fun r => exists_table_of_answers uniformRank
    (d := fun h : List.Vector V r => d h.1) (fun h => (hE _ h.1).1) (p := fun h => K h.1)
    fun h => law h.1
  refine ⟨M, hM, fun b b' h h' hh hh' len => ?_⟩
  refine (tablePair_apply M ⟨h, rfl⟩ ⟨h', len.symm⟩).trans ((pair _ _ _).trans ?_)
  simp only [d, drawn_of_prefix hh, drawn_of_prefix hh']

/-- Let `v n` be one end of the recursion with `n` tokens left. If tables attain it at all pairs of
histories that can be reached and have between one and `j` tokens left, one step at a time, then
their mean is `v n` at all these pairs. -/
private theorem tableMean_eq_of_steps (hK : IsRowStochastic K) {M : AnswerTables V}
    (hM : HasKernel K M) {v : ℕ → List V → List V → ℝ} {p p' : List V} {j N : ℕ}
    (step : ∀ n < j, ∀ h h', Reaches K p h → Reaches K p' h' → h.length + (n + 1) = N →
      h'.length + (n + 1) = N → v (n + 1) h h' =
        ∑ b, ∑ b', tablePair M h h' b b' * v n (h ++ [b]) (h' ++ [b'])) (n : ℕ) (hn : n ≤ j) :
    ∀ h h', Reaches K p h → Reaches K p' h' → h.length + n = N → h'.length + n = N →
      tableMean M (v 0) n h h' = v n h h' := by
  induction n with
  | zero => exact fun h h' _ _ _ _ => tableMean_zero _ _ _ _
  | succ n ih =>
    intro h h' hh hh' l l'
    rw [tableMean_succ, step n (by omega) h h' hh hh' l l']
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases zero : tablePair M h h' b b' = 0
    · rw [zero, zero_mul, zero_mul]
    · have coupled := hM.isCoupling (show h.length = h'.length by omega)
      rw [ih (by omega) _ _
        (hh.next_of_ne_zero hK fun e => zero (coupled.eq_zero_of_left_eq_zero e b'))
        (hh'.next_of_ne_zero hK fun e => zero (coupled.eq_zero_of_right_eq_zero e b))
        (by simp; omega) (by simp; omega)]

/-- **One family of tables for all tokens of the run.** Let `v n` be one end of the recursion with
`n` tokens left. The run goes on from `w ++ [b]` for a possible token `b ≠ a`, and the replay goes
on from `w ++ [a]`, both for `m` tokens. Suppose that at every pair of histories some joint law of
the next tokens attains `v`. Suppose also that from the second of these steps on, answers `e b` of
the run and answers `e'` of the replay, which read one uniform number, attain it at all pairs of
histories that can be reached. Then some tables attain `v` for all tokens `b` at once.

At the first step the pairs of histories form a star around `w ++ [a]`, and joint laws on a star
have a common table. -/
theorem exists_tables_of_star (hK : IsRowStochastic K) {v : ℕ → List V → List V → ℝ} {a : V}
    {m : ℕ} {w : List V}
    (attained : ∀ n h h', ∃ J, IsCoupling (K h) (K h') J ∧
      v (n + 1) h h' = ∑ b, ∑ b', J b b' * v n (h ++ [b]) (h' ++ [b']))
    {e : {b // b ≠ a ∧ 0 < K w b} → List V → ℝ → V} {e' : List V → ℝ → V}
    (he : ∀ b, AnswersFrom (fun h => {K h}) (e b)) (he' : AnswersFrom (fun h => {K h}) e')
    (ranked : ∀ b n h h', Reaches K (w ++ [b.1]) h → Reaches K (w ++ [a]) h' →
      h.length + (n + 1) = w.length + (m + 1) → h'.length + (n + 1) = w.length + (m + 1) →
      w.length + 2 ≤ h.length → v (n + 1) h h' = ∑ x, ∑ y,
        sharedNoiseTable uniformRank (e b h) (e' h') x y * v n (h ++ [x]) (h' ++ [y])) :
    ∃ M : AnswerTables V, HasKernel K M ∧ ∀ b, b ≠ a → 0 < K w b →
      tableMean M (v 0) m (w ++ [b]) (w ++ [a]) = v m (w ++ [b]) (w ++ [a]) := by
  cases m with
  | zero =>
    obtain ⟨M, hM⟩ := exists_hasKernel hK
    exact ⟨M, hM, fun b _ _ => tableMean_zero _ _ _ _⟩
  | succ k =>
    -- the later steps read one uniform number
    let E (b : V) : List V → ℝ → V := if hb : b ≠ a ∧ 0 < K w b then e ⟨b, hb⟩ else e'
    have hE (b : V) : AnswersFrom (fun h => {K h}) (E b) := by
      by_cases hb : b ≠ a ∧ 0 < K w b
      · simp only [E, dite_eq_left hb]
        exact he _
      · simp only [E, dite_eq_right hb]
        exact he'
    have replay : E a = e' := dite_eq_right fun h => h.1 rfl
    obtain ⟨M₂, hM₂, pair⟩ := exists_tables_of_answers hE w a
    -- the first step is a star
    choose J hJ eq using fun b => attained k (w ++ [b]) (w ++ [a])
    let leaf (b : V) : List.Vector V (w.length + 1) := ⟨w ++ [b], by simp⟩
    have inj {b b' : V} (same : leaf b = leaf b') : b = b' := by
      have := congrArg Subtype.val same
      simpa [leaf] using this
    obtain ⟨m₁, hm₁, star⟩ := complete_star (fun h : List.Vector V (w.length + 1) => K h.1)
      (fun h => hK h.1) (leaf a) ((Finset.univ.erase a).image leaf) (by
        intro mem
        obtain ⟨b, hb, same⟩ := Finset.mem_image.mp mem
        exact (Finset.mem_erase.mp hb).1 (inj same))
      (fun h x y => J (drawn w a h.1) y x) (by
        intro h hh
        obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hh
        simp only [leaf, drawn_of_prefix (List.prefix_refl _)]
        exact (hJ b).transpose)
    let M := Function.update M₂ (w.length + 1) m₁
    refine ⟨M, hM₂.update hm₁, fun b ne pos => ?_⟩
    have first (x y : V) : tablePair M (w ++ [b]) (w ++ [a]) x y = J b x y := by
      have here : M (w.length + 1) = m₁ := Function.update_self _ _ _
      have swap : pairMass m₁ (leaf b) (leaf a) x y = pairMass m₁ (leaf a) (leaf b) y x := by
        simp only [pairMass, pushMass, Prod.mk.injEq]
        exact Finset.sum_congr rfl fun t _ => by congr 1; exact propext and_comm
      rw [tablePair_apply M (leaf b) (leaf a), here, swap,
        star (leaf b) (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ b⟩))]
      simp only [leaf, drawn_of_prefix (List.prefix_refl _)]
    have later := tableMean_eq_of_steps hK hM₂ (v := v) (p := w ++ [b]) (p' := w ++ [a]) (j := k)
      (N := w.length + (k + 1 + 1)) (fun n hn h h' hh hh' l l' => by
        have mine : E b = e ⟨b, ne, pos⟩ := dite_eq_left ⟨ne, pos⟩
        rw [pair b a h h' hh.prefix hh'.prefix (by omega), mine, replay]
        exact ranked ⟨b, ne, pos⟩ n h h' hh hh' l l' (by omega)) k le_rfl
    rw [tableMean_succ, eq b]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [first]
    by_cases zero : J b x y = 0
    · rw [zero, zero_mul, zero_mul]
    · rw [tableMean_congr (N := M₂) _ fun r hr _ => Function.update_of_ne (by
          simp only [List.length_append, List.length_singleton] at hr
          omega) _ _,
        later _ _
          (Reaches.start.next_of_ne_zero hK fun e => zero ((hJ b).eq_zero_of_left_eq_zero e y))
          (Reaches.start.next_of_ne_zero hK fun e => zero ((hJ b).eq_zero_of_right_eq_zero e x))
          (by simp; omega) (by simp; omega)]

end Tables

/-! ### The exact range -/

/-- **How often a change saves a failed run, any number of later steps.** Fix a row-stochastic
kernel, an outcome with the values `0` and `1`, a history `w` and a token `a`. The runs draw the
next token and then `m` more, and the replays have `a` in place of the next token. If the chance of
success orders the histories after `w` and each single next token, from the second later step on,
then the chances that occur under samplers with this kernel are exactly the numbers between
`rescueRateLow` and `rescueRateHigh`. -/
theorem rescueRateRangeOfOrderedChances : RescueRateRangeOfOrderedChances.{u} := by
  intro V _ _ K hK g hg a m w order r
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact rescueRate_mem_Icc hK hg a m w hf
  · intro hr
    have closed (b : V) : ∀ h ∈ {h | Reaches K (w ++ [b]) h}, ∀ x, K h x ≠ 0 →
        h ++ [x] ∈ {h | Reaches K (w ++ [b]) h} := fun h hh x hx =>
      Reaches.next_of_ne_zero hK hh hx
    obtain ⟨⟨e, e', he, he', low⟩, d, d', hd, hd', high⟩ := exists_rankings_of_orderedChances
      (ι := {b // b ≠ a ∧ 0 < K w b}) (W := fun b => {h | Reaches K (w ++ [b.1]) h})
      (W' := {h | Reaches K (w ++ [a]) h}) hK hg (fun b => closed b) (closed a)
      (fun b => order b (.inr b.2.2)) (order a (.inl rfl))
    obtain ⟨M, hM, eqM⟩ := exists_tables_of_star hK
      (v := pairLow (fun h => {K h}) (fun h => {K h}) (rescues g)) (m := m)
      (fun n h h' => exists_coupling_pairLow_kernel hK (rescues g) n h h') he he'
      fun b n h h' hh hh' l l' long => low b n h hh h' hh' l l' (by omega)
    obtain ⟨M', hM', eqM'⟩ := exists_tables_of_star hK
      (v := pairHigh (fun h => {K h}) (fun h => {K h}) (rescues g)) (m := m)
      (fun n h h' => by
        obtain ⟨J, hJ, eq⟩ := exists_coupling_pairLow_kernel hK (fun h h' => -rescues g h h') n h h'
        refine ⟨J, hJ, ?_⟩
        simp only [pairHigh_eq_neg_pairLow, eq, mul_neg, Finset.sum_neg_distrib]) hd hd'
      fun b n h h' hh hh' l l' long => high b n h hh h' hh' l l' (by omega)
    -- the chance as a function of the tables
    let Ψ (M : AnswerTables V) : ℝ := ∑ b ∈ Finset.univ.erase a,
      K w b * tableMean M (rescues g) m (w ++ [b]) (w ++ [a])
    have mean {M : AnswerTables V} {v : List V → List V → ℝ}
        (eq : ∀ b, b ≠ a → 0 < K w b →
          tableMean M (rescues g) m (w ++ [b]) (w ++ [a]) = v (w ++ [b]) (w ++ [a])) :
        Ψ M = ∑ b ∈ Finset.univ.erase a, K w b * v (w ++ [b]) (w ++ [a]) := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rcases (hK.nonneg w b).eq_or_lt with zero | pos
      · rw [← zero, zero_mul, zero_mul]
      · rw [eq b (Finset.mem_erase.mp hb).1 pos]
    obtain ⟨L, hL, eq⟩ := hM.exists_eq_of_mem_Icc hM' (Ψ := Ψ)
      (continuous_finsetSum _ fun b _ => continuous_const.mul (continuous_tableMean _ _ _ _))
      (r := r) (by
        rw [mean eqM, mean eqM']
        exact hr)
    obtain ⟨U, _, μ, f, prob, sampler, tables⟩ :=
      exists_sampler_of_tableMean hK hL (w.length + (m + 1))
    refine ⟨U, _, μ, f, prob, sampler, ?_⟩
    rw [rescueRate_eq_sum hg a m w sampler, ← eq]
    exact Finset.sum_congr rfl fun b _ => by rw [tables _ _ (by simp) (by simp; omega)]

/-- **How often a change saves a failed run, at most three later steps.** Fix a row-stochastic
kernel, an outcome with the values `0` and `1`, a history `w` and a token `a`. The runs draw the
next token and then at most three more, and the replays have `a` in place of the next token. Then
the chances that occur under samplers with this kernel are exactly the numbers between
`rescueRateLow` and `rescueRateHigh`. -/
theorem rescueRateRange : RescueRateRange.{u} := by
  intro V _ _ K hK g hg a m hm w r
  exact rescueRateRangeOfOrderedChances hK hg a m w
    (fun b _ => orderedChances_last hK hg (by omega) _) r

/-- **One other token.** If the runs can draw only one token `b` other than `a` at the changed step,
the same holds for at most four later steps. So for an agent that writes bits the runs may differ
at the changed step at no cost. -/
theorem rescueRateRange_of_one_other {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) {a b : V} (ne : b ≠ a)
    {m : ℕ} (hm : m ≤ 4) (w : List V) (only : ∀ x, x ≠ a → x ≠ b → K w x = 0) (r : ℝ) :
    (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
      IsProbabilityMeasure μ ∧ IsSampler K (w.length + (m + 1)) μ f ∧
        rescueRate μ f g a m w = r) ↔
      r ∈ Icc (rescueRateLow K g a m w) (rescueRateHigh K g a m w) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact rescueRate_mem_Icc hK hg a m w hf
  intro hr
  have one (F : V → ℝ) : ∑ x ∈ Finset.univ.erase a, K w x * F x = K w b * F b := by
    refine Finset.sum_eq_single b (fun x hx other => ?_) fun h =>
      (h (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ b⟩)).elim
    rw [only x (Finset.mem_erase.mp hx).1 other, zero_mul]
  rw [rescueRateLow, rescueRateHigh, one, one] at hr
  have length : (w ++ [b]).length + m = w.length + (m + 1) := by simp; omega
  -- the chance for the one pair of histories
  obtain ⟨r', hr', eq⟩ : ∃ r' ∈ Icc
      (pairLow (fun h => {K h}) (fun h => {K h}) (rescues g) m (w ++ [b]) (w ++ [a]))
      (pairHigh (fun h => {K h}) (fun h => {K h}) (rescues g) m (w ++ [b]) (w ++ [a])),
      K w b * r' = r := by
    rcases (hK.nonneg w b).eq_or_lt with zero | pos
    · rw [← zero, zero_mul, zero_mul] at hr
      obtain ⟨M, hM⟩ := exists_hasKernel hK
      exact ⟨_, hM.tableMean_mem_Icc hK (rescues g) m (by simp),
        by rw [← zero, zero_mul]; exact le_antisymm hr.1 hr.2⟩
    · refine ⟨r / K w b, ⟨?_, ?_⟩, mul_div_cancel₀ _ pos.ne'⟩
      · rw [le_div_iff₀ pos, mul_comm]
        exact hr.1
      · rw [div_le_iff₀ pos, mul_comm]
        exact hr.2
  obtain ⟨U, _, μ, f, prob, sampler, mean⟩ := rescueRangeAttained hK hg hm (h := w ++ [b])
    (h' := w ++ [a]) (by simp) (by simpa using ne) r' hr'
  rw [length] at sampler
  exact ⟨U, _, μ, f, prob, sampler, by rw [rescueRate_eq_sum hg a m w sampler, one, mean, eq]⟩

end WhichStep.Replay
