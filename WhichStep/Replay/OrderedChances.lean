module

public import WhichStep.Replay.LastTwoSteps
public import WhichStep.Replay.OrderedChancesStatement
public import WhichStep.Replay.RankedRuns
public import WhichStep.Replay.TwoWorldsShort

/-! # A better chance stays a better chance: how often a change saves a failed run

Two different histories of equal length are continued on one noise. The question is that the first
run fails and the second succeeds. Suppose that the chance of success orders the histories
(`OrderedChances`). Then the recursion over pairs of histories is exact for every number of steps.

* `rescueRangeOfOrderedChances`: all values between the two ends of the recursion occur, if the
  order holds from the third later token on. The later steps rank their tokens by the chance of
  success and read one uniform number each. This rule is best for all pairs of histories at once,
  so the first two steps are a question about two steps, and for such questions some tables of
  answers attain the ends.
* `leastRescueOfOrderedChances`: if all histories after both starts are ordered together, one
  sampler of this kind attains the least chance, which is the gain in the chance of success or
  zero. With it a change to a better chance never ruins a run.
* `orderedChances_last`, `orderedChances_of_two_values`: the order always holds at the last step,
  and for an agent whose chance of success has only two values at each step.
* `OrderedBy.orderedChances`: if any score of histories keeps its order in this sense and a better
  score at the end means a better outcome, then the chance of success keeps its order too. So no
  other score has to be looked for.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Probability (IsProbVec IsRowStochastic eventMass eventMass_def eventMass_le_one
  eventMass_nonneg)
open Basic.Sampling (IsCalibrated MeasurableFibres ae_mem_Ico_uniformRank
  measureReal_mem_eq_eventMass sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel)

universe u

/-! ### Histories that can be reached -/

section Reaches

variable {V : Type u} {K : TokenKernel V} {h w k : List V}

/-- A history that can be reached from `h` starts with `h`. -/
theorem Reaches.prefix (hw : Reaches K h w) : h <+: w := by
  induction hw with
  | start => exact List.prefix_refl _
  | next _ _ ih => exact ih.trans (List.prefix_append _ _)

/-- What can be reached from a reached history can be reached. -/
theorem Reaches.trans (hw : Reaches K h w) (hk : Reaches K w k) : Reaches K h k := by
  induction hk with
  | start => exact hw
  | next _ pos ih => exact ih.next pos

end Reaches

variable {V : Type u} [Fintype V] {K : TokenKernel V} {g : List V → ℝ} {N q : ℕ}
  {W : Set (List V)}

/-- A token that is not impossible leads to a history that can be reached. -/
theorem Reaches.next_of_ne_zero (hK : IsRowStochastic K) {h w : List V} (hw : Reaches K h w)
    {b : V} (hb : K w b ≠ 0) : Reaches K h (w ++ [b]) :=
  hw.next (lt_of_le_of_ne (hK.nonneg w b) (Ne.symm hb))

/-! ### The chance of success as a score -/

/-- The expected outcome after the history `w`, for runs of `N` tokens. For an outcome with the
values `0` and `1` it is the chance of success. -/
noncomputable def chance (K : TokenKernel V) (g : List V → ℝ) (N : ℕ) (w : List V) : ℝ :=
  value K g (N - w.length) w

/-- After a complete run the chance is the outcome. -/
theorem chance_of_length_eq {w : List V} (len : w.length = N) : chance K g N w = g w := by
  rw [chance, len, Nat.sub_self, value_at_end]

/-- The chance is the mean of the chance after the next token. -/
theorem chance_eq_sum {w : List V} (lt : w.length < N) :
    chance K g N w = ∑ b, K w b * chance K g N (w ++ [b]) := by
  obtain ⟨n, hn⟩ : ∃ n, N - w.length = n + 1 := ⟨N - w.length - 1, by omega⟩
  rw [chance, hn, value_one_step]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [chance, List.length_append, List.length_singleton, show N - (w.length + 1) = n by omega]

/-- Ordered chances say that the chance of success is a score for which a better history stays
better. -/
theorem orderedChances_iff : OrderedChances K g N W q ↔ OrderedBy K (chance K g N) W q N := by
  have next (w : List V) (b : V) :
      chance K g N (w ++ [b]) = value K g (N - w.length - 1) (w ++ [b]) := by
    rw [chance, List.length_append, List.length_singleton, Nat.sub_sub]
  constructor
  · intro H w hw k hk len hq hN le z
    have key := H w hw k hk len hq hN (by rw [chance, chance, ← len] at le; exact le) z
    simpa only [next, ← len] using key
  · intro H w hw k hk len hq hN le z
    have key := H w hw k hk len hq hN (by rw [chance, chance, ← len]; exact le) z
    simpa only [next, ← len] using key

/-- The chance is the mean of the chance after an answer with the law of the kernel. -/
private theorem integral_chance {w : List V} {e : ℝ → V} (fibres : MeasurableFibres e)
    (law : IsCalibrated uniformRank e (K w)) (lt : w.length < N) :
    ∫ u, chance K g N (w ++ [e u]) ∂uniformRank = chance K g N w := by
  rw [integral_comp_eq_sum_fibres fibres fun b => chance K g N (w ++ [b]), chance_eq_sum lt]
  exact Finset.sum_congr rfl fun b _ => by rw [law b]

private theorem integrable_chance {e : ℝ → V} (fibres : MeasurableFibres e) (w : List V) :
    Integrable (fun u => chance K g N (w ++ [e u])) uniformRank :=
  integrable_comp_of_measurableFibres fibres fun b => chance K g N (w ++ [b])

/-- For almost every number the next history stays in the set. -/
private theorem ae_next_mem (closed : ∀ w ∈ W, ∀ b, K w b ≠ 0 → w ++ [b] ∈ W) {w : List V}
    (hw : w ∈ W) {e : ℝ → V} (law : IsCalibrated uniformRank e (K w)) :
    ∀ᵐ u ∂uniformRank, w ++ [e u] ∈ W := by
  filter_upwards [ae_ne_zero_of_isCalibrated law] with u hu
  exact closed w hw _ hu

/-- **Any score will do.** Suppose that for some score of histories a better history stays better,
and that at the end a better score means at least the same outcome. Then the chance of success
orders the histories too. -/
theorem OrderedBy.orderedChances {A : List V → ℝ} (order : OrderedBy K A W q N)
    (hK : IsRowStochastic K) (closed : ∀ w ∈ W, ∀ b, K w b ≠ 0 → w ++ [b] ∈ W)
    (last : ∀ w ∈ W, ∀ k ∈ W, w.length = N → k.length = N → A w ≤ A k → g w ≤ g k) :
    OrderedChances K g N W q := by
  rw [orderedChances_iff]
  choose d hd using fun w => exists_ranks (hK w) fun b => A (w ++ [b])
  have int (w : List V) : Integrable (fun u => chance K g N (w ++ [d w u])) uniformRank :=
    integrable_chance (hd w).fibres w
  -- the chance rises with the score
  have rises (n : ℕ) : ∀ w ∈ W, ∀ k ∈ W, w.length + n = N → k.length + n = N → q ≤ w.length →
      A w ≤ A k → chance K g N w ≤ chance K g N k := by
    induction n with
    | zero =>
      intro w hw k hk l l' _ le
      rw [chance_of_length_eq l, chance_of_length_eq l']
      exact last w hw k hk l l' le
    | succ n ih =>
      intro w hw k hk l l' hq le
      rw [← integral_chance (hd w).fibres (hd w).law (by omega),
        ← integral_chance (hd k).fibres (hd k).law (by omega)]
      refine integral_mono_ae (int w) (int k) ?_
      filter_upwards [ae_mem_Ico_uniformRank, ae_next_mem closed hw (hd w).law,
        ae_next_mem closed hk (hd k).law] with u hu h₁ h₂
      exact ih _ h₁ _ h₂ (by simp; omega) (by simp; omega) (by simp; omega)
        ((hd w).le_of_tails (hd k) (order w hw k hk (by omega) hq (by omega) le) hu)
  have next {w k : List V} (hw : w ∈ W) (hk : k ∈ W) (len : w.length = k.length)
      (hq : q ≤ w.length) (hN : w.length < N) (le : A w ≤ A k) :
      ∀ᵐ u ∂uniformRank, chance K g N (w ++ [d w u]) ≤ chance K g N (k ++ [d k u]) := by
    filter_upwards [ae_mem_Ico_uniformRank, ae_next_mem closed hw (hd w).law,
      ae_next_mem closed hk (hd k).law] with u hu h₁ h₂
    exact rises (N - w.length - 1) _ h₁ _ h₂ (by simp; omega) (by simp; omega) (by simp; omega)
      ((hd w).le_of_tails (hd k) (order w hw k hk len hq hN le) hu)
  have tail (w : List V) (z : ℝ) : eventMass (K w) {b | z ≤ chance K g N (w ++ [b])} =
      uniformRank.real {u | z ≤ chance K g N (w ++ [d w u])} := by
    rw [← funext (hd w).law]
    exact (measureReal_mem_eq_eventMass uniformRank (hd w).fibres
      {b | z ≤ chance K g N (w ++ [b])}).symm
  intro w hw k hk len hq hN le z
  have pointwise : ∀ᵐ u ∂uniformRank,
      chance K g N (w ++ [d w u]) ≤ chance K g N (k ++ [d k u]) := by
    rcases le_total (A w) (A k) with h | h
    · exact next hw hk len hq hN h
    · -- the scores are the other way round, so the two chances agree, and so do the next ones
      have back := next hk hw len.symm (len ▸ hq) (len ▸ hN) h
      have zero : ∫ u, (chance K g N (w ++ [d w u]) - chance K g N (k ++ [d k u])) ∂uniformRank =
          0 := by
        refine le_antisymm ?_ (integral_nonneg_of_ae (back.mono fun u h => sub_nonneg.mpr h))
        rw [integral_sub (int w) (int k), integral_chance (hd w).fibres (hd w).law hN,
          integral_chance (hd k).fibres (hd k).law (len ▸ hN)]
        exact sub_nonpos.mpr le
      filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
        (back.mono fun u h => sub_nonneg.mpr h) ((int w).sub (int k))).mp zero] with u hu
      exact (sub_eq_zero.mp hu).le
  rw [tail, tail]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (pointwise.mono fun u h hz => le_trans hz h))

/-- Fewer histories and a later start need less. -/
theorem OrderedChances.mono {W' : Set (List V)} {q' : ℕ} (H : OrderedChances K g N W q)
    (hW : W' ⊆ W) (hq : q ≤ q') : OrderedChances K g N W' q' :=
  fun w hw k hk len h => H w (hW hw) k (hW hk) len (hq.trans h)

/-- Two laws of a score with the same two values are ordered by their means. -/
private theorem tails_of_two_values {p r x y : V → ℝ} (hp : IsProbVec p) (hr : IsProbVec r)
    {lo hi : ℝ} (two : ∀ b, p b ≠ 0 → x b = lo ∨ x b = hi)
    (two' : ∀ b, r b ≠ 0 → y b = lo ∨ y b = hi) (le : ∑ b, p b * x b ≤ ∑ b, r b * y b) (z : ℝ) :
    eventMass p {b | z ≤ x b} ≤ eventMass r {b | z ≤ y b} := by
  classical
  wlog order : lo ≤ hi generalizing lo hi
  · exact this (fun b hb => (two b hb).symm) (fun b hb => (two' b hb).symm) (not_le.mp order).le
  rcases le_or_gt z lo with low | low
  · -- every possible token reaches the level
    have all : eventMass r {b | z ≤ y b} = 1 := by
      rw [eventMass_def, ← hr.sum_eq_one]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : r b = 0
      · simp [hb]
      · refine ite_eq_left (show z ≤ y b from ?_)
        rcases two' b hb with h | h <;> rw [h]
        · exact low
        · exact low.trans order
    rw [all]
    exact eventMass_le_one hp _
  rcases le_or_gt z hi with high | high
  · -- the tokens that reach the level are those with the larger value
    have mean {p x : V → ℝ} (hp : IsProbVec p) (two : ∀ b, p b ≠ 0 → x b = lo ∨ x b = hi) :
        ∑ b, p b * x b = lo + (hi - lo) * eventMass p {b | z ≤ x b} := by
      have split : ∑ b, p b * x b =
          ∑ b, (lo * p b + (hi - lo) * if b ∈ {b | z ≤ x b} then p b else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        by_cases hb : p b = 0
        · simp [hb]
        · rcases two b hb with h | h
          · have out : b ∉ {b | z ≤ x b} := fun hz => absurd (hz.trans h.le) (not_le.mpr low)
            rw [ite_eq_right out, h]
            ring
          · have reached : b ∈ {b | z ≤ x b} := high.trans h.ge
            rw [ite_eq_left reached, h]
            ring
      rw [split, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one,
        mul_one, eventMass_def]
    rw [mean hp two, mean hr two'] at le
    exact le_of_mul_le_mul_left (by linarith) (sub_pos.mpr (low.trans_le high))
  · -- no possible token reaches the level
    have none : eventMass p {b | z ≤ x b} = 0 := by
      rw [eventMass_def]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases hb : p b = 0
      · simp [hb]
      · refine ite_eq_right (show ¬ z ≤ x b from not_le.mpr ?_)
        rcases two b hb with h | h <;> rw [h]
        · exact order.trans_lt high
        · exact high
    rw [none]
    exact eventMass_nonneg hr.nonneg _

/-- **Two values at each step.** Suppose that after the histories in `W` of each length, from `q`
on, the next chance of success has at most two values. Then the chances are ordered. Every agent
whose state has only two values is of this kind. -/
theorem orderedChances_of_two_values (hK : IsRowStochastic K) (lo hi : ℕ → ℝ)
    (two : ∀ w ∈ W, q ≤ w.length → w.length < N → ∀ b, K w b ≠ 0 →
      value K g (N - w.length - 1) (w ++ [b]) = lo w.length ∨
        value K g (N - w.length - 1) (w ++ [b]) = hi w.length) : OrderedChances K g N W q := by
  intro w hw k hk len hq hN le z
  obtain ⟨n, hn⟩ : ∃ n, N - w.length = n + 1 := ⟨N - w.length - 1, by omega⟩
  have two₁ := two w hw hq hN
  have two₂ := two k hk (len ▸ hq) (len ▸ hN)
  rw [← len] at two₂
  rw [hn] at le two₁ two₂ ⊢
  rw [value_one_step, value_one_step] at le
  exact tails_of_two_values (hK w) (hK k) two₁ two₂ le z

/-- **The last step.** For an outcome with the values `0` and `1` the chances are always ordered at
the histories with one token left. -/
theorem orderedChances_last (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (hq : N ≤ q + 1) (W : Set (List V)) : OrderedChances K g N W q :=
  orderedChances_of_two_values hK (fun _ => 0) (fun _ => 1) fun w _ h₁ h₂ b _ => by
    rw [show N - w.length - 1 = 0 by omega, value_at_end]
    exact hg _

/-! ### Tables whose later steps are ranked -/

section Tables

variable [DecidableEq V] {h h' : List V}

omit [Fintype V] [DecidableEq V] in
/-- No history starts with two different histories of equal length. -/
private theorem not_prefix_of_prefix {w : List V} (len : h.length = h'.length) (ne : h ≠ h')
    (hw : h' <+: w) : ¬ h <+: w := fun hw' =>
  ne ((List.prefix_of_prefix_length_le hw' hw len.le).eq_of_length len)

/-- Two different histories of equal length have no common extension. So answers for the
extensions of the first and answers for the extensions of the second, which read one uniform
number, are entries of common tables. -/
private theorem exists_tables_of_ranking {e e' : List V → ℝ → V}
    (he : AnswersFrom (fun h => {K h}) e) (he' : AnswersFrom (fun h => {K h}) e')
    (len : h.length = h'.length) (ne : h ≠ h') :
    ∃ M : AnswerTables V, HasKernel K M ∧ ∀ w w', h <+: w → h' <+: w' → w.length = w'.length →
      tablePair M w w' = sharedNoiseTable uniformRank (e w) (e' w') := by
  classical
  let d (w : List V) : ℝ → V := if h <+: w then e w else e' w
  have fibres (w : List V) : MeasurableFibres (d w) := by
    simp only [d]
    split
    · exact (he w).1
    · exact (he' w).1
  have law (w : List V) : IsCalibrated uniformRank (d w) (K w) := by
    simp only [d]
    split
    · obtain ⟨-, p, hp, hlaw⟩ := he w
      rwa [mem_singleton_iff.mp hp] at hlaw
    · obtain ⟨-, p, hp, hlaw⟩ := he' w
      rwa [mem_singleton_iff.mp hp] at hlaw
  choose M hM pair using fun r => exists_table_of_answers uniformRank
    (d := fun g : List.Vector V r => d g.1) (fun g => fibres g.1) (p := fun g => K g.1)
    fun g => law g.1
  refine ⟨M, hM, fun w w' hw hw' hl => ?_⟩
  refine (tablePair_apply M ⟨w, rfl⟩ ⟨w', hl.symm⟩).trans ((pair _ _ _).trans ?_)
  simp only [d, hw, not_prefix_of_prefix len ne hw', ite_true, ite_false]

/-- The mean of a question under tables with the kernel `K` depends only on its values at the
histories that can be reached. -/
private theorem tableMean_congr_reached (hK : IsRowStochastic K) {M : AnswerTables V}
    (hM : HasKernel K M) {F G : List V → List V → ℝ} {k : ℕ} (len : h.length = h'.length)
    (same : ∀ w w', Reaches K h w → Reaches K h' w' → w.length = h.length + k →
      w'.length = h.length + k → F w w' = G w w') :
    tableMean M F k h h' = tableMean M G k h h' := by
  induction k generalizing h h' with
  | zero =>
    rw [tableMean_zero, tableMean_zero]
    exact same h h' .start .start rfl len.symm
  | succ k ih =>
    rw [tableMean_succ, tableMean_succ]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    by_cases zero : tablePair M h h' b b' = 0
    · rw [zero, zero_mul, zero_mul]
    · have coupled := hM.isCoupling len
      have hb : K h b ≠ 0 := fun h => zero (coupled.eq_zero_of_left_eq_zero h b')
      have hb' : K h' b' ≠ 0 := fun h => zero (coupled.eq_zero_of_right_eq_zero h b)
      rw [ih (by simp [len]) fun w w' hw hw' l l' => same w w'
        ((Reaches.start.next_of_ne_zero hK hb).trans hw)
        ((Reaches.start.next_of_ne_zero hK hb').trans hw')
        (by simp at l; omega) (by simp at l'; omega)]

/-- **The later steps are ranked.** Let `v n` be one end of the recursion with `n` tokens left.
Suppose that ranked answers attain it at all pairs of histories that can be reached and have
between one and `j` tokens left, and that some tables attain it over the first `k` steps. Then
some tables attain it over all `k + j` steps. -/
theorem exists_tables_of_ranked_steps (hK : IsRowStochastic K) {v : ℕ → List V → List V → ℝ}
    {k j : ℕ} (len : h.length = h'.length) (ne : h ≠ h')
    (first : ∃ M : AnswerTables V, HasKernel K M ∧ tableMean M (v j) k h h' = v (k + j) h h')
    (ranked : ∃ e e' : List V → ℝ → V, AnswersFrom (fun h => {K h}) e ∧
      AnswersFrom (fun h => {K h}) e' ∧ ∀ n < j, ∀ w w', Reaches K h w → Reaches K h' w' →
        w.length + (n + 1) = h.length + k + j → w'.length + (n + 1) = h.length + k + j →
          v (n + 1) w w' = ∑ b, ∑ b', sharedNoiseTable uniformRank (e w) (e' w') b b' *
            v n (w ++ [b]) (w' ++ [b'])) :
    ∃ M : AnswerTables V, HasKernel K M ∧ tableMean M (v 0) (k + j) h h' = v (k + j) h h' := by
  obtain ⟨M₁, hM₁, start⟩ := first
  obtain ⟨e, e', he, he', step⟩ := ranked
  obtain ⟨M₂, hM₂, pair⟩ := exists_tables_of_ranking he he' len ne
  -- the ranked tables attain the end at all pairs of histories with at most `j` tokens left
  have last (n : ℕ) (hn : n ≤ j) : ∀ w w', Reaches K h w → Reaches K h' w' →
      w.length + n = h.length + k + j → w'.length + n = h.length + k + j →
      tableMean M₂ (v 0) n w w' = v n w w' := by
    induction n with
    | zero => exact fun w w' _ _ _ _ => tableMean_zero _ _ _ _
    | succ n ih =>
      intro w w' hw hw' hl hl'
      rw [tableMean_succ, step n (by omega) w w' hw hw' hl hl',
        ← pair w w' hw.prefix hw'.prefix (by omega)]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
      by_cases zero : tablePair M₂ w w' b b' = 0
      · rw [zero, zero_mul, zero_mul]
      · have coupled := hM₂.isCoupling (show w.length = w'.length by omega)
        rw [ih (by omega) _ _
          (hw.next_of_ne_zero hK fun h => zero (coupled.eq_zero_of_left_eq_zero h b'))
          (hw'.next_of_ne_zero hK fun h => zero (coupled.eq_zero_of_right_eq_zero h b))
          (by simp; omega) (by simp; omega)]
  let M : AnswerTables V := fun r => if r < h.length + k then M₁ r else M₂ r
  have hM : HasKernel K M := fun r => by
    simp only [M]
    split
    · exact hM₁ r
    · exact hM₂ r
  refine ⟨M, hM, ?_⟩
  rw [tableMean_add, ← start]
  refine (tableMean_congr_reached hK hM len fun w w' hw hw' l l' => ?_).trans
    (tableMean_congr _ fun r _ hr => ite_eq_left hr)
  rw [tableMean_congr (N := M₂) _ fun r hr _ => ite_eq_right (by omega)]
  exact last j le_rfl w w' hw hw' (by omega) (by omega)

end Tables

/-- **How often a change saves a failed run, any number of steps.** Fix a row-stochastic kernel, an
outcome with the values `0` and `1`, and two different histories of equal length. If the chance of
success orders the histories after each of them from the third later token on, then every number
between `pairLow` and `pairHigh` is the chance, under some sampler with this kernel, that the run
from the first history fails and the run from the second succeeds on the same noise. For at most
four more steps the condition always holds (`orderedChances_last`). -/
theorem rescueRangeOfOrderedChances : RescueRangeOfOrderedChances.{u} := by
  intro V _ _ K hK g hg m h h' len ne order order' r hr
  by_cases short : m ≤ 2
  · exact pairRangeAttained hK (rescues g) short len ne r hr
  obtain ⟨j, rfl⟩ : ∃ j, m = 2 + j := ⟨m - 2, by omega⟩
  have rows (w : List V) := (rowEnvelope_one (hK w)).symm
  obtain ⟨⟨e, e', he, he', low⟩, d, d', hd, hd', high⟩ := exists_ranking_of_orderedBy
    (α := fun _ => 1) (α' := fun _ => 1) hK hK (fun _ => one_pos) (fun _ => one_pos)
    (fun _ => le_rfl) (fun _ => le_rfl) rows rows
    (fun w (hw : Reaches K h w) b hb => hw.next_of_ne_zero hK hb)
    (fun w (hw : Reaches K h' w) b hb => hw.next_of_ne_zero hK hb)
    (fun w => by rcases hg w with e | e <;> rw [e] <;> norm_num)
    (fun w hw => chance_of_length_eq hw) (orderedChances_iff.mp order)
    (orderedChances_iff.mp order')
  obtain ⟨M, hM, eqM⟩ := exists_tables_of_ranked_steps hK
    (v := pairLow (fun g => {K g}) (fun g => {K g}) (rescues g)) (k := 2) (j := j) len ne
    (by
      obtain ⟨M, hM, eq⟩ := exists_tables_eq_pairLow hK
        (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) j) le_rfl len ne
      exact ⟨M, hM, eq.trans (pairLow_add _ _ _ _ _ _ _).symm⟩)
    ⟨e, e', he, he', fun n hn w w' hw hw' l l' =>
      low n w hw w' hw' (by omega) (by omega) (by omega)⟩
  obtain ⟨M', hM', eqM'⟩ := exists_tables_of_ranked_steps hK
    (v := pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g)) (k := 2) (j := j) len ne
    (by
      obtain ⟨M, hM, eq⟩ := exists_tables_eq_pairHigh hK
        (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) j) le_rfl len ne
      exact ⟨M, hM, eq.trans (pairHigh_add _ _ _ _ _ _ _).symm⟩)
    ⟨d, d', hd, hd', fun n hn w w' hw hw' l l' =>
      high n w hw w' hw' (by omega) (by omega) (by omega)⟩
  exact exists_sampler_of_mem_Icc hK hM hM' (rescues g) len (by
    rwa [show tableMean M (rescues g) (2 + j) h h' = _ from eqM,
      show tableMean M' (rescues g) (2 + j) h h' = _ from eqM'])

/-! ### The least share of rescued runs -/

/-- The least chance that the first run fails and the second succeeds is at least the gain in the
chance of success. This holds for every kernel. -/
theorem max_zero_sub_le_pairLow (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1) (n : ℕ)
    (w w' : List V) : max 0 (value K g n w' - value K g n w) ≤
      pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) n w w' := by
  induction n generalizing w w' with
  | zero =>
    rw [value_at_end, value_at_end, pairLow]
    rcases hg w with e | e <;> rcases hg w' with e' | e' <;> norm_num [rescues, e, e']
  | succ n ih =>
    obtain ⟨J, hJ, eq⟩ := exists_coupling_pairLow_kernel hK (rescues g) n w w'
    rw [eq, value_one_step, value_one_step]
    refine max_le (Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun b' _ =>
      mul_nonneg (hJ.nonneg b b') ((le_max_left _ _).trans (ih _ _))) ?_
    have mean : ∑ b', K w' b' * value K g n (w' ++ [b']) - ∑ b, K w b * value K g n (w ++ [b]) =
        ∑ b, ∑ b', J b b' * (value K g n (w' ++ [b']) - value K g n (w ++ [b])) := by
      simp only [mul_sub, Finset.sum_sub_distrib]
      congr 1
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun b' _ => by rw [← hJ.col b', Finset.sum_mul]
      · exact Finset.sum_congr rfl fun b _ => by rw [← hJ.row b, Finset.sum_mul]
    rw [mean]
    exact Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
      mul_le_mul_of_nonneg_left ((le_max_right _ _).trans (ih _ _)) (hJ.nonneg b b')

/-- **One uniform number per step.** Let the chance of success order the histories in `W`, and let
the sampler list the tokens by the chance of success after them, best first. Then for two
histories in `W` of equal length the chance that the first run fails and the second succeeds is
the gain in the chance of success, or zero. -/
theorem pairMean_of_ranks (hg : ∀ h, g h = 0 ∨ g h = 1)
    (closed : ∀ w ∈ W, ∀ b, K w b ≠ 0 → w ++ [b] ∈ W) (order : OrderedChances K g N W q)
    {d : List V → ℝ → V} (hd : ∀ w, Ranks (fun b => chance K g N (w ++ [b])) (K w) (d w))
    (n : ℕ) {w w' : List V} (hw : w ∈ W) (hw' : w' ∈ W) (len : w.length + n = N)
    (len' : w'.length + n = N) (hq : q ≤ w.length) :
    pairMean uniformRank d (rescues g) n w w' = max 0 (chance K g N w' - chance K g N w) := by
  have better := orderedChances_iff.mp order
  induction n generalizing w w' with
  | zero =>
    rw [pairMean_zero, chance_of_length_eq len, chance_of_length_eq len']
    rcases hg w with e | e <;> rcases hg w' with e' | e' <;> norm_num [rescues, e, e']
  | succ n ih =>
    have next : ∀ᵐ u ∂uniformRank,
        pairMean uniformRank d (rescues g) n (w ++ [d w u]) (w' ++ [d w' u]) =
          max 0 (chance K g N (w' ++ [d w' u]) - chance K g N (w ++ [d w u])) := by
      filter_upwards [ae_next_mem closed hw (hd w).law, ae_next_mem closed hw' (hd w').law]
        with u h₁ h₂
      exact ih h₁ h₂ (by simp; omega) (by simp; omega) (by simp; omega)
    rw [pairMean_succ fun k => (hd k).fibres, integral_congr_ae next]
    rcases le_total (chance K g N w) (chance K g N w') with le | le
    · rw [max_eq_right (sub_nonneg.mpr le),
        ← integral_chance (hd w).fibres (hd w).law (by omega),
        ← integral_chance (hd w').fibres (hd w').law (by omega),
        ← integral_sub (integrable_chance (hd w').fibres w') (integrable_chance (hd w).fibres w)]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_Ico_uniformRank] with u hu
      exact max_eq_right (sub_nonneg.mpr ((hd w).le_of_tails (hd w')
        (better w hw w' hw' (by omega) hq (by omega) le) hu))
    · rw [max_eq_left (sub_nonpos.mpr le)]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [ae_mem_Ico_uniformRank] with u hu
      exact max_eq_left (sub_nonpos.mpr ((hd w').le_of_tails (hd w)
        (better w' hw' w hw (by omega) (by omega) (by omega) le) hu))

/-- **The least share of rescued runs.** Fix a row-stochastic kernel, an outcome with the values `0`
and `1`, and two histories of equal length. If the chance of success orders all histories after
the two, then the least chance that the run from the first fails and the run from the second
succeeds is the gain in the chance of success, or zero. The sampler that lists the tokens by the
chance of success after them and reads one uniform number per step attains it. With this sampler
the run from the history with the better chance never fails where the other run succeeds. -/
theorem leastRescueOfOrderedChances : LeastRescueOfOrderedChances.{u} := by
  intro V _ _ K hK g hg m h h' len order
  choose d hd using fun w => exists_ranks (hK w) fun b => chance K g (h.length + m) (w ++ [b])
  have sampler : IsSampler K (h.length + m) uniformRank d :=
    ⟨fun w => (hd w).fibres, fun w _ => (hd w).law⟩
  have closed : ∀ w ∈ {w | Reaches K h w ∨ Reaches K h' w}, ∀ b, K w b ≠ 0 →
      w ++ [b] ∈ {w | Reaches K h w ∨ Reaches K h' w} := fun w hw b hb =>
    hw.imp (fun hw => hw.next_of_ne_zero hK hb) fun hw => hw.next_of_ne_zero hK hb
  have here : chance K g (h.length + m) h = value K g m h := by
    rw [chance, Nat.add_sub_cancel_left]
  have here' : chance K g (h.length + m) h' = value K g m h' := by
    rw [chance, len, Nat.add_sub_cancel_left]
  have mean := pairMean_of_ranks hg closed order hd m (.inl .start) (.inr .start) rfl
    (by omega) le_rfl
  have back := pairMean_of_ranks hg closed order hd m (.inr .start) (.inl .start) (by omega)
    rfl (by omega)
  rw [here, here'] at mean back
  refine ⟨le_antisymm ?_ (max_zero_sub_le_pairLow hK hg m h h'), d, sampler, mean, fun le => ?_⟩
  · rw [← mean]
    exact (pairMean_mem_Icc hK (rescues g) len sampler).1
  · exact back.trans (max_eq_left (sub_nonpos.mpr le))

end WhichStep.Replay
