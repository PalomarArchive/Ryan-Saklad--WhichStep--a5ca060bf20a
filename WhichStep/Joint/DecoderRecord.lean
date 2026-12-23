module

public import WhichStep.Joint.DecoderRecordStatement
public import WhichStep.Joint.FrequencyGap
public import WhichStep.Joint.LinkedPathsClear
public import WhichStep.Joint.LinkedPathsStates
public import WhichStep.Joint.QuantileRows
public import WhichStep.Joint.RowMean

/-! # The least chance of blaming the first step of one record

With independent steps, only the complete row of the second step matters. It has to keep the
recorded zero, so an answer after another first token is good with probability at least
`1 - (1 - p) / α`, where `p` is its probability under the kernel and `α` that of the recorded zero.
One uniform number for the whole row attains this bound for all first tokens at once
(`isLeast_some_reply`).

With linked steps, the two backward marks bound the chance. The later zeros of the record have a
mass `m`. The good answers after `3` have at most the mass `1 - m`, and so have those after `2`. So
both fit beside the record, and the lower mark at the root is zero.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling
open Replay Linked

/-! ### Independent steps: one good answer of one step -/

section Reply

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

open Classical in
/-- **The least chance of a good answer.** At step `r` every history `x` in `B` has a set `good x`
of good answers, and the recorded history is not in `B`. Let `x₀` be a history in `B` whose good
answers have the largest probability `p`, and let `α` be the probability of the recorded token. Over
all possible laws of the complete row given the run, the least probability that some history in `B`
gets a good answer is the positive part of `1 - (1 - p) / α`. -/
theorem isLeast_some_reply (hK : IsRowStochastic K) (hs : Observed K s) {r : Fin T}
    {B : Finset (Fin r → V)} (out : past s r ∉ B) (good : (Fin r → V) → Set V) {x₀ : Fin r → V}
    (mem : x₀ ∈ B) (best : ∀ x ∈ B, eventMass (K (List.ofFn x)) (good x) ≤
      eventMass (K (List.ofFn x₀)) (good x₀)) :
    IsLeast ((fun q => eventMass q {z : StepRow V r | ∃ x ∈ B, z x ∈ good x}) ''
        {q | PosteriorRow K s r q})
      (max 0 (1 - (1 - eventMass (K (List.ofFn x₀)) (good x₀)) / K (before [] s r) (s r))) := by
  classical
  have α0 := hs r
  have α1 := (hK (before [] s r)).le_one (s r)
  set α := K (before [] s r) (s r)
  set p := eventMass (K (List.ofFn x₀)) (good x₀)
  have lower {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q) :
      max 0 (1 - (1 - p) / α) ≤ eventMass q {z : StepRow V r | ∃ x ∈ B, z x ∈ good x} := by
    refine max_le (eventMass_nonneg hq.law.nonneg _) ?_
    have cap := eventMass_le_div_of_mem_rowEnvelope (Frequency.answer_mem_envelope hs hq x₀)
      (good x₀)ᶜ
    rw [eventMass_pushMass, eventMass_compl_eq (hK _), Set.preimage_compl,
      eventMass_compl_eq hq.law] at cap
    have sub : eventMass q ((fun z : StepRow V r => z x₀) ⁻¹' good x₀) ≤
        eventMass q {z : StepRow V r | ∃ x ∈ B, z x ∈ good x} :=
      eventMass_mono hq.law.nonneg fun z hz => ⟨x₀, mem, hz⟩
    linarith
  refine ⟨?_, by rintro _ ⟨q, hq, rfl⟩; exact lower hq⟩
  -- one uniform number, bad answers first
  let c (x : Fin r → V) (b : V) : ℝ := if b ∈ good x then 1 else 0
  obtain ⟨q, hq, Z, fibres, law, eq⟩ := Quantile.exists_lowRow hK hs r c
  refine ⟨q, hq, le_antisymm ?_ (lower hq)⟩
  have mass : eventMass q {z : StepRow V r | ∃ x ∈ B, z x ∈ good x} =
      uniformRank.real {t | ∃ x ∈ B, Z t x ∈ good x} := by
    refine Eq.trans ?_ (measureReal_mem_eq_eventMass uniformRank fibres
      {z : StepRow V r | ∃ x ∈ B, z x ∈ good x}).symm
    exact congrArg (eventMass · _) (funext fun z => (law z).symm)
  have late : ∀ᵐ t ∂uniformRank,
      t ∈ {t | ∃ x ∈ B, Z t x ∈ good x} → t ∈ Set.Ico ((1 - p) / α) 1 := by
    have inside : ∀ᵐ t ∂uniformRank, t ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [← volume_restrict_Ioo_eq_uniformRank]
      exact ae_restrict_mem measurableSet_Ioo
    filter_upwards [eq, inside] with t score ht
    rintro ⟨x, hx, yes⟩
    refine ⟨?_, ht.2⟩
    have value := score x
    rw [rowQuantile, ite_eq_right fun e : x = past s r => out (e ▸ hx),
      show c x (Z t x) = 1 from ite_eq_left yes] at value
    by_contra! early
    rw [lt_div_iff₀ α0, mul_comm] at early
    have bad : ∑ b with c x b ≤ 0, K (List.ofFn x) b =
        1 - eventMass (K (List.ofFn x)) (good x) := by
      rw [← eventMass_compl_eq (hK _), eventMass_eq_sum_filter]
      refine Finset.sum_congr (Finset.filter_congr fun b _ => ?_) fun _ _ => rfl
      by_cases hb : b ∈ good x <;> simp [c, hb]
    have small := (Quantile.scoreQuantile_le_iff (c := c x) (x := 0) (hK (List.ofFn x))
      (mul_pos α0 ht.1) ((mul_le_of_le_one_left ht.1.le α1).trans ht.2.le)).mpr
        (by rw [bad]; linarith [best x hx])
    rw [← value] at small
    exact absurd small (by norm_num)
  have le : uniformRank {t | ∃ x ∈ B, Z t x ∈ good x} ≤ ENNReal.ofReal (1 - (1 - p) / α) :=
    (measure_mono_ae late).trans ((Measure.restrict_apply_le _ _).trans_eq Real.volume_Ico)
  refine mass.trans_le ?_
  rw [measureReal_def]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top le).trans_eq ?_
  rw [ENNReal.toReal_ofReal', max_comm]

open Classical in
/-- A condition on the answers of one step has the same least probability over all samplers with
independent steps as over the possible laws of this one row. -/
theorem isLeast_attainable_row [Inhabited V] (hK : IsRowStochastic K) (hs : Observed K s)
    (r : Fin T) (E : StepRow V r → Prop) {lo : ℝ}
    (least : IsLeast ((fun q => eventMass q {z : StepRow V r | E z}) ''
      {q | PosteriorRow K s r q}) lo) :
    IsLeast (attainable K s fun u => E fun x => u (List.ofFn x)) lo := by
  classical
  rw [attainable_eq_image hK hs]
  constructor
  · obtain ⟨q, hq, value⟩ := least.1
    obtain ⟨q', hq'⟩ := exists_posteriorRow hK hs
    have all (i : Fin T) : PosteriorRow K s i (Function.update q' r q i) := by
      by_cases e : i = r
      · subst e
        rw [Function.update_self]
        exact hq
      · rw [Function.update_of_ne e]
        exact hq' i
    refine ⟨Function.update q' r q, all, ?_⟩
    have one := rowMean_row (fun i => (all i).law) r E
    rw [Function.update_self] at one
    exact one.trans value
  · rintro _ ⟨q, hq, rfl⟩
    exact (least.2 ⟨q r, hq r, rfl⟩).trans_eq (rowMean_row (fun i => (hq i).law) r E).symm

end Reply

/-! ### Linked steps: bounds for the lower mark -/

namespace Linked

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {Q : (Fin T → V) → (Fin T → V) → Prop}

/-- The lower mark is at most the mass of the recorded answers. -/
theorem lower_le_mass (hK : IsRowStochastic K) (n : ℕ) {h : List V} (z : List V)
    (len : h.length + n = T) : lower K s Q n h z ≤ recordMass K s h := by
  classical
  obtain ⟨M, hM, low⟩ := exists_lower (s := s) (Q := Q) hK n z len
  have pos := eventMass_nonneg hM.nonneg (Fails s Q n h z)
  linarith

/-- **Off the recorded path.** The lower mark is at most the probability of the answers after which
some transcript may still succeed. -/
theorem lower_le_answers (hK : IsRowStochastic K) {n : ℕ} {h z : List V}
    (len : h.length + (n + 1) = T) (off : ¬ h <+: List.ofFn s) (good : Finset V)
    (none : ∀ b ∉ good, ∀ a, lower K s Q n (h ++ [a]) (z ++ [b]) = 0) :
    lower K s Q (n + 1) h z ≤ ∑ b ∈ good, K h b := by
  classical
  have all : agreeing s h = Set.univ :=
    Set.eq_univ_of_forall fun b i e => (off (e ▸ recorded_prefix s i)).elim
  have child (a : V) : recordMass K s (h ++ [a]) = 1 :=
    recordMass_off fun on => off ((List.prefix_append h [a]).trans on)
  have short (a : V) : (h ++ [a]).length + n = T := by simp; omega
  rw [lower, leastChild_off off, all]
  simp only [Set.mem_univ, Finset.filter_true, child]
  have rule : ∑ b ∈ good, K h b = ∑ b, if b ∈ good then K h b else 0 := by simp
  rw [rule]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases hb : b ∈ good
  · rw [ite_eq_left hb]
    refine mul_le_of_le_one_right ((hK h).nonneg b) (sub_le_self 1 (le_ciInf fun a => ?_))
    rw [← child a]
    exact sub_nonneg.mpr (lower_le_mass hK n _ (short a))
  · simp [hb, none b hb]

/-- **On the recorded path.** If nothing succeeds after the recorded token, and the marks after all
other tokens leave room for the later recorded answers, then the lower mark is zero. -/
theorem lower_recorded_le (hK : IsRowStochastic K) (i : Fin T) {n : ℕ} {z : List V}
    (same : lower K s Q n (before [] s i ++ [s i]) (z ++ [s i]) = 0)
    (room : ∀ a, a ≠ s i → lower K s Q n (before [] s i ++ [a]) (z ++ [s i]) ≤
      1 - recordMass K s (before [] s i ++ [s i])) :
    lower K s Q (n + 1) (before [] s i) z ≤ 0 := by
  classical
  rw [lower, leastChild_recorded hK, agreeing_recorded]
  refine Finset.sum_nonpos fun b mem => ?_
  obtain rfl : b = s i := by simpa using mem
  refine mul_nonpos_of_nonneg_of_nonpos ((hK _).nonneg _) (sub_nonpos.mpr (le_ciInf fun a => ?_))
  by_cases ha : a = s i
  · rw [ha, same, sub_zero]
  · rw [recordMass_off (mt (recorded_child s i a).mp ha)]
    linarith [room a ha]

end Linked

/-! ### The record -/

namespace CountDown

/-- The history before the second step. -/
theorem history_one {V : Type} (x : Fin 3 → V) : before [] x 1 = [x 0] := by
  simp [before, List.ofFn_succ]

/-- The history before the third step. -/
theorem history_two {V : Type} (x : Fin 3 → V) : before [] x 2 = [x 0, x 1] := by
  simp [before, List.ofFn_succ]

/-- The falling triples start with `3` or `2`. -/
theorem falling_table : ∀ a b c : Fin 4, b < a → c < b →
    a = 3 ∧ (b = 1 ∨ b = 2) ∨ a = 2 ∧ b = 1 := by decide

/-- The transcripts that repair the record if only the first token may be edited. -/
theorem repairs_iff (x z : Fin 3 → Fin 4) : Repairs record falling start x z ↔
    (x 1 < x 0 ∧ x 2 < x 1) ∧ (x 1 = 0 ∨ x 1 = z 1) ∧ (x 2 = 0 ∨ x 2 = z 2) := by
  have win : falling (List.ofFn x) = true ↔ x 1 < x 0 ∧ x 2 < x 1 := by
    simp [List.ofFn_succ, falling]
  have inside : edits record x z ⊆ (start : Set (Fin 3)) ↔
      (x 1 = 0 ∨ x 1 = z 1) ∧ (x 2 = 0 ∨ x 2 = z 2) := by
    constructor
    · intro sub
      have held (i : Fin 3) (ne : i ≠ 0) : x i = 0 ∨ x i = z i := by
        by_contra no
        rw [not_or] at no
        exact ne (by simpa using sub (show i ∈ edits record x z from no))
      exact ⟨held 1 (by decide), held 2 (by decide)⟩
    · rintro ⟨one, two⟩ i ⟨ne, ne'⟩
      fin_cases i
      · simp
      · exact (one.elim ne ne').elim
      · exact (two.elim ne ne').elim
  rw [Repairs, win, inside]

variable {K : TokenKernel (Fin 4)}

/-- The record has positive probability. -/
theorem observed (rows : RecordedRows K) : Observed K record := by
  have two : 0 < K [0] 0 := by rw [rows.second]; norm_num
  have three : 0 < K [0, 0] 0 := by rw [rows.third]; norm_num
  intro i
  fin_cases i
  · change 0 < K (before [] record 0) 0
    rw [before_zero]
    exact rows.first
  · change 0 < K (before [] record 1) 0
    rw [history_one]
    exact two
  · change 0 < K (before [] record 2) 0
    rw [history_two]
    exact three

/-- **When the first step passes.** The number after `3` has to be `2`, or the number after `2` has
to be `1`. The final zero can be held. -/
theorem pass_first_iff (never : K [3] 1 = 0) {u : List (Fin 4) → Fin 4} (legal : Legal K record u) :
    Pass falling start u ↔ u [3] = 2 ∨ u [2] = 1 := by
  rw [pass_iff_somePath rfl ⟨legal.factual, legal.2⟩]
  simp only [SomePath, repairs_iff, Linked.answers, history_one, history_two]
  constructor
  · rintro ⟨x, ⟨down, down'⟩, second, _⟩
    have natural : x 1 = u [x 0] := second.resolve_left fun e => by
      rw [e] at down'
      exact Fin.not_lt_zero _ down'
    rcases falling_table _ _ _ down down' with ⟨first, b | b⟩ | ⟨first, b⟩
    · rw [first, b] at natural
      have pos := (legal.1 [3] (by decide)).1
      rw [← natural, never] at pos
      exact absurd pos (lt_irrefl 0)
    · rw [first, b] at natural
      exact .inl natural.symm
    · rw [first, b] at natural
      exact .inr natural.symm
  · rintro (e | e)
    · exact ⟨![3, 2, 0], ⟨by decide, by decide⟩, .inr e.symm, .inl rfl⟩
    · exact ⟨![2, 1, 0], ⟨by decide, by decide⟩, .inr e.symm, .inl rfl⟩

/-- The history `3`. -/
def afterThree : Fin (1 : Fin 3) → Fin 4 := fun _ => 3

/-- The history `2`. -/
def afterTwo : Fin (1 : Fin 3) → Fin 4 := fun _ => 2

/-- **Independent steps.** The least probability that the first step passes. -/
theorem isLeast_independent (hK : IsRowStochastic K) (rows : RecordedRows K) :
    IsLeast (attainable K record (Pass falling start)) (64708 / 363361) := by
  classical
  have hs := observed rows
  have apart : afterThree ≠ afterTwo := fun e => by
    have := congrFun e ⟨0, by decide⟩
    exact absurd this (by decide)
  let good (x : Fin (1 : Fin 3) → Fin 4) : Set (Fin 4) := if x = afterTwo then {1} else {2}
  have two : eventMass (K (List.ofFn afterTwo)) (good afterTwo) = 0.402694 := by
    rw [show good afterTwo = {1} from ite_eq_left rfl, eventMass_singleton]
    exact rows.one_after_two
  have three : eventMass (K (List.ofFn afterThree)) (good afterThree) = 0.366195 := by
    rw [show good afterThree = {2} from ite_eq_right apart, eventMass_singleton]
    exact rows.two_after_three
  have least := isLeast_some_reply hK hs (r := 1) (B := {afterThree, afterTwo}) (by
      have other (y : Fin (1 : Fin 3) → Fin 4) (ne : y ⟨0, by decide⟩ ≠ 0) : past record 1 ≠ y :=
        fun e => ne (congrFun e ⟨0, by decide⟩).symm
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨other _ (by decide), other _ (by decide)⟩)
    good (x₀ := afterTwo) (by simp) (by
      intro x mem
      rcases Finset.mem_insert.mp mem with rfl | mem
      · rw [two, three]
        norm_num
      · rw [Finset.mem_singleton.mp mem])
  have zero : K (before [] record 1) (record 1) = 0.726722 := by
    rw [history_one]
    exact rows.second
  have value : max 0 (1 - (1 - (0.402694 : ℝ)) / 0.726722) = 64708 / 363361 := by
    rw [max_eq_right] <;> norm_num
  have event : {z : StepRow (Fin 4) (1 : Fin 3) | ∃ x ∈ ({afterThree, afterTwo} : Finset _),
      z x ∈ good x} = {z | z afterThree = 2 ∨ z afterTwo = 1} := by
    ext z
    simp [good, apart]
  rw [two, zero, value, event] at least
  rw [attainable_congr fun u legal => pass_first_iff rows.one_after_three legal]
  exact isLeast_attainable_row hK hs 1 (fun z => z afterThree = 2 ∨ z afterTwo = 1) least

/-! ### The marks of the record -/

/-- The two later zeros of the record. -/
theorem mass_later (rows : RecordedRows K) :
    recordMass K record [0] = 0.726722 * 0.783432 := by
  have one := recordMass_step K record 1
  have two := recordMass_step K record 2
  rw [history_one] at one
  rw [history_two] at two
  rw [recordMass_leaf (h := [record 0, record 1] ++ [record 2]) rfl, mul_one] at two
  change recordMass K record [0] = K [0] 0 * recordMass K record [0, 0] at one
  change recordMass K record [0, 0] = K [0, 0] 0 at two
  rw [one, two, rows.second, rows.third]

/-- After the first token `0` or `1` nothing succeeds. -/
theorem lower_low (hK : IsRowStochastic K) {a : Fin 4} (low : a = 0 ∨ a = 1) :
    lower K record (Repairs record falling start) 2 [a] [0] = 0 := by
  refine (marks_zero hK fun x y lx ly => ?_).1
  obtain ⟨b, c, rfl⟩ := List.length_eq_two.mp lx
  obtain ⟨b', c', rfl⟩ := List.length_eq_two.mp ly
  rw [repairs_iff]
  rintro ⟨⟨down, down'⟩, -⟩
  change b < a at down
  change c < b at down'
  rcases falling_table a b c down down' with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact absurd low (by decide)

/-- After two tokens a success needs the natural answer at the second step. -/
theorem lower_second (hK : IsRowStochastic K) {a a' b' : Fin 4}
    (no : ¬ (a = 3 ∧ (b' = 1 ∨ b' = 2) ∨ a = 2 ∧ b' = 1)) :
    lower K record (Repairs record falling start) 1 ([a] ++ [a']) ([0] ++ [b']) = 0 := by
  refine (marks_zero hK fun x y lx ly => ?_).1
  obtain ⟨c, rfl⟩ := List.length_eq_one_iff.mp lx
  obtain ⟨c', rfl⟩ := List.length_eq_one_iff.mp ly
  rw [repairs_iff]
  rintro ⟨⟨down, down'⟩, second, -⟩
  change a' < a at down
  change c < a' at down'
  change a' = 0 ∨ a' = b' at second
  obtain rfl : a' = b' := second.resolve_left fun e => by
    rw [e] at down'
    exact Fin.not_lt_zero _ down'
  exact no (falling_table a a' c down down')

/-- **Linked steps.** The lower mark of the first step is zero. -/
theorem lower_first_le (hK : IsRowStochastic K) (rows : RecordedRows K) :
    lower K record (Repairs record falling start) 3 [] [] ≤ 0 := by
  have root := lower_recorded_le (s := record) (Q := Repairs record falling start) (n := 2)
    (z := []) hK (0 : Fin 3)
  rw [before_zero] at root
  refine root (lower_low hK (.inl rfl)) fun a ne => ?_
  change lower K record (Repairs record falling start) 2 [a] [0] ≤ 1 - recordMass K record [0]
  rw [mass_later rows]
  have off (b : Fin 4) (nb : b ≠ 0) : ¬ [b] <+: List.ofFn record := fun on => by
    have head := List.prefix_iff_eq_take.mp on
    exact nb (by simpa [List.ofFn_succ, record] using head)
  have two : lower K record (Repairs record falling start) 2 [2] [0] ≤
      ∑ b ∈ ({1} : Finset (Fin 4)), K [2] b :=
    lower_le_answers (n := 1) (h := [2]) (z := [0]) hK rfl (off 2 (by decide)) {1}
      fun b hb a' => lower_second (a := 2) (a' := a') (b' := b) hK (by simpa using hb)
  have three : lower K record (Repairs record falling start) 2 [3] [0] ≤
      ∑ b ∈ ({1, 2} : Finset (Fin 4)), K [3] b :=
    lower_le_answers (n := 1) (h := [3]) (z := [0]) hK rfl (off 3 (by decide)) {1, 2}
      fun b hb a' => lower_second (a := 3) (a' := a') (b' := b) hK (by simpa using hb)
  rw [Finset.sum_singleton, rows.one_after_two] at two
  rw [Finset.sum_pair (by decide), rows.one_after_three, rows.two_after_three] at three
  have cases : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by revert a; decide
  rcases cases with rfl | rfl | rfl | rfl
  · exact absurd rfl ne
  · rw [lower_low hK (.inr rfl)]
    norm_num
  · exact two.trans (by norm_num)
  · exact three.trans (by norm_num)

/-- The lower mark of the first step is zero. -/
theorem lower_first (hK : IsRowStochastic K) (rows : RecordedRows K) :
    lower K record (Repairs record falling start) 3 [] [] = 0 := by
  refine le_antisymm (lower_first_le hK rows) ?_
  have hs := observed rows
  obtain ⟨Ω, _, P, f, _, _, eq⟩ := lower_mem hK hs (Repairs record falling start)
  by_contra! neg
  have below := div_neg_of_neg_of_pos neg (recordMass_pos hs [])
  rw [← eq] at below
  exact absurd below (not_lt.mpr measureReal_nonneg)

/-! ### The published rows -/

/-- Every published row adds up to one million. -/
theorem publishedRow_sum (h : List (Fin 4)) : ∑ a, publishedRow h a = 1000000 := by
  unfold publishedRow
  split <;> simp [Fin.sum_univ_four]

/-- The published rows are probabilities. -/
theorem published_stochastic : IsRowStochastic published := fun h => by
  refine ⟨fun a => by unfold published; positivity, ?_⟩
  have total := congrArg (Nat.cast (R := ℝ)) (publishedRow_sum h)
  push_cast at total
  simp only [published]
  rw [← Finset.sum_div, total]
  norm_num

/-- The published rows have the entries that matter for the record. -/
theorem published_rows : RecordedRows published := by
  constructor <;> norm_num [published, publishedRow]

end CountDown

open CountDown in
/-- **How seldom the first step can be blamed.** -/
theorem decoder_record : DecoderRecord := by
  refine ⟨⟨published_stochastic, observed published_rows, published_rows⟩, ⟨by norm_num, ?_⟩,
    fun {K} hK rows => ?_⟩
  · rw [abs_lt]
    constructor <;> norm_num
  have hs := observed rows
  have low :
      lower K record (Repairs record falling CountDown.start) 3 [] [] / recordMass K record [] = 0 := by
    rw [lower_first hK rows, zero_div]
  refine ⟨rfl, fun u legal => pass_first_iff rows.one_after_three legal,
    isLeast_independent hK rows, ⟨mass_later rows, by rw [mass_later rows]; norm_num⟩, ⟨?_, ?_⟩,
    fun v => ⟨isLeast_blameChances (isLeast_independent hK rows) v, ?_⟩⟩
  · have mem := lower_mem hK hs (Repairs record falling CountDown.start)
    rw [low] at mem
    rwa [linkedValues_congr fun u hu => pass_iff_somePath rfl hu CountDown.start]
  · rintro _ ⟨Ω, _, P, f, _, _, rfl⟩
    exact measureReal_nonneg
  · have least := ((linked_clear hK hs (g := falling) rfl).1 v).1 CountDown.start
    rw [low] at least
    simpa using least

end WhichStep.Joint
