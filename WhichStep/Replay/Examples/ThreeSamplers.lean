module

public import WhichStep.Basic.Relabeling
public import WhichStep.Replay.Examples.CreditOfOppositeRuns
public import WhichStep.Replay.PointOfNoReturn

/-! # One failed run under three samplers

This is the agent of `oppositeBlame`. The first two steps are fair bits, and the third step has the
tokens `0`, `1` and `2`. The run `1, 1, 0` fails.

| first two tokens | `0` | `1` | `2` | success when the last token is |
|---|---|---|---|---|
| `1, 1` | `1/6` | `4/6` | `1/6` | never |
| `1, 0` | `1/6` | `2/6` | `3/6` | `0` or `1` |
| `0, 0` or `0, 1` | `1/6` | `2/6` | `3/6` | `2` |

A sampler that reads only the next-token law has two blames here, and they add up to one. The blame
of the first step is the chance that a noise that gives `0` after `1, 1` gives `2` after the change
(`blames_eq_lastToken`).

* *Inverse CDF in the order `0, 1, 2`*: blames `0` and `1`. *In the order `1, 0, 2`*: blames `1` and
  `0` (`orderedBlames`). `threeSeeds` shows for these two that every single kept seed says so.
* *Gumbel-max*: a kept seed gives `0` with probability `3/4` and `2` with probability `1/4`, so the
  blames are `1/4` and `3/4` (`gumbelSeeds`). For every sampler it takes six seeds on average to
  bring the last token back (`keptSeed_law`).

The point of no return of this run is its second token. But in the order `1, 0, 2` no change of the
second token saves the run (`noReturn_after_two`). So the step that loses the last chance need not
be a step to repair.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres agreementCell clocks cumulative draw
  draw_isCalibratedOn draw_measurableFibres draw_respects inverseCDF inverseCDF_eq_iff
  inverseCDF_law inverseCDF_measurableFibres inverseCell raceTable raceTable_coupling
  raceTable_diag_eq raceTable_eq_sharedNoiseTable raceTable_eq_winner sharedNoiseTable uniformRank
  winner)
open Basic.Sequence (before tapeLaw)
open Basic.Relabeling.IDOrder (orderedDraw)

universe v

/-! ### Samplers that read only the next-token law -/

section LawSamplers

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {S : (Fin 3 → ℝ) → U → Fin 3}

omit [IsProbabilityMeasure μ] in
/-- A sampler that reads only the next-token law and is exact for every law is a sampler for this
agent. -/
theorem isSampler_orderKernel (fibres : ∀ p, IsProbVec p → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) :
    IsSampler orderKernel 3 μ fun h => S (orderKernel h) :=
  ⟨fun h => fibres _ (orderKernel_stochastic h),
    fun h _ => exact_law _ (orderKernel_stochastic h)⟩

omit [IsProbabilityMeasure μ] in
/-- What a noise that gives the last token of the run gives after two changed bits. -/
private theorem lastRow (hS : IsSampler orderKernel 3 μ fun h => S (orderKernel h))
    {x y : Fin 3} (ne : [x, y] ≠ [1, 1]) (c : Fin 3) :
    posteriorKernel μ (fun h => S (orderKernel h)) orderRun (fun h => S (orderKernel h))
        [x, y] c =
      6 * μ.real {z | S ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧ S ![1 / 6, 2 / 6, 3 / 6] z = c} := by
  have key := posteriorKernel_eq_div hS orderRun (fun h => S (orderKernel h))
    (h := [x, y]) (by simp) c
  have old : before [] orderRun ⟨[x, y].length, by simp⟩ = [1, 1] := rfl
  have token : orderRun ⟨[x, y].length, by simp⟩ = 0 := rfl
  have row : orderKernel [1, 1] = ![1 / 6, 4 / 6, 1 / 6] := by simp [orderKernel]
  have row' : orderKernel [x, y] = ![1 / 6, 2 / 6, 3 / 6] := by simp [orderKernel, ne]
  rw [key, old, token, sharedNoiseTable, row, row']
  simp only [Matrix.cons_val_zero]
  ring

omit [IsProbabilityMeasure μ] in
/-- After a change of the first bit the second bit stays, because its law does not change. -/
private theorem middleRow (hS : IsSampler orderKernel 3 μ fun h => S (orderKernel h))
    (c : Fin 3) :
    posteriorKernel μ (fun h => S (orderKernel h)) orderRun (fun h => S (orderKernel h))
        [0] c = if c = 1 then 1 else 0 := by
  have key := posteriorKernel_eq_div hS orderRun (fun h => S (orderKernel h))
    (h := [0]) (by simp) c
  have old : before [] orderRun ⟨[(0 : Fin 3)].length, by simp⟩ = [1] := rfl
  have token : orderRun ⟨[(0 : Fin 3)].length, by simp⟩ = 1 := rfl
  have row : orderKernel [1] = ![1 / 2, 1 / 2, 0] := by simp [orderKernel]
  have row' : orderKernel [0] = ![1 / 2, 1 / 2, 0] := by simp [orderKernel]
  have law := hS.law [1] (by simp) 1
  rw [key, old, token, sharedNoiseTable, row']
  simp only [row] at law ⊢
  split_ifs with same
  · subst same
    simp only [and_self, law]
    norm_num
  · have none : {z | S ![1 / 2, 1 / 2, 0] z = 1 ∧ S ![1 / 2, 1 / 2, 0] z = c} = ∅ := by
      ext z
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
      exact fun one other => same (other.symm.trans one)
    rw [none, measureReal_empty, zero_div]

/-- **Both blames are chances of one seed.** Take a sampler that reads only the next-token law. The
blame of the first step is the chance that a noise that gives the token `0` from the law
`1/6, 4/6, 1/6` gives the token `2` from the law `1/6, 2/6, 3/6`. The blame of the second step is
the chance that it gives `0` or `1`. -/
theorem blames_eq_lastToken (fibres : ∀ p, IsProbVec p → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) :
    blame μ (fun h => S (orderKernel h)) orderOutcome orderRun 0 0 =
        6 * μ.real {z | S ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧ S ![1 / 6, 2 / 6, 3 / 6] z = 2} ∧
      blame μ (fun h => S (orderKernel h)) orderOutcome orderRun 1 0 =
        6 * μ.real {z | S ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧ S ![1 / 6, 2 / 6, 3 / 6] z = 0} +
          6 * μ.real {z | S ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧ S ![1 / 6, 2 / 6, 3 / 6] z = 1} := by
  have hS := isSampler_orderKernel fibres exact_law
  constructor
  · rw [blame_eq_value hS orderRun_pos]
    change value _ orderOutcome 2 [0] = _
    simp only [value_one_step, value_at_end, Fin.sum_univ_three, List.cons_append, List.nil_append,
      middleRow hS]
    have last0 : orderOutcome [0, 1, 0] = 0 := by simp [orderOutcome]
    have last1 : orderOutcome [0, 1, 1] = 0 := by simp [orderOutcome]
    have last2 : orderOutcome [0, 1, 2] = 1 := by simp [orderOutcome]
    rw [last0, last1, last2, lastRow hS (x := 0) (y := 1) (by decide) 2]
    norm_num
  · rw [blame_eq_value hS orderRun_pos]
    change value _ orderOutcome 1 [1, 0] = _
    simp only [value_one_step, value_at_end, Fin.sum_univ_three, List.cons_append, List.nil_append]
    have last0 : orderOutcome [1, 0, 0] = 1 := by simp [orderOutcome]
    have last1 : orderOutcome [1, 0, 1] = 1 := by simp [orderOutcome]
    have last2 : orderOutcome [1, 0, 2] = 0 := by simp [orderOutcome]
    rw [last0, last1, last2, lastRow hS (x := 1) (y := 0) (by decide) 0,
      lastRow hS (x := 1) (y := 0) (by decide) 1]
    ring

/-- **Six seeds.** For every such sampler it takes six seeds on average to bring back the last token
of the run. A kept seed then answers the two changed histories alike, with the probabilities of
`blames_eq_lastToken`. -/
theorem keptSeed_law (fibres : ∀ p, IsProbVec p → MeasurableFibres (S p))
    (exact_law : IsCalibratedOn {p | IsProbVec p} μ S) :
    ∫ ω, ((firstFit (fun h => S (orderKernel h)) orderRun ω 2 : ℝ) + 1)
        ∂tapeLaw (freshNoise μ) 3 = 6 ∧
      ∀ h ∈ ({[0, 1], [1, 0]} : Set (List (Fin 3))), ∀ c,
        (tapeLaw (freshNoise μ) 3).real {ω | S (orderKernel h)
            (kept (fun h => S (orderKernel h)) orderRun ω 2) = c} =
          6 * μ.real {z | S ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧ S ![1 / 6, 2 / 6, 3 / 6] z = c} := by
  have hS := isSampler_orderKernel fibres exact_law
  constructor
  · have mean := meanDraws orderRun_pos hS {2}
    simp only [Finset.sum_singleton] at mean
    refine mean.trans ?_
    norm_num [orderKernel, before, orderRun]
  · rintro h (rfl | rfl) c
    · rw [← lastRow hS (x := 0) (y := 1) (by decide)]
      exact measureReal_kept_answer orderRun_pos hS (h := [0, 1]) (by simp) c
    · rw [← lastRow hS (x := 1) (y := 0) (by decide)]
      exact measureReal_kept_answer orderRun_pos hS (h := [1, 0]) (by simp) c

end LawSamplers

/-! ### Gumbel-max -/

private theorem isProbVec_old : IsProbVec (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) :=
  ⟨fun a => by fin_cases a <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

private theorem isProbVec_new : IsProbVec (![1 / 6, 2 / 6, 3 / 6] : Fin 3 → ℝ) :=
  ⟨fun a => by fin_cases a <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

/-- The joint law of the two last tokens under Gumbel-max, when the first of them is `0`. The token
`1` loses odds against the token `0`, so a noise that gives `0` before the change does not give `1`
after it. -/
private theorem raceTable_zero_row :
    raceTable (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) ![1 / 6, 2 / 6, 3 / 6] 0 0 = 1 / 8 ∧
      raceTable (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) ![1 / 6, 2 / 6, 3 / 6] 0 1 = 0 ∧
      raceTable (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) ![1 / 6, 2 / 6, 3 / 6] 0 2 = 1 / 24 := by
  have stay :
      raceTable (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) ![1 / 6, 2 / 6, 3 / 6] 0 0 = 1 / 8 := by
    rw [raceTable_diag_eq _ _ isProbVec_old.nonneg isProbVec_new.nonneg]
    norm_num [agreementCell, Fin.sum_univ_three]
  have never : raceTable (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) ![1 / 6, 2 / 6, 3 / 6] 0 1 = 0 := by
    rw [raceTable_eq_winner _ _ isProbVec_old.nonneg isProbVec_new.nonneg]
    have empty : winner (![1 / 6, 4 / 6, 1 / 6] : Fin 3 → ℝ) 0 ∩
        winner (![1 / 6, 2 / 6, 3 / 6] : Fin 3 → ℝ) 1 = ∅ := by
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      rintro ⟨_, first, wins⟩ ⟨_, _, wins'⟩
      have one := wins 1 (by decide)
      have two := wins' 0 (by decide)
      norm_num at one two
      linarith
    rw [empty, measureReal_empty]
  refine ⟨stay, never, ?_⟩
  have row := (raceTable_coupling _ _ isProbVec_old isProbVec_new).row 0
  rw [Fin.sum_univ_three, stay, never] at row
  norm_num at row
  linarith

private theorem draw_pair (c : Fin 3) :
    (clocks (Fin 3)).real
        {x | draw ![1 / 6, 4 / 6, 1 / 6] x = 0 ∧ draw ![1 / 6, 2 / 6, 3 / 6] x = c} =
      raceTable ![1 / 6, 4 / 6, 1 / 6] ![1 / 6, 2 / 6, 3 / 6] 0 c := by
  rw [raceTable_eq_sharedNoiseTable _ _ isProbVec_old isProbVec_new (draw _) (draw _)
    (draw_respects _) (draw_respects _)]
  rfl

/-- **The seeds of Gumbel-max.** The run `1, 1, 0` comes from Gumbel-max, and its random numbers
are lost. It takes six seeds on average to bring the last token `0` back. After each of the two
changes a kept seed gives `0` with probability `3/4`, never `1`, and `2` with probability `1/4`. So
the blame of the first step is `1/4` and the blame of the second step is `3/4`. -/
theorem gumbelSeeds :
    ∃ f : List (Fin 3) → (Fin 3 → ℝ) → Fin 3, f = (fun h => draw (orderKernel h)) ∧
      IsSampler orderKernel 3 (clocks (Fin 3)) f ∧
      ∫ ω, ((firstFit f orderRun ω 2 : ℝ) + 1) ∂tapeLaw (freshNoise (clocks (Fin 3))) 3 = 6 ∧
      (∀ h ∈ ({[0, 1], [1, 0]} : Set (List (Fin 3))), ∀ c,
        (tapeLaw (freshNoise (clocks (Fin 3))) 3).real {ω | f h (kept f orderRun ω 2) = c} =
          (![3 / 4, 0, 1 / 4] : Fin 3 → ℝ) c) ∧
      blame (clocks (Fin 3)) f orderOutcome orderRun 0 0 = 1 / 4 ∧
      blame (clocks (Fin 3)) f orderOutcome orderRun 1 0 = 3 / 4 := by
  obtain ⟨stay, never, move⟩ := raceTable_zero_row
  have fibres (p : Fin 3 → ℝ) (_ : IsProbVec p) := draw_measurableFibres p
  obtain ⟨six, seeds⟩ := keptSeed_law fibres draw_isCalibratedOn
  obtain ⟨first, second⟩ := blames_eq_lastToken fibres draw_isCalibratedOn
  refine ⟨_, rfl, isSampler_orderKernel fibres draw_isCalibratedOn, six, fun h hh c => ?_,
    first.trans ?_, second.trans ?_⟩
  · rw [seeds h hh c, draw_pair]
    fin_cases c
    · exact (congrArg (6 * ·) stay).trans (by norm_num)
    · exact (congrArg (6 * ·) never).trans (by norm_num)
    · exact (congrArg (6 * ·) move).trans (by norm_num)
  · rw [draw_pair, move]
    norm_num
  · rw [draw_pair, draw_pair, stay, never]
    norm_num

/-! ### The inverse CDF in two orders

`orderedDraw e` is the inverse CDF that lists the tokens in the order `e 0, e 1, e 2`. It reads only
the next-token law. -/

private theorem ordered_fibre (e : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ) (a : Fin 3) :
    {z | orderedDraw e p z = a} = {z | inverseCDF (p ∘ e) z = e.symm a} := by
  ext z
  simp [orderedDraw, Equiv.eq_symm_apply]

private theorem ordered_fibres (e : Equiv.Perm (Fin 3)) (p : Fin 3 → ℝ) (hp : IsProbVec p) :
    MeasurableFibres (orderedDraw e p) := by
  intro a
  rw [ordered_fibre]
  exact inverseCDF_measurableFibres _ (fun i => hp.nonneg (e i)) _

private theorem ordered_calibrated (e : Equiv.Perm (Fin 3)) :
    IsCalibratedOn {p | IsProbVec p} uniformRank (orderedDraw e) := by
  intro p hp a
  rw [ordered_fibre, inverseCDF_law _ (IsProbVec.comp_equiv hp e)]
  simp

private theorem ordered_eq_iff (e : Equiv.Perm (Fin 3)) {p : Fin 3 → ℝ} (hp : IsProbVec p) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) (a : Fin 3) :
    orderedDraw e p z = a ↔ inverseCell (p ∘ e) z (e.symm a) := by
  rw [← inverseCDF_eq_iff _ (hp.comp_equiv e) hz, orderedDraw, Equiv.eq_symm_apply]

/-- If every noise that gives `0` before the change gives `y` after it, then the joint law of the
two answers is concentrated on `y`. -/
private theorem ordered_pair (e : Equiv.Perm (Fin 3)) (y : Fin 3)
    (last : ∀ z ∈ Ico (0 : ℝ) 1, orderedDraw e ![1 / 6, 4 / 6, 1 / 6] z = 0 →
      orderedDraw e ![1 / 6, 2 / 6, 3 / 6] z = y) (c : Fin 3) :
    uniformRank.real {z | orderedDraw e ![1 / 6, 4 / 6, 1 / 6] z = 0 ∧
      orderedDraw e ![1 / 6, 2 / 6, 3 / 6] z = c} = if c = y then 1 / 6 else 0 := by
  have inside : ∀ᵐ z ∂uniformRank, z ∈ Ico (0 : ℝ) 1 := ae_restrict_mem measurableSet_Ico
  split_ifs with same
  · have law := ordered_calibrated e _ isProbVec_old 0
    simp only [Matrix.cons_val_zero] at law
    refine Eq.trans (measureReal_congr ?_) law
    filter_upwards [inside] with z hz
    exact ⟨fun both => both.1, fun zero => ⟨zero, (last z hz zero).trans same.symm⟩⟩
  · rw [measureReal_def, measure_eq_zero_iff_ae_notMem.mpr, ENNReal.toReal_zero]
    filter_upwards [inside] with z hz both
    exact same (both.2.symm.trans (last z hz both.1))

/-- **The blames of two inverse CDFs.** The same run under the inverse CDF. If the tokens are listed
in the order `0, 1, 2`, the first step has the blame `0` and the second step has the blame `1`. In
the order `1, 0, 2` it is the other way round. -/
theorem orderedBlames :
    (blame uniformRank (fun h => orderedDraw 1 (orderKernel h)) orderOutcome
          orderRun 0 0 = 0 ∧
        blame uniformRank (fun h => orderedDraw 1 (orderKernel h)) orderOutcome
          orderRun 1 0 = 1) ∧
      blame uniformRank (fun h => orderedDraw (Equiv.swap 0 1) (orderKernel h)) orderOutcome
          orderRun 0 0 = 1 ∧
        blame uniformRank (fun h => orderedDraw (Equiv.swap 0 1) (orderKernel h)) orderOutcome
          orderRun 1 0 = 0 := by
  have swap_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  have keeps := ordered_pair 1 0 fun z hz token => by
    rw [ordered_eq_iff _ isProbVec_old hz] at token
    rw [ordered_eq_iff _ isProbVec_new hz]
    simpa [inverseCell, cumulative, Fin.sum_univ_three, pull_end] using token
  have moves := ordered_pair (Equiv.swap 0 1) 2 fun z hz token => by
    rw [ordered_eq_iff _ isProbVec_old hz] at token
    rw [ordered_eq_iff _ isProbVec_new hz]
    simp [inverseCell, cumulative, Fin.sum_univ_three, swap_two] at token ⊢
    constructor <;> linarith [hz.2]
  obtain ⟨first, second⟩ := blames_eq_lastToken (ordered_fibres 1) (ordered_calibrated 1)
  obtain ⟨first', second'⟩ :=
    blames_eq_lastToken (ordered_fibres (Equiv.swap 0 1)) (ordered_calibrated (Equiv.swap 0 1))
  rw [first, second, first', second', keeps, keeps, keeps, moves, moves, moves]
  norm_num

/-! ### The point of no return -/

/-- **Changing the point of no return need not save the run.** The run `1, 1, 0` loses its last
chance at its second token: after one token reruns succeed with probability `1/4`, and after two
tokens never (`value_along_orderRun`). This is the last step with a nonzero credit
(`credits_orderRun`). But under the inverse CDF in the order `1, 0, 2` no change of the second token
saves the run. -/
theorem noReturn_after_two :
    IsLeast {m | rerunChance orderKernel orderOutcome orderRun m = 0} 2 ∧
      ∀ a, blame uniformRank (fun h => orderedDraw (Equiv.swap 0 1) (orderKernel h)) orderOutcome
        orderRun 1 a = 0 := by
  obtain ⟨-, second, third⟩ := credits_orderRun
  constructor
  · refine (isLeast_noReturn_iff orderKernel_stochastic (fun h => ?_) orderRun_pos
      (by simp [orderOutcome, orderRun]) 1).mpr ⟨fun zero => ?_, fun r hr => ?_⟩
    · unfold orderOutcome
      split_ifs <;> norm_num
    · have quarter : (-1 / 4 : ℝ) = 0 := second.symm.trans zero
      norm_num at quarter
    · rw [show r = 2 by omega]
      exact third
  · intro a
    by_cases zero : a = 0
    · rw [zero]
      exact orderedBlames.2.2
    · have hS := isSampler_orderKernel (ordered_fibres (Equiv.swap 0 1))
        (ordered_calibrated (Equiv.swap 0 1))
      rw [blame_eq_value hS orderRun_pos]
      change value _ orderOutcome 1 [1, a] = 0
      simp only [value_one_step, value_at_end, List.cons_append, List.nil_append]
      refine Finset.sum_eq_zero fun c _ => ?_
      have fails : orderOutcome [1, a, c] = 0 := by
        have : [1, a, c] ∉ [[1, 0, 0], [1, 0, 1], [0, 0, 2], [0, 1, (2 : Fin 3)]] := by
          simp [zero]
        exact ite_eq_right this
      rw [fails, mul_zero]

end WhichStep.Replay.Examples
