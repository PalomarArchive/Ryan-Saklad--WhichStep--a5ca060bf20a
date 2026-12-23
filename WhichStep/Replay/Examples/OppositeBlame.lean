module

public import WhichStep.Replay.BlameCases

/-! # The same reruns and opposite blame

The first two steps are fair bits and the third step has the tokens `0`, `1` and `2`. The run is
`1, 1, 0` and it fails.

| first two tokens | `0` | `1` | `2` | success when the last token is |
|---|---|---|---|---|
| `1, 1` | `1/6` | `4/6` | `1/6` | never |
| `1, 0` | `1/6` | `2/6` | `3/6` | `0` or `1` |
| `0, 0` or `0, 1` | `1/6` | `2/6` | `3/6` | `2` |

Plain reruns after a change of the first token to `0` succeed with probability `1/2`. So do plain
reruns after a change of the second token to `0`. A replay with the inverse CDF depends on the
order of the tokens.

* In the order `0, 1, 2` both replays keep the last token `0`. The change of the second token
  saves the run, and the change of the first one does not.
* In the order `1, 0, 2` both replays end with the token `2`. The change of the first token saves
  the run, and the change of the second one does not.

`oppositeBlame` proves this. `blame_eq_of_ae` is the general tool: when the outcome of a replay is
certain, it is the blame.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (IsCalibratedFamily MeasurableFibres cumulative inverseCDF inverseCDF_eq_iff
  inverseCDF_law inverseCDF_measurableFibres inverseCell uniformRank)
open Basic.Sequence (before measurableFibres_rollout rollout rollout_eq_iff rollout_law tapeLaw
  traceMass_prod)

universe u v

/-- **A certain replay.** Let the run `s` have positive probability. If the replay has the outcome
`c` on almost every tape that gives the run `s`, then the blame is `c`. -/
theorem blame_eq_of_ae {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h))
    {g : List V → ℝ} {T : ℕ} {s : Fin T → V} (pos : tapeLaw μ T {u | rollout f [] T u = s} ≠ 0)
    {t : Fin T} {a : V} {c : ℝ}
    (same : ∀ᵐ u ∂tapeLaw μ T, rollout f [] T u = s →
      g (List.ofFn (rollout (changed f t a) [] T u)) = c) :
    blame μ f g s t a = c := by
  have meas : MeasurableSet {u : Fin T → U | rollout f [] T u = s} :=
    measurableFibres_rollout f fibres [] T s
  have prob := ProbabilityTheory.cond_isProbabilityMeasure (μ := tapeLaw μ T) pos
  have eq : ∀ᵐ u ∂ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s},
      g (List.ofFn (rollout (changed f t a) [] T u)) = c := by
    filter_upwards [ProbabilityTheory.ae_cond_mem meas,
      ProbabilityTheory.cond_absolutelyContinuous.ae_le same] with u hu h
    exact h hu
  rw [blame, integral_congr_ae eq, integral_const, probReal_univ, one_smul]

/-! ### The kernel, the outcome and the run -/

/-- The next-token laws of the example. -/
noncomputable def orderKernel (h : List (Fin 3)) : Fin 3 → ℝ :=
  if h.length < 2 then ![1 / 2, 1 / 2, 0]
  else if h = [1, 1] then ![1 / 6, 4 / 6, 1 / 6] else ![1 / 6, 2 / 6, 3 / 6]

/-- The outcome of the example: `1` for the successful runs and `0` for all others. -/
def orderOutcome (h : List (Fin 3)) : ℝ :=
  if h ∈ [[1, 0, 0], [1, 0, 1], [0, 0, 2], [0, 1, 2]] then 1 else 0

/-- The failed run of the example. -/
def orderRun : Fin 3 → Fin 3 := ![1, 1, 0]

/-- The rows of the example are probability vectors. -/
theorem orderKernel_stochastic : IsRowStochastic orderKernel := by
  intro h
  unfold orderKernel
  split_ifs <;> refine ⟨fun a => ?_, ?_⟩ <;>
    first
      | (fin_cases a <;> norm_num)
      | norm_num [Fin.sum_univ_three]

/-- The run of the example has positive probability. -/
theorem orderRun_pos (r : Fin 3) : 0 < orderKernel (before [] orderRun r) (orderRun r) := by
  fin_cases r <;> simp [orderKernel, before, orderRun]

/-! ### The inverse CDF in a given order of the tokens -/

/-- The inverse CDF that lists the tokens in the order `e 0, e 1, e 2`. -/
private noncomputable def listed (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) (z : ℝ) : Fin 3 :=
  e (inverseCDF (orderKernel h ∘ e) z)

private theorem listed_fibre (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) (a : Fin 3) :
    {z | listed e h z = a} = {z | inverseCDF (orderKernel h ∘ e) z = e.symm a} := by
  ext z
  simp [listed, Equiv.eq_symm_apply]

private theorem listed_calibrated (e : Equiv.Perm (Fin 3)) :
    IsCalibratedFamily uniformRank (listed e) orderKernel := by
  intro h a
  rw [listed_fibre, inverseCDF_law _ ((orderKernel_stochastic h).comp_equiv e)]
  simp

private theorem listed_fibres (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) :
    MeasurableFibres (listed e h) := by
  intro a
  rw [listed_fibre]
  exact inverseCDF_measurableFibres _ (fun i => orderKernel_stochastic.nonneg h (e i)) _

/-- A noise in `[0, 1)` gives the token `a` exactly when it lies in the cell of `a`. -/
private theorem listed_eq_iff (e : Equiv.Perm (Fin 3)) (h : List (Fin 3)) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) (a : Fin 3) :
    listed e h z = a ↔ inverseCell (orderKernel h ∘ e) z (e.symm a) := by
  rw [← inverseCDF_eq_iff _ ((orderKernel_stochastic h).comp_equiv e) hz, listed,
    Equiv.eq_symm_apply]

/-- In the order `0, 1, 2` the noises that give the token `0` after `1, 1` also give it after
`1, 0`. They are `[0, 1/6)` in both cases. -/
private theorem keeps_token (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1) (token : listed 1 [1, 1] z = 0) :
    listed 1 [1, 0] z = 0 := by
  rw [listed_eq_iff _ _ hz] at token ⊢
  simpa [inverseCell, cumulative, Fin.sum_univ_three, orderKernel, pull_end] using token

/-- In the order `1, 0, 2` the noises that give the token `0` after `1, 1` give the token `2` after
`1, 0`. They are `[4/6, 5/6)`, and the token `2` has the cell `[3/6, 1)` after `1, 0`. -/
private theorem moves_token (z : ℝ) (hz : z ∈ Ico (0 : ℝ) 1)
    (token : listed (Equiv.swap 0 1) [1, 1] z = 0) : listed (Equiv.swap 0 1) [1, 0] z = 2 := by
  have swap_two : Equiv.swap (0 : Fin 3) 1 2 = 2 := by decide
  rw [listed_eq_iff _ _ hz] at token ⊢
  simp [inverseCell, cumulative, Fin.sum_univ_three, orderKernel, swap_two] at token ⊢
  constructor <;> linarith [hz.2]

/-! ### The blames -/

/-- Let every noise that gives the token `0` after `1, 1` give the token `y` after `1, 0`. Then the
blame of the first step is the outcome of `0, 1, y`, and the blame of the second step is the
outcome of `1, 0, y`. -/
private theorem blames_eq (e : Equiv.Perm (Fin 3)) (y : Fin 3)
    (last : ∀ z ∈ Ico (0 : ℝ) 1, listed e [1, 1] z = 0 → listed e [1, 0] z = y) :
    blame uniformRank (listed e) orderOutcome orderRun 0 0 = orderOutcome [0, 1, y] ∧
      blame uniformRank (listed e) orderOutcome orderRun 1 0 = orderOutcome [1, 0, y] := by
  have pos : tapeLaw uniformRank 3 {u | rollout (listed e) [] 3 u = orderRun} ≠ 0 := by
    intro zero
    have law := rollout_law uniformRank (listed e) orderKernel (listed_calibrated e) [] 3 orderRun
    rw [measureReal_def, zero, ENNReal.toReal_zero, traceMass_prod] at law
    exact (Finset.prod_pos fun r _ => orderRun_pos r).ne law
  have inside : ∀ᵐ u ∂tapeLaw uniformRank 3, ∀ i, u i ∈ Ico (0 : ℝ) 1 :=
    Filter.eventually_all.mpr fun _ =>
      Measure.tendsto_eval_ae_ae.eventually (ae_restrict_mem measurableSet_Ico)
  constructor
  · refine blame_eq_of_ae (listed_fibres e) pos ?_
    filter_upwards [inside] with u hu hrun
    rw [rollout_eq_iff] at hrun
    have replay : rollout (changed (listed e) (0 : Fin 3) 0) [] 3 u = ![0, 1, y] := by
      rw [rollout_eq_iff]
      intro i
      fin_cases i
      · rfl
      · exact hrun 1
      · exact last (u 2) (hu 2) (hrun 2)
    rw [replay]
    rfl
  · refine blame_eq_of_ae (listed_fibres e) pos ?_
    filter_upwards [inside] with u hu hrun
    rw [rollout_eq_iff] at hrun
    have replay : rollout (changed (listed e) (1 : Fin 3) 0) [] 3 u = ![1, 0, y] := by
      rw [rollout_eq_iff]
      intro i
      fin_cases i
      · exact hrun 0
      · rfl
      · exact last (u 2) (hu 2) (hrun 2)
    rw [replay]
    rfl

/-- **Same reruns, opposite blame.** For one kernel and one failed run, plain reruns after a change
of the first step and after a change of the second step both succeed with probability `1/2`. One
inverse CDF saves the run with certainty by the second change and never by the first. The inverse
CDF that lists the same tokens in another order saves it with certainty by the first change and
never by the second. -/
theorem oppositeBlame : OppositeBlame := by
  obtain ⟨keepFirst, keepSecond⟩ := blames_eq 1 0 keeps_token
  obtain ⟨moveFirst, moveSecond⟩ := blames_eq (Equiv.swap 0 1) 2 moves_token
  refine ⟨orderKernel, orderOutcome, orderRun, 1, Equiv.swap 0 1, orderKernel_stochastic,
    fun h => ?_, orderRun_pos, ?_, by decide, by decide, ?_, ?_, keepFirst.trans ?_,
    keepSecond.trans ?_, moveFirst.trans ?_, moveSecond.trans ?_⟩
  · unfold orderOutcome
    split <;> simp
  · simp [orderOutcome, orderRun]
  · change value orderKernel orderOutcome 2 [0] = 1 / 2
    simp only [value_one_step, value_at_end, Fin.sum_univ_three]
    norm_num [orderKernel, orderOutcome]
  · change value orderKernel orderOutcome 1 [1, 0] = 1 / 2
    simp only [value_one_step, value_at_end, Fin.sum_univ_three]
    norm_num [orderKernel, orderOutcome]
  all_goals simp [orderOutcome]

end WhichStep.Replay.Examples
