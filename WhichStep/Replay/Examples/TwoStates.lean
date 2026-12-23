module

public import WhichStep.Replay.RescueFewStates

/-! # Two states: what a sampler that reads only the state cannot do

An agent has a good and a bad state. Each step leads to the good state with probability `9/10`, from
both states. The run is in one state, a change moves it to the other one, and two steps are left.
How often does the run fail and its replay succeed, on the same noise?

| samplers | values that occur |
|---|---|
| all samplers with these laws | from `0` to `1/10` |
| those that read only the step, the state and the noise | from `0` to `1/50` |

A sampler that reads the whole history can let every final failure of the run meet a success of the
replay. If a sampler reads only the state, then after the first step the two states differ with
probability at most `2/10`. Equal states have identical last answers. From different states the run
fails and the replay succeeds with probability at most `1/10`. Both bounds are attained by the
sampler that gives the two states disjoint failure events at each step.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec bernoulliVec bernoulliVec_apply_false bernoulliVec_apply_true
  isProbVec_bernoulliVec pushMass)

/-- The agent with the good state `true` and the bad state `false`. From both states each step leads
to the good state with probability `9/10`. The token is the next state. -/
noncomputable def twoStates : StateAgent Bool Bool where
  start := false
  law _ _ := bernoulliVec (9 / 10)
  next _ _ b := b
  good x := x

private theorem isProbVec_twoStates (r : ℕ) (x : Bool) : IsProbVec (twoStates.law r x) :=
  isProbVec_bernoulliVec (by norm_num) (by norm_num)

/-- The state is the last token. -/
theorem twoStates_state (h : List Bool) (b : Bool) : twoStates.state (h ++ [b]) = b :=
  twoStates.state_append h b

/-- **All samplers.** After two different histories of equal length exactly the numbers from `0` to
`1/10` are the chance, under some sampler with the laws of the agent, that the first run fails and
the second succeeds. -/
theorem twoStates_pairValues {h h' : List Bool} (len : h.length = h'.length) (ne : h ≠ h') :
    pairValues twoStates.kernel (rescues twoStates.outcome) 2 h h' = Icc 0 (1 / 10) := by
  have kernel : twoStates.kernel = bitKernel fun _ => 9 / 10 := by
    funext g
    simp [StateAgent.kernel, twoStates, bitKernel]
  have outcome : twoStates.outcome =
      fun g => ((if twoStates.state g then 1 else 0 : ℚ) : ℝ) := by
    funext g
    change (if twoStates.state g then 1 else 0 : ℝ) = _
    split <;> simp
  have range (g : List Bool) : (fun _ : List Bool => (9 / 10 : ℚ)) g ∈ Icc (0 : ℚ) 1 := by
    norm_num
  rw [StateAgent.pairValues_of_card_le_two isProbVec_twoStates (by simp) 2 len ne, kernel, outcome,
    rescues_cast, pairLow_bits range, pairHigh_bits range]
  congr 1
  · simp only [bitLow, bitMean, twoStates_state]
    norm_num
  · simp only [bitHigh, bitMean, twoStates_state]
    norm_num

/-- A sum over the maps from the two states to the two tokens. -/
private theorem sum_maps (F : (Bool → Bool) → ℝ) :
    ∑ φ, F φ = ∑ a, ∑ b, F fun x => if x then b else a := by
  rw [← (Equiv.boolArrowEquivProd Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => congrArg F ?_
  funext x
  cases x <;> rfl

/-- One law of the answers for the step: the tokens of the two states are both bad with probability
`t`, and each is bad with probability `1/10`. -/
private noncomputable def answers (t : ℝ) (φ : Bool → Bool) : ℝ :=
  if φ false then if φ true then 8 / 10 + t else 1 / 10 - t
  else if φ true then 1 / 10 - t else t

private theorem answers_mem {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) (r : ℕ) :
    answers t ∈ twoStates.answerLaws r := by
  obtain ⟨h₀, h₁⟩ := ht
  refine ⟨⟨fun φ => ?_, ?_⟩, fun x => funext fun b => ?_⟩
  · unfold answers
    split <;> split <;> linarith
  · rw [sum_maps]
    simp [answers]
    ring
  · rw [pushMass, sum_maps]
    cases x <;> cases b <;>
      · simp [answers, twoStates, bernoulliVec_apply_true, bernoulliVec_apply_false]
        ring

/-- After two steps with the same law of the answers. -/
private theorem chance_answers (t : ℝ) (r : ℕ) {x x' : Bool} (other : x ≠ x') :
    twoStates.chanceTable (fun _ => answers t) 2 r x x' = 2 * (1 / 10 - t) ^ 2 := by
  simp only [StateAgent.chanceTable, StateAgent.stepBack, sum_maps]
  cases x <;> cases x' <;> first
    | exact absurd rfl other
    | simp [answers, twoStates]
      ring

/-- **Samplers that read only the state.** After two histories of equal length with different states
exactly the numbers from `0` to `1/50` are the chance, under some sampler that reads only the step,
the state and the noise, that the first run fails and the second succeeds. -/
theorem twoStates_stateValues {h h' : List Bool} (len : h.length = h'.length)
    (other : twoStates.state h ≠ twoStates.state h') :
    twoStates.stateValues 2 h h' = Icc 0 (1 / 50) := by
  obtain ⟨-, low, high, nonneg, le, -, eq⟩ := stateRange twoStates isProbVec_twoStates 2 len
  have image := StateAgent.stateValues_eq_image isProbVec_twoStates 2 len
  have occurs {t : ℝ} (ht : t ∈ Icc (0 : ℝ) (1 / 10)) : 2 * (1 / 10 - t) ^ 2 ∈ Icc low high := by
    rw [← eq, image]
    exact ⟨fun _ => answers t, answers_mem ht, chance_answers t _ other⟩
  have most : high ≤ 1 / 50 := by
    have mem := right_mem_Icc.mpr le
    rw [← eq, image] at mem
    obtain ⟨π, hπ, value⟩ := mem
    rw [← value]
    -- the token of each state is bad with probability `1/10`
    have bad (r : ℕ) (x : Bool) :
        ∑ φ : Bool → Bool, (if φ x = false then π r φ else 0) = 1 / 10 := by
      refine (congrFun ((hπ r).2 x) false).trans ?_
      simp only [twoStates, bernoulliVec_apply_false]
      norm_num
    -- with one step left equal states give `0` and different states at most `1/10`
    have last (r : ℕ) (y y' : Bool) : twoStates.chanceTable π 1 r y y' ≤
        if y = y' then 0 else 1 / 10 := by
      simp only [StateAgent.chanceTable, StateAgent.stepBack]
      split
      · rename_i same
        subst same
        refine (Finset.sum_eq_zero fun φ _ => ?_).le
        rw [ite_eq_right fun both => by simp [both.1] at both, mul_zero]
      · rw [← bad r y]
        refine Finset.sum_le_sum fun φ _ => ?_
        have pos := (hπ r).1.nonneg φ
        by_cases hy : φ y = false
        · rw [ite_eq_left hy]
          exact mul_le_of_le_one_right pos (by split <;> norm_num)
        · rw [ite_eq_right hy, ite_eq_right fun both => hy both.1, mul_zero]
    calc twoStates.chanceTable π 2 h.length (twoStates.state h) (twoStates.state h')
        = ∑ φ, π h.length φ * twoStates.chanceTable π 1 (h.length + 1) (φ (twoStates.state h))
            (φ (twoStates.state h')) := rfl
      _ ≤ ∑ φ : Bool → Bool, 1 / 10 *
            ((if φ (twoStates.state h) = false then π h.length φ else 0) +
              if φ (twoStates.state h') = false then π h.length φ else 0) := by
          refine Finset.sum_le_sum fun φ _ => ?_
          have pos := (hπ h.length).1.nonneg φ
          have key := mul_le_mul_of_nonneg_left (last (h.length + 1) (φ (twoStates.state h))
            (φ (twoStates.state h'))) pos
          refine key.trans ?_
          cases φ (twoStates.state h) <;> cases φ (twoStates.state h') <;> simp <;> linarith
      _ = 1 / 50 := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib, bad, bad]
          norm_num
  have zero := (occurs (t := 1 / 10) (by norm_num)).1
  have top := (occurs (t := 0) (by norm_num)).2
  norm_num at zero top
  rw [eq, le_antisymm zero nonneg, le_antisymm most top]

/-- **Two states, two steps.** A run and its replay start from two histories of equal length with
different states. Under all samplers with the laws of the agent the rescue probability takes the
values from `0` to `1/10`. Under those that read only the step, the state and the noise it takes the
values from `0` to `1/50`. -/
theorem twoStates_ranges {h h' : List Bool} (len : h.length = h'.length)
    (other : twoStates.state h ≠ twoStates.state h') :
    pairValues twoStates.kernel (rescues twoStates.outcome) 2 h h' = Icc 0 (1 / 10) ∧
      twoStates.stateValues 2 h h' = Icc 0 (1 / 50) :=
  ⟨twoStates_pairValues len fun e => other (e ▸ rfl), twoStates_stateValues len other⟩

end WhichStep.Replay.Examples
