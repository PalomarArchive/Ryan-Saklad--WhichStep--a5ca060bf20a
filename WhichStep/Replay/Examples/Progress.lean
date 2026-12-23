module

public import WhichStep.Replay.OrderedChances

/-! # Counting right steps

A step of an agent goes right (`true`) or wrong (`false`), and the agent succeeds if enough steps go
right. The chance that the next step goes right may depend on the number of steps and on the number
of right steps so far, in any way. Then the chance of success orders all histories
(`orderedChances_counter`), so the recursion for two worlds is exact for every number of steps.

The example has five fair steps to go, and success needs three right ones. A fix makes one more
step right in advance.

| start | right steps still needed | chance of success |
|---|---|---|
| without the fix | 3 | `1/2` |
| with the fix | 2 | `13/16` |

How often does the run without the fix fail and the run with the fix succeed, on the same noise?
The least share is the gain `13/16 - 1/2 = 5/16`, and the greatest is `1/2`, which are all failed
runs. Exactly the numbers between them occur (`progress`). So the fix would have saved at least
five of eight failed runs, and perhaps all. If the change spoils a step instead, some sampler never
turns a failure into a success (`progress_spoiled`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec_apply_false bernoulliVec_apply_true
  eventMass_empty eventMass_le_one eventMass_nonneg eventMass_univ)
open Basic.Sampling (uniformRank)
open Basic.Sequence (TokenKernel)

/-- **A counter of right steps.** Let the law of the next step depend only on the number of steps
and on the number of right steps so far, and let more right steps be at least as good at the end.
Then the chance of success orders all histories. -/
theorem orderedChances_counter {K : TokenKernel Bool} (hK : IsRowStochastic K)
    {g : List Bool → ℝ} {N : ℕ}
    (same : ∀ w k : List Bool, w.length = k.length → w.count true = k.count true → K w = K k)
    (more : ∀ w k : List Bool, w.length = N → k.length = N → w.count true ≤ k.count true →
      g w ≤ g k) (W : Set (List Bool)) (q : ℕ) : OrderedChances K g N W q := by
  have count (w : List Bool) (b : Bool) :
      (((w ++ [b]).count true : ℕ) : ℝ) = w.count true + b.toNat := by
    cases b <;> simp
  have order : OrderedBy K (fun w => (w.count true : ℝ)) univ q N := by
    intro w _ k _ len _ _ le z
    simp only [count]
    rcases (Nat.cast_le.mp le).eq_or_lt with eq | lt
    · rw [same w k len eq, eq]
    · -- after a wrong step the longer count is still at least the other count after a right step
      have step : (w.count true : ℝ) + 1 ≤ k.count true := by exact_mod_cast lt
      by_cases low : z ≤ k.count true
      · have all : {b : Bool | z ≤ (k.count true : ℝ) + b.toNat} = univ :=
          eq_univ_of_forall fun b => low.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
        rw [all, eventMass_univ, (hK k).sum_eq_one]
        exact eventMass_le_one (hK w) _
      · have none : {b : Bool | z ≤ (w.count true : ℝ) + b.toNat} = ∅ := by
          refine eq_empty_of_forall_notMem fun b hb => low (le_trans hb (le_trans ?_ step))
          cases b <;> simp
        rw [none, eventMass_empty]
        exact eventMass_nonneg (hK k).nonneg _
  exact (order.orderedChances hK (fun _ _ _ _ => mem_univ _) fun w _ k _ l l' le =>
    more w k l l' (Nat.cast_le.mp le)).mono (subset_univ _) le_rfl

/-- Every step goes right with chance one half. -/
def fairSteps : List Bool → ℚ := fun _ => 1 / 2

/-- The outcome of a run: `1` if at least `n` of its steps are right, and `0` otherwise. -/
def atLeast (n : ℕ) (h : List Bool) : ℚ := if n ≤ h.count true then 1 else 0

private theorem fairSteps_mem_Icc (h : List Bool) : fairSteps h ∈ Icc (0 : ℚ) 1 := by
  norm_num [fairSteps]

private theorem atLeast_eq_zero_or_one (n : ℕ) (h : List Bool) :
    (atLeast n h : ℝ) = 0 ∨ (atLeast n h : ℝ) = 1 := by
  unfold atLeast
  split <;> simp

private theorem ordered_atLeast (n N : ℕ) (W : Set (List Bool)) (q : ℕ) :
    OrderedChances (bitKernel fairSteps) (fun h => (atLeast n h : ℝ)) N W q :=
  orderedChances_counter (isRowStochastic_bitKernel fairSteps_mem_Icc) (fun _ _ _ _ => rfl)
    (fun w k _ _ le => by
      unfold atLeast
      split
      · rename_i h
        rw [ite_eq_left (h.trans le)]
      · split <;> simp) W q

/-- **The two chances of success.** With one right step in advance the chance rises from `1/2` to
`13/16`. -/
theorem progress_chances :
    value (bitKernel fairSteps) (fun h => (atLeast 3 h : ℝ)) 5 [false] = 1 / 2 ∧
      value (bitKernel fairSteps) (fun h => (atLeast 3 h : ℝ)) 5 [true] = 13 / 16 := by
  constructor <;>
    · simp [value_one_step, value_at_end, bitKernel, bernoulliVec_apply_true,
        bernoulliVec_apply_false, fairSteps, atLeast]
      norm_num

/-- **Five fair steps, three right ones needed.** A number is the chance, under some sampler with
fair steps, that the run without the fix fails and the run with the fix succeeds on the same noise,
exactly when it lies between `5/16` and `1/2`. -/
theorem progress {r : ℝ} :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsProbabilityMeasure μ ∧ IsSampler (bitKernel fairSteps) 6 μ f ∧
        pairMean μ f (rescues fun h => (atLeast 3 h : ℝ)) 5 [false] [true] = r) ↔
      r ∈ Icc (5 / 16 : ℝ) (1 / 2) := by
  have hK := isRowStochastic_bitKernel fairSteps_mem_Icc
  have low : pairLow (fun g => {bitKernel fairSteps g}) (fun g => {bitKernel fairSteps g})
      (rescues fun h => (atLeast 3 h : ℝ)) 5 [false] [true] = 5 / 16 := by
    rw [(leastRescueOfOrderedChances hK (atLeast_eq_zero_or_one 3) (m := 5) (h := [false])
      (h' := [true]) rfl (ordered_atLeast 3 _ _ _)).1, progress_chances.1, progress_chances.2]
    norm_num
  have high : pairHigh (fun g => {bitKernel fairSteps g}) (fun g => {bitKernel fairSteps g})
      (rescues fun h => (atLeast 3 h : ℝ)) 5 [false] [true] = 1 / 2 := by
    rw [rescues_cast, pairHigh_bits fairSteps_mem_Icc,
      show bitHigh fairSteps (fun h h' => (1 - atLeast 3 h) * atLeast 3 h') 5 [false] [true] =
        1 / 2 by decide +kernel]
    norm_num
  rw [← low, ← high]
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact pairMean_mem_Icc hK _ rfl hf
  · exact fun hr => rescueRangeOfOrderedChances hK (atLeast_eq_zero_or_one 3) (m := 5)
      (h := [false]) (h' := [true]) rfl (by decide) (ordered_atLeast 3 _ _ _)
      (ordered_atLeast 3 _ _ _) r hr

/-- **A change that spoils a step.** Five fair steps are to go. The run needs three right ones, and
the change spoils a step, so that its replay needs four. Then some sampler with fair steps never
turns a failed run into a successful one. -/
theorem progress_spoiled : ∃ f : List Bool → ℝ → Bool,
    IsSampler (bitKernel fairSteps) 6 uniformRank f ∧
      pairMean uniformRank f (rescues fun h => (atLeast 4 h : ℝ)) 5 [true] [false] = 0 := by
  obtain ⟨-, f, hf, mean, -⟩ := leastRescueOfOrderedChances
    (isRowStochastic_bitKernel fairSteps_mem_Icc) (atLeast_eq_zero_or_one 4) (m := 5) (h := [true])
    (h' := [false]) rfl (ordered_atLeast 4 _ _ _)
  refine ⟨f, hf, mean.trans (max_eq_left (sub_nonpos.mpr ?_))⟩
  simp [value_one_step, value_at_end, bitKernel, bernoulliVec_apply_true,
    bernoulliVec_apply_false, fairSteps, atLeast]
  norm_num

end WhichStep.Replay.Examples
