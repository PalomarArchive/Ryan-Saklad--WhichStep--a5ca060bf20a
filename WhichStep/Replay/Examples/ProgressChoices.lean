module

public import WhichStep.Replay.Examples.Progress

/-! # Counting right steps: two simple ways to choose the bits

In the example of `Progress.lean` five steps are to go. Each is right (`true`) with probability one
half, whatever happened before, and success needs three right ones. The change makes one more step
right in advance. The chance that the run fails and its replay succeeds can be any number between
`5/16` and `1/2`. Two samplers that read each bit from one noise attain the ends.

| the bits of the replay | the chance of a rescue |
|---|---|
| the bits of the run (`sameBits`) | `5/16` |
| the complements of all five bits of the run (`complementedBits`) | `1/2` |
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Sampling (uniformRank)
open Basic.Sequence (rollout rollout_apply)

/-- One noise gives the same bit after every history: `true` if the noise is less than `1/2`. -/
noncomputable def sameBits : List Bool → ℝ → Bool := rankedBits fairSteps fun _ => false

/-- One noise gives the same bit after all histories that start with `false`, and the other bit
after all histories that start with `true`. -/
noncomputable def complementedBits : List Bool → ℝ → Bool :=
  rankedBits fairSteps fun h => h.head? == some true

/-- The chances of the example lie between `0` and `1`. -/
private theorem fairSteps_mem_Icc (h : List Bool) : fairSteps h ∈ Icc (0 : ℚ) 1 := by
  norm_num [fairSteps]

/-- **The same bits attain the lower end.** The change makes one step right in advance. If the
replay has the bits of the run, then the chance of a rescue is `5/16`. -/
theorem progress_same_bits :
    pairMean uniformRank sameBits (rescues fun h => (atLeast 3 h : ℝ)) 5 [false] [true] =
      5 / 16 := by
  rw [rescues_cast, sameBits, pairMean_rankedBits fairSteps_mem_Icc,
    show bitRanked fairSteps (fun _ => false) (fun h h' => (1 - atLeast 3 h) * atLeast 3 h') 5
      [false] [true] = 5 / 16 by decide +kernel]
  norm_num

/-- **Complements attain the upper end.** The change makes one step right in advance. If the replay
has the complements of all five bits of the run, then the chance of a rescue is `1/2`. So every
failed run is rescued. -/
theorem progress_complemented_bits :
    pairMean uniformRank complementedBits (rescues fun h => (atLeast 3 h : ℝ)) 5 [false] [true] =
      1 / 2 := by
  rw [rescues_cast, complementedBits, pairMean_rankedBits fairSteps_mem_Icc,
    show bitRanked fairSteps (fun h => h.head? == some true)
      (fun h h' => (1 - atLeast 3 h) * atLeast 3 h') 5 [false] [true] = 1 / 2 by decide +kernel]
  norm_num

/-- **A spoiled step never rescues a run on the same bits.** For every number `n` of right steps
that are needed, every number `m` of later steps and all noises: if the change turns a right step
into a wrong one, then the replay with the bits of the run does not succeed where the run fails. -/
theorem sameBits_never_rescue (n m : ℕ) (u : Fin m → ℝ) :
    rescues (fun h => (atLeast n h : ℝ)) ([true] ++ List.ofFn (rollout sameBits [true] m u))
      ([false] ++ List.ofFn (rollout sameBits [false] m u)) = 0 := by
  have same : rollout sameBits [false] m u = rollout sameBits [true] m u :=
    funext fun i => by rw [rollout_apply, rollout_apply]; rfl
  rw [same]
  simp only [rescues, atLeast, List.singleton_append, List.count_cons_self, ne_eq,
    Bool.false_eq_true, not_false_eq_true, List.count_cons_of_ne]
  split_ifs <;> first | omega | simp

end WhichStep.Replay.Examples
