module

public import WhichStep.Replay.Examples.LinkedNoises
public import WhichStep.Replay.Revival

/-! # A run that is brought back step by step loses the link between its steps

Take the agent of `LinkedNoises.lean`. The noises of its two later steps are linked by a fixed bit
`c`, and every run looks right. Suppose that the noises of the failed run `1, 0, 0` are lost. Bring
the run back as in `Revival.lean`: for each step draw fresh noises until one gives the token of the
run, and keep this noise. Then replay with the first bit `0` on the kept noises.

A draw takes the noise of one step. So the kept noises of different steps are independent, and the
method works with an agent whose steps are independent. Its mean outcome is `1/2` for both values of
`c` (`revival_misses_link`). With the noises of the run itself the replay always fails for `c = 0`,
and it always succeeds for `c = 1`. So the noises have to be stored if they may be linked.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory
open Basic.Probability (bernoulliVec isProbVec_uniform toMeasure toMeasure_real_singleton)
open Basic.Sequence (before rollout tapeLaw)

private theorem isProbabilityMeasure_twoBits : IsProbabilityMeasure twoBits :=
  inferInstanceAs (IsProbabilityMeasure (toMeasure _ isProbVec_uniform))

/-- The noise of each of the two linked steps alone consists of two independent fair bits. -/
theorem map_linked (c : Bool) (r : Fin 2) : (linked c).map (fun u => u r) = twoBits := by
  have _ := isProbabilityMeasure_twoBits
  have _ : IsProbabilityMeasure (linked c) :=
    (Measure.isProbabilityMeasure_map_iff Measurable.of_discrete.aemeasurable).mpr inferInstance
  have _ : IsProbabilityMeasure ((linked c).map fun u => u r) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply r).aemeasurable).mpr inferInstance
  refine ext_iff_measureReal_singleton.mpr fun z => ?_
  rw [map_measureReal_apply (measurable_pi_apply r) (measurableSet_singleton z), twoBits,
    toMeasure_real_singleton]
  exact ((linkedNoises c).1 r z).trans (by norm_num)

/-- **A method that draws the steps one by one misses the link.** Let the noises of the two later
steps be linked by the bit `c`.

* The noise of each step alone consists of two independent fair bits. So a method that draws noises
  of one step at a time gets the same draws for both values of `c`.
* It keeps for every step the first noise that gives the token of the failed run `1, 0, 0`. The
  replay with the first bit `0` on the kept noises succeeds with probability `1/2`.
* On the noises of the run itself this replay succeeds with probability `0` for `c = 0` and `1` for
  `c = 1`. -/
theorem revival_misses_link (c : Bool) :
    (∀ r, (linked c).map (fun u => u r) = twoBits) ∧
      ∫ ω, linkOutcome (List.ofFn (rollout (changed linkAnswer 0 false) [] 3
        (kept linkAnswer ![true, false, false] ω))) ∂tapeLaw (freshNoise twoBits) 3 = 1 / 2 ∧
      ∫ u, linkOutcome ([false] ++ List.ofFn (rollout linkAnswer [false] 2 u))
        ∂ProbabilityTheory.cond (linked c) {u | rollout linkAnswer [true] 2 u = ![false, false]} =
          if c then 1 else 0 := by
  have _ := isProbabilityMeasure_twoBits
  have pos (r : Fin 3) : 0 < bitKernel linkChance (before [] ![true, false, false] r)
      (![true, false, false] r) := by
    fin_cases r <;> norm_num [bitKernel, bernoulliVec, linkChance, before]
  refine ⟨map_linked c, ?_, (linkedNoises c).2.2.2⟩
  have key := (revivedBlame pos isSampler_linkAnswer linkOutcome 0 false).1
  exact key.trans (independentNoises isSampler_linkAnswer).2

end WhichStep.Replay.Examples
