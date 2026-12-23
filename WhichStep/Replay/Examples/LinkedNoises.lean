module

public import WhichStep.Replay.LinkedNoises
public import WhichStep.Replay.TwoWorldsRanking

/-! # Two linked steps: runs look the same, and the blame is another one

All tokens are bits, with `true` for `1`. The first bit is `1` without the change and `0` with it.
Then come two more steps.

| first bit | second bit | third bit | success if |
|---|---|---|---|
| `1` | fair bit `x` | blank `0` | `x = 1` |
| `0` | fair bit `x'` | fair bit `y` | `y = 1` |

If the two steps draw independently, then `y` is independent of `x`. So for every sampler the
change saves one half of the failed runs (`independentNoises`). For instance, let every step read
two fair bits as in `linkAnswer` (`isSampler_linkAnswer`).

Now link the noises of the two steps: the third step answers `x + x' + b + c` after the history
`0, b`, where `x` and `x'` are the two answers of the second step and `c` is a fixed bit
(`linkedNoises`).

* The noise of each step alone still consists of two fair bits. So an experiment with one step
  shows nothing, also if it shows one noise to many histories.
* Every run looks right, also if some of its tokens are overwritten: after `0, b` the bit
  `x + x' + b + c` is fair and independent of `x'`, and after `1` the third bit is the blank.
* In the replay `b = x'`, so the third bit is `x + c`. For `c = 0` the change saves no failed run,
  and for `c = 1` it saves all of them.

The link shows only if the noise of the second step is used after both first bits and the noise of
the third step is used as well. The replay does this. The two values `0` and `1` are the ends of the
range in `looksRight_blame_iff`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec isProbVec_uniform toMeasure
  toMeasure_real_setOf toMeasure_real_singleton)
open Basic.Sequence (before rollout rollout_eq_iff)

universe v

/-! ### The agent -/

/-- The chance that the next bit is `1`. After the first bit `1` the third bit is a blank, which is
always `0`. All other bits are fair. -/
def linkChance : List Bool → ℚ
  | [true, _] => 0
  | _ => 1 / 2

/-- The outcome. After the first bit `1` the second bit decides, and after `0` the third one. -/
def linkOutcome : List Bool → ℝ
  | [true, x, _] => if x then 1 else 0
  | [false, _, y] => if y then 1 else 0
  | _ => 0

/-- The answers of the agent. Each step reads two bits. The second step answers with the first of
them after the token `1`, and with the second of them after `0`. The third step answers with the
blank if the first token is `1`. After `0, b` it adds `b` to the first of its two bits. -/
def linkAnswer : List Bool → Bool × Bool → Bool
  | [false], z => z.2
  | [true, _], _ => false
  | [false, b], z => xor z.1 b
  | _, z => z.1

private theorem range_link (h : List Bool) : linkChance h ∈ Icc (0 : ℚ) 1 := by
  unfold linkChance
  split <;> norm_num

private theorem stochastic_link : IsRowStochastic (bitKernel linkChance) :=
  isRowStochastic_bitKernel range_link

/-- Two independent fair bits. -/
noncomputable def twoBits : Measure (Bool × Bool) := toMeasure _ isProbVec_uniform

/-- **The same answers with independent noises.** If every step reads two fresh fair bits, the agent
is a sampler for its kernel. -/
theorem isSampler_linkAnswer : IsSampler (bitKernel linkChance) 3 twoBits linkAnswer where
  fibres _ _ := MeasurableSet.of_discrete
  law h hh a := by
    refine (toMeasure_real_setOf isProbVec_uniform fun z => linkAnswer h z = a).trans ?_
    rw [Fintype.sum_prod_type]
    rcases h with _ | ⟨b, _ | ⟨b', _ | ⟨_, _⟩⟩⟩
    · cases a <;> norm_num [linkAnswer, bitKernel, bernoulliVec, linkChance]
    · cases b <;> cases a <;> norm_num [linkAnswer, bitKernel, bernoulliVec, linkChance]
    · cases b <;> cases b' <;> cases a <;>
        norm_num [linkAnswer, bitKernel, bernoulliVec, linkChance]
    · simp only [List.length_cons] at hh
      omega

/-- The noises of the two steps, as a function of the two bits `x` and `x'`. -/
def link (c : Bool) (z : Bool × Bool) : Fin 2 → Bool × Bool :=
  ![z, (xor (xor z.1 z.2) c, z.1)]

/-- **Two linked noises.** The second step reads two fair bits `x` and `x'`, and the third step
reads `x + x' + c` and `x`. -/
noncomputable def linked (c : Bool) : Measure (Fin 2 → Bool × Bool) := twoBits.map (link c)

private theorem linked_real (c : Bool) (Q : (Fin 2 → Bool × Bool) → Prop) [DecidablePred Q] :
    (linked c).real {u | Q u} = ∑ z, if Q (link c z) then 1 / 4 else 0 := by
  rw [linked, map_measureReal_apply Measurable.of_discrete MeasurableSet.of_discrete]
  refine (toMeasure_real_setOf isProbVec_uniform fun z => Q (link c z)).trans ?_
  norm_num

private theorem integral_linked (c : Bool) (F : (Fin 2 → Bool × Bool) → ℝ) :
    ∫ u, F u ∂linked c = ∑ z, 1 / 4 * F (link c z) := by
  have _ : IsProbabilityMeasure twoBits :=
    inferInstanceAs (IsProbabilityMeasure (toMeasure _ isProbVec_uniform))
  rw [linked, integral_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [twoBits, toMeasure_real_singleton]
  norm_num

private theorem two_steps {U : Type*} (f : List Bool → U → Bool) (h : List Bool) (u : Fin 2 → U) :
    List.ofFn (rollout f h 2 u) = [f h (u 0), f (h ++ [f h (u 0)]) (u 1)] := by
  simp [rollout, List.ofFn_succ, Fin.tail]

/-! ### Linked steps -/

/-- **Runs do not show the link.** Let the noises of the two later steps be linked. Each noise alone
is uniform on the four pairs of bits, and every run looks right. But for `c = 0` the change saves
no failed run, and for `c = 1` it saves all of them. The failed runs are half of all runs. -/
theorem linkedNoises (c : Bool) :
    (∀ r z, (linked c).real {u | u r = z} = 1 / 4) ∧
      LooksRight (bitKernel linkChance) 1 (linked c) linkAnswer ∧
      ∫ u, rescues linkOutcome ([true] ++ List.ofFn (rollout linkAnswer [true] 2 u))
        ([false] ++ List.ofFn (rollout linkAnswer [false] 2 u)) ∂linked c =
          (if c then 1 / 2 else 0) ∧
      ∫ u, linkOutcome ([false] ++ List.ofFn (rollout linkAnswer [false] 2 u))
        ∂ProbabilityTheory.cond (linked c) {u | rollout linkAnswer [true] 2 u = ![false, false]} =
          if c then 1 else 0 := by
  refine ⟨fun r z => ?_, ⟨fun h a => MeasurableSet.of_discrete, fun h hh x y => ?_⟩, ?_, ?_⟩
  · rw [linked_real, Fintype.sum_prod_type]
    obtain ⟨z₁, z₂⟩ := z
    fin_cases r <;> cases c <;> cases z₁ <;> cases z₂ <;> simp [link]
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hh
    have first : before [b] x 0 = [b] := by simp [before]
    have second : before [b] x 1 = [b, x 0] := by simp [before, List.ofFn_succ]
    rw [linked_real, Fin.prod_univ_two, first, second, Fintype.sum_prod_type]
    simp only [Fin.forall_fin_two, first, second]
    generalize x 0 = x₀
    generalize y 0 = y₀
    generalize y 1 = y₁
    cases b <;> cases x₀ <;> cases y₀ <;> cases y₁ <;> cases c <;>
      norm_num [link, linkAnswer, bitKernel, bernoulliVec, linkChance]
  · rw [integral_linked, Fintype.sum_prod_type]
    simp only [two_steps]
    cases c <;> norm_num [link, linkAnswer, linkOutcome, rescues]
  · have split (F : (Fin 2 → Bool × Bool) → ℝ) (E : Set (Fin 2 → Bool × Bool)) :
        ∫ u, F u ∂ProbabilityTheory.cond (linked c) E =
          ((linked c).real E)⁻¹ * ∫ u, E.indicator F u ∂linked c := by
      rw [ProbabilityTheory.cond, integral_smul_measure,
        integral_indicator MeasurableSet.of_discrete, ENNReal.toReal_inv]
      rfl
    have run : {u : Fin 2 → Bool × Bool | rollout linkAnswer [true] 2 u = ![false, false]} =
        {u | (u 0).1 = false} := by
      ext u
      simp [rollout_eq_iff, Fin.forall_fin_two, before, linkAnswer]
    rw [run, split, linked_real, integral_linked, Fintype.sum_prod_type, Fintype.sum_prod_type]
    simp only [two_steps, indicator_apply, mem_ofPred_eq]
    cases c <;> norm_num [link, linkAnswer, linkOutcome]

/-! ### Independent steps -/

/-- **Independent steps.** For every sampler with this kernel the change saves one quarter of all
runs, and it saves the failed run with probability one half. -/
theorem independentNoises {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel linkChance) 3 μ f) :
    pairMean μ f (rescues linkOutcome) 2 [true] [false] = 1 / 4 ∧
      blame μ f linkOutcome ![true, false, false] 0 false = 1 / 2 := by
  constructor
  · obtain ⟨M, hM, eq⟩ := exists_tables_of_sampler stochastic_link hf
    rw [← eq (rescues linkOutcome) 2 (h := [true]) (h' := [false]) rfl (by simp)]
    -- the third bit is fair after the change, whatever it is paired with
    have last (b b' : Bool) : tableMean M (rescues linkOutcome) 1 ([true] ++ [b])
        ([false] ++ [b']) = if b then 0 else 1 / 2 := by
      have col := (hM.isCoupling (g := [true, b]) (g' := [false, b']) rfl).col true
      rw [Fintype.sum_bool] at col
      simp only [tableMean_succ, tableMean_zero, Fintype.sum_bool]
      cases b
      · norm_num [rescues, linkOutcome, bitKernel, bernoulliVec, linkChance] at col ⊢
        linarith
      · norm_num [rescues, linkOutcome]
    have row := (hM.isCoupling (g := [true]) (g' := [false]) rfl).row false
    rw [Fintype.sum_bool] at row
    rw [tableMean_succ]
    simp only [last, Fintype.sum_bool]
    norm_num [bitKernel, bernoulliVec, linkChance] at row ⊢
    linarith
  · have pos (r : Fin 3) : 0 < bitKernel linkChance (before [] ![true, false, false] r)
        (![true, false, false] r) := by
      fin_cases r <;> norm_num [bitKernel, bernoulliVec, linkChance, before]
    have row (h : List Bool) (hh : h.length < 3) :=
      posteriorKernel_mem_rowEnvelope stochastic_link hf pos hh
    have sum := (row [false] (by simp)).2
    -- the run gave its blank with probability one, so the third bit is still fair given the run
    have fair (b : Bool) : posteriorKernel μ f ![true, false, false] f [false, b] true = 1 / 2 := by
      obtain ⟨le, sum⟩ := row [false, b] (by simp)
      have one : taken (bitKernel linkChance) ![true, false, false] 2 = 1 := by
        norm_num [taken, bitKernel, bernoulliVec, linkChance, before]
      have no := (le false).2
      have yes := (le true).2
      rw [show [false, b].length = 2 from rfl, one] at no yes
      norm_num [bitKernel, bernoulliVec, linkChance] at no yes
      rw [Fintype.sum_bool] at sum
      linarith
    rw [blame_eq_value hf pos]
    change value (posteriorKernel μ f ![true, false, false] f) linkOutcome 2 [false] = 1 / 2
    rw [Fintype.sum_bool] at sum
    simp only [value_one_step, value_at_end, Fintype.sum_bool]
    simp [linkOutcome, fair]
    linarith

end WhichStep.Replay.Examples
