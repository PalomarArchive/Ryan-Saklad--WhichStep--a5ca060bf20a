module

public import WhichStep.Replay.Examples.FiveStepsNotExact
public import WhichStep.Replay.UnlikelyTokensStatement

/-! # Two wordings of one message close the gap

In the example of `FiveStepsNotExact.lean` the recursion gives the lower bound `0` for the chance of
a rescue, and every sampler gives at least `1/32`. The replay does not know the bit `i` that the run
draws at step 2, because its own step 2 has only one possible token.

Here a token is a message together with its wording. The messages have the kernel of that example
(`isClassKernel_wordings`), and only the messages matter for the outcome. At step 2 of the replay
the one possible message has two wordings, both equally likely. All other messages have one wording.
Then some sampler never rescues a run (`wordings_close_the_gap`).

The sampler `wordingSampler` reads one fair coin per step. At step 2 the wording in the replay
repeats the bit `i` of the run. At step 4 the replay has the bit of the run, except for `i = j = 1`,
where it has the other bit. This meets all four wishes of the example. The last step ranks success
first in both worlds.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec_apply_false bernoulliVec_apply_true fairCoin
  fairCoin_apply isProbVec_fairCoin pushMass toMeasure toMeasure_real_setOf)
open Basic.Sequence (TokenKernel rollout)

/-- The kernel on pairs of a message and a wording. The messages have the kernel of the example with
five later steps. After the history of the replay with one token, the message is `0` and its two
wordings are equally likely. After every other history the wording is `false`. -/
noncomputable def wordings : TokenKernel (Bool × Bool) := fun h x =>
  if h.map Prod.fst = [true] then if x.1 = false then 1 / 2 else 0
  else if x.2 = false then bitKernel fiveChance (h.map Prod.fst) x.1 else 0

/-- All chances of the example are `0`, `1/2` or `1`. -/
theorem fiveChance_values (h : List Bool) :
    fiveChance h = 0 ∨ fiveChance h = 1 / 2 ∨ fiveChance h = 1 := by
  unfold fiveChance
  split <;> first
    | norm_num; done
    | rename_i b; cases b <;> norm_num

/-- After every history the message has the law that the example gives to it. -/
theorem isClassKernel_wordings : IsClassKernel Prod.fst wordings (bitKernel fiveChance) := by
  intro h
  funext b
  by_cases start : h.map Prod.fst = [true]
  · have chance : fiveChance [true] = 0 := rfl
    simp only [pushMass, wordings, start, ite_true, Fintype.sum_prod_type, Fintype.sum_bool,
      bitKernel, chance]
    cases b <;> norm_num [bernoulliVec_apply_false, bernoulliVec_apply_true]
  · simp only [pushMass, wordings, start, ite_false, Fintype.sum_prod_type, Fintype.sum_bool]
    cases b <;> simp

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_wordings : IsRowStochastic wordings := by
  intro h
  have law := isRowStochastic_bitKernel oneFreeBitEach_five.range (h.map Prod.fst)
  constructor
  · intro x
    unfold wordings
    split_ifs <;> first | exact law.nonneg _ | norm_num
  · by_cases start : h.map Prod.fst = [true]
    · simp only [wordings, start, ite_true, Fintype.sum_prod_type, Fintype.sum_bool]
      norm_num
    · have sum := law.sum_eq_one
      simp only [wordings, start, ite_false, Fintype.sum_prod_type, Fintype.sum_bool] at sum ⊢
      simpa using sum

/-- The bit that a fair coin `z` gives for the chance `x`, if `x` is `0`, `1/2` or `1`. -/
def coinBit (x : ℚ) (z : Bool) : Bool := if x = 1 / 2 then z else decide (x = 1)

/-- The sampler that reads one fair coin `z` per step.

* At step 2 of the replay the wording is `z`. In the run `z` is the bit `i`.
* At step 4 of the replay, if the wording at step 2 and the bit at step 3 are both `1`, the bit is
  the opposite of `z`.
* At all other steps the bit is `z` if its chance is one half. -/
def wordingSampler (h : List (Bool × Bool)) (z : Bool) : Bool × Bool :=
  if h.map Prod.fst = [true] then (false, z)
  else if h = [(true, false), (false, true), (true, false)] then (!z, false)
  else (coinBit (fiveChance (h.map Prod.fst)) z, false)

/-- The sampler has the kernel `wordings`. -/
theorem isSampler_wordingSampler (T : ℕ) :
    IsSampler wordings T (toMeasure fairCoin isProbVec_fairCoin) wordingSampler := by
  refine ⟨fun _ _ => MeasurableSet.of_discrete, fun h _ => ?_⟩
  rintro ⟨b, w⟩
  rw [toMeasure_real_setOf]
  simp only [Fintype.sum_bool, fairCoin_apply]
  by_cases start : h.map Prod.fst = [true]
  · simp only [wordingSampler, wordings, start, ite_true, Prod.mk.injEq]
    cases b <;> cases w <;> norm_num
  · by_cases twist : h = [(true, false), (false, true), (true, false)]
    · subst twist
      have chance : fiveChance [true, false, true] = 1 / 2 := rfl
      simp only [wordingSampler, wordings, bitKernel, List.map_cons, List.map_nil, chance]
      cases b <;> cases w <;> norm_num [bernoulliVec_apply_false, bernoulliVec_apply_true]
    · simp only [wordingSampler, wordings, start, twist, ite_false, bitKernel, coinBit]
      rcases fiveChance_values (h.map Prod.fst) with eq | eq | eq <;> rw [eq] <;> cases b <;>
        cases w <;> norm_num [bernoulliVec_apply_false, bernoulliVec_apply_true]

/-- **No run is rescued.** For all coins, if the run fails, then so does its replay. -/
theorem wordingSampler_never_rescues (u : Fin 5 → Bool) :
    lastBit (([(true, false)] ++ List.ofFn (rollout wordingSampler [(true, false)] 5 u)).map
        Prod.fst) ≤
      lastBit (([(false, false)] ++ List.ofFn (rollout wordingSampler [(false, false)] 5 u)).map
        Prod.fst) := by
  revert u
  decide +kernel

/-- If the replay succeeds only where the run succeeds, then no failed run is rescued. -/
private theorem rescues_eq_zero {h h' : List Bool} (le : lastBit h' ≤ lastBit h) :
    rescues (fun h => (lastBit h : ℝ)) h h' = 0 := by
  have le : (lastBit h' : ℝ) ≤ lastBit h := Rat.cast_le.mpr le
  rcases lastBit_eq_zero_or_one h with e | e
  · rcases lastBit_eq_zero_or_one h' with e' | e'
    · simp [rescues, e']
    · rw [e, e'] at le
      norm_num at le
  · simp [rescues, e]

/-- **Two wordings of one message close the gap.** The messages have the kernel of the example with
five later steps, and one message comes in two equally likely wordings. Then some sampler has the
chance `0` that the run fails and its replay succeeds. For the messages alone every sampler has at
least `1/32` (`fiveSteps_mem_Icc`). -/
theorem wordings_close_the_gap :
    IsRowStochastic wordings ∧ IsClassKernel Prod.fst wordings (bitKernel fiveChance) ∧
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List (Bool × Bool) → U → Bool × Bool),
      IsProbabilityMeasure μ ∧ IsSampler wordings 6 μ f ∧
        pairMean μ f (fun g g' => rescues (fun h => (lastBit h : ℝ)) (g.map Prod.fst)
          (g'.map Prod.fst)) 5 [(false, false)] [(true, false)] = 0 := by
  refine ⟨isRowStochastic_wordings, isClassKernel_wordings, Bool, inferInstance,
    toMeasure fairCoin isProbVec_fairCoin, wordingSampler, inferInstance,
    isSampler_wordingSampler 6, integral_eq_zero_of_ae (.of_forall fun u =>
      rescues_eq_zero (wordingSampler_never_rescues u))⟩

end WhichStep.Replay.Examples
