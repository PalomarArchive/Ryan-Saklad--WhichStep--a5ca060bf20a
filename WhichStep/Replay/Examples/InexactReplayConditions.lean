module

public import WhichStep.Replay.InexactReplayStatement
public import WhichStep.Replay.TwoWorldsRanking

/-! # Two conditions of the bounds for inexact replays cannot be dropped

`InexactReplay` lets a fault depend on the noise of its own step only. If a fault may depend on the
noise of an earlier step, the bound given the run fails, although the faults of different steps are
independent of each other (`independentFaults_not_enough`).

`InexactReplayOnAverage` lets the change look at the run only up to its own step. If the change may
look at a later token, the bound on average fails, and the replay can be wrong in every run
(`change_must_not_look_ahead`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic bernoulliVec isProbVec_bernoulliVec measureReal_cond_eq_div
  toMeasure_real_uniformPMF_fiber_le uniformPMF)
open Basic.Sampling (IsCalibrated MeasurableFibres uniformRank uniformRank_real_Iio)
open Basic.Sequence (TokenKernel before generate rollout rollout_eq_iff tapeLaw tapeLaw_map_eval)

/-! ### A fault that reads an earlier noise -/

/-- The chance that the noise of one step lies in a set does not depend on the other steps. -/
private theorem tapeLaw_real_eval {U : Type*} [MeasurableSpace U] (μ : Measure U)
    [IsProbabilityMeasure μ] {n : ℕ} (i : Fin n) {A : Set U} (hA : MeasurableSet A) :
    (tapeLaw μ n).real {u | u i ∈ A} = μ.real A := by
  conv_rhs => rw [← tapeLaw_map_eval μ i]
  rw [map_measureReal_apply (measurable_pi_apply i) hA]
  rfl

/-- **Independent faults are not enough.** Take `0 < ε ≤ α ≤ 1`. The agent writes three bits. The
first and the third are always `false`, and the second is `true` with probability `α`. The run is
`false, true, false`, and the first bit is changed to `true`.

The engine reads the noises `u` of all steps. It never errs at the second step. At the third step it
errs exactly if the noise of the second step is less than `ε`, and these noises fit the run. After
every history this has probability `ε`, and the faults of the two steps are independent. With these
numbers the bound of `InexactReplay` is `ε`. But given the run the replay on the engine is wrong
with probability `ε / α`. -/
theorem independentFaults_not_enough {α ε : ℝ} (hα : α ≤ 1) (hε : 0 < ε) (le : ε ≤ α) :
    ∃ (K : TokenKernel Bool) (s : Fin 3 → Bool) (f : List Bool → ℝ → Bool)
      (e : List Bool → (Fin 3 → ℝ) → Bool),
      IsRowStochastic K ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧ IsSampler K 3 uniformRank f ∧
      s 0 = false ∧ taken K s 1 = α ∧ taken K s 2 = 1 ∧
      (∀ h, h.length = 1 → ∀ u, e h u = f h (u 1)) ∧
      (∀ h, h.length = 2 → (tapeLaw uniformRank 3).real {u | e h u ≠ f h (u 2)} = ε) ∧
      (∀ h h', h.length = 1 → h'.length = 2 → IndepSet {u | e h u ≠ f h (u 1)}
        {u | e h' u ≠ f h' (u 2)} (tapeLaw uniformRank 3)) ∧
      1 - ∏ r ∈ Finset.Ico 1 3, (1 - min 1 ((if r = 2 then ε else 0) / taken K s r)) = ε ∧
      (ProbabilityTheory.cond (tapeLaw uniformRank 3) {u | rollout f [] 3 u = s}).real
        {u | true :: generate (fun h => e h u) 2 [true] ≠ lateRun f s 0 true u} = ε / α := by
  have hα₀ : 0 < α := hε.trans_le le
  let x : List Bool → ℝ := fun h => if h.length = 1 then α else 0
  let K : TokenKernel Bool := fun h => bernoulliVec (x h)
  let s : Fin 3 → Bool := ![false, true, false]
  let f : List Bool → ℝ → Bool := fun h z => if h.length = 1 then rankedBit α false z else false
  let e : List Bool → (Fin 3 → ℝ) → Bool := fun h u =>
    if h.length = 2 then decide (u 1 < ε) else f h (u 1)
  have range (h : List Bool) : x h ∈ Icc (0 : ℝ) 1 := by
    simp only [x]
    split
    · exact ⟨hα₀.le, hα⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have row₀ : K (before [] s 0) (s 0) = 1 := by simp [K, x, s, before, bernoulliVec]
  have row₁ : K (before [] s 1) (s 1) = α := by simp [K, x, s, before, bernoulliVec]
  have row₂ : K (before [] s 2) (s 2) = 1 := by simp [K, x, s, before, bernoulliVec]
  have taken₁ : taken K s 1 = α := by
    rw [taken, dite_eq_left (by norm_num)]
    exact row₁
  have taken₂ : taken K s 2 = 1 := by
    rw [taken, dite_eq_left (by norm_num)]
    exact row₂
  have sampler : IsSampler K 3 uniformRank f := by
    refine ⟨fun h => ?_, fun h _ => ?_⟩
    · by_cases one : h.length = 1
      · simpa only [f, one, ite_true] using measurableFibres_rankedBit α false
      · intro b
        simp only [f, one, ite_false]
        exact MeasurableSet.const _
    · by_cases one : h.length = 1
      · simpa only [f, K, x, one, ite_true] using isCalibrated_rankedBit ⟨hα₀.le, hα⟩ false
      · intro b
        simp only [f, K, x, one, ite_false]
        cases b <;> simp [bernoulliVec]
  have fault (h : List Bool) (two : h.length = 2) :
      {u : Fin 3 → ℝ | e h u ≠ f h (u 2)} = {u | u 1 ∈ Iio ε} := by
    ext u
    simp [e, f, two]
  have run : {u : Fin 3 → ℝ | rollout f [] 3 u = s} = {u | u 1 ∈ Iio α} := by
    ext u
    simp [rollout_eq_iff, Fin.forall_fin_succ, before, f, s, rankedBit]
  have wrong : {u : Fin 3 → ℝ | true :: generate (fun h => e h u) 2 [true] ≠
      lateRun f s 0 true u} = {u | u 1 ∈ Iio ε} := by
    ext u
    have late : lateRun f s 0 true u = [true, f [true] (u 1), false] := by
      simp [lateRun, before, f, List.ofFn_succ, rollout, Fin.tail]
    rw [mem_ofPred_eq, late]
    simp [generate, e]
  have cut : {u : Fin 3 → ℝ | u 1 ∈ Iio α} ∩ {u | u 1 ∈ Iio ε} = {u | u 1 ∈ Iio ε} :=
    inter_eq_right.mpr fun u (hu : u 1 < ε) => hu.trans_le le
  have mass {c : ℝ} (hc : c ∈ Icc (0 : ℝ) 1) :
      (tapeLaw uniformRank 3).real {u : Fin 3 → ℝ | u 1 ∈ Iio c} = c := by
    rw [tapeLaw_real_eval uniformRank 1 measurableSet_Iio, uniformRank_real_Iio hc.1 hc.2]
  refine ⟨K, s, f, e, fun h => isProbVec_bernoulliVec (range h).1 (range h).2, fun r => ?_, sampler,
    rfl, taken₁, taken₂, fun h one u => ?_, fun h two => ?_, fun h h' one two => ?_, ?_, ?_⟩
  · fin_cases r
    · exact row₀.symm ▸ one_pos
    · exact row₁.symm ▸ hα₀
    · exact row₂.symm ▸ one_pos
  · simp [e, one]
  · rw [fault h two, mass ⟨hε.le, le.trans hα⟩]
  · have none : {u : Fin 3 → ℝ | e h u ≠ f h (u 1)} = ∅ := by
      ext u
      simp [e, one]
    rw [none]
    exact indepSet_empty_left _
  · rw [show Finset.Ico 1 3 = {1, 2} from rfl, Finset.prod_pair (by norm_num), taken₁, taken₂]
    norm_num
    exact le.trans hα
  · have fits : MeasurableSet {u : Fin 3 → ℝ | u 1 ∈ Iio α} :=
      measurable_pi_apply 1 measurableSet_Iio
    rw [run, wrong, measureReal_cond_eq_div _ fits, cut, mass ⟨hε.le, le.trans hα⟩,
      mass ⟨hα₀.le, hα⟩]

/-! ### A change that reads a later token -/

/-- **The change must not look ahead.** There are `n` numbers. The first token of every run is the
blank `none`. The second token is the noise of its step, which is uniform on the numbers. The engine
errs at the second step exactly if this noise is the number that stands at the first step. After
every history this has probability at most `1 / n`. So for a change of the first token that does not
look at the second one, `InexactReplayOnAverage` gives the bound `1 / n`.

Now change the first token of every run to its second token. This is a real change in every run, and
the replay on the engine is wrong in every run. -/
theorem change_must_not_look_ahead (n : ℕ) [NeZero n] :
    ∃ (K : TokenKernel (Option (Fin n))) (μ : Measure (Fin n))
      (f e : List (Option (Fin n)) → Fin n → Option (Fin n)),
      IsRowStochastic K ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧
      (∀ h, MeasurableFibres (e h)) ∧ FaultsAtMost μ f e 2 0 (fun _ => 1 / n) ∧
      ∀ u : Fin 2 → Fin n,
        rollout f [] 2 u 1 ≠ rollout f [] 2 u 0 ∧
        lateRun e (rollout f [] 2 u) 0 (rollout f [] 2 u 1) u ≠
          lateRun f (rollout f [] 2 u) 0 (rollout f [] 2 u 1) u := by
  let μ : Measure (Fin n) := (uniformPMF (Fin n)).toMeasure
  let f : List (Option (Fin n)) → Fin n → Option (Fin n) := fun h z =>
    if h.length = 0 then none else some z
  let e : List (Option (Fin n)) → Fin n → Option (Fin n) := fun h z =>
    if h = [some z] then none else f h z
  have fibres (h : List (Option (Fin n))) (σ : List (Option (Fin n)) → Fin n → Option (Fin n)) :
      MeasurableFibres (σ h) := fun _ => MeasurableSet.of_discrete
  have sampler : IsSampler (fun h b => μ.real {z | f h z = b}) 2 μ f :=
    ⟨fun h => fibres h f, fun h _ b => rfl⟩
  refine ⟨fun h b => μ.real {z | f h z = b}, μ, f, e,
    fun h => (show IsCalibrated μ (f h) fun b => μ.real {z | f h z = b} from
      fun b => rfl).isProbVec (fibres h f),
    inferInstance, sampler, fun h => fibres h e, fun h low high => ?_, fun u => ?_⟩
  · obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp (show h.length = 1 by omega)
    have few : {z | e [b] z ≠ f [b] z} ⊆ {z | some z = b} := by
      intro z hz
      by_contra other
      exact hz (by simp [e, Ne.symm other])
    have one : Fintype.card {z : Fin n // some z = b} ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun z z' =>
        Subtype.ext (Option.some_injective _ (z.property.trans z'.property.symm))
    have key := toMeasure_real_uniformPMF_fiber_le (some : Fin n → Option (Fin n)) b 1 one
    rw [Fintype.card_fin, Nat.cast_one] at key
    exact (measureReal_mono few).trans key
  · have tokens : rollout f [] 2 u = ![none, some (u 1)] := by
      ext i
      fin_cases i <;> simp [rollout, f, Fin.tail]
    rw [tokens]
    refine ⟨by simp, ?_⟩
    simp [lateRun, before, f, e, List.ofFn_succ, rollout]

end WhichStep.Replay.Examples
