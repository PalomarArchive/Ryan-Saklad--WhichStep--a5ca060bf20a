module

public import WhichStep.Replay.MixedNoises
public import WhichStep.Replay.ReplayKernel

/-! # Two examples with two fair bits

*A step that moves nothing can still need noise.* After a change an agent draws two fair bits, and
success means that they differ. The first of them does not move the expected outcome: it is `1/2`
before this bit and after it. But the noise of this step matters for the blame, because the bit
decides which value of the next one is a success. Take two samplers that differ only in how they
draw the first bit after the change. Given the run, this bit is `1` with probability `1/4` under one
and `3/4` under the other. The second bit is `1` with probability `3/4` under both. Then the blames
are `5/8` and `3/8` (`stillStep_needs_noise`).

*New trials have to be built before the failures are selected.* An agent draws two fair bits, and
success means that both are `1`. If the first bit is changed to `1`, one third of the failures is
saved. All noises are independent, so new trials with the noises of different stored trials show the
same rate. But if the failures are selected first and then their noises are mixed, the rate is `1/4`
(`select_after_mixing`).

Bits are written as `false` for `0` and `true` for `1`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory ProbabilityTheory
open Basic.Probability (IsRowStochastic fairCoin fairCoin_apply isProbVec_fairCoin
  isProbVec_uniformVec measureReal_cond_eq_div toMeasure toMeasure_real_setOf
  toMeasure_real_singleton uniformVec uniformVec_apply)
open Basic.Sampling (sharedNoiseTable)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe w

/-! ### A step that moves nothing -/

/-- Every token is a fair bit. -/
noncomputable def fairBits : TokenKernel Bool := fun _ => fairCoin

/-- Success after the first bit `1`: the two later bits differ. -/
def laterBitsDiffer (h : List Bool) : ℝ :=
  if h = [true, true, false] ∨ h = [true, false, true] then 1 else 0

/-- The noise of a step: one of eight equally likely numbers. -/
noncomputable abbrev eightNoises : Measure (Fin 8) :=
  toMeasure (uniformVec (Fin 8)) isProbVec_uniformVec

/-- A sampler for fair bits. After the first bit `1` the rule `first` draws the next bit, and the
one after it is `1` for the noises `1, 2, 3, 4`. After every other history the bit is `1` for the
noises `4, 5, 6, 7`. -/
def eightSampler (first : Fin 8 → Bool) : List Bool → Fin 8 → Bool
  | [true], z => first z
  | [true, _], z => decide (1 ≤ z.val ∧ z.val ≤ 4)
  | _, z => decide (4 ≤ z.val)

private theorem real_count (P : Fin 8 → Prop) [DecidablePred P] {n : ℕ}
    (count : (Finset.univ.filter P).card = n) : eightNoises.real {z | P z} = n / 8 := by
  rw [toMeasure_real_setOf]
  simp only [uniformVec_apply, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_const, count, nsmul_eq_mul]
  push_cast
  ring

private theorem isSampler_eight {first : Fin 8 → Bool}
    (fair : ∀ b, (Finset.univ.filter fun z => first z = b).card = 4) :
    IsSampler fairBits 3 eightNoises (eightSampler first) := by
  refine ⟨fun h b => (Set.toFinite _).measurableSet, fun h _ b => ?_⟩
  have count : (Finset.univ.filter fun z => eightSampler first h z = b).card = 4 := by
    match h with
    | [true] => exact fair b
    | [true, _] =>
      change (Finset.univ.filter fun z : Fin 8 =>
        decide (1 ≤ z.val ∧ z.val ≤ 4) = b).card = 4
      cases b <;> decide
    | [] | [false] | [false, _] | true :: _ :: _ :: _ | false :: _ :: _ :: _ =>
      change (Finset.univ.filter fun z : Fin 8 => decide (4 ≤ z.val) = b).card = 4
      cases b <;> decide
  rw [real_count _ count, fairBits, fairCoin_apply]
  norm_num

private theorem isRowStochastic_fairBits : IsRowStochastic fairBits :=
  fun _ => isProbVec_fairCoin

/-- Given that the run took the token `0`, the noise is one of `0, 1, 2, 3`. -/
private theorem posterior_eight {first : Fin 8 → Bool}
    (fair : ∀ b, (Finset.univ.filter fun z => first z = b).card = 4) {h : List Bool}
    (long : 0 < h.length) (short : h.length < 3) (b : Bool) {n : ℕ}
    (count : (Finset.univ.filter fun z : Fin 8 =>
      decide (4 ≤ z.val) = false ∧ eightSampler first h z = b).card = n) :
    posteriorKernel eightNoises (eightSampler first) (fun _ : Fin 3 => false) (eightSampler first)
      h b = n / 4 := by
  have old (z : Fin 8) :
      eightSampler first (before [] (fun _ : Fin 3 => false) ⟨h.length, short⟩) z =
        decide (4 ≤ z.val) := by
    have cases : h.length = 1 ∨ h.length = 2 := by omega
    rcases cases with one | two
    · simp only [one]
      rfl
    · simp only [two]
      rfl
  rw [posteriorKernel_eq_div (isSampler_eight fair) _ _ short, sharedNoiseTable]
  simp only [old]
  rw [real_count _ count, fairBits, fairCoin_apply]
  ring

/-- A rule for the first bit after the change. It is `1` for the noises `3, 4, 5, 6`. Given that the
noise is one of `0, 1, 2, 3`, this has probability `1/4`. -/
def rareOne (z : Fin 8) : Bool := decide (3 ≤ z.val ∧ z.val ≤ 6)

/-- Another rule for this bit. It is `1` for the noises `1, 2, 3, 4`. Given that the noise is one of
`0, 1, 2, 3`, this has probability `3/4`. -/
def oftenOne (z : Fin 8) : Bool := decide (1 ≤ z.val ∧ z.val ≤ 4)

private theorem blame_eight {first : Fin 8 → Bool}
    (fair : ∀ b, (Finset.univ.filter fun z => first z = b).card = 4) {n m : ℕ}
    (one : (Finset.univ.filter fun z : Fin 8 =>
      decide (4 ≤ z.val) = false ∧ first z = true).card = n)
    (zero : (Finset.univ.filter fun z : Fin 8 =>
      decide (4 ≤ z.val) = false ∧ first z = false).card = m) :
    blame eightNoises (eightSampler first) laterBitsDiffer (fun _ : Fin 3 => false) 0 true =
      n / 4 * (1 / 4) + m / 4 * (3 / 4) := by
  have pos (r : Fin 3) : 0 < fairBits (before [] (fun _ : Fin 3 => false) r) false := by
    norm_num [fairBits]
  have row1 := posterior_eight fair (h := [true]) (by simp) (by simp) true one
  have row0 := posterior_eight fair (h := [true]) (by simp) (by simp) false zero
  have next (b : Bool) : posteriorKernel eightNoises (eightSampler first) (fun _ : Fin 3 => false)
      (eightSampler first) [true, b] true = 3 / 4 := by
    have := posterior_eight fair (h := [true, b]) (by simp) (by simp) true (n := 3)
      (show (Finset.univ.filter fun z : Fin 8 => decide (4 ≤ z.val) = false ∧
        decide (1 ≤ z.val ∧ z.val ≤ 4) = true).card = 3 by decide)
    simpa using this
  have next' (b : Bool) : posteriorKernel eightNoises (eightSampler first) (fun _ : Fin 3 => false)
      (eightSampler first) [true, b] false = 1 / 4 := by
    have := posterior_eight fair (h := [true, b]) (by simp) (by simp) false (n := 1)
      (show (Finset.univ.filter fun z : Fin 8 => decide (4 ≤ z.val) = false ∧
        decide (1 ≤ z.val ∧ z.val ≤ 4) = false).card = 1 by decide)
    simpa using this
  rw [blame_eq_value (isSampler_eight fair) pos]
  change value _ laterBitsDiffer 2 [true] = _
  simp only [value_one_step, value_at_end, Fintype.sum_bool, List.cons_append, List.nil_append,
    row1, row0, next, next']
  norm_num [laterBitsDiffer]

/-- **A step that moves nothing can still need noise.** All tokens are fair bits, and the run is
`0, 0, 0`. Change its first bit to `1`. Then success means that the two later bits differ. The first
of these bits does not move the expected outcome, whatever it is. Now take two samplers that differ
only in how they draw this bit. Given the run, it is `1` with probability `1/4` under the first
sampler and `3/4` under the second one. The next bit is `1` with probability `3/4` under both,
whatever the bit before it is. Then the blames are `5/8` and `3/8`. -/
theorem stillStep_needs_noise :
    IsRowStochastic fairBits ∧
      (∀ b, value fairBits laterBitsDiffer 1 [true, b] = value fairBits laterBitsDiffer 2 [true]) ∧
      IsSampler fairBits 3 eightNoises (eightSampler rareOne) ∧
      IsSampler fairBits 3 eightNoises (eightSampler oftenOne) ∧
      (∀ h, h ≠ [true] → eightSampler rareOne h = eightSampler oftenOne h) ∧
      posteriorKernel eightNoises (eightSampler rareOne) (fun _ : Fin 3 => false)
        (eightSampler rareOne) [true] true = 1 / 4 ∧
      posteriorKernel eightNoises (eightSampler oftenOne) (fun _ : Fin 3 => false)
        (eightSampler oftenOne) [true] true = 3 / 4 ∧
      (∀ b, posteriorKernel eightNoises (eightSampler rareOne) (fun _ : Fin 3 => false)
        (eightSampler rareOne) [true, b] true = 3 / 4) ∧
      blame eightNoises (eightSampler rareOne) laterBitsDiffer (fun _ : Fin 3 => false) 0 true =
        5 / 8 ∧
      blame eightNoises (eightSampler oftenOne) laterBitsDiffer (fun _ : Fin 3 => false) 0 true =
        3 / 8 := by
  have fair (b : Bool) : (Finset.univ.filter fun z => rareOne z = b).card = 4 := by
    cases b <;> decide
  have fair' (b : Bool) : (Finset.univ.filter fun z => oftenOne z = b).card = 4 := by
    cases b <;> decide
  refine ⟨isRowStochastic_fairBits, fun b => ?_, isSampler_eight fair, isSampler_eight fair',
    fun h ne => ?_, ?_, ?_, fun b => ?_, ?_, ?_⟩
  · simp only [value_one_step, value_at_end, Fintype.sum_bool, List.cons_append, List.nil_append]
    cases b <;> norm_num [laterBitsDiffer, fairBits]
  · funext z
    match h, ne with
    | [], _ => rfl
    | [false], _ => rfl
    | [true], ne => exact absurd rfl ne
    | [true, _], _ => rfl
    | [false, _], _ => rfl
    | true :: _ :: _ :: _, _ => rfl
    | false :: _ :: _ :: _, _ => rfl
  · rw [posterior_eight fair (by simp) (by simp) true (n := 1) (by decide)]
    norm_num
  · rw [posterior_eight fair' (by simp) (by simp) true (n := 3) (by decide)]
    norm_num
  · rw [posterior_eight fair (by simp) (by simp) true (n := 3) (by cases b <;> decide)]
    norm_num
  · rw [blame_eight fair (n := 1) (m := 3) (by decide) (by decide)]
    norm_num
  · rw [blame_eight fair' (n := 3) (m := 1) (by decide) (by decide)]
    norm_num

/-! ### Select the failures after mixing -/

/-- The noise of a step is a fair bit. -/
noncomputable abbrev bitNoise : Measure Bool := toMeasure fairCoin isProbVec_fairCoin

/-- The agent writes the bit that it reads. -/
def writeNoise : List Bool → Bool → Bool := fun _ z => z

/-- Success: both bits are `1`. -/
def bothOnes (h : List Bool) : ℝ := if h = [true, true] then 1 else 0

private theorem run_fails (u : Fin 2 → Bool) :
    bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0 ↔ ¬ (u 0 = true ∧ u 1 = true) := by
  have path : List.ofFn (rollout writeNoise [] 2 u) = [u 0, u 1] := by
    simp [rollout, writeNoise, List.ofFn_succ, Fin.tail]
  rw [path, bothOnes]
  simp

private theorem replay_succeeds (u : Fin 2 → Bool) :
    bothOnes (List.ofFn (rollout (changed writeNoise 0 true) [] 2 u)) = 1 ↔ u 1 = true := by
  have path : List.ofFn (rollout (changed writeNoise 0 true) [] 2 u) = [true, u 1] := by
    simp [rollout, changed, writeNoise, List.ofFn_succ, Fin.tail]
  rw [path, bothOnes]
  simp

private theorem real_box (ν : Fin 2 → Measure Bool) [∀ r, IsProbabilityMeasure (ν r)] (x y : Bool) :
    (Measure.pi ν).real {u | u 0 = x ∧ u 1 = y} = (ν 0).real {x} * (ν 1).real {y} := by
  have eq : {u : Fin 2 → Bool | u 0 = x ∧ u 1 = y} = Set.univ.pi ![{x}, {y}] := by
    ext u
    simp [Set.mem_pi, Fin.forall_fin_two]
  rw [eq, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
  rfl

private theorem real_false (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ν.real {false} = 1 - ν.real {true} := by
  rw [← probReal_compl_eq_one_sub (measurableSet_singleton true)]
  congr 1
  ext b
  cases b <;> simp

private theorem real_fails (ν : Fin 2 → Measure Bool) [∀ r, IsProbabilityMeasure (ν r)] {p : ℝ}
    (law : ∀ r, (ν r).real {true} = p) :
    (Measure.pi ν).real {u | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0} = 1 - p ^ 2 := by
  have eq : {u : Fin 2 → Bool | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0} =
      {u | u 0 = true ∧ u 1 = true}ᶜ := by
    ext u
    exact run_fails u
  rw [eq, probReal_compl_eq_one_sub (Set.toFinite _).measurableSet, real_box, law, law]
  ring

/-- The rate of rescue among failures if both bits are independent and `1` with probability `p`. -/
private theorem share_of_bits (ν : Fin 2 → Measure Bool) [∀ r, IsProbabilityMeasure (ν r)] {p : ℝ}
    (law : ∀ r, (ν r).real {true} = p) :
    rescueShare (Measure.pi ν) writeNoise bothOnes 0 true = (1 - p) * p / (1 - p ^ 2) := by
  have saved : {u : Fin 2 → Bool | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0} ∩
      {u | bothOnes (List.ofFn (rollout (changed writeNoise 0 true) [] 2 u)) = 1} =
        {u | u 0 = false ∧ u 1 = true} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, run_fails, replay_succeeds]
    generalize u 0 = x
    generalize u 1 = y
    cases x <;> cases y <;> simp
  rw [rescueShare, measureReal_cond_eq_div _ (Set.toFinite _).measurableSet, real_fails ν law]
  refine congrArg (· / _) ((congrArg _ saved).trans ?_)
  rw [real_box, real_false, law, law]

private theorem bitNoise_real (b : Bool) : bitNoise.real {b} = 1 / 2 :=
  toMeasure_real_singleton isProbVec_fairCoin b

/-- **Select the failures after mixing.** The two bits of a run are independent and fair, and
success means that both are `1`. The first bit is changed to `1`. This saves one third of the
failures. New trials in which every step takes its noise from another stored trial show the same
rate. Now select the failures first, and let every step of a new trial take its noise from another
one of the failures. Then the rate among the failures is `1/4`. -/
theorem select_after_mixing {ι : Type w} [Fintype ι] {σ : Fin 2 → ι} (inj : Function.Injective σ) :
    rescueShare (tapeLaw bitNoise 2) writeNoise bothOnes 0 true = 1 / 3 ∧
      rescueShare ((Measure.pi fun _ : ι => tapeLaw bitNoise 2).map (mixed σ)) writeNoise bothOnes
        0 true = 1 / 3 ∧
      rescueShare ((Measure.pi fun _ : ι => cond (tapeLaw bitNoise 2)
        {u | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0}).map (mixed σ)) writeNoise
          bothOnes 0 true = 1 / 4 := by
  have stored : rescueShare (tapeLaw bitNoise 2) writeNoise bothOnes 0 true = 1 / 3 := by
    refine (share_of_bits (fun _ => bitNoise) fun _ => bitNoise_real true).trans ?_
    norm_num
  refine ⟨stored, ?_, ?_⟩
  · rw [rescueShare_mixed inj
      (Basic.Sequence.tapeLaw_iIndepFun bitNoise 2) writeNoise bothOnes 0 true]
    exact stored
  · have fails := real_fails (fun _ => bitNoise) fun _ => bitNoise_real true
    have some : tapeLaw bitNoise 2
        {u | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0} ≠ 0 := by
      intro zero
      rw [measureReal_def, zero] at fails
      norm_num at fails
    have _ := cond_isProbabilityMeasure some
    have joint : ∀ r : Fin 2, (tapeLaw bitNoise 2).real
        ({u | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0} ∩ {u | u r = true}) =
          1 / 4 := by
      have one := real_box (fun _ => bitNoise) true false
      have two := real_box (fun _ => bitNoise) false true
      rw [bitNoise_real, bitNoise_real] at one two
      refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
      · refine Eq.trans ?_ (one.trans (by norm_num))
        congr 1
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, run_fails]
        generalize u 0 = x
        generalize u 1 = y
        cases x <;> cases y <;> simp
      · refine Eq.trans ?_ (two.trans (by norm_num))
        congr 1
        ext u
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, run_fails]
        generalize u 0 = x
        generalize u 1 = y
        cases x <;> cases y <;> simp
    have law (r : Fin 2) : ((cond (tapeLaw bitNoise 2)
        {u | bothOnes (List.ofFn (rollout writeNoise [] 2 u)) = 0}).map fun u => u r).real {true} =
          1 / 3 := by
      rw [map_measureReal_apply (measurable_pi_apply r) (measurableSet_singleton true),
        measureReal_cond_eq_div _ (Set.toFinite _).measurableSet, fails]
      refine (congrArg (· / _) (joint r)).trans ?_
      norm_num
    rw [map_mixed inj, share_of_bits _ law]
    norm_num

end WhichStep.Replay.Examples
