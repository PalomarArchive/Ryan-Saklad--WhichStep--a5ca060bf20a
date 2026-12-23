module

public import WhichStep.Replay.Examples.FiveStepsNotExact
public import WhichStep.Replay.TwoChangesAttained

/-! # Is step 2 the decisive one? Four later steps

All tokens are bits, with `true` for `1`. The run is `0, 0, 0, 0, 0` and it fails, because success
means that step 5 is `1`. One correction puts a `1` at step 1, the other puts a `1` at step 2.

* After the first correction step 2 is a fair bit `z` and step 3 is `0`.
* After the second correction step 3 is a fair bit `z'`.
* In both cases step 4 is a fair bit `u`. If `z` (or `z'`) is `0`, step 5 is `1` exactly when
  `u = 1`. If it is `1`, step 5 is a fair bit.
* In the run the token at step 3 has probability `1/2`. Those at steps 2, 4 and 5 have
  probability `1`.

Each correction alone saves the run with probability `1/2`. How often does the first one fail and
the second one succeed on the same noise, given the run?

| the chance that only the second correction saves the run | least | greatest |
|---|---|---|
| in the recursion | `0` | `1/2` |
| under a sampler | `1/8` | `3/8` |

If `z ≠ z'`, the chance of this is `1/4`. If `z = z'`, it can be any number between `0` and `1/2`.
Given the run, `z'` can have any law. But a sampler has one such law, and `z` is a fair bit that is
independent of `z'`. So `z ≠ z'` has the chance `1/2`. The recursion lets the law of `z'` depend on
`z`, so there `z'` can always be equal to `z`.

* `fourSteps`: the values that samplers give are exactly the numbers between `1/8` and `3/8`.
* `fourSteps_recursion`: the recursion gives `0` and `1/2`.
* `twoChangesRange_needs_three_steps`: so three cannot be replaced by four in
  `WhichStep.Replay.TwoChangesRangeAttained`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Bounds (nominal_mem_envelope rowEnvelope)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic bernoulliVec bernoulliVec_apply_false
  bernoulliVec_apply_true isCoupling_mul)
open Basic.Sampling (sharedNoiseTable uniformRank)
open Basic.Sequence (TokenKernel before coupledTrace)

universe v

/-! ### The run and the two corrections -/

/-- The chance that the next bit is `1`. -/
def fourChance : List Bool → ℚ
  | [false] | [true, _] | [false, false, false] | [false, false, _, _] => 0
  | [true, false, _, u] | [false, true, false, u] => u.toNat
  | _ => 1 / 2

/-- The run of the example: five bits `0`. -/
def fourRun : Fin 5 → Bool := fun _ => false

private theorem range_four (h : List Bool) : fourChance h ∈ Icc (0 : ℚ) 1 := by
  unfold fourChance
  split <;> first
    | norm_num; done
    | rename_i b; cases b <;> norm_num

/-- The rows of the example are probability vectors. -/
theorem fourKernel_stochastic : IsRowStochastic (bitKernel fourChance) :=
  isRowStochastic_bitKernel range_four

private theorem run_chance (r : Fin 5) : bitKernel fourChance (before [] fourRun r) (fourRun r) =
    if r = 0 ∨ r = 2 then 1 / 2 else 1 := by
  have chance : ∀ r : Fin 5,
      fourChance (before [] fourRun r) = if r = 0 ∨ r = 2 then 1 / 2 else 0 := by
    decide +kernel
  change bernoulliVec (fourChance (before [] fourRun r) : ℝ) false = _
  rw [bernoulliVec_apply_false, chance]
  split <;> norm_num

/-- The run of the example has positive probability. -/
theorem fourRun_pos (r : Fin 5) :
    0 < bitKernel fourChance (before [] fourRun r) (fourRun r) := by
  rw [run_chance]
  split <;> norm_num

private theorem taken_four (r : Fin 5) :
    taken (bitKernel fourChance) fourRun r = if r = 0 ∨ r = 2 then 1 / 2 else 1 := by
  rw [taken, dite_eq_left r.isLt]
  exact run_chance r

/-! ### What every sampler gives -/

/-- If the run has a certain token at a step, then the noise of this step given the run is fresh
noise. -/
private theorem noiseGiven_of_certain {V : Type*} {K : TokenKernel V} {T : ℕ} {U : Type v}
    [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (hf : IsSampler K T μ f) {s : Fin T → V} {r : Fin T} (certain : K (before [] s r) (s r) = 1) :
    noiseGiven μ f s r = μ := by
  have mass : μ {z | f (before [] s r) z = s r} = 1 := by
    rw [← ENNReal.toReal_eq_one_iff]
    exact (hf.law _ (by rw [length_before_nil]; exact r.isLt) _).trans certain
  have all := (mem_ae_iff_prob_eq_one (hf.fibres _ _)).mpr mass
  simp only [noiseGiven, r.isLt, dite_true, ProbabilityTheory.cond, Fin.eta, mass, inv_one,
    one_smul]
  exact Measure.restrict_eq_self_of_ae_mem all

private theorem row_bits {q α : ℝ} {p : Bool → ℝ} (hp : p ∈ rowEnvelope (bernoulliVec q) α) :
    p = bernoulliVec (p true) ∧ p true ≤ q / α ∧ 1 - p true ≤ (1 - q) / α := by
  have sum := hp.2
  rw [Fintype.sum_bool] at sum
  have no : p false = 1 - p true := by linarith
  refine ⟨?_, (hp.1 true).2, no ▸ (hp.1 false).2⟩
  funext b
  cases b
  · exact no
  · rfl

private theorem single_true : (Pi.single true 1 : Bool → ℝ) = bernoulliVec 1 := by
  funext b
  cases b <;> simp [bernoulliVec]

private theorem single_false : (Pi.single false 1 : Bool → ℝ) = bernoulliVec 0 := by
  funext b
  cases b <;> simp [bernoulliVec]

/-- **What every sampler gives.** Given the run, the bit `z'` has some law `ρ`. The bit `z` is fair
and independent of `z'`. So the mean of a question about the two replays is the mean over `ρ` and
over a fair bit of what the last two steps give. -/
theorem fourSteps_mean {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List Bool → U → Bool} (hf : IsSampler (bitKernel fourChance) 5 μ f)
    (c : List Bool → List Bool → ℝ) : ∃ ρ : Bool → ℝ, IsProbVec ρ ∧
      pairBlame μ f c fourRun 0 true 1 true =
        1 / 2 * ∑ b, ρ b * ∑ z, pairMean μ f c 2 [true, z, false] [false, true, b] := by
  let R := posteriorPair μ f fourRun (replayed f fourRun 0 true) (replayed f fourRun 1 true)
  let W (n : ℕ) (h h' : List Bool) : ℝ := ∑ x, ∑ y, coupledTrace R h h' n x y *
    c (h ++ List.ofFn x) (h' ++ List.ofFn y)
  have step (n : ℕ) (h h' : List Bool) :
      W (n + 1) h h' = ∑ b, ∑ b', R h h' b b' * W n (h ++ [b]) (h' ++ [b']) :=
    coupledTrace_mean_succ R c n h h'
  have rows {h h' : List Bool} (len : h.length = h'.length) :
      IsCoupling (posteriorKernel μ f fourRun (replayed f fourRun 0 true) h)
        (posteriorKernel μ f fourRun (replayed f fourRun 1 true) h') (R h h') :=
    isCoupling_posteriorPair μ f fourRun (measurableFibres_replayed hf.fibres fourRun 0 true h)
      (measurableFibres_replayed hf.fibres fourRun 1 true h') len
  have mem (h : List Bool) (hh : h.length < 5) :=
    posteriorKernel_mem_replayRows fourKernel_stochastic hf fourRun_pos 0 true hh
  have mem' (h : List Bool) (hh : h.length < 5) :=
    posteriorKernel_mem_replayRows fourKernel_stochastic hf fourRun_pos 1 true hh
  -- the rows of the first three steps
  have taken₁ : taken (bitKernel fourChance) fourRun 1 = 1 := by simpa using taken_four 1
  have taken₂ : taken (bitKernel fourChance) fourRun 2 = 1 / 2 := by simpa using taken_four 2
  have first₀ : posteriorKernel μ f fourRun (replayed f fourRun 0 true) [] = bernoulliVec 1 := by
    simpa [replayRows, single_true] using mem [] (by simp)
  have second₀ : posteriorKernel μ f fourRun (replayed f fourRun 1 true) [] = bernoulliVec 0 := by
    simpa [replayRows, single_false, fourRun] using mem' [] (by simp)
  have first₁ : posteriorKernel μ f fourRun (replayed f fourRun 0 true) [true] =
      bernoulliVec (1 / 2) := by
    have row := mem [true] (by simp)
    simp only [replayRows, List.length_singleton, taken₁] at row
    obtain ⟨eq, up, down⟩ := row_bits row
    rw [eq]
    congr 1
    norm_num [fourChance] at up down
    linarith
  have second₁ : posteriorKernel μ f fourRun (replayed f fourRun 1 true) [false] =
      bernoulliVec 1 := by
    simpa [replayRows, single_true] using mem' [false] (by simp)
  have first₂ (z : Bool) : posteriorKernel μ f fourRun (replayed f fourRun 0 true) [true, z] =
      bernoulliVec 0 := by
    have row := mem [true, z] (by simp)
    simp only [replayRows, List.length_cons, List.length_nil, Nat.reduceAdd, taken₂] at row
    obtain ⟨eq, up, -⟩ := row_bits row
    have low := (row.1 true).1
    rw [eq]
    congr 1
    norm_num [fourChance] at up
    linarith
  obtain ⟨ρ, hρ, second₂⟩ : ∃ ρ : Bool → ℝ, IsProbVec ρ ∧
      posteriorKernel μ f fourRun (replayed f fourRun 1 true) [false, true] = ρ :=
    ⟨_, isProbVec_of_mem_replayRows (mem' [false, true] (by simp)), rfl⟩
  have no : ρ false = 1 - ρ true := by
    have := hρ.sum_eq_one
    rw [Fintype.sum_bool] at this
    linarith
  have bits : ρ = bernoulliVec (ρ true) := by
    funext b
    cases b
    · exact no
    · rfl
  -- the first three steps
  have one : W 5 [] [] = W 4 [true] [false] := by
    have joint := rows (h := []) (h' := []) rfl
    rw [first₀, second₀] at joint
    obtain ⟨eq, low, high⟩ := sum_coupling_bits joint fun b b' => W 4 ([] ++ [b]) ([] ++ [b'])
    have both : R [] [] true true = 0 := by
      norm_num at low high
      linarith
    rw [step, eq, both]
    simp [bitMean]
  have two : W 4 [true] [false] = 1 / 2 * ∑ z, W 3 [true, z] [false, true] := by
    have joint := rows (h := [true]) (h' := [false]) rfl
    rw [first₁, second₁] at joint
    obtain ⟨eq, low, high⟩ := sum_coupling_bits joint
      fun b b' => W 3 ([true] ++ [b]) ([false] ++ [b'])
    have both : R [true] [false] true true = 1 / 2 := by
      norm_num at low high
      linarith
    rw [step, eq, both]
    simp only [bitMean, List.cons_append, List.nil_append, Fintype.sum_bool]
    ring
  have three (z : Bool) : W 3 [true, z] [false, true] =
      ∑ b, ρ b * W 2 [true, z, false] [false, true, b] := by
    have joint := rows (h := [true, z]) (h' := [false, true]) rfl
    rw [first₂, second₂, bits] at joint
    obtain ⟨eq, low, high⟩ := sum_coupling_bits joint
      fun b b' => W 2 ([true, z] ++ [b]) ([false, true] ++ [b'])
    have both : R [true, z] [false, true] true true = 0 := by
      have := hρ.nonneg true
      simp only [this, inf_of_le_left] at high
      exact le_antisymm high ((le_max_left _ _).trans low)
    rw [step, eq, both]
    simp only [bitMean, List.cons_append, List.nil_append, Fintype.sum_bool, no]
    ring
  -- the last two steps read fresh noise
  have fresh {h h' : List Bool} (r : Fin 5) (late : r = 3 ∨ r = 4) (len : h.length = r)
      (len' : h'.length = r) : R h h' = sharedNoiseTable μ (f h) (f h') := by
    have certain : bitKernel fourChance (before [] fourRun r) (fourRun r) = 1 := by
      rw [run_chance, ite_eq_right (by rcases late with rfl | rfl <;> decide)]
    have pos : 1 < r.val := by rcases late with rfl | rfl <;> decide
    have at_h : replayed f fourRun 0 true h = f h := by
      funext z
      simp only [replayed, len]
      rw [dite_eq_right (by simp), ite_eq_right (by simp; omega)]
    have at_h' : replayed f fourRun 1 true h' = f h' := by
      funext z
      simp only [replayed, len']
      rw [dite_eq_right (by simp; omega), ite_eq_right (by simp; omega)]
    simp only [R, posteriorPair, at_h, at_h', len, noiseGiven_of_certain hf certain]
  have last (z b : Bool) : W 2 [true, z, false] [false, true, b] =
      pairMean μ f c 2 [true, z, false] [false, true, b] := by
    have done (h h' : List Bool) : W 0 h h' = pairMean μ f c 0 h h' := by
      simp [W, pairMean]
    rw [step, pairMean_succ_eq_sum hf.fibres, fresh 3 (.inl rfl) rfl rfl]
    refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun d' _ => ?_
    rw [step, pairMean_succ_eq_sum hf.fibres, fresh 4 (.inr rfl) rfl rfl]
    simp only [done]
  refine ⟨ρ, hρ, ?_⟩
  have start : pairBlame μ f c fourRun 0 true 1 true = W 5 [] [] := by
    rw [pairBlame_eq_sum μ hf.fibres]
    rfl
  rw [start, one, two]
  simp only [three, last, Fintype.sum_bool]
  ring

/-- **Every sampler has at least `1/8` and at most `3/8`.** -/
theorem fourSteps_mem_Icc {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List Bool → U → Bool}
    (hf : IsSampler (bitKernel fourChance) 5 μ f) :
    pairBlame μ f (rescues fun h => (lastBit h : ℝ)) fourRun 0 true 1 true ∈
      Icc (1 / 8 : ℝ) (3 / 8) := by
  let c (h h' : List Bool) : ℚ := (1 - lastBit h) * lastBit h'
  have question : rescues (fun h => (lastBit h : ℝ)) = fun h h' => (c h h' : ℝ) := rescues_cast _
  obtain ⟨ρ, hρ, eq⟩ := fourSteps_mean hf (rescues fun h => (lastBit h : ℝ))
  have ends (z b : Bool) := pairMean_mem_Icc fourKernel_stochastic
    (rescues fun h => (lastBit h : ℝ)) (m := 2) (h := [true, z, false]) (h' := [false, true, b])
    rfl hf
  simp only [question, pairLow_bits range_four, pairHigh_bits range_four] at ends
  have low : ∀ b, 1 / 4 ≤ ∑ z, bitLow fourChance c 2 [true, z, false] [false, true, b] := by
    decide +kernel
  have high : ∀ b, ∑ z, bitHigh fourChance c 2 [true, z, false] [false, true, b] ≤ 3 / 4 := by
    decide +kernel
  have between (b : Bool) : ∑ z, pairMean μ f (fun h h' => (c h h' : ℝ)) 2 [true, z, false]
      [false, true, b] ∈ Icc (1 / 4 : ℝ) (3 / 4) := by
    have below := Rat.cast_le (K := ℝ) |>.mpr (low b)
    have above := Rat.cast_le (K := ℝ) |>.mpr (high b)
    rw [Rat.cast_sum] at below above
    constructor
    · refine le_trans (by norm_num) (below.trans (Finset.sum_le_sum fun z _ => (ends z b).1))
    · exact (Finset.sum_le_sum fun z _ => (ends z b).2).trans (above.trans (by norm_num))
  have left := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (between b).1 (hρ.nonneg b)
  have right := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (between b).2 (hρ.nonneg b)
  rw [← Finset.sum_mul, hρ.sum_eq_one] at left right
  rw [eq]
  simp only [question]
  constructor <;> linarith

private theorem ranked_value (up : List Bool → Bool) {r : ℚ}
    (value : ∀ b, ∑ z, bitRanked fourChance up (fun h h' => (1 - lastBit h) * lastBit h') 2
      [true, z, false] [false, true, b] = r) :
    pairBlame uniformRank (rankedBits fourChance up) (rescues fun h => (lastBit h : ℝ)) fourRun
      0 true 1 true = 1 / 2 * r := by
  obtain ⟨ρ, hρ, eq⟩ := fourSteps_mean (isSampler_rankedBits range_four up 5)
    (rescues fun h => (lastBit h : ℝ))
  rw [eq, rescues_cast]
  simp only [pairMean_rankedBits range_four]
  have cast (b : Bool) := congrArg (fun q : ℚ => (q : ℝ)) (value b)
  simp only [Rat.cast_sum] at cast
  simp only [cast, ← Finset.sum_mul, hρ.sum_eq_one, one_mul]

/-- **Both ends occur.** Let every step read one uniform number and return `1` for the least
numbers. Then the chance is `1/8`. If the steps after the first correction return `1` for the
greatest numbers instead, it is `3/8`. -/
theorem fourSteps_attained :
    pairBlame uniformRank (rankedBits fourChance fun _ => false)
        (rescues fun h => (lastBit h : ℝ)) fourRun 0 true 1 true = 1 / 8 ∧
      pairBlame uniformRank (rankedBits fourChance fun h => h.head? == some true)
        (rescues fun h => (lastBit h : ℝ)) fourRun 0 true 1 true = 3 / 8 := by
  constructor
  · rw [ranked_value (r := 1 / 4) _ (by decide +kernel)]
    norm_num
  · rw [ranked_value (r := 3 / 4) _ (by decide +kernel)]
    norm_num

/-- **The exact range for four later steps.** A number is the chance, given the run, that the first
correction fails and the second succeeds under some sampler with the kernel of the example exactly
when it lies between `1/8` and `3/8`. -/
theorem fourSteps {r : ℝ} :
    (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsProbabilityMeasure μ ∧ IsSampler (bitKernel fourChance) 5 μ f ∧
        pairBlame μ f (rescues fun h => (lastBit h : ℝ)) fourRun 0 true 1 true = r) ↔
      r ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  constructor
  · rintro ⟨U, _, μ, f, _, hf, rfl⟩
    exact fourSteps_mem_Icc hf
  · intro hr
    exact exists_sampler_between_replays (isSampler_rankedBits range_four (fun _ => false) 5)
      (isSampler_rankedBits range_four (fun h => h.head? == some true) 5) _ 0 true 1 true
      (by rwa [fourSteps_attained.1, fourSteps_attained.2])

/-! ### What the recursion gives -/

section Recursion

variable {V : Type*} [Fintype V] {Q Q' : List V → Set (V → ℝ)}

/-- The only part of a law with mass `1` is the law itself. -/
private theorem rowEnvelope_one {q : V → ℝ} (hq : IsProbVec q) : rowEnvelope q 1 = {q} := by
  ext p
  constructor
  · intro hp
    have le (b : V) (_ : b ∈ Finset.univ) : p b ≤ q b := by simpa using (hp.1 b).2
    have eq := (Finset.sum_eq_sum_iff_of_le le).mp (hp.2.trans hq.sum_eq_one.symm)
    exact funext fun b => eq b (Finset.mem_univ b)
  · rintro rfl
    exact nominal_mem_envelope _ hq one_pos le_rfl

/-- The lower end reads the rows only at the histories that are still incomplete. -/
private theorem pairLow_congr {Q₁ Q₁' : List V → Set (V → ℝ)} (c : List V → List V → ℝ) {n : ℕ}
    {h h' : List V} (rows : ∀ g, h.length ≤ g.length → g.length < h.length + n → Q g = Q₁ g)
    (rows' : ∀ g, h'.length ≤ g.length → g.length < h'.length + n → Q' g = Q₁' g) :
    pairLow Q Q' c n h h' = pairLow Q₁ Q₁' c n h h' := by
  induction n generalizing h h' with
  | zero => rfl
  | succ n ih =>
    have next (b b' : V) : pairLow Q Q' c n (h ++ [b]) (h' ++ [b']) =
        pairLow Q₁ Q₁' c n (h ++ [b]) (h' ++ [b']) := by
      refine ih (fun g hg hl => rows g ?_ ?_) fun g hg hl => rows' g ?_ ?_ <;>
        simp only [List.length_append, List.length_singleton] at hg hl <;> omega
    simp only [pairLow, rows h le_rfl (by omega), rows' h' le_rfl (by omega), next]

/-- The least mean of a nonnegative question is nonnegative. -/
private theorem pairLow_nonneg {c : List V → List V → ℝ} (nonneg : ∀ g g', 0 ≤ c g g') (n : ℕ)
    (h h' : List V) : 0 ≤ pairLow Q Q' c n h h' := by
  induction n generalizing h h' with
  | zero => exact nonneg h h'
  | succ n ih =>
    refine Real.sInf_nonneg ?_
    rintro _ ⟨p, -, q, -, J, hJ, rfl⟩
    exact Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun b' _ =>
      mul_nonneg (hJ.nonneg b b') (ih _ _)

/-- A bound for the question at all pairs of complete histories bounds its greatest mean. -/
private theorem pairHigh_le (prob : ∀ g, ∀ p ∈ Q g, IsProbVec p) {c : List V → List V → ℝ} {C : ℝ}
    (nonneg : 0 ≤ C) {n : ℕ} {h h' : List V} (bound : ∀ g g', g.length = h.length + n →
      g'.length = h'.length + n → c g g' ≤ C) : pairHigh Q Q' c n h h' ≤ C := by
  induction n generalizing h h' with
  | zero => exact bound h h' rfl rfl
  | succ n ih =>
    refine Real.sSup_le ?_ nonneg
    rintro _ ⟨p, hp, q, -, J, hJ, rfl⟩
    have total : ∑ b, ∑ b', J b b' * C = C := by
      simp only [← Finset.sum_mul, hJ.row, (prob h p hp).sum_eq_one, one_mul]
    refine le_trans (Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun b' _ =>
      mul_le_mul_of_nonneg_left (ih fun g g' hg hg' => bound g g' ?_ ?_) (hJ.nonneg b b')) total.le
    · simp only [List.length_append, List.length_singleton] at hg
      omega
    · simp only [List.length_append, List.length_singleton] at hg'
      omega

end Recursion

private theorem bernoulliVec_mem {p q α : ℝ} (yes : 0 ≤ p ∧ p ≤ q / α)
    (no : 0 ≤ 1 - p ∧ 1 - p ≤ (1 - q) / α) : bernoulliVec p ∈ rowEnvelope (bernoulliVec q) α := by
  refine ⟨fun b => ?_, by simp [bernoulliVec]⟩
  cases b
  · exact no
  · exact yes

/-- Independent next bits with allowed laws bound the lower end from above. -/
private theorem pairLow_le_product {Q Q' : List Bool → Set (Bool → ℝ)}
    (prob : ∀ g, ∀ p ∈ Q g, IsProbVec p) (prob' : ∀ g, ∀ p ∈ Q' g, IsProbVec p)
    (c : List Bool → List Bool → ℝ) (n : ℕ) {h h' : List Bool} {p q : ℝ}
    (hp : bernoulliVec p ∈ Q h) (hq : bernoulliVec q ∈ Q' h') :
    pairLow Q Q' c (n + 1) h h' ≤
      (1 - p) * ((1 - q) * pairLow Q Q' c n (h ++ [false]) (h' ++ [false]) +
          q * pairLow Q Q' c n (h ++ [false]) (h' ++ [true])) +
        p * ((1 - q) * pairLow Q Q' c n (h ++ [true]) (h' ++ [false]) +
          q * pairLow Q Q' c n (h ++ [true]) (h' ++ [true])) := by
  refine (pairLow_succ_le (prob h) hp hq (isCoupling_mul (prob h _ hp) (prob' h' _ hq)) c n).trans
    (le_of_eq ?_)
  simp only [Fintype.sum_bool, bernoulliVec_apply_true, bernoulliVec_apply_false]
  ring

/-- After both corrections the rows of the last two steps are the rows of the kernel. -/
private theorem rows_late (t : Fin 5) (a : Bool) (ht : t ≤ 1) (g : List Bool)
    (hg : g.length = 3 ∨ g.length = 4) :
    replayRows (bitKernel fourChance) fourRun t a g = {bitKernel fourChance g} := by
  have ht' : t.val ≤ 1 := ht
  have one : taken (bitKernel fourChance) fourRun g.length = 1 := by
    rcases hg with e | e <;> rw [e]
    · simpa using taken_four 3
    · simpa using taken_four 4
  rw [replayRows, dite_eq_right (by omega), ite_eq_right (by omega), one,
    rowEnvelope_one (fourKernel_stochastic g)]

/-- The recursion may let `z'` be equal to `z`. -/
private theorem pairLow_le_equal (c : List Bool → List Bool → ℝ) :
    pairLow (replayRows (bitKernel fourChance) fourRun 0 true)
        (replayRows (bitKernel fourChance) fourRun 1 true) c 5 [] [] ≤
      1 / 2 * ∑ z, pairLow (fun g => {bitKernel fourChance g}) (fun g => {bitKernel fourChance g})
        c 2 [true, z, false] [false, true, z] := by
  have prob (t : Fin 5) (g : List Bool) :
      ∀ p ∈ replayRows (bitKernel fourChance) fourRun t true g, IsProbVec p :=
    fun p hp => isProbVec_of_mem_replayRows hp
  have taken₁ : taken (bitKernel fourChance) fourRun 1 = 1 := by simpa using taken_four 1
  have taken₂ : taken (bitKernel fourChance) fourRun 2 = 1 / 2 := by simpa using taken_four 2
  have one := pairLow_le_product (prob 0) (prob 1) c 4 (h := []) (h' := []) (p := 1) (q := 0)
    (by simp [replayRows, single_true]) (by simp [replayRows, single_false, fourRun])
  have two := pairLow_le_product (prob 0) (prob 1) c 3 (h := [true]) (h' := [false]) (p := 1 / 2)
    (q := 1) (by
      simp only [replayRows, List.length_singleton, taken₁]
      exact bernoulliVec_mem (by norm_num [fourChance]) (by norm_num [fourChance]))
    (by simp [replayRows, single_true])
  have three (z : Bool) := pairLow_le_product (prob 0) (prob 1) c 2 (h := [true, z])
    (h' := [false, true]) (p := 0) (q := if z then 1 else 0) (by
      simp only [replayRows, List.length_cons, List.length_nil, Nat.reduceAdd, taken₂]
      exact bernoulliVec_mem (by norm_num [fourChance]) (by norm_num [fourChance])) (by
      simp only [replayRows, List.length_cons, List.length_nil, Nat.reduceAdd, taken₂]
      cases z <;> exact bernoulliVec_mem (by norm_num [fourChance]) (by norm_num [fourChance]))
  have last (z b : Bool) := pairLow_congr
    (Q := replayRows (bitKernel fourChance) fourRun 0 true)
    (Q' := replayRows (bitKernel fourChance) fourRun 1 true)
    (Q₁ := fun g => {bitKernel fourChance g}) (Q₁' := fun g => {bitKernel fourChance g}) c (n := 2)
    (h := [true, z, false]) (h' := [false, true, b])
    (fun g hg hl => rows_late 0 true (by decide) g (by simp at hg hl; omega))
    fun g hg hl => rows_late 1 true (by decide) g (by simp at hg hl; omega)
  have no := three false
  have yes := three true
  simp only [List.cons_append, List.nil_append, last, Bool.false_eq_true, ite_true, ite_false]
    at one two no yes
  rw [Fintype.sum_bool]
  linarith

/-- **The recursion gives `0` and `1/2`.** -/
theorem fourSteps_recursion :
    pairLow (replayRows (bitKernel fourChance) fourRun 0 true)
        (replayRows (bitKernel fourChance) fourRun 1 true)
        (rescues fun h => (lastBit h : ℝ)) 5 [] [] = 0 ∧
      pairHigh (replayRows (bitKernel fourChance) fourRun 0 true)
        (replayRows (bitKernel fourChance) fourRun 1 true)
        (rescues fun h => (lastBit h : ℝ)) 5 [] [] = 1 / 2 := by
  let c (h h' : List Bool) : ℚ := (1 - lastBit h) * lastBit h'
  have question : rescues (fun h => (lastBit h : ℝ)) = fun h h' => (c h h' : ℝ) := rescues_cast _
  have nonneg (h h' : List Bool) : (0 : ℝ) ≤ c h h' := by
    rcases lastBit_eq_zero_or_one h with e | e <;> rcases lastBit_eq_zero_or_one h' with e' | e' <;>
      simp [c, e, e']
  rw [question]
  constructor
  · refine le_antisymm ((pairLow_le_equal _).trans ?_) (pairLow_nonneg nonneg _ _ _)
    simp only [pairLow_bits range_four]
    have zero : ∀ z, bitLow fourChance c 2 [true, z, false] [false, true, z] = 0 := by
      decide +kernel
    simp [zero]
  · refine le_antisymm ?_ ?_
    · refine (pairHigh_add _ _ _ 3 2 [] []).trans_le (pairHigh_le
        (fun g p hp => isProbVec_of_mem_replayRows hp) (by norm_num) fun g g' hg hg' => ?_)
      have small : ∀ x y z x' y' z' : Bool,
          bitHigh fourChance c 2 [x, y, z] [x', y', z'] ≤ 1 / 2 := by
        decide +kernel
      obtain ⟨x, y, z, rfl⟩ := List.length_eq_three.mp hg
      obtain ⟨x', y', z', rfl⟩ := List.length_eq_three.mp hg'
      have rows := pairLow_congr (Q := replayRows (bitKernel fourChance) fourRun 0 true)
        (Q' := replayRows (bitKernel fourChance) fourRun 1 true)
        (Q₁ := fun g => {bitKernel fourChance g}) (Q₁' := fun g => {bitKernel fourChance g})
        (fun h h' => -(c h h' : ℝ)) (n := 2) (h := [x, y, z]) (h' := [x', y', z'])
        (fun g hg hl => rows_late 0 true (by decide) g (by simp at hg hl; omega))
        fun g hg hl => rows_late 1 true (by decide) g (by simp at hg hl; omega)
      rw [pairHigh_eq_neg_pairLow, rows, ← pairHigh_eq_neg_pairLow, pairHigh_bits range_four]
      refine (Rat.cast_le (K := ℝ) |>.mpr (small x y z x' y' z')).trans ?_
      norm_num
    · have low := pairLow_le_equal fun h h' => -(c h h' : ℝ)
      rw [pairHigh_eq_neg_pairLow]
      have half : ∀ z, bitHigh fourChance c 2 [true, z, false] [false, true, z] = 1 / 2 := by
        decide +kernel
      have ends (z : Bool) : pairLow (fun g => {bitKernel fourChance g})
          (fun g => {bitKernel fourChance g}) (fun h h' => -(c h h' : ℝ)) 2 [true, z, false]
            [false, true, z] = -(1 / 2) := by
        have := pairHigh_bits range_four c 2 [true, z, false] [false, true, z]
        rw [pairHigh_eq_neg_pairLow, half] at this
        push_cast at this
        linarith
      rw [Fintype.sum_bool, ends, ends] at low
      linarith

/-- **Three cannot be replaced by four.** The statement
`WhichStep.Replay.TwoChangesRangeAttained` is false for `T ≤ t + 5` in place of
`T ≤ t + 4`. -/
theorem twoChangesRange_needs_three_steps :
    ¬ ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
      ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
      ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
      ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
        T ≤ t.val + 5 →
      ∀ r ∈ Icc (pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] [])
          (pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] []),
        ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
            pairBlame μ f (rescues g) s t a t' a' = r := by
  intro all
  obtain ⟨low, high⟩ := fourSteps_recursion
  obtain ⟨U, _, μ, f, _, hf, eq⟩ := all fourKernel_stochastic lastBit_eq_zero_or_one fourRun
    fourRun_pos 0 1 true true (by decide) (by decide) (by decide) (by decide) le_rfl 0
    (by rw [low, high]; norm_num)
  have := (fourSteps_mem_Icc hf).1
  rw [eq] at this
  norm_num at this

end WhichStep.Replay.Examples
