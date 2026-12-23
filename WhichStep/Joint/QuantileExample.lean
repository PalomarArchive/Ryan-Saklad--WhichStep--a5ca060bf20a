module

public import WhichStep.Joint.QuantilePass
public import WhichStep.Joint.RowVertices

/-! # The quantile formula in two systems with equal children

The two systems of `EqualChildren` have three steps and the recorded run `000`. Only the first step
may be edited. A fair trial follows the first token `1`, and another one follows the first token
`2`.

* If both trials happen at the second step, the histories `1` and `2` have the same quantile
  function. It jumps from zero to one at `1 / 2`. The integral of the maximum is `1 / 2`.
* If the second trial happens at the third step, the quantile function of the history `2` is the
  constant `1 / 2`. The integral of the maximum is `3 / 4`.

By `ThreeSteps` these integrals are the smallest probabilities that the edit succeeds.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Bounds

namespace TwoTrials

/-- The quantile function before the second step for the history that consists of the token `a`. -/
noncomputable def quantileAfter (K : TokenKernel (Fin 3)) (g : List (Fin 3) → Bool) (a : Fin 3) :
    ℝ → ℝ :=
  rowQuantile K zeros 1 (answerScore K zeros g first 1) fun _ => a

/-- The step function that jumps from zero to one at `1 / 2`. -/
noncomputable def halfStep (t : ℝ) : ℝ := if t ≤ 1 / 2 then 0 else 1

end TwoTrials

open TwoTrials in
/-- **The formula in the example.** Let `0 < t ≤ 1`. If both trials share a step, then the
histories `1` and `2` have the same quantile function, the step function `halfStep`. If the trials
happen at different steps, then the history `1` has this function, and the quantile function of the
history `2` is the constant `1 / 2`. The formula gives `1 / 2` for the first system and `3 / 4` for
the second one. These are the smallest probabilities that editing the first step succeeds. In both
systems the probability of a success after the first token `1` is `1 / 2` for every sampler with
independent steps, and so is the one after `2`. -/
def QuantileExample : Prop :=
  (∀ t ∈ Set.Ioc (0 : ℝ) 1,
    quantileAfter sameStep sameStepGrade 1 t = halfStep t ∧
    quantileAfter sameStep sameStepGrade 2 t = halfStep t ∧
    quantileAfter twoSteps twoStepsGrade 1 t = halfStep t ∧
    quantileAfter twoSteps twoStepsGrade 2 t = 1 / 2) ∧
  quantileValue sameStep zeros sameStepGrade first 1 = 1 / 2 ∧
  quantileValue twoSteps zeros twoStepsGrade first 1 = 3 / 4 ∧
  IsLeast (attainable sameStep zeros (Pass sameStepGrade first)) (1 / 2) ∧
  IsLeast (attainable twoSteps zeros (Pass twoStepsGrade first)) (3 / 4) ∧
  ∀ a : Fin 3, a ≠ 0 →
    attainable sameStep zeros (FromHere sameStepGrade [a]) = {1 / 2} ∧
    attainable twoSteps zeros (FromHere twoStepsGrade [a]) = {1 / 2}

namespace TwoTrials

open Frequency

/-! ### Scores -/

/-- If the recorded token was certain, the smallest mean is the mean. -/
theorem lowerTail_one {p : Fin 3 → ℝ} (hp : IsProbVec p) (w : Fin 3 → ℝ) :
    lowerTail p 1 w = ∑ a, p a * w a := by
  obtain ⟨c, hc, eq⟩ := exists_eq_lowerTail hp one_pos le_rfl w
  rw [rowEnvelope_one hp, Set.mem_singleton_iff] at hc
  rw [← eq, hc]

/-- The bound after two tokens. -/
theorem passBound_two {K : TokenKernel (Fin 3)} (hK : IsRowStochastic K)
    (certain : K (before [] zeros 2) (zeros 2) = 1) (g : List (Fin 3) → Bool) (a b : Fin 3) :
    passBound K zeros g first 1 [a, b] =
      max (if g [a, b, 0] then 1 else 0) (∑ c, K [a, b] c * if g [a, b, c] then 1 else 0) := by
  rw [passBound_run (r := 2) rfl (by decide), certain, lowerTail_one (hK _)]
  simp only [passBound_zero]
  rfl

/-- The score of the answer `b` to the history `a`. -/
theorem answerScore_after (K : TokenKernel (Fin 3)) (g : List (Fin 3) → Bool) (a b : Fin 3) :
    answerScore K zeros g first 1 (fun _ => a) b =
      max (passBound K zeros g first 1 [a, 0]) (passBound K zeros g first 1 [a, b]) := rfl

/-- In the first system the score is one for the answer `1` after `1` and `2`, and zero else. -/
theorem score_sameStep (a b : Fin 3) :
    answerScore sameStep zeros sameStepGrade first 1 (fun _ => a) b =
      if a ≠ 0 ∧ b = 1 then 1 else 0 := by
  rw [answerScore_after, passBound_two sameStep_stochastic (sameStep_certain 2),
    passBound_two sameStep_stochastic (sameStep_certain 2)]
  fin_cases a <;> fin_cases b <;> norm_num [sameStep, sure, sameStepGrade, Fin.sum_univ_three]

/-- In the second system the score after `1` is one for the answer `1` and zero else. After `2` it
is `1 / 2` for every answer, because the recorded token `0` leads to the trial. -/
theorem score_twoSteps (a b : Fin 3) :
    answerScore twoSteps zeros twoStepsGrade first 1 (fun _ => a) b =
      if a = 2 then 1 / 2 else if a = 1 ∧ b = 1 then 1 else 0 := by
  rw [answerScore_after, passBound_two twoSteps_stochastic (twoSteps_certain 2),
    passBound_two twoSteps_stochastic (twoSteps_certain 2)]
  fin_cases a <;> fin_cases b <;>
    norm_num [twoSteps, sure, fair, twoStepsGrade, Fin.sum_univ_three]

/-! ### Quantiles -/

/-- The quantile function of a fair trial. -/
theorem scoreQuantile_fair {c : Fin 3 → ℝ} (hc : ∀ b, c b = if b = 1 then 1 else 0) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : scoreQuantile fair c t = halfStep t := by
  have total (x : ℝ) : ∑ b with c b ≤ x, fair b =
      (if 0 ≤ x then 1 / 2 else 0) + if 1 ≤ x then 1 / 2 else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [hc, fair]
  apply le_antisymm
  · rw [Quantile.scoreQuantile_le_iff isProbVec_fair ht.1 ht.2, total, halfStep]
    split_ifs <;> linarith [ht.2]
  · by_contra! low
    have level := (Quantile.scoreQuantile_le_iff isProbVec_fair ht.1 ht.2).mp (le_refl
      (scoreQuantile fair c t))
    rw [total] at level
    rw [halfStep] at low
    split_ifs at low level <;> linarith [ht.1]

/-- The quantile function of a certain answer. -/
theorem scoreQuantile_sure {c : Fin 3 → ℝ} {v : ℝ} (hc : ∀ b, c b = v) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) : scoreQuantile sure c t = v := by
  have total (x : ℝ) : ∑ b with c b ≤ x, sure b = if v ≤ x then 1 else 0 := by
    rw [Finset.sum_filter, Fin.sum_univ_three]
    norm_num [hc, sure]
  apply le_antisymm
  · rw [Quantile.scoreQuantile_le_iff isProbVec_sure ht.1 ht.2, total, ite_eq_left le_rfl]
    exact ht.2
  · have level := (Quantile.scoreQuantile_le_iff isProbVec_sure ht.1 ht.2).mp (le_refl
      (scoreQuantile sure c t))
    rw [total] at level
    by_contra low
    rw [ite_eq_right low] at level
    exact ht.1.not_ge level

/-- The history `0` is the recorded one. -/
theorem quantileAfter_zero (K : TokenKernel (Fin 3)) (g : List (Fin 3) → Bool) (t : ℝ) :
    quantileAfter K g 0 t = answerScore K zeros g first 1 (fun _ => 0) 0 := by
  rw [quantileAfter, rowQuantile]
  exact ite_eq_left rfl

/-- The recorded second token was certain. So the quantile after another first token is the quantile
of the whole law. -/
theorem quantileAfter_other {K : TokenKernel (Fin 3)}
    (certain : K (before [] zeros 1) (zeros 1) = 1) (g : List (Fin 3) → Bool) {a : Fin 3}
    (ne : a ≠ 0) (t : ℝ) : quantileAfter K g a t =
      scoreQuantile (K [a]) (answerScore K zeros g first 1 fun _ => a) t := by
  rw [quantileAfter, rowQuantile, certain, one_mul]
  exact ite_eq_right fun eq => ne (congrFun eq ⟨0, by decide⟩)

/-- The quantile functions in the first system. -/
theorem quantile_sameStep {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a : Fin 3) :
    quantileAfter sameStep sameStepGrade a t = if a = 0 then 0 else halfStep t := by
  by_cases zero : a = 0
  · subst zero
    rw [quantileAfter_zero, score_sameStep]
    simp
  · have law : sameStep [a] = fair := by
      fin_cases a <;> simp_all [sameStep]
    rw [quantileAfter_other (sameStep_certain 1) _ zero, law, ite_eq_right zero]
    exact scoreQuantile_fair (fun b => (score_sameStep a b).trans (by simp [zero])) ht

/-- The quantile functions in the second system. -/
theorem quantile_twoSteps {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) (a : Fin 3) :
    quantileAfter twoSteps twoStepsGrade a t =
      if a = 0 then 0 else if a = 1 then halfStep t else 1 / 2 := by
  fin_cases a
  · change quantileAfter twoSteps twoStepsGrade 0 t = _
    rw [quantileAfter_zero, score_twoSteps]
    simp
  · change quantileAfter twoSteps twoStepsGrade 1 t = _
    have law : twoSteps [1] = fair := by simp [twoSteps]
    rw [quantileAfter_other (twoSteps_certain 1) _ (by decide), law]
    exact (scoreQuantile_fair (fun b => (score_twoSteps 1 b).trans (by simp)) ht).trans (by simp)
  · change quantileAfter twoSteps twoStepsGrade 2 t = _
    have law : twoSteps [2] = sure := by simp [twoSteps]
    rw [quantileAfter_other (twoSteps_certain 1) _ (by decide), law]
    exact (scoreQuantile_sure (v := 1 / 2) (fun b => (score_twoSteps 2 b).trans (by simp))
      ht).trans (by simp)

/-! ### Integrals -/

/-- The integral of a function that jumps from `u` to `v` at `1 / 2`. -/
theorem integral_jump {u v : ℝ} (le : u ≤ v) :
    ∫ t in (0 : ℝ)..1, (if t ≤ 1 / 2 then u else v) = (u + v) / 2 := by
  have mono : Monotone fun t : ℝ => if t ≤ 1 / 2 then u else v := by
    intro a b hab
    dsimp only
    split_ifs <;> linarith
  have left : ∫ t in (0 : ℝ)..(1 / 2), (if t ≤ 1 / 2 then u else v) =
      ∫ _ in (0 : ℝ)..(1 / 2), u := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    exact ite_eq_left ht.2
  have right : ∫ t in (1 / 2 : ℝ)..1, (if t ≤ 1 / 2 then u else v) =
      ∫ _ in (1 / 2 : ℝ)..1, v := by
    refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
    rw [Set.uIoc_of_le (by norm_num)] at ht
    exact ite_eq_right ht.1.not_ge
  rw [← intervalIntegral.integral_add_adjacent_intervals (b := 1 / 2) mono.intervalIntegrable
    mono.intervalIntegrable, left, right, intervalIntegral.integral_const,
    intervalIntegral.integral_const]
  simp only [smul_eq_mul]
  ring

/-- The formula, if the largest quantile among the first tokens jumps from `u` to `v` at `1 / 2`. -/
theorem quantileValue_eq {K : TokenKernel (Fin 3)} {g : List (Fin 3) → Bool} {u v : ℝ} (le : u ≤ v)
    (below : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∀ a, quantileAfter K g a t ≤ if t ≤ 1 / 2 then u else v)
    (reached : ∀ t ∈ Set.Ioc (0 : ℝ) 1, ∃ a, quantileAfter K g a t = if t ≤ 1 / 2 then u else v) :
    quantileValue K zeros g first 1 = (u + v) / 2 := by
  have single (x : Fin (1 : Fin 3) → Fin 3) : x = fun _ => x ⟨0, by decide⟩ := by
    funext i
    exact congrArg x (Fin.ext (by have := i.isLt; simp at this; omega))
  have every (a : Fin 3) : (fun _ => a) ∈ allStarts K zeros first (1 : Fin 3) := by
    refine Quantile.mem_allStarts.mpr fun i lt => .inl (Finset.mem_singleton.mpr (Fin.ext ?_))
    simp at lt
    simp [lt]
  rw [quantileValue, ← integral_jump le]
  refine intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall fun t ht => ?_)
  rw [Set.uIoc_of_le zero_le_one] at ht
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun x _ => ?_
    rw [single x]
    exact below t ht _
  · obtain ⟨a, eq⟩ := reached t ht
    rw [← eq]
    exact Finset.le_sup' (fun x => rowQuantile K zeros 1 (answerScore K zeros g first 1) x t)
      (every a)

/-- The largest quantile in the first system is the step function itself. -/
theorem value_sameStep : quantileValue sameStep zeros sameStepGrade first 1 = 1 / 2 := by
  rw [quantileValue_eq zero_le_one (fun t ht a => ?_) fun t ht => ⟨1, ?_⟩]
  · norm_num
  · rw [quantile_sameStep ht, halfStep]
    split_ifs <;> norm_num
  · rw [quantile_sameStep ht, halfStep]
    simp

/-- The largest quantile in the second system jumps from `1 / 2` to one at `1 / 2`. -/
theorem value_twoSteps : quantileValue twoSteps zeros twoStepsGrade first 1 = 3 / 4 := by
  rw [quantileValue_eq (u := 1 / 2) (v := 1) (by norm_num) (fun t ht a => ?_) fun t ht => ?_]
  · norm_num
  · rw [quantile_twoSteps ht, halfStep]
    split_ifs <;> norm_num
  · by_cases low : t ≤ 1 / 2
    · refine ⟨2, ?_⟩
      rw [quantile_twoSteps ht, ite_eq_left low]
      simp
    · refine ⟨1, ?_⟩
      rw [quantile_twoSteps ht, halfStep, ite_eq_right low, ite_eq_right low]
      simp

end TwoTrials

open TwoTrials in
/-- **The formula in the example.** -/
theorem quantileExample : QuantileExample := by
  refine ⟨fun t ht => ⟨?_, ?_, ?_, ?_⟩, value_sameStep, value_twoSteps, ?_, ?_, fun a ne => ?_⟩
  · simp [quantile_sameStep ht]
  · simp [quantile_sameStep ht]
  · simp [quantile_twoSteps ht]
  · simp [quantile_twoSteps ht]
  · have least := (threeSteps sameStep_stochastic sameStep_observed (g := sameStepGrade) rfl
      first).2
    rwa [ite_eq_right (by decide), value_sameStep] at least
  · have least := (threeSteps twoSteps_stochastic twoSteps_observed (g := twoStepsGrade) rfl
      first).2
    rwa [ite_eq_right (by decide), value_twoSteps] at least
  · simpa only [ne, ite_false] using equalChildren.2.2.1 a

end WhichStep.Joint
