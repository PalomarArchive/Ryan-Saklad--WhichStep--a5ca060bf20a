module

public import WhichStep.Basic.Testing
public import WhichStep.Replay.Revival
public import WhichStep.Replay.RevivalCountStatement

/-! # How many copies and how many runs are enough

Hoeffding's bound for `N` independent trials with a score in `[0, 1]`
(`measureReal_trials_abs_mean_sub_ge_le`) is at most `δ` for `N ≥ log (2 / δ) / (2 * ε ^ 2)`. The
trials are copies of the kept noises (`enoughCopies`), failed runs, or pairs of runs on common
noises (`enoughRuns`). The numbers `738` and `185` need `log 40` with an error below `0.001`
(`log_forty_mem`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (measureReal_abs_mean_sub_ge_le measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (measurableFibres_rollout rollout tapeLaw tapeLaw_iIndepFun tapeLaw_map_eval)
open Basic.Testing (two_mul_exp_neg_le_of_log_div_le)

universe u v

/-! ### Independent trials -/

section Trials

variable {X : Type*} [MeasurableSpace X]

/-- **Hoeffding's bound for trials.** The mean score of `N` independent trials differs from the
expected score of one trial by `ε` or more with probability at most `2 * exp (-2 * N * ε ^ 2)`, if
the score lies in `[0, 1]`. -/
theorem measureReal_trials_abs_mean_sub_ge_le (P : Measure X) [IsProbabilityMeasure P] {F : X → ℝ}
    (meas : Measurable F) (range : ∀ x, F x ∈ Icc (0 : ℝ) 1) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (tapeLaw P N).real {w | ε ≤ |(∑ i, F (w i)) / N - ∫ x, F x ∂P|} ≤
      2 * Real.exp (-2 * N * ε ^ 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · refine measureReal_le_one.trans ?_
    simp
  have ind : iIndepFun (fun (i : Fin N) (w : Fin N → X) => F (w i)) (tapeLaw P N) :=
    (tapeLaw_iIndepFun P N).comp (fun _ x => F x) fun _ => meas
  have mean (i : Fin N) : ∫ w, F (w i) ∂tapeLaw P N = ∫ x, F x ∂P := by
    have key := integral_map (μ := tapeLaw P N) (φ := fun w => w i)
      (measurable_pi_apply i).aemeasurable (by exact meas.aestronglyMeasurable)
    rw [tapeLaw_map_eval] at key
    exact key.symm
  have bound := measureReal_abs_mean_sub_ge_le (t := ε) ind
    (fun i => (meas.comp (measurable_pi_apply i)).aemeasurable) (lo := 0) (hi := 1)
    (fun i => Filter.Eventually.of_forall fun w => range _) hε
  have hN' : (N : ℝ) ≠ 0 := by positivity
  simp only [mean, Fintype.card_fin, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hN', sub_zero, one_pow, div_one] at bound
  exact bound

/-- If an error is `ε` or more with probability at most `δ`, then it is less than `ε` with
probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_lt {P : Measure X} [IsProbabilityMeasure P] {D : X → ℝ} {ε δ : ℝ}
    (rare : P.real {x | ε ≤ D x} ≤ δ) : 1 - δ ≤ P.real {x | D x < ε} := by
  have all : {x | D x < ε} ∪ {x | ε ≤ D x} = univ := by
    ext x
    simpa using lt_or_ge (D x) ε
  have cover := measureReal_union_le (μ := P) {x | D x < ε} {x | ε ≤ D x}
  rw [all, probReal_univ] at cover
  linarith

/-- **Enough trials.** With `N ≥ log (2 / δ) / (2 * ε ^ 2)` independent trials the mean score is
within less than `ε` of the expected score with probability at least `1 - δ`. -/
theorem one_sub_le_measureReal_trials (P : Measure X) [IsProbabilityMeasure P] {F : X → ℝ}
    (meas : Measurable F) (range : ∀ x, F x ∈ Icc (0 : ℝ) 1) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε)
    (hδ : 0 < δ) (enough : Real.log (2 / δ) / (2 * ε ^ 2) ≤ N) :
    1 - δ ≤ (tapeLaw P N).real {w | |(∑ i, F (w i)) / N - ∫ x, F x ∂P| < ε} :=
  one_sub_le_measureReal_lt ((measureReal_trials_abs_mean_sub_ge_le P meas range N hε.le).trans
    (two_mul_exp_neg_le_of_log_div_le hε hδ enough))

/-- **Enough trials for a chance.** With `N ≥ log (2 / δ) / (2 * ε ^ 2)` independent trials the
fraction of trials in the event `C` is within less than `ε` of the chance of `C` with probability at
least `1 - δ`. -/
theorem one_sub_le_measureReal_fraction (P : Measure X) [IsProbabilityMeasure P] {C : Set X}
    (hC : MeasurableSet C) {N : ℕ} {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    (enough : Real.log (2 / δ) / (2 * ε ^ 2) ≤ N) :
    1 - δ ≤ (tapeLaw P N).real
      {w | |(({i | w i ∈ C} : Set (Fin N)).ncard : ℝ) / N - P.real C| < ε} := by
  classical
  have key := one_sub_le_measureReal_trials P (F := C.indicator 1)
    (measurable_one.indicator hC) (fun x => by by_cases hx : x ∈ C <;> simp [hx]) hε hδ enough
  have count (w : Fin N → X) : ∑ i, C.indicator (1 : X → ℝ) (w i) =
      (({i | w i ∈ C} : Set (Fin N)).ncard : ℝ) := by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun i _ => by by_cases hi : w i ∈ C <;> simp [hi]
  simpa only [count, integral_indicator_one hC] using key

end Trials

/-! ### Copies of a lost run -/

/-- **Enough copies.** -/
theorem enoughCopies : EnoughCopies.{u, v} := fun pos _ _ _ _ _ hf _ hg t a _ _ _ hε hδ enough =>
  one_sub_le_measureReal_lt ((revivalError pos hf hg t a _ hε.le).trans
    (two_mul_exp_neg_le_of_log_div_le hε hδ enough))

/-- `log 40` lies between `3.6887` and `3.689`. -/
theorem log_forty_mem : Real.log 40 ∈ Icc (3.6887 : ℝ) 3.689 := by
  have split : 3 * Real.log 40 = 16 * Real.log 2 + Real.log (125 / 128) := by
    rw [show (3 : ℝ) * Real.log 40 = ((3 : ℕ) : ℝ) * Real.log 40 by norm_num,
      show (16 : ℝ) * Real.log 2 = ((16 : ℕ) : ℝ) * Real.log 2 by norm_num, ← Real.log_pow,
      ← Real.log_pow, ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have low := Real.log_two_gt_d9
  have high := Real.log_two_lt_d9
  have up := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
  have down := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
  norm_num at up down
  constructor <;> norm_num <;> linarith

private theorem copies_twentieth :
    ⌈Real.log (2 / 0.05) / (2 * 0.05 ^ 2)⌉₊ = 738 := by
  obtain ⟨low, high⟩ := log_forty_mem
  rw [Nat.ceil_eq_iff (by norm_num), show (2 : ℝ) / 0.05 = 40 by norm_num]
  constructor <;> norm_num <;> norm_num at low high <;> linarith

private theorem copies_tenth : ⌈Real.log (2 / 0.05) / (2 * 0.1 ^ 2)⌉₊ = 185 := by
  obtain ⟨low, high⟩ := log_forty_mem
  rw [Nat.ceil_eq_iff (by norm_num), show (2 : ℝ) / 0.05 = 40 by norm_num]
  constructor <;> norm_num <;> norm_num at low high <;> linarith

/-- **738 copies and 185 copies.** -/
theorem copyNumbers : CopyNumbers.{u, v} := by
  refine ⟨copies_twentieth, copies_tenth, ?_⟩
  intro V _ K T s pos U _ μ _ f hf g hg t a
  have first := enoughCopies pos hf hg t a (N := 738) (ε := 0.05) (δ := 0.05) (by norm_num)
    (by norm_num) (Nat.ceil_le.mp copies_twentieth.le)
  have second := enoughCopies pos hf hg t a (N := 185) (ε := 0.1) (δ := 0.05) (by norm_num)
    (by norm_num) (Nat.ceil_le.mp copies_tenth.le)
  constructor
  · refine le_trans (by norm_num) (first.trans_eq ?_)
    norm_num
  · refine le_trans (by norm_num) (second.trans_eq ?_)
    norm_num

/-! ### Failed runs and pairs of runs -/

section Runs

variable {V : Type u} {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V}

/-- The noises on which the run from `h` has a given outcome form a measurable set. -/
theorem measurableSet_outcome [Countable V] (fibres : ∀ h, MeasurableFibres (f h)) (g : List V → ℝ)
    (m : ℕ) (h : List V) (x : ℝ) :
    MeasurableSet {u : Fin m → U | g (h ++ List.ofFn (rollout f h m u)) = x} :=
  (measurableFibres_rollout f fibres h m).measurableSet_preimage
    {y | g (h ++ List.ofFn y) = x}

omit [IsProbabilityMeasure μ] in
/-- For outcomes `0` and `1`, the mean of `rescues` is the chance that the run from `h` fails and
the run from `h'` on the same noises succeeds. -/
theorem pairMean_rescues_eq_measureReal [Countable V] (fibres : ∀ h, MeasurableFibres (f h))
    {g : List V → ℝ} (zero_one : ∀ h, g h = 0 ∨ g h = 1) (m : ℕ) (h h' : List V) :
    pairMean μ f (rescues g) m h h' = (tapeLaw μ m).real
      ({u | g (h ++ List.ofFn (rollout f h m u)) = 0} ∩
        {u | g (h' ++ List.ofFn (rollout f h' m u)) = 1}) := by
  rw [← integral_indicator_one ((measurableSet_outcome fibres g m h 0).inter
    (measurableSet_outcome fibres g m h' 1)), pairMean]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  rcases zero_one (h ++ List.ofFn (rollout f h m u)) with hu | hu <;>
    rcases zero_one (h' ++ List.ofFn (rollout f h' m u)) with hu' | hu' <;>
    simp [rescues, indicator, hu, hu']

/-- **Enough runs.** -/
theorem enoughRuns : EnoughRuns.{u, v} := by
  intro V _ U _ μ _ f fibres g zero_one m h h' N ε δ hε hδ enough fails saved
  have hfails : MeasurableSet fails := measurableSet_outcome fibres g m h 0
  have hsaved : MeasurableSet saved := measurableSet_outcome fibres g m h' 1
  rw [pairMean_rescues_eq_measureReal fibres zero_one]
  refine ⟨fun some => ?_, one_sub_le_measureReal_fraction _ (hfails.inter hsaved) hε hδ enough⟩
  have : IsProbabilityMeasure (ProbabilityTheory.cond (tapeLaw μ m) fails) :=
    cond_isProbabilityMeasure fun none => some.ne' (by rw [measureReal_def, none]; rfl)
  have key := one_sub_le_measureReal_fraction (ProbabilityTheory.cond (tapeLaw μ m) fails) hsaved
    hε hδ enough
  rwa [measureReal_cond_eq_div _ hfails] at key

/-- **738 runs.** -/
theorem runNumbers : RunNumbers.{u, v} := by
  intro V _ U _ μ _ f fibres g zero_one m h h' fails saved
  obtain ⟨first, second⟩ := enoughRuns (μ := μ) fibres zero_one m h h' (N := 738) (ε := 0.05)
    (δ := 0.05) (by norm_num) (by norm_num) (Nat.ceil_le.mp copies_twentieth.le)
  refine ⟨fun some => le_trans (by norm_num) ((first some).trans_eq ?_),
    le_trans (by norm_num) (second.trans_eq ?_)⟩ <;> norm_num <;> rfl

end Runs

end WhichStep.Replay
