module

public import WhichStep.Basic.Gumbel2
public import WhichStep.Basic.Relabeling
public import WhichStep.Replay.PartlyMeasured
public import WhichStep.Replay.QuickBound
public import WhichStep.Replay.RevivalPrice

/-! # Numbers for bringing a run back

* `revivalPrice_numbers`: for an error probability of `0.05`, the lower bound of `RevivalPrice` is
  between `0.021` and `0.0211` times `W / ε ^ 2`, if no later token was nearly certain. The copies
  of `RevivalError` need between `1.844` and `1.845` times `W / ε ^ 2` draws. So the two differ by
  a factor of about `88`.
* `blame_of_idle_steps`: if the steps after the change do not matter for the outcome, then the
  blame is known without any draw. So the lower bound speaks about the worst agent.
* `leave_out_likely_token`: all later steps are brought back except one, and this one took a token
  of probability at least `0.9`. Then the mistake is at most `0.1`.
* `leave_out_attained`: for every probability `α` of the token at the step that is left out, the
  mistake can be as large as `1 - α`. For `α = 1 / 6` this is `5 / 6` (`leave_out_rare_token`).
* `hundredTokens`: there are `100` equally likely tokens, and the probability `1 / 100` is moved
  from the last token to the first. The inverse CDF then changes its token with probability
  `99 / 100`, and Gumbel-max with probability at most `2 / 101`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec IsRowStochastic totalVariation)
open Basic.Sampling (IsCalibrated.isProbVec clocks draw envelope inverseCDF uniformRank)
open Basic.Sequence (TokenKernel before isProbVec_traceMass)
open Basic.Processes (Cuts)
open Basic.Gumbel (gumbel_disagreement_envelope)
open Basic.InverseCDF (sharpCuts)
open Basic.Relabeling.IDOrder (rankDamage sharp_rankDamage_range)

universe u v

/-! ### The two prices -/

/-- `log 19` lies between `2.9405` and `2.946`. -/
private theorem log_nineteen_bounds : Real.log 19 ∈ Ioo (2.9405 : ℝ) 2.946 := by
  have low : 140 * Real.log 2 ≤ 33 * Real.log 19 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 140 ≤ 19 ^ 33)
    rwa [Real.log_pow, Real.log_pow] at this
  have high : 4 * Real.log 19 ≤ 17 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (19 : ℝ) ^ 4 ≤ 2 ^ 17)
    rwa [Real.log_pow, Real.log_pow] at this
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  constructor <;> linarith

/-- `log 40` lies between `3.6885` and `3.6894`. -/
private theorem log_forty_bounds : Real.log 40 ∈ Ioo (3.6885 : ℝ) 3.6894 := by
  have split : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
    rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    norm_num
  have low : 65 * Real.log 2 ≤ 28 * Real.log 5 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 65 ≤ 5 ^ 28)
    rwa [Real.log_pow, Real.log_pow] at this
  have high : 31 * Real.log 5 ≤ 72 * Real.log 2 := by
    have := Real.log_le_log (by norm_num) (by norm_num : (5 : ℝ) ^ 31 ≤ 2 ^ 72)
    rwa [Real.log_pow, Real.log_pow] at this
  have := Real.log_two_gt_d9
  have := Real.log_two_lt_d9
  rw [split]
  constructor <;> linarith

/-- **The two prices for an error probability of `0.05`.** Let `W` be the sum of the numbers
`1 / α r`. The lower bound of `RevivalPrice` is `W / ε ^ 2` times
`g / 21 * (1 - 2 δ) * log ((1 - δ) / δ)`, where `g = 1 / 6` if no later token was nearly certain.
By `RevivalError`, about `log (2 / δ) / (2 ε ^ 2)` copies are enough,
and a copy costs `W` draws on average. For `δ = 0.05` the two factors of `W / ε ^ 2` are about
`0.021` and `1.84`, and their ratio is about `88`. -/
theorem revivalPrice_numbers :
    1 / 6 / 21 * (1 - 2 * 0.05) * Real.log ((1 - 0.05) / 0.05) ∈ Ioo (0.021 : ℝ) 0.0211 ∧
      Real.log (2 / 0.05) / 2 ∈ Ioo (1.844 : ℝ) 1.845 ∧
      Real.log (2 / 0.05) / 2 / (1 / 6 / 21 * (1 - 2 * 0.05) * Real.log ((1 - 0.05) / 0.05)) ∈
        Ioo (87.6 : ℝ) 87.9 := by
  rw [show ((1 - 0.05) / 0.05 : ℝ) = 19 by norm_num, show (2 / 0.05 : ℝ) = 40 by norm_num]
  obtain ⟨low, high⟩ := log_nineteen_bounds
  obtain ⟨low', high'⟩ := log_forty_bounds
  have pos : 0 < 1 / 6 / 21 * (1 - 2 * 0.05) * Real.log 19 := by
    have : 0 < Real.log 19 := by linarith
    positivity
  refine ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- **A particular agent can be cheaper.** Suppose that after the change the outcome is `c` whatever
the later steps do. Then every sampler with this kernel has the blame `c`. So the method that names
`c` without any draw makes no mistake. -/
theorem blame_of_idle_steps {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {g : List V → ℝ} {t : Fin T} {a : V} {c : ℝ}
    (idle : ∀ x : Fin (T - (t + 1)) → V, g (before [] s t ++ [a] ++ List.ofFn x) = c)
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (hf : IsSampler K T μ f) {ε : ℝ} (hε : 0 < ε) (w : ℕ → U) :
    blame μ f g s t a = c ∧
      NamesWithin (T := T) f (fun _ => .inr c) (blame μ f g s t a) ε w ∧
      drawCount (T := T) f (fun _ => .inr c) w = 0 := by
  have rows : IsRowStochastic (posteriorKernel μ f s f) := fun h => by
    have _ := isProbabilityMeasure_noiseGiven hf pos h.length
    exact IsCalibrated.isProbVec (μ := noiseGiven μ f s h.length) (hf.fibres h) fun _ => rfl
  have eq : blame μ f g s t a = c := by
    rw [blame_eq_value hf pos]
    refine (Finset.sum_congr rfl fun x _ => congrArg (_ * ·) (idle x)).trans ?_
    rw [← Finset.sum_mul, (isProbVec_traceMass rows _ _).sum_eq_one, one_mul]
  refine ⟨eq, ⟨0, c, rfl, by rwa [eq, sub_self, abs_zero]⟩, ?_⟩
  simp [drawCount, shownBy_of_stop (f := f) (M := fun _ => .inr c) (past := []) rfl]

/-! ### Steps that are not brought back -/

/-- **A likely token can be left to reruns.** Bring back all later steps except step `r`, and let
the token of the run at this step have a probability of at least `0.9`. Then the mean outcome of the
replays differs from the blame by at most `0.1`. -/
theorem leave_out_likely_token {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}
    (hK : IsRowStochastic K) {g : List V → ℝ} (range : ∀ h, g h ∈ Icc (0 : ℝ) 1) {T : ℕ}
    {s : Fin T → V} (pos : ∀ r, 0 < K (before [] s r) (s r)) {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V} (hf : IsSampler K T μ f)
    {t r : Fin T} (later : t < r) (likely : 0.9 ≤ K (before [] s r) (s r)) {a : V}
    (ne : a ≠ s t) :
    |blame μ f g s t a - value (measuredKernel K μ f s ((Finset.Ico (t.val + 1) T).erase r)) g
      (T - (t + 1)) (before [] s t ++ [a])| ≤ 0.1 := by
  refine (partlyMeasuredError hK range s pos hf _ t a ne).trans ?_
  have mem : r.val ∈ Finset.Ico (t.val + 1) T := Finset.mem_Ico.mpr ⟨later, r.isLt⟩
  have one : Finset.Ico (t.val + 1) T \ (Finset.Ico (t.val + 1) T).erase r = {r.val} := by
    rw [Finset.sdiff_erase mem, Finset.sdiff_self, insert_empty_eq]
  rw [one, Finset.prod_singleton, taken, dite_eq_left r.isLt]
  linarith

/-- **The mistake can be `1 - α`.** Let `α` be any probability that is not zero. There are an agent
with two tokens and two steps, a run whose second token had the probability `α`, a change of its
first token and a sampler with the following property. If the second step is not brought back but
left to reruns, then the mean outcome differs from the blame by exactly `1 - α`. -/
theorem leave_out_attained {α : ℝ} (hα : α ∈ Ioc (0 : ℝ) 1) :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin 2 → Bool) (U : Type)
      (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      K (before [] s 1) (s 1) = α ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧
      |blame μ f g s 0 (!s 0) - value (measuredKernel K μ f s ∅) g 1 [!s 0]| = 1 - α := by
  obtain ⟨K, g, s, hK, values, pos, chance, rerun, top⟩ :=
    quickBoundAttained 0 (fun _ => α) (fun _ => hα) α ⟨hα.1.le, hα.2⟩
  rw [Fin.prod_univ_one, div_self hα.1.ne', min_self] at top
  obtain ⟨U, _, μ, f, prob, hf, hit⟩ := blameRangeAttained hK g s pos (bestBlame K g s)
    fun t a _ => ⟨(rerunBlame_mem hK g pos t a).1.trans (rerunBlame_mem hK g pos t a).2, le_rfl⟩
  have plain : measuredKernel K μ f s ∅ = K := by
    funext h b
    simp [measuredKernel]
  refine ⟨K, g, s, U, _, μ, f, hK, values, pos, chance 0, prob, hf, ?_⟩
  rw [hit 0 _ (by simp), top, plain, show value K g 1 [!s 0] = α from rerun]
  exact abs_of_nonneg (sub_nonneg.mpr hα.2)

/-- **A rare token matters.** If the token of the run had the probability `1 / 6`, the mistake can
be `5 / 6`. -/
theorem leave_out_rare_token :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin 2 → Bool) (U : Type)
      (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      K (before [] s 1) (s 1) = 1 / 6 ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧
      |blame μ f g s 0 (!s 0) - value (measuredKernel K μ f s ∅) g 1 [!s 0]| = 5 / 6 := by
  have key := leave_out_attained (α := 1 / 6) ⟨by norm_num, by norm_num⟩
  norm_num at key ⊢
  exact key

/-! ### One hundred tokens -/

/-- One hundred equally likely tokens. -/
noncomputable def hundredEqual : Fin 100 → ℝ := fun _ => 1 / 100

/-- The probability `1 / 100` has been moved from the last token to the first. -/
noncomputable def hundredMoved : Fin 100 → ℝ :=
  fun i => if i.val = 0 then 2 / 100 else if i.val = 99 then 0 else 1 / 100

private theorem mass_equal :
    (sharpCuts 98 (1 / 100) (by norm_num) (by norm_num) false).mass = hundredEqual := by
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [Cuts.mass, sharpCuts, hundredEqual, Bool.toNat_false, add_zero]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · norm_num
  · rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right pos.ne', Nat.cast_sub (by omega),
      Nat.cast_sub (by omega)]
    push_cast
    ring

private theorem mass_moved :
    (sharpCuts 98 (1 / 100) (by norm_num) (by norm_num) true).mass = hundredMoved := by
  funext i
  obtain ⟨i, hi⟩ := i
  simp only [Cuts.mass, sharpCuts, hundredMoved, Bool.toNat_true]
  rcases Nat.eq_zero_or_pos i with rfl | pos
  · norm_num
  · rw [ite_eq_right (Nat.succ_ne_zero i), ite_eq_right pos.ne', ite_eq_right pos.ne']
    split_ifs with last
    · subst last
      norm_num
    · rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
      push_cast
      ring

/-- In the order of the numbers the ordered inverse CDF is the inverse CDF. -/
private theorem rankDamage_refl {n : ℕ} (p q : Fin (n + 1) → ℝ) :
    rankDamage (Equiv.refl (Fin (n + 1))) p q =
      uniformRank.real {u | inverseCDF p u ≠ inverseCDF q u} :=
  rfl

/-- **One hundred equal tokens.** The probability `1 / 100` is moved from the last token to the
first. The two laws have the total variation distance `1 / 100`. The inverse CDF, on the same random
number, changes its token with probability `99 / 100`. Gumbel-max, on the same random numbers,
changes it with probability at most `2 / 101`. -/
theorem hundredTokens :
    IsProbVec hundredEqual ∧ IsProbVec hundredMoved ∧
      totalVariation hundredEqual hundredMoved = 1 / 100 ∧
      uniformRank.real {u | inverseCDF hundredEqual u ≠ inverseCDF hundredMoved u} = 99 / 100 ∧
      (clocks (Fin 100)).real {x | draw hundredEqual x ≠ draw hundredMoved x} ≤ 2 / 101 := by
  have key := sharp_rankDamage_range 98 (1 / 100) (by norm_num) (by norm_num)
  simp only [mass_equal, mass_moved] at key
  obtain ⟨tv, damage, -⟩ := key
  have old : IsProbVec hundredEqual := ⟨fun _ => by norm_num [hundredEqual], by
    simp [hundredEqual]⟩
  have new : IsProbVec hundredMoved := by
    refine ⟨fun i => ?_, ?_⟩
    · unfold hundredMoved
      split_ifs <;> norm_num
    · rw [← mass_moved]
      refine (Fin.sum_univ_eq_sum_range (fun k =>
        (sharpCuts 98 (1 / 100) (by norm_num) (by norm_num) true).F (k + 1) -
          (sharpCuts 98 (1 / 100) (by norm_num) (by norm_num) true).F k) 100).trans ?_
      rw [Finset.sum_range_sub, Cuts.start, Cuts.finish (n := 100), sub_zero]
  refine ⟨old, new, tv, (rankDamage_refl _ _).symm.trans (damage.trans (by norm_num)), ?_⟩
  refine (gumbel_disagreement_envelope _ _ old new).trans ?_
  rw [tv, envelope]
  norm_num

end WhichStep.Replay.Examples
