module

public import WhichStep.Joint.BackwardPass
public import WhichStep.Joint.FrequencyGapChance

/-! # The gap between the frequency bound and the smallest probability

* `isLeast_blameChances`: the smallest probability that a group passes is also the smallest
  probability that some member of it is blamed, over all samplers and refinements.
* `frequencyGap`: the example with `2 ^ k` labels.
* `twoLabels`: for two labels and fair trials the bound is `1 / 2` and the probability is `3 / 4`.
* `frequencyGapLimit`, `largeGap`: with many labels the bound tends to zero and the smallest
  probability to one.
-/

@[expose] public section

namespace WhichStep.Joint

open Filter Basic.Sequence Basic.Probability
open Structural

/-! ### From passing to blame -/

section Blame

variable {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}
  {g : List V → Bool} {D : Finset (Fin T)}

/-- In every refinement some member of the group is blamed at least as often as the group passes. -/
theorem exists_attainable_le {v : Version} {c : ℝ} (hc : c ∈ blameChances K s g D v) :
    ∃ p ∈ attainable K s (Pass g D), p ≤ c := by
  obtain ⟨Ω, _, μ, f, ν, W, N, _, hf, ref, rfl⟩ := hc
  exact ⟨_, ⟨Ω, _, μ, f, ‹_›, hf, rfl⟩,
    onRun_mono hf fun _ _ pass => some_member_blamed ref v pass⟩

/-- The smallest probability that the group passes is the smallest probability that some member of
it is blamed, over all samplers with independent steps and all refinements. -/
theorem isLeast_blameChances [Nontrivial V] {lo : ℝ}
    (least : IsLeast (attainable K s (Pass g D)) lo) (v : Version) :
    IsLeast (blameChances K s g D v) lo := by
  obtain ⟨-, Ω, _, μ, f, ν, W, N, prob, hf, ref, eq⟩ := leastBlame g D least
  refine ⟨⟨Ω, _, μ, f, ν, W, N, prob, hf, ref, eq v⟩, fun c hc => ?_⟩
  obtain ⟨p, hp, le⟩ := exists_attainable_le hc
  exact (least.2 hp).trans le

end Blame

/-! ### The example -/

open Gap in
/-- **The bound and the smallest probability in the example.** -/
theorem frequencyGap : FrequencyGap := by
  intro k e
  refine ⟨someTrial_zeroRun k, fun {p} p0 p1 => ?_, fun {p η} η0 ηp η1 p1 => ?_⟩
  · have hK : IsRowStochastic (labelKernel e p 0) :=
      isRowStochastic_labelKernel p0 p1 le_rfl zero_le_one
    have hs : Observed (labelKernel e p 0) (zeroRun k) := observed one_pos
    have value {q : (r : Fin (labelSteps k)) → StepRow Bool r → ℝ}
        (hq : ∀ r, PosteriorRow (labelKernel e p 0) (zeroRun k) r (q r)) :
        rowMean q (Pass (someTrial k) {firstStep k}) = 1 - (1 - p) ^ 2 ^ k :=
      le_antisymm (rowMean_le p1 hq) (by simpa using le_rowMean p1 p0 le_rfl one_pos hq)
    have all : attainable (labelKernel e p 0) (zeroRun k) (Pass (someTrial k) {firstStep k}) =
        {1 - (1 - p) ^ 2 ^ k} := by
      rw [attainable_eq_image hK hs]
      obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
      refine Set.Subset.antisymm ?_ (Set.singleton_subset_iff.mpr ⟨q, hq, value hq⟩)
      rintro _ ⟨q, hq, rfl⟩
      exact value hq
    refine ⟨hK, hs, ?_, all, isLeast_blameChances ?_⟩
    · simpa using passBound_labelKernel (e := e) p1 le_rfl p0 (by norm_num : (0 : ℝ) < 1 / 2)
    · rw [all]
      exact isLeast_singleton
  · have p0 : 0 < p := η0.trans ηp
    have hK : IsRowStochastic (labelKernel e p η) :=
      isRowStochastic_labelKernel p0.le p1.le η0.le (by linarith)
    have hs : Observed (labelKernel e p η) (zeroRun k) := observed (by linarith)
    have lower : ∀ c ∈ attainable (labelKernel e p η) (zeroRun k)
        (Pass (someTrial k) {firstStep k}),
        (1 - (2 ^ k - 1) * η / (1 - η)) * (1 - ((1 - p) / (1 - η)) ^ 2 ^ k) ≤ c := by
      rw [attainable_eq_image hK hs]
      rintro _ ⟨q, hq, rfl⟩
      exact le_rowMean p1.le ηp.le η0.le (by linarith) hq
    refine ⟨hK, labelKernel_pos p0 p1 η0 (by linarith),
      passBound_labelKernel p1.le η0.le ηp.le η1, ?_, lower, fun v c hc => ?_⟩
    · rw [div_le_iff₀ (by linarith)]
      nlinarith
    · obtain ⟨p, hp, le⟩ := exists_attainable_le hc
      exact (lower p hp).trans le

/-- **Two labels and fair trials.** The bound is `1 / 2`, and the edit of the first step works with
probability `3 / 4` for every sampler with independent steps. -/
theorem twoLabels (e : (Fin 1 → Bool) ≃ Fin (2 ^ 1)) :
    passBound (labelKernel e (1 / 2) 0) (zeroRun 1) (someTrial 1) {firstStep 1} 4 [] = 1 / 2 ∧
    attainable (labelKernel e (1 / 2) 0) (zeroRun 1) (Pass (someTrial 1) {firstStep 1}) =
      {3 / 4} := by
  obtain ⟨-, -, bound, all, -⟩ :=
    (frequencyGap e).2.1 (p := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨bound, all.trans (by norm_num)⟩

/-! ### Many labels -/

namespace Gap

/-- **Explicit rates.** Let there be `m = x ^ 2` labels, and take `p = 1 / x` and
`η = 1 / x ^ 8`. Then the lower bound for the smallest probability is at least `1 - 4 / x`. -/
theorem one_sub_le_product {m : ℕ} {x : ℝ} (hx : x ^ 2 = m) (pos : 0 < x) (big : 2 ≤ m) :
    1 - 4 / x ≤ (1 - (m - 1) * (1 / x ^ 8) / (1 - 1 / x ^ 8)) *
      (1 - ((1 - 1 / x) / (1 - 1 / x ^ 8)) ^ m) := by
  have m2 : (2 : ℝ) ≤ x ^ 2 := by rw [hx]; exact_mod_cast big
  have x1 : 1 < x := by nlinarith
  have x6 : 8 ≤ x ^ 6 := by
    calc (8 : ℝ) = 2 ^ 3 := by norm_num
      _ ≤ (x ^ 2) ^ 3 := pow_le_pow_left₀ (by norm_num) m2 3
      _ = x ^ 6 := by ring
  have x8 : 16 ≤ x ^ 8 := by
    calc (16 : ℝ) = 2 ^ 4 := by norm_num
      _ ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) m2 4
      _ = x ^ 8 := by ring
  have small : 1 / x ^ 8 ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have half : 1 / 2 ≤ 1 - 1 / x ^ 8 := by linarith
  -- the label bits
  have first : (m - 1) * (1 / x ^ 8) / (1 - 1 / x ^ 8) ≤ 2 / x := by
    rw [← hx, div_le_div_iff₀ (by linarith) pos]
    have e8 : (x ^ 2 - 1) * (1 / x ^ 8) * x ≤ 1 / x ^ 5 := by
      rw [show (x ^ 2 - 1) * (1 / x ^ 8) * x = (x ^ 2 - 1) * x / x ^ 8 by ring,
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [pow_pos pos 6, pow_pos pos 8]
    have e5 : 1 / x ^ 5 ≤ 1 := (div_le_one (by positivity)).mpr (one_le_pow₀ x1.le)
    linarith
  have first0 : 0 ≤ (m - 1) * (1 / x ^ 8) / (1 - 1 / x ^ 8) := by
    apply div_nonneg (mul_nonneg _ (by positivity)) (by linarith)
    rw [← hx]
    linarith
  -- the trials
  have second : ((1 - 1 / x) / (1 - 1 / x ^ 8)) ^ m ≤ 2 / x := by
    rw [div_pow, div_le_div_iff₀ (pow_pos (by linarith) m) pos]
    have fail : (1 - 1 / x) ^ m * x ≤ 1 := by
      have base : 1 - 1 / x ≤ Real.exp (-(1 / x)) := Real.one_sub_le_exp_neg _
      have nonneg : 0 ≤ 1 - 1 / x := by
        rw [sub_nonneg, div_le_one pos]
        exact x1.le
      have all : (1 - 1 / x) ^ m ≤ Real.exp (-x) := by
        refine (pow_le_pow_left₀ nonneg base m).trans_eq ?_
        rw [← Real.exp_nat_mul, ← hx]
        congr 1
        field_simp
      have grow : x ≤ Real.exp x := (lt_add_one x).le.trans (Real.add_one_le_exp x)
      calc (1 - 1 / x) ^ m * x ≤ Real.exp (-x) * Real.exp x :=
            mul_le_mul all grow pos.le (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have keep : 1 / 2 ≤ (1 - 1 / x ^ 8) ^ m := by
      have bern := one_add_mul_le_pow (a := -(1 / x ^ 8)) (by linarith) m
      rw [← hx] at bern
      have loss : x ^ 2 * (1 / x ^ 8) ≤ 1 / 2 := by
        rw [show x ^ 2 * (1 / x ^ 8) = 1 / x ^ 6 by field_simp,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      calc (1 : ℝ) / 2 ≤ 1 + x ^ 2 * -(1 / x ^ 8) := by linarith
        _ ≤ (1 + -(1 / x ^ 8)) ^ m := bern
        _ = (1 - 1 / x ^ 8) ^ m := by rw [← sub_eq_add_neg]
    linarith
  have second0 : 0 ≤ ((1 - 1 / x) / (1 - 1 / x ^ 8)) ^ m := by
    refine pow_nonneg (div_nonneg ?_ (by linarith)) m
    rw [sub_nonneg, div_le_one pos]
    exact x1.le
  have four : 4 / x = 2 / x + 2 / x := by ring
  rw [four]
  nlinarith [mul_nonneg first0 second0]

end Gap

open Gap in
/-- **Many labels.** The bound tends to zero, and the smallest probability tends to one. -/
theorem frequencyGapLimit : FrequencyGapLimit := by
  intro ε ε0
  have grow : Tendsto (fun k : ℕ => √((2 : ℝ) ^ k)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)
  filter_upwards [grow.eventually_gt_atTop (4 / ε), eventually_ge_atTop 1]
    with k large k1 e p η hp hη
  set x := √((2 : ℝ) ^ k)
  have hx : x ^ 2 = ((2 ^ k : ℕ) : ℝ) := by
    rw [Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  have pos : 0 < x := Real.sqrt_pos.mpr (by positivity)
  have big : 2 ≤ 2 ^ k := by simpa using Nat.pow_le_pow_right two_pos k1
  have m2 : (2 : ℝ) ≤ x ^ 2 := by rw [hx]; exact_mod_cast big
  have x1 : 1 < x := by nlinarith
  have p_eq : p = 1 / x := by
    rw [hp, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, one_div]
  have η_eq : η = 1 / x ^ 8 := by
    rw [hη, Real.rpow_neg (by positivity), one_div]
    congr 1
    rw [show x ^ 8 = (x ^ 2) ^ 4 by ring, Real.sq_sqrt (by positivity)]
    exact_mod_cast Real.rpow_natCast ((2 : ℝ) ^ k) 4
  have η0 : 0 < η := by rw [η_eq]; positivity
  have p1 : p < 1 := by
    rw [p_eq, div_lt_one pos]
    exact x1
  have ηp : η < p := by
    rw [p_eq, η_eq]
    exact one_div_lt_one_div_of_lt pos (lt_self_pow₀ x1 (by norm_num))
  have η1 : η < 1 / 2 := by
    rw [η_eq]
    apply one_div_lt_one_div_of_lt two_pos
    calc (2 : ℝ) < 2 ^ 4 := by norm_num
      _ ≤ (x ^ 2) ^ 4 := pow_le_pow_left₀ (by norm_num) m2 4
      _ = x ^ 8 := by ring
  obtain ⟨hK, full, bound, le, -, blame⟩ := (frequencyGap e).2.2 η0 ηp η1 p1
  have small : 4 / x < ε := by
    rw [div_lt_iff₀ pos]
    rw [div_lt_iff₀ ε0] at large
    linarith
  refine ⟨hK, full, ?_, fun v c hc => ?_⟩
  · rw [bound]
    refine le.trans_lt (lt_of_le_of_lt ?_ small)
    rw [p_eq]
    exact div_le_div_of_nonneg_right (by norm_num) pos.le
  · have rate := one_sub_le_product hx pos big
    have key := blame v c hc
    rw [p_eq, η_eq] at key
    push_cast at rate
    linarith

/-- **The gap can be arbitrarily close to one**, for one step and a strictly positive kernel. -/
theorem largeGap : LargeGap := by
  intro ε ε0
  obtain ⟨k, hk⟩ := (frequencyGapLimit ε ε0).exists
  have e : (Fin k → Bool) ≃ Fin (2 ^ k) := Fintype.equivFinOfCardEq (by simp)
  obtain ⟨hK, full, small, large⟩ := hk e _ _ rfl rfl
  exact ⟨_, _, zeroRun k, someTrial k, firstStep k, hK, full, Gap.someTrial_zeroRun k, small, large⟩

end WhichStep.Joint
