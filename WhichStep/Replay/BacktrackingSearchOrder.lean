module

public import WhichStep.Replay.BacktrackingSearchNeeds
public import WhichStep.Replay.BacktrackingSearchRounds

/-! # The number of reruns of the best search, up to constant factors

This file puts the two sides together and proves `SearchOrder` and `SearchOrderSmall`.

*Enough.* Let `l = log (1 / (1 - v))`, and let `k` be the least number with `(1 - v) ^ k ≤ 1 / 16`.
Then `k l ≤ 4 log 2 + l`. Since `l ≥ 2 v / (2 - v)`, this gives `k v ≤ 4 log 2` for all `v`. For
`v ≤ 1 / 2` one has `l ≤ log 2`, and this gives `k l ≤ 5 log 2`. The rest is `exists_search_le`.

*Needed.* By `SearchNeeds` a limit `n` satisfies `n log (1 + v) ≥ log ((1 - δ) T)` and
`n l ≥ log ((1 - δ) / δ)`. For `T ≥ 2` and `δ ≤ 1 / 3` the two right sides are at least
`17 / 41` of `log T` and `63 / 100` of `log (1 / δ)`. And `41 / 17 + 100 / 63 < 4`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Real Set
open scoped ENNReal
open Basic.Sequence (QueryTree)

universe u

/-! ### Logarithms -/

/-- `log (1 / (1 - v))` is at least `2 v / (2 - v)`. -/
theorem two_mul_div_le_log_one_div {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    2 * v / (2 - v) ≤ log (1 / (1 - v)) := by
  have q : 0 < 1 - v := sub_pos.mpr hv.2
  have key := le_log_one_add_of_nonneg (div_nonneg hv.1.le q.le)
  have left : 1 + v / (1 - v) = 1 / (1 - v) := by
    rw [eq_div_iff q.ne', add_mul, div_mul_cancel₀ _ q.ne']
    ring
  have below : v / (1 - v) + 2 = (2 - v) / (1 - v) := by
    rw [eq_div_iff q.ne', add_mul, div_mul_cancel₀ _ q.ne']
    ring
  rwa [left, below, ← mul_div_assoc, div_div_div_cancel_right₀ q.ne'] at key

/-- `log (1 / (1 - v))` is at least `v`. -/
theorem le_log_one_div_one_sub {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) : v ≤ log (1 / (1 - v)) := by
  have := log_le_sub_one_of_pos (sub_pos.mpr hv.2)
  rw [one_div, log_inv]
  linarith

private theorem half_le_log_two : 1 / 2 ≤ log (2 : ℝ) := by
  have := one_sub_inv_le_log_of_pos (two_pos (α := ℝ))
  linarith

private theorem log_le_mul_log {a b : ℝ} (ha : 0 < a) {m n : ℕ} (le : a ^ m ≤ b ^ n) :
    m * log a ≤ n * log b := by
  rw [← log_pow, ← log_pow]
  exact log_le_log (pow_pos ha m) le

/-- For `T ≥ 2` and `δ ≤ 1 / 3` the number `log ((1 - δ) T)` is at least `17 / 41` of `log T`. -/
private theorem log_names_ge {T : ℕ} (hT : 2 ≤ T) {δ : ℝ} (hδ : δ ≤ 1 / 3) :
    17 / 41 * log T ≤ log ((1 - δ) * T) := by
  have T_ge : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have two : log 2 ≤ log (T : ℝ) := log_le_log two_pos T_ge
  have small := log_le_mul_log (a := 3 / 2) (b := 2) (m := 41) (n := 24) (by norm_num)
    (by norm_num)
  have split : log (2 / 3 * T) = log T - log (3 / 2) := by
    rw [log_mul (by norm_num) (by linarith), show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, log_inv]
    ring
  have mono : log (2 / 3 * T) ≤ log ((1 - δ) * T) :=
    log_le_log (by linarith) (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
  push_cast at small
  linarith

/-- For `δ ≤ 1 / 3` the number `log ((1 - δ) / δ)` is at least `63 / 100` of `log (1 / δ)`. -/
private theorem log_odds_ge {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) (1 / 3)) :
    63 / 100 * log (1 / δ) ≤ log ((1 - δ) / δ) := by
  have three : log 3 ≤ log (1 / δ) := by
    refine log_le_log three_pos ?_
    rw [le_div_iff₀ hδ.1]
    linarith [hδ.2]
  have small := log_le_mul_log (a := 3 / 2) (b := 3) (m := 100) (n := 37) (by norm_num)
    (by norm_num)
  have split : log (2 / 3 / δ) = log (1 / δ) - log (3 / 2) := by
    rw [log_div (by norm_num) hδ.1.ne', log_div one_ne_zero hδ.1.ne', log_one,
      show (2 / 3 : ℝ) = (3 / 2)⁻¹ by norm_num, log_inv]
    ring
  have mono : log (2 / 3 / δ) ≤ log ((1 - δ) / δ) :=
    log_le_log (div_pos (by norm_num) hδ.1)
      (div_le_div_of_nonneg_right (by linarith [hδ.2]) hδ.1.le)
  push_cast at small
  linarith

/-! ### Both sides -/

section Sides

variable {T : ℕ} {v δ : ℝ}

/-- The number of reruns that is enough. -/
private theorem enough (hT : 2 ≤ T) (hv : v ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 3)) :
    ∃ search : QueryTree ℕ Bool ℕ,
      (search.maxDepth : ℝ) ≤ 16 * (log T / v) + 6 * (log (1 / δ) / log (1 / (1 - v))) ∧
      (v ≤ 1 / 2 →
        (search.maxDepth : ℝ) ≤ 20 * ((log T + log (1 / δ)) / log (1 / (1 - v)))) ∧
      ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p → 1 - δ ≤ nameProb p t search := by
  obtain ⟨k, k_le, search, reruns, names⟩ :=
    exists_search_le hT hv ⟨hδ.1, hδ.2.trans_lt (by norm_num)⟩
  have l_ge := two_mul_div_le_log_one_div hv
  have l_pos : 0 < log (1 / (1 - v)) := hv.1.trans_le (le_log_one_div_one_sub hv)
  have two := half_le_log_two
  have two_ne : log (2 : ℝ) ≠ 0 := (show 0 < log (2 : ℝ) by linarith).ne'
  have d_pos : 0 ≤ log (1 / δ) :=
    log_nonneg ((one_le_div hδ.1).mpr (hδ.2.trans (by norm_num)))
  -- `y` is the logarithm of `T` to the base `2`
  obtain ⟨y, y_pos, hy⟩ : ∃ y : ℝ, 0 ≤ y ∧ y * log 2 = log T :=
    ⟨log T / log 2, div_nonneg (log_natCast_nonneg T) (by linarith), div_mul_cancel₀ _ two_ne⟩
  rw [← hy, mul_div_cancel_right₀ _ two_ne] at reruns
  rw [← hy]
  refine ⟨search, reruns.trans (add_le_add_left ?_ _), fun small => reruns.trans ?_, names⟩
  · -- `k v ≤ 4 log 2`
    have kv : k * v ≤ 4 * log 2 := by
      refine le_of_mul_le_mul_right ?_ l_pos
      have rest : 0 < 2 - v := by linarith [hv.2]
      have l_ge' := (div_le_iff₀ rest).mp l_ge
      have room : 0 ≤ 4 * log 2 - v := by linarith [hv.2]
      have h₁ := mul_le_mul_of_nonneg_left k_le hv.1.le
      -- `4 v log 2 ≤ (4 log 2 - v) l`
      have h₂ : 4 * log 2 * v ≤ (4 * log 2 - v) * log (1 / (1 - v)) := by
        refine le_of_mul_le_mul_right ?_ rest
        have h₃ := mul_le_mul_of_nonneg_left l_ge' room
        nlinarith [mul_nonneg hv.1.le hv.1.le, mul_nonneg (mul_nonneg hv.1.le hv.1.le)
          (sub_nonneg.mpr two)]
      nlinarith
    rw [← mul_div_assoc, le_div_iff₀ hv.1]
    linarith [mul_le_mul_of_nonneg_left kv y_pos]
  · -- `k l ≤ 5 log 2`
    have l_le : log (1 / (1 - v)) ≤ log 2 := by
      refine log_le_log (one_div_pos.mpr (sub_pos.mpr hv.2)) ?_
      rw [div_le_iff₀ (sub_pos.mpr hv.2)]
      linarith
    have kl : k * log (1 / (1 - v)) ≤ 5 * log 2 := by linarith
    have first : 4 * k * y ≤ 20 * (y * log 2 / log (1 / (1 - v))) := by
      rw [← mul_div_assoc, le_div_iff₀ l_pos]
      linarith [mul_le_mul_of_nonneg_left kl y_pos]
    have second := div_nonneg d_pos l_pos.le
    rw [add_div]
    linarith

/-- The number of reruns that is needed with a fixed limit. -/
private theorem needed (hT : 2 ≤ T) (hv : v ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioc (0 : ℝ) (1 / 3)) {n : ℕ}
    (names : (1 - δ) * T ≤ (1 + v) ^ n) (odds : (1 - δ) * (1 - v) ^ n ≤ δ) :
    (log T / v + log (1 / δ) / log (1 / (1 - v))) / 4 ≤ n := by
  have l_pos : 0 < log (1 / (1 - v)) := hv.1.trans_le (le_log_one_div_one_sub hv)
  have q_pos : 0 < 1 - v := sub_pos.mpr hv.2
  have d_pos : 0 < 1 - δ := by linarith [hδ.2]
  have T_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have first : 17 / 41 * (log T / v) ≤ n := by
    rw [← mul_div_assoc, div_le_iff₀ hv.1]
    refine (log_names_ge hT hδ.2).trans ((log_le_log (mul_pos d_pos T_pos) names).trans ?_)
    rw [log_pow]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n)
    have := log_le_sub_one_of_pos (show 0 < 1 + v by linarith [hv.1])
    linarith
  have second : 63 / 100 * (log (1 / δ) / log (1 / (1 - v))) ≤ n := by
    rw [← mul_div_assoc, div_le_iff₀ l_pos]
    refine (log_odds_ge hδ).trans ?_
    have := log_le_log (mul_pos d_pos (pow_pos q_pos n)) odds
    rw [log_mul d_pos.ne' (pow_pos q_pos n).ne', log_pow] at this
    rw [log_div d_pos.ne' hδ.1.ne', one_div, log_inv]
    linarith
  have := Nat.cast_nonneg (α := ℝ) n
  linarith

/-- The mean number of reruns that is needed. -/
private theorem needed_on_average (hT : 2 ≤ T) (hv : v ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioc (0 : ℝ) (1 / 3)) {price : ℕ → ℝ≥0∞}
    (names : ENNReal.ofReal (T * ((1 - δ) * log ((1 - δ) * T) / log (1 + v))) ≤
      ∑ j ∈ Finset.Icc 1 T, price j)
    (odds : ENNReal.ofReal ((1 - δ) * log ((1 - δ) / δ) / log (1 / (1 - v))) ≤ price 1) :
    ∃ j ∈ Finset.Icc 1 T,
      ENNReal.ofReal ((log T / v + log (1 / δ) / log (1 / (1 - v))) / 6) ≤ price j := by
  have l_pos : 0 < log (1 / (1 - v)) := hv.1.trans_le (le_log_one_div_one_sub hv)
  have b_pos : 0 < log (1 + v) := log_pos (by linarith [hv.1])
  have b_le : log (1 + v) ≤ v := by
    have := log_le_sub_one_of_pos (show 0 < 1 + v by linarith [hv.1])
    linarith
  have d_ge : 2 / 3 ≤ 1 - δ := by linarith [hδ.2]
  have T_log : 0 ≤ log (T : ℝ) := log_natCast_nonneg T
  have d_log : 0 ≤ log (1 / δ) :=
    log_nonneg ((one_le_div hδ.1).mpr (hδ.2.trans (by norm_num)))
  have one : 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have first : 34 / 123 * (log T / v) ≤ (1 - δ) * log ((1 - δ) * T) / log (1 + v) := by
    have num : 34 / 123 * log T ≤ (1 - δ) * log ((1 - δ) * T) := by
      have large := log_names_ge hT hδ.2
      have := mul_le_mul_of_nonneg_right d_ge (show 0 ≤ log ((1 - δ) * T) by linarith)
      linarith
    calc 34 / 123 * (log T / v) = 34 / 123 * log T / v := (mul_div_assoc _ _ _).symm
      _ ≤ 34 / 123 * log T / log (1 + v) :=
          div_le_div_of_nonneg_left (by linarith) b_pos b_le
      _ ≤ _ := div_le_div_of_nonneg_right num b_pos.le
  have second : 21 / 50 * (log (1 / δ) / log (1 / (1 - v))) ≤
      (1 - δ) * log ((1 - δ) / δ) / log (1 / (1 - v)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ l_pos.le
    have large := log_odds_ge hδ
    have := mul_le_mul_of_nonneg_right d_ge (show 0 ≤ log ((1 - δ) / δ) by linarith)
    linarith
  have A := div_nonneg T_log hv.1.le
  have B := div_nonneg d_log l_pos.le
  by_cases enough : (log T / v + log (1 / δ) / log (1 / (1 - v))) / 6 ≤
      (1 - δ) * log ((1 - δ) * T) / log (1 + v)
  · obtain ⟨j, hj, le⟩ := ENNReal.exists_le_of_sum_le ⟨1, one⟩
      (f := fun _ => ENNReal.ofReal ((1 - δ) * log ((1 - δ) * T) / log (1 + v))) (g := price) (by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        rwa [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast] at names)
    exact ⟨j, hj, (ENNReal.ofReal_le_ofReal enough).trans le⟩
  · exact ⟨1, one, (ENNReal.ofReal_le_ofReal (by linarith)).trans odds⟩

/-- The number in `SearchOrderSmall` is at most the one in `SearchOrder`. -/
private theorem small_le (hv : v ∈ Ioo (0 : ℝ) 1) :
    (log T + log (1 / δ)) / log (1 / (1 - v)) ≤ log T / v + log (1 / δ) / log (1 / (1 - v)) := by
  rw [add_div]
  exact add_le_add_left
    (div_le_div_of_nonneg_left (log_natCast_nonneg T) hv.1 (le_log_one_div_one_sub hv)) _

end Sides

/-- **The number of reruns of the best search, up to constant factors.** -/
theorem searchOrder : SearchOrder.{u} := by
  intro T hT v δ hv hδ
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1.le, hv.2.le⟩
  have hδ' : δ < 1 := hδ.2.trans_lt (by norm_num)
  obtain ⟨search, reruns, _, names⟩ := enough hT hv hδ
  refine ⟨⟨search, reruns, names⟩, ?_⟩
  intro C _ κ _
  refine ⟨fun limit right => ?_, fun meas right => ?_⟩
  · obtain ⟨many, odds⟩ := searchNeeds hv' hδ' limit right
    exact needed hT hv hδ many (odds hT)
  · obtain ⟨many, odds⟩ := searchNeedsWithoutLimit hv ⟨hδ.1, hδ'⟩ meas right
    refine needed_on_average hT hv hδ many ((odds 1 (Finset.mem_Ico.mpr ⟨le_rfl, hT⟩)).trans ?_)
    refine lintegral_mono fun c => openPrice_mono (chanceUntil_mem_Icc hv' 1) (fun m => ?_) _
    rcases eq_or_ne m 1 with rfl | ne
    · rw [Pi.single_eq_same, Pi.one_apply]
    · rw [Pi.single_eq_of_ne ne, Pi.one_apply]
      exact zero_le_one

/-- **The same for small chances.** -/
theorem searchOrderSmall : SearchOrderSmall.{u} := by
  intro T hT v δ hv hδ
  have hv' : v ∈ Ioo (0 : ℝ) 1 := ⟨hv.1, hv.2.trans_lt (by norm_num)⟩
  obtain ⟨search, _, reruns, names⟩ := enough hT hv' hδ
  refine ⟨⟨search, reruns hv.2, names⟩, ?_⟩
  have le := small_le (T := T) (δ := δ) hv'
  obtain ⟨-, needs⟩ := searchOrder.{u} hT hv' hδ
  intro C _ κ _
  obtain ⟨fixed, average⟩ := needs (κ := κ)
  refine ⟨fun limit right => le_trans (by linarith) (fixed limit right), fun meas right => ?_⟩
  obtain ⟨j, hj, many⟩ := average meas right
  exact ⟨j, hj, (ENNReal.ofReal_le_ofReal (by linarith)).trans many⟩

end WhichStep.Replay
