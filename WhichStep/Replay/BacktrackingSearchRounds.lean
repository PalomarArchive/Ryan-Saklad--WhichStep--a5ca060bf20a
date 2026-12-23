module

public import WhichStep.Replay.BacktrackingSearch

/-! # How many rounds the search that goes back needs

This file proves `EnoughRounds`, and it bounds the number of reruns of the best choice of `k` and
`N` (`exists_search_le`). It also proves `SearchByBisection`, and the numbers for a run of 50 tokens
(`SearchNumbers`).

*Proof.* Let `W` be the number of successes among `N` independent trials of chance `r`. The mean of
`y ^ (2 W)` is `(1 - r + r y ^ 2) ^ N`. So for every `y ≥ 1` the event `2 W > N - L` has probability
at most `y ^ (L - N - 1) (1 - r + r y ^ 2) ^ N` (`one_sub_failuresLead_mul_pow_le`). For
`y ^ 2 = 1 / r` this is less than `2 ^ N r ^ ((N - L + 1) / 2)`. For `r ≤ 1 / 16` the factor `2 ^ N`
is at most `r ^ (-N / 4)`. So the probability is at most `r ^ (N / 4 - (L - 1) / 2)`.
-/

@[expose] public section

namespace WhichStep.Replay

open Real Set
open Basic.Probability (binomialMass binomialMass_eq binomialMass_nonneg sum_binomialMass)
open Basic.Sequence (QueryTree)

/-- The mean of `z ^ W` for the number `W` of successes among `n` trials of chance `r`. -/
theorem sum_binomialMass_mul_pow (n : ℕ) (r z : ℝ) :
    ∑ w ∈ Finset.range (n + 1), binomialMass n w r * z ^ w = (1 - r + r * z) ^ n := by
  rw [show 1 - r + r * z = r * z + (1 - r) by ring, add_pow]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [binomialMass_eq, mul_pow]
  ring

/-- For every `y ≥ 1`, the probability that the failures among `N` trials do not lead by `L` is at
most `y ^ L (1 - r + r y ^ 2) ^ N / y ^ (N + 1)`. -/
theorem one_sub_failuresLead_mul_pow_le {r y : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) (hy : 1 ≤ y)
    (N L : ℕ) :
    (1 - failuresLead r N L) * y ^ (N + 1) ≤ y ^ L * (1 - r + r * y ^ 2) ^ N := by
  have rest : 1 - failuresLead r N L = ∑ w ∈ Finset.range (N + 1),
      binomialMass N w r * if 2 * (w : ℤ) + L ≤ N then 0 else 1 := by
    rw [sub_eq_iff_eq_add, failuresLead, ← Finset.sum_add_distrib]
    refine (sum_binomialMass N r).symm.trans (Finset.sum_congr rfl fun w _ => ?_)
    split_ifs <;> ring
  rw [rest, ← sum_binomialMass_mul_pow, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_le_sum fun w _ => ?_
  have mass := binomialMass_nonneg h0 h1 N w
  have y_pos : 0 < y := one_pos.trans_le hy
  split_ifs with few
  · rw [mul_zero, zero_mul]
    positivity
  · calc binomialMass N w r * 1 * y ^ (N + 1)
        ≤ binomialMass N w r * 1 * y ^ (L + 2 * w) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy (by omega)) (by linarith)
      _ = y ^ L * (binomialMass N w r * (y ^ 2) ^ w) := by
          rw [pow_add, pow_mul]
          ring

/-- **Enough rounds.** -/
theorem enoughRounds : EnoughRounds := by
  intro T hT v δ hv hδ k N small enough
  rw [sum_filter_eq_failuresLead]
  set r := (1 - v) ^ k with hr
  set L := Nat.clog 2 T
  set ρ := k * log (1 / (1 - v)) with hρ
  have r_pos : 0 < r := pow_pos (sub_pos.mpr hv.2) k
  have r_le : r ≤ 1 := small.trans (by norm_num)
  have log_r : log r = -ρ := by
    rw [hr, log_pow, hρ, one_div, log_inv]
    ring
  have four : 4 * log 2 ≤ ρ := by
    have := log_le_log r_pos small
    rw [log_r, show (1 / 16 : ℝ) = (2 ^ 4)⁻¹ by norm_num, log_inv, log_pow] at this
    push_cast at this
    linarith
  have ρ_pos : 0 < ρ := by linarith [log_pos (one_lt_two (α := ℝ))]
  have square : r * exp (ρ / 2) ^ 2 = 1 := by
    rw [← exp_nat_mul, show ((2 : ℕ) : ℝ) * (ρ / 2) = -log r by rw [log_r]; push_cast; ring,
      exp_neg, exp_log r_pos, mul_inv_cancel₀ r_pos.ne']
  have key := one_sub_failuresLead_mul_pow_le r_pos.le r_le (one_le_exp (by positivity : 0 ≤ ρ / 2))
    N L
  have two : (1 - r + 1) ^ N ≤ exp (N * (ρ / 4)) := by
    calc (1 - r + 1) ^ N ≤ 2 ^ N := pow_le_pow_left₀ (by linarith) (by linarith) N
      _ = exp (N * log 2) := by rw [exp_nat_mul, exp_log two_pos]
      _ ≤ exp (N * (ρ / 4)) := exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg N))
  rw [square, ← exp_nat_mul, ← exp_nat_mul] at key
  have bound : 1 - failuresLead r N L ≤ δ := by
    refine le_of_mul_le_mul_right ?_ (exp_pos ((N + 1 : ℕ) * (ρ / 2)))
    refine key.trans ((mul_le_mul_of_nonneg_left two (exp_pos _).le).trans ?_)
    conv_rhs => rw [← exp_log hδ]
    rw [← exp_add, ← exp_add, exp_le_exp]
    have scaled := mul_le_mul_of_nonneg_right enough (by positivity : 0 ≤ ρ / 4)
    have cancel : 4 * (log (1 / δ) / ρ) * (ρ / 4) = -log δ := by
      rw [one_div, log_inv]
      field_simp
    rw [add_mul, cancel] at scaled
    push_cast
    linarith
  linarith

/-- With `L = ⌈log₂ T⌉` one has `7 L - 5 ≤ 8 log₂ T`. -/
theorem seven_mul_clog_sub_le {T : ℕ} (hT : 2 ≤ T) :
    (7 * (Nat.clog 2 T : ℝ) - 5) * log 2 ≤ 8 * log T := by
  have power := Nat.pow_pred_clog_lt_self 2 (show 1 < T from hT)
  have two_pos' : 0 < log (2 : ℝ) := log_pos one_lt_two
  have T_pos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have L_pos : 0 < Nat.clog 2 T := Nat.clog_pos one_lt_two hT
  obtain one | two | three : Nat.clog 2 T = 1 ∨ Nat.clog 2 T = 2 ∨ 3 ≤ Nat.clog 2 T := by omega
  · have : log 2 ≤ log T := log_le_log two_pos (by exact_mod_cast hT)
    rw [one]
    push_cast
    linarith
  · rw [two] at power
    have T_ge : 2 < T := by simpa using power
    have : log 3 ≤ log T := log_le_log three_pos (by exact_mod_cast Nat.succ_le_of_lt T_ge)
    have nine : 9 * log 2 ≤ 8 * log (3 : ℝ) := by
      have := log_le_log (by norm_num) (by norm_num : (2 : ℝ) ^ 9 ≤ 3 ^ 8)
      rw [log_pow, log_pow] at this
      exact_mod_cast this
    rw [two]
    push_cast
    linarith
  · have : ((Nat.clog 2 T).pred : ℝ) * log 2 ≤ log T := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast power.le)
    have pred : ((Nat.clog 2 T).pred : ℝ) = Nat.clog 2 T - 1 := by
      rw [Nat.pred_eq_sub_one, Nat.cast_sub L_pos, Nat.cast_one]
    have three' : (3 : ℝ) ≤ Nat.clog 2 T := by exact_mod_cast three
    rw [pred] at this
    nlinarith

/-- **The number of reruns.** Let `T ≥ 2`, `0 < v < 1` and `0 < δ < 1`. Let `k` be the least number
with `(1 - v) ^ k ≤ 1 / 16`. Some search with at most
`4 k log₂ T + 6 log (1 / δ) / log (1 / (1 - v))` reruns names the right number with probability at
least `1 - δ`. -/
theorem exists_search_le {T : ℕ} (hT : 2 ≤ T) {v δ : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1)
    (hδ : δ ∈ Ioo (0 : ℝ) 1) :
    ∃ k : ℕ, k * log (1 / (1 - v)) ≤ 4 * log 2 + log (1 / (1 - v)) ∧
      ∃ search : QueryTree ℕ Bool ℕ,
        (search.maxDepth : ℝ) ≤ 4 * k * (log T / log 2) + 6 * (log (1 / δ) / log (1 / (1 - v))) ∧
        ∀ t ∈ Finset.Icc 1 T, ∀ {p : ℕ → ℝ}, LostAfter v t p → 1 - δ ≤ nameProb p t search := by
  have q_pos : 0 < 1 - v := sub_pos.mpr hv.2
  have l_pos : 0 < log (1 / (1 - v)) := log_pos (one_lt_one_div q_pos (by linarith [hv.1]))
  have two_pos' : 0 < log (2 : ℝ) := log_pos one_lt_two
  have d_pos : 0 < log (1 / δ) := log_pos (one_lt_one_div hδ.1 hδ.2)
  have L_pos : (1 : ℝ) ≤ Nat.clog 2 T := by exact_mod_cast Nat.clog_pos one_lt_two hT
  set l := log (1 / (1 - v)) with hl
  set k := ⌈4 * log 2 / l⌉₊ with hk
  have k_ge : 4 * log 2 ≤ k * l := (div_le_iff₀ l_pos).mp (Nat.le_ceil _)
  have k_le : k * l ≤ 4 * log 2 + l := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 4 * log 2 / l by positivity)).le
    calc (k : ℝ) * l ≤ (4 * log 2 / l + 1) * l := mul_le_mul_of_nonneg_right this l_pos.le
      _ = 4 * log 2 + l := by field_simp
  have k_pos : (0 : ℝ) < k := by
    by_contra zero
    have : (k : ℝ) * l ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp zero) l_pos.le
    linarith
  have small : (1 - v) ^ k ≤ 1 / 16 := by
    rw [← log_le_log_iff (pow_pos q_pos k) (by norm_num), log_pow,
      show (1 / 16 : ℝ) = (2 ^ 4)⁻¹ by norm_num, log_inv, log_pow]
    rw [hl, one_div, log_inv] at k_ge
    push_cast
    linarith
  set x := 2 * ((Nat.clog 2 T : ℝ) - 1) + 4 * (log (1 / δ) / (k * l)) with hx
  have x_pos : 0 < x := add_pos_of_nonneg_of_pos (by linarith) (by positivity)
  obtain ⟨search, reruns, names⟩ := searchGoesBack (show 0 < T by omega) k ⌈x⌉₊
  refine ⟨k, k_le, search, ?_, fun t ht p lost => ?_⟩
  · have N_pos : 0 < ⌈x⌉₊ := Nat.ceil_pos.mpr x_pos
    have N_le := (Nat.ceil_lt_add_one x_pos.le).le
    have doubled : 2 * (search.maxDepth : ℝ) ≤ k * (3 * ⌈x⌉₊ + Nat.clog 2 T - 2) := by
      have whole := (Nat.mul_le_mul_left 2 reruns).trans (Nat.mul_div_le _ 2)
      have cast : ((3 * ⌈x⌉₊ + Nat.clog 2 T - 2 : ℕ) : ℝ) = 3 * ⌈x⌉₊ + Nat.clog 2 T - 2 := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      rw [← cast]
      exact_mod_cast whole
    have cancel : k * (4 * (log (1 / δ) / (k * l))) = 4 * (log (1 / δ) / l) := by
      field_simp
    have steps := seven_mul_clog_sub_le hT
    have halvings : 7 * (Nat.clog 2 T : ℝ) - 5 ≤ 8 * (log T / log 2) := by
      rw [← mul_div_assoc, le_div_iff₀ two_pos']
      exact steps
    have first := mul_le_mul_of_nonneg_left halvings k_pos.le
    have second := mul_le_mul_of_nonneg_left N_le k_pos.le
    rw [hx] at second
    nlinarith
  · exact (enoughRounds hT hv hδ.1 small (Nat.le_ceil _)).trans
      (names ⟨hv.1.le, hv.2.le⟩ t ht lost)

/-! ### Bisection -/

/-- Bisection in the interval `(a, b]` with at most `n` questions and up to `k` reruns for each of
them. A success from the middle `m` leads to `(m, b]`, and `k` failures lead to `(a, m]`. -/
def bisectWith (k : ℕ) : ℕ → ℕ → ℕ → QueryTree ℕ Bool ℕ
  | 0, _, b => .done b
  | n + 1, a, b =>
    if b ≤ a + 1 then .done b
    else askUntil ((a + b) / 2) (bisectWith k n ((a + b) / 2) b) (bisectWith k n a ((a + b) / 2)) k

theorem maxDepth_bisectWith_le (k n a b : ℕ) : (bisectWith k n a b).maxDepth ≤ k * n := by
  induction n generalizing a b with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    rw [bisectWith]
    split_ifs
    · exact Nat.zero_le _
    · rw [Nat.mul_succ, Nat.add_comm (k * n) k]
      exact maxDepth_askUntil_le (ih _ _) (ih _ _) k

/-- The error of bisection grows by at most `(1 - v) ^ k` with every question. -/
theorem one_sub_le_nameProb_bisectWith {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) {t : ℕ} {p : ℕ → ℝ}
    (lost : LostAfter v t p) (k : ℕ) {n a b : ℕ} (lower : a < t) (upper : t ≤ b)
    (size : b ≤ a + 2 ^ n) : 1 - n * (1 - v) ^ k ≤ nameProb p t (bisectWith k n a b) := by
  have hp (m : ℕ) : p m ∈ Icc (0 : ℝ) 1 := by
    rcases lt_or_ge m t with lt | ge
    · exact ⟨hv.1.trans (lost.1 m lt).1, (lost.1 m lt).2⟩
    · rw [lost.2 m ge]
      exact ⟨le_rfl, zero_le_one⟩
  have err : 0 ≤ (1 - v) ^ k := pow_nonneg (sub_nonneg.mpr hv.2) k
  induction n generalizing a b with
  | zero =>
    have eq : b = t := by
      rw [pow_zero] at size
      omega
    simp [bisectWith, nameProb, eq]
  | succ n ih =>
    have more := mul_nonneg (Nat.cast_nonneg (α := ℝ) n) err
    rw [bisectWith]
    push_cast
    split_ifs with small
    · rw [nameProb, ite_eq_left (show b = t by omega)]
      linarith
    · rw [pow_succ] at size
      rw [nameProb_askUntil]
      by_cases before : (a + b) / 2 < t
      · have yes := ih (a := (a + b) / 2) before upper (by omega)
        have yes_le := (nameProb_mem_Icc hp t (bisectWith k n ((a + b) / 2) b)).2
        have no_ge := (nameProb_mem_Icc hp t (bisectWith k n a ((a + b) / 2))).1
        have fail : 0 ≤ 1 - p ((a + b) / 2) := sub_nonneg.mpr (hp _).2
        have fail_ge := pow_nonneg fail k
        have fail_le : (1 - p ((a + b) / 2)) ^ k ≤ (1 - v) ^ k :=
          pow_le_pow_left₀ fail (by linarith [(lost.1 _ before).1]) k
        have := mul_nonneg fail_ge no_ge
        have := mul_nonneg fail_ge (sub_nonneg.mpr yes_le)
        linarith
      · have no := ih (b := (a + b) / 2) lower (not_lt.mp before) (by omega)
        rw [lost.2 _ (not_lt.mp before), sub_zero, one_pow, sub_self, zero_mul, zero_add, one_mul]
        linarith

/-- **Bisection.** -/
theorem searchByBisection : SearchByBisection := by
  intro T _ k
  refine ⟨bisectWith k (Nat.clog 2 T) 0 T, maxDepth_bisectWith_le _ _ _ _,
    fun hv t ht p lost => ?_⟩
  obtain ⟨one, le⟩ := Finset.mem_Icc.mp ht
  exact one_sub_le_nameProb_bisectWith hv lost k one le
    (by simpa using Nat.le_pow_clog one_lt_two T)

/-- **A run of 50 tokens.** -/
theorem searchNumbers : SearchNumbers := by
  have six : Nat.clog 2 50 = 6 :=
    le_antisymm (Nat.clog_le_of_le_pow (by norm_num))
      ((Nat.lt_clog_iff_pow_lt one_lt_two).mpr (by norm_num))
  refine ⟨six, ?_, ?_, ?_, ?_⟩
  · have base : (1 / (1 - 0.2) : ℝ) = 5 / 4 := by norm_num
    have goal : (6 / 0.05 : ℝ) = 120 := by norm_num
    have pos : 0 < log (5 / 4 : ℝ) := log_pos (by norm_num)
    rw [base, goal, Nat.ceil_eq_iff (by norm_num)]
    constructor
    · rw [lt_div_iff₀ pos, ← log_pow]
      exact log_lt_log (by norm_num) (by norm_num)
    · rw [div_le_iff₀ pos, ← log_pow]
      exact log_le_log (by norm_num) (by norm_num)
  · obtain ⟨search, reruns, names⟩ := searchByBisection (T := 50) (by norm_num) 22
    rw [six] at reruns names
    refine ⟨search, reruns, fun t ht p lost => ?_⟩
    refine le_trans ?_ (names (v := 0.2) (by norm_num) t ht lost)
    norm_num
  · rw [six]
  · rw [six]
    have few : (Finset.range (10 + 1)).filter (fun w => 2 * w + 6 ≤ 10) = {0, 1, 2} := by decide
    rw [few, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [binomialMass_eq]
    norm_num [Nat.choose]

end WhichStep.Replay
