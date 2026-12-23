module

public import WhichStep.Parents.ParentEveryMethod
public import WhichStep.Parents.ParentExploreRun

/-! # The least number of reads up to universal constants

The search with exploration gives the upper bound (`leastReads_le_rate`) and the bounds that every
procedure pays give the lower bounds. For `δ ≤ 1/4` the following holds with explicit constants.

* `explicitRate`: the least number of reads is at most `20 (2^r log(1/δ) / γ + r log d)`. It is at
  least `1/12` of this rate if `γ ≤ 1/2`, or if `r ≥ 2` and `δ ≥ 1 / (d - r + 2)`.
* `fixedConfidenceRate`: at a fixed `δ` the rate is a lower bound for all `γ ≤ 1`, up to a constant
  that depends on `δ`.
* `grouped_lower`: `arrayCost + r log d` is at most three times the least number of reads.
* `grouped_upper`: the least number of reads is at most a constant times `arrayCost + r log d` if
  `2^r log(1/δ) / γ` is at most a constant times `arrayCost`. This holds for `γ ≤ 1/2`
  (`rate_le_arrayCost`).
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

universe u v

/-! ### Estimates -/

/-- `(n / k) ^ k ≤ n choose k`, without division. -/
theorem pow_le_pow_mul_choose {n k : ℕ} (hk : k ≤ n) : n ^ k ≤ k ^ k * n.choose k := by
  have step : n ^ k * k.factorial ≤ k ^ k * n.descFactorial k := by
    rw [← Nat.descFactorial_self k, Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_prod_range]
    calc n ^ k * ∏ i ∈ range k, (k - i) = ∏ i ∈ range k, n * (k - i) := by
          rw [prod_mul_distrib, prod_const, card_range]
      _ ≤ ∏ i ∈ range k, k * (n - i) := by
          refine prod_le_prod fun i _ => ?_
          rw [Nat.mul_sub, Nat.mul_sub, mul_comm n k]
          exact Nat.sub_le_sub_left (Nat.mul_le_mul_right i hk) _
      _ = k ^ k * ∏ i ∈ range k, (n - i) := by
          rw [prod_mul_distrib, prod_const, card_range]
  rw [Nat.descFactorial_eq_factorial_mul_choose, mul_left_comm, mul_comm (n ^ k)] at step
  exact Nat.le_of_mul_le_mul_left step (Nat.factorial_pos k)

private theorem cube_le (r : ℕ) : (r : ℝ) ^ 3 ≤ 4 * 2 ^ r := by
  have : r ^ 3 ≤ 4 * 2 ^ r := by
    rcases Nat.lt_or_ge r 10 with h | h
    · interval_cases r <;> norm_num
    · induction r, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2 : 10 * n ≤ n ^ 2 := by nlinarith
        have h3 : 10 * n ^ 2 ≤ n ^ 3 := by nlinarith [sq_nonneg n]
        rw [pow_succ 2 n]
        nlinarith
  exact_mod_cast this

private theorem sq_le (r : ℕ) : (r : ℝ) ^ 2 ≤ 9 / 8 * 2 ^ r := by
  have : 8 * r ^ 2 ≤ 9 * 2 ^ r := by
    rcases Nat.lt_or_ge r 6 with h | h
    · interval_cases r <;> norm_num
    · induction r, h using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have h2 : 6 * n ≤ n ^ 2 := by nlinarith
        rw [pow_succ 2 n]
        nlinarith
  have : (8 : ℝ) * r ^ 2 ≤ 9 * 2 ^ r := by exact_mod_cast this
  linarith

/-- `e log x ≤ x`. -/
private theorem exp_mul_log_le {x : ℝ} (hx : 0 < x) : Real.exp 1 * Real.log x ≤ x := by
  have e := Real.exp_pos 1
  have h := Real.log_le_sub_one_of_pos (div_pos hx e)
  rw [Real.log_div hx.ne' e.ne', Real.log_exp, sub_le_sub_iff_right, le_div_iff₀ e] at h
  linarith

private theorem log_four : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num

section Confidence

variable {δ : ℝ}

/-- For `δ ≤ 1/4` the logarithm `log(1/δ)` is at least `2 log 2`. -/
theorem two_log_two_le (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) : 2 * Real.log 2 ≤ Real.log (1 / δ) := by
  rw [← log_four]
  refine Real.log_le_log (by norm_num) ?_
  rw [le_div_iff₀ hδ]
  linarith

/-- The odds `ρ = δ / (1 - δ)` have at least half the logarithm. -/
theorem log_le_two_log_odds (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) :
    Real.log (1 / δ) ≤ 2 * Real.log (1 / (δ / (1 - δ))) := by
  have g : 0 < 1 - δ := by linarith
  have two : 2 * Real.log (1 / (δ / (1 - δ))) = Real.log ((1 / (δ / (1 - δ))) ^ 2) := by
    rw [Real.log_pow]
    norm_num
  rw [two]
  refine Real.log_le_log (by positivity) ?_
  rw [one_div_div, div_pow, div_le_div_iff₀ hδ (by positivity)]
  nlinarith

theorem odds_le (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) : δ / (1 - δ) ≤ 4 / 3 * δ := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `-log(1 - γ) ≤ 2γ` for `γ ≤ 1/2`. -/
theorem neg_log_one_sub_le {γ : ℝ} (h0 : 0 ≤ γ) (h2 : γ ≤ 1 / 2) : -Real.log (1 - γ) ≤ 2 * γ := by
  have g : 0 < 1 - γ := by linarith
  have h := Real.one_sub_inv_le_log_of_pos g
  have : (1 - γ)⁻¹ ≤ 1 + 2 * γ := by
    rw [inv_le_iff_one_le_mul₀ g]
    nlinarith
  linarith

end Confidence

/-! ### The least number of reads -/

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} {r T : ℕ} {γ δ : ℝ}

theorem leastReads_le (h : Recovers I Y r γ δ T) : leastReads I Y r γ δ ≤ T := Nat.sInf_le h

/-- The least number of reads is attained. -/
theorem recovers_leastReads (hr : 1 ≤ r) (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    Recovers I Y r γ δ (leastReads I Y r γ δ) :=
  Nat.sInf_mem (s := {T | Recovers I Y r γ δ T}) ⟨_,
    explorationCost I Y (Nat.clog 2 (Fintype.card I)) r (1 / 4) γ δ
      (Nat.le_pow_clog Nat.one_lt_two _) hr (by norm_num) (by norm_num) h0 h1 hδ hδ1⟩

/-- `2 ^ r` is small against the first term of the rate. -/
private theorem two_pow_le (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) :
    18 * 2 ^ r ≤ 13 * (2 ^ r * Real.log (1 / δ) / γ) := by
  have l := two_log_two_le hδ h4
  have two := Real.log_two_gt_d9
  have p : (0 : ℝ) < 2 ^ r := by positivity
  rw [mul_div_assoc', le_div_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left h1 p.le, mul_le_mul_of_nonneg_left l p.le]

/-- **The upper bound.** The search with exploration makes at most
`20 (2^r log(1/δ) / γ + r log d)` reads. -/
theorem leastReads_le_rate (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ) (h1 : γ ≤ 1)
    (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) :
    leastReads I Y r γ δ ≤ 20 * parentRate (Fintype.card I) r γ δ := by
  set d := Fintype.card I
  let b := Nat.clog 2 d
  let X : ℝ := 2 ^ r * Real.log (1 / δ) / γ
  have hd1 : 1 ≤ d := hr.trans hd
  have d1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have r1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have l := two_log_two_le hδ h4
  have two := Real.log_two_gt_d9
  have p : (0 : ℝ) < 2 ^ r := by positivity
  have logd : 0 ≤ Real.log d := Real.log_nonneg d1
  -- the attempts
  have hN : (attempts r (1 / 4) γ δ : ℝ) ≤ 24 / 7 * X + 1 := by
    have log2 : Real.log (2 / δ) ≤ 3 / 2 * Real.log (1 / δ) := by
      rw [div_eq_mul_one_div, Real.log_mul (by norm_num) (by positivity)]
      linarith
    have pos : 0 ≤ Real.log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
    have g : 0 < (2 - 1 / 4) * γ := by linarith
    refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_left ?_ 1)
    calc 2 ^ (r + 2) * Real.log (2 / δ) / ((2 - 1 / 4) * γ)
        ≤ 2 ^ (r + 2) * (3 / 2 * Real.log (1 / δ)) / ((2 - 1 / 4) * γ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left log2 (by positivity)) g.le
      _ = 24 / 7 * X := by
          simp only [X, pow_add]
          field_simp
          ring
  -- the probes
  have hL : (probes r (1 / 4) : ℝ) ≤ 4 * r ^ 2 + 1 := by
    unfold probes
    split_ifs
    · rw [Nat.cast_zero]
      positivity
    · have x : (0 : ℝ) < r / (1 / 4) := by positivity
      have log0 : 0 ≤ Real.log (r / (1 / 4)) := Real.log_nonneg (by
        rw [le_div_iff₀ (by norm_num)]
        linarith)
      refine (Nat.ceil_lt_add_one (by positivity)).le.trans (add_le_add_left ?_ 1)
      have e := mul_le_mul_of_nonneg_left (exp_mul_log_le x) (show (0 : ℝ) ≤ r by linarith)
      calc Real.exp 1 * r * Real.log (r / (1 / 4))
          = r * (Real.exp 1 * Real.log (r / (1 / 4))) := by ring
        _ ≤ r * (r / (1 / 4)) := e
        _ = 4 * r ^ 2 := by ring
  -- the bisections
  have hb : (b : ℝ) * Real.log 2 ≤ Real.log d + Real.log 2 := by
    have : (2 : ℝ) ^ b ≤ d * 2 := by
      rcases hd1.eq_or_lt with one | more
      · simp only [b, ← one, Nat.clog_one_right]
        norm_num
      · have h := Nat.pow_pred_clog_lt_self 2 more
        have pos : 0 < b := Nat.clog_pos Nat.one_lt_two more
        have : 2 ^ b ≤ d * 2 := by
          rw [← Nat.succ_pred_eq_of_pos pos, pow_succ]
          exact Nat.mul_le_mul_right 2 h.le
        exact_mod_cast this
    calc (b : ℝ) * Real.log 2 = Real.log (2 ^ b) := (Real.log_pow _ _).symm
      _ ≤ Real.log (d * 2) := Real.log_le_log (by positivity) this
      _ = _ := Real.log_mul (by positivity) (by norm_num)
  have hb' : (b : ℝ) ≤ 3 / 2 * Real.log d + 1 := by nlinarith
  have cost := leastReads_le (explorationCost I Y b r (1 / 4) γ δ
    (Nat.le_pow_clog Nat.one_lt_two _) hr (by norm_num) (by norm_num) h0 h1 hδ (by linarith))
  have cost' : (leastReads I Y r γ δ : ℝ) ≤
      2 * attempts r (1 / 4) γ δ + r * (probes r (1 / 4) + b) := by exact_mod_cast cost
  have small : 18 * (2 : ℝ) ^ r ≤ 13 * X := two_pow_le h0 h1 hδ h4
  have lin : (r : ℝ) + 1 ≤ 2 ^ r := by exact_mod_cast Nat.lt_two_pow_self
  have rL := mul_le_mul_of_nonneg_left (add_le_add hL hb') (show (0 : ℝ) ≤ r by linarith)
  have cube := cube_le r
  have rate : parentRate d r γ δ = X + r * Real.log d := rfl
  have X0 : 0 ≤ X := by
    have : (0 : ℝ) ≤ 13 * X := le_trans (by positivity) small
    linarith
  have rlog : 0 ≤ r * Real.log d := mul_nonneg (by linarith) logd
  rw [rate]
  calc (leastReads I Y r γ δ : ℝ)
      ≤ 2 * (24 / 7 * X + 1) + r * (4 * r ^ 2 + 1 + (3 / 2 * Real.log d + 1)) := by linarith
    _ = 48 / 7 * X + 4 * r ^ 3 + 2 * (r + 1) + 3 / 2 * (r * Real.log d) := by ring
    _ ≤ 48 / 7 * X + 18 * 2 ^ r + 3 / 2 * (r * Real.log d) := by linarith
    _ ≤ 20 * (X + r * Real.log d) := by linarith

/-! ### Lower bounds -/

/-- A procedure makes at least `(2/3) 2^r / γ` reads. -/
theorem two_pow_le_reads [Nontrivial Y] (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) (h : Recovers I Y r γ δ T) :
    2 * 2 ^ r ≤ 3 * (γ * T) := by
  have low := (everyMethodPays I Y r T γ δ hr hd h0 h1 hδ (by linarith) h).1
  have ρ : 2 / 3 ≤ 1 - δ / (1 - δ) := by linarith [odds_le hδ h4]
  rw [div_le_iff₀ h0] at low
  have p : (0 : ℝ) < 2 ^ r := by positivity
  nlinarith [mul_le_mul_of_nonneg_right ρ p.le]

/-- **Telling the parents apart.** A procedure makes at least `(r log d) / 2` reads. -/
theorem log_card_le_reads [Nontrivial Y] (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) (h : Recovers I Y r γ δ T) :
    r * Real.log (Fintype.card I) ≤ 2 * T := by
  set d := Fintype.card I
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have r0 : (0 : ℝ) < r := by exact_mod_cast hr
  have d0 : (0 : ℝ) < d := by exact_mod_cast hr.trans hd
  have low : 2 * (2 : ℝ) ^ r ≤ 3 * T := by
    have h := two_pow_le_reads hr hd h0 h1 hδ h4 h
    nlinarith [mul_le_mul_of_nonneg_right h1 T0]
  have p2 : (2 : ℝ) ≤ 2 ^ r := by
    calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have count := (everyMethodPays I Y r T γ δ hr hd h0 h1 hδ (by linarith) h).2.2.1
  have c0 : (0 : ℝ) < d.choose r := Nat.cast_pos.mpr (Nat.choose_pos hd)
  have single : (d.choose r : ℝ) ≤ ∑ j ∈ range (r + 1), (d.choose j : ℝ) :=
    single_le_sum (f := fun j => (d.choose j : ℝ)) (fun _ _ => Nat.cast_nonneg _)
      (mem_range.mpr (Nat.lt_succ_self r))
  have less : 3 / 4 * (d.choose r : ℝ) ≤ (1 - δ) * ∑ j ∈ range (r + 1), (d.choose j : ℝ) := by
    refine mul_le_mul (by linarith) single c0.le (by linarith)
  rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))] at count
  have count' := (Real.log_le_log (by positivity) less).trans count
  rw [Real.log_mul (by norm_num) c0.ne'] at count'
  have quarter : -(1 / 3) ≤ Real.log (3 / 4) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 4 by norm_num)
    norm_num at this ⊢
    linarith
  have binom : r * Real.log d ≤ r * Real.log r + Real.log (d.choose r) := by
    have h : (d : ℝ) ^ r ≤ (r : ℝ) ^ r * d.choose r := by exact_mod_cast pow_le_pow_mul_choose hd
    have h := Real.log_le_log (by positivity) h
    rwa [Real.log_mul (by positivity) c0.ne', Real.log_pow, Real.log_pow] at h
  have rr : r * Real.log r ≤ 9 / 16 * 2 ^ r := by
    have e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have l : 0 ≤ Real.log r := Real.log_nonneg (by exact_mod_cast hr)
    have h := exp_mul_log_le r0
    have h' : 2 * Real.log r ≤ r := by nlinarith
    nlinarith [sq_le r]
  have two := Real.log_two_lt_d9
  have : (T : ℝ) * Real.log 2 ≤ T * 0.6931471808 := mul_le_mul_of_nonneg_left two.le T0
  linarith

/-- For `γ ≤ 1/2` the first term of the rate is at most four times `arrayCost`. -/
theorem rate_le_arrayCost (hd : r ≤ Fintype.card I) (h0 : 0 < γ) (h2 : γ ≤ 1 / 2) (hδ : 0 < δ)
    (h4 : δ ≤ 1 / 4) : 2 ^ r * Real.log (1 / δ) / γ ≤ 4 * arrayCost I r γ δ := by
  have low := (le_arrayCost (I := I) hd h0 (by linarith) hδ (by linarith)).2 (by linarith)
  have g : 0 < -Real.log (1 - γ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  have small := neg_log_one_sub_le h0.le h2
  have half := log_le_two_log_odds hδ h4
  have p : (0 : ℝ) < 2 ^ r := by positivity
  have C0 : (0 : ℝ) ≤ arrayCost I r γ δ := Nat.cast_nonneg _
  rw [div_le_iff₀ g] at low
  rw [div_le_iff₀ h0]
  nlinarith [mul_le_mul_of_nonneg_left half p.le, mul_le_mul_of_nonneg_left small C0]

/-- A procedure makes at least `arrayCost` reads, for answers in any type with two values. -/
theorem arrayCost_le_reads [Nontrivial Y] (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1) (h : Recovers I Y r γ δ T) :
    arrayCost I r γ δ ≤ T :=
  (everyMethodPays I Y r T γ δ hr hd h0 h1 hδ hδ1 h).2.2.2.2

/-- For `r ≥ 2` and `δ ≥ 1 / (d - r + 2)` a procedure makes at least `2^r log(1/δ) / 5` reads. This
holds even if every unit shows every parent. -/
theorem rate_le_reads_of_columns [Nontrivial Y] (hr : 2 ≤ r) (hd : r ≤ Fintype.card I)
    (h0 : 0 < γ) (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (large : 1 / ((Fintype.card I : ℝ) - r + 2) ≤ δ) (h : Recovers I Y r γ δ T) :
    2 ^ r * Real.log (1 / δ) ≤ 5 * T := by
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have low : 2 * (2 : ℝ) ^ r ≤ 3 * T := by
    have h := two_pow_le_reads (by omega) hd h0 h1 hδ h4 h
    nlinarith [mul_le_mul_of_nonneg_right h1 T0]
  have col := (everyMethodPays I Y r T γ δ (by omega) hd h0 h1 hδ (by linarith) h).2.2.2.1 hr
  let D : ℝ := (Fintype.card I : ℝ) - r + 2
  have hD : 2 ≤ D := by
    have : (r : ℝ) ≤ Fintype.card I := by exact_mod_cast hd
    simp only [D]
    linarith
  have hD0 : 0 < D := by linarith
  have one : 1 ≤ δ * D := by
    rwa [div_le_iff₀ hD0] at large
  have odds := odds_le hδ h4
  have odds0 : 0 ≤ δ / (1 - δ) := div_nonneg hδ.le (by linarith)
  have E : 1 + (D - 1) * (δ / (1 - δ)) ≤ 7 / 3 * (δ * D) := by nlinarith
  have E0 : 0 < 1 + (D - 1) * (δ / (1 - δ)) := by nlinarith
  have ratio : 3 / 7 * (1 / δ) ≤ D / (1 + (D - 1) * (δ / (1 - δ))) := by
    rw [le_div_iff₀ E0]
    calc 3 / 7 * (1 / δ) * (1 + (D - 1) * (δ / (1 - δ))) ≤ 3 / 7 * (1 / δ) * (7 / 3 * (δ * D)) :=
          mul_le_mul_of_nonneg_left E (by positivity)
      _ = D := by field_simp
  have logs := Real.log_le_log (by positivity) ratio
  rw [Real.log_mul (by norm_num) (by positivity)] at logs
  have const : -(4 / 3) ≤ Real.log (3 / 7) := by
    have := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 3 / 7 by norm_num)
    norm_num at this ⊢
    linarith
  change 2 ^ (r - 2) * Real.logb 2 (D / (1 + (D - 1) * (δ / (1 - δ)))) ≤ T at col
  rw [Real.logb, mul_div_assoc', div_le_iff₀ (Real.log_pos (by norm_num))] at col
  have p : (0 : ℝ) < 2 ^ (r - 2) := by positivity
  have split : (2 : ℝ) ^ r = 4 * 2 ^ (r - 2) := by
    obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
    rw [Nat.add_sub_cancel, pow_add]
    ring
  have two := Real.log_two_lt_d9
  have : (T : ℝ) * Real.log 2 ≤ T * 0.6931471808 := mul_le_mul_of_nonneg_left two.le T0
  have main : 2 ^ (r - 2) * (Real.log (1 / δ) - 4 / 3) ≤ T * Real.log 2 :=
    (mul_le_mul_of_nonneg_left (by linarith) p.le).trans col
  rw [split] at low ⊢
  linarith

/-! ### Rates -/

/-- **An explicit rate**, with the constants `1/12` and `20`. -/
theorem explicitRate : ExplicitRate.{u, v} := by
  refine ⟨1 / 12, 20, by norm_num, by norm_num, ?_⟩
  intro I _ _ Y _ r γ δ hr hd h0 h1 hδ h4
  have best := recovers_leastReads (I := I) (Y := Y) hr h0 h1 hδ (by linarith)
  refine ⟨best, leastReads_le_rate hr hd h0 h1 hδ h4, fun regime => ?_⟩
  set T := leastReads I Y r γ δ
  have T0 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have tell := log_card_le_reads hr hd h0 h1 hδ h4 best
  have first : 2 ^ r * Real.log (1 / δ) / γ ≤ 10 * T := by
    by_cases h2 : γ ≤ 1 / 2
    · have h := rate_le_arrayCost (I := I) hd h0 h2 hδ h4
      have : (arrayCost I r γ δ : ℝ) ≤ T :=
        Nat.cast_le.mpr (arrayCost_le_reads hr hd h0 h1 hδ (by linarith) best)
      linarith
    · obtain ⟨two, large⟩ := regime.resolve_left h2
      have h := rate_le_reads_of_columns two hd h0 h1 hδ h4 large best
      rw [div_le_iff₀ h0]
      nlinarith
  unfold parentRate
  linarith

/-- **The rate at a fixed confidence level**, with the constant `1 / (2 log(1/δ) + 2)`. -/
theorem fixedConfidenceRate : FixedConfidenceRate.{u, v} := by
  intro δ hδ h4
  have l : 0 < Real.log (1 / δ) := by
    have := two_log_two_le hδ h4
    linarith [Real.log_two_gt_d9]
  refine ⟨1 / (2 * Real.log (1 / δ) + 2), by positivity, ?_⟩
  intro I _ _ Y _ r γ hr hd h0 h1
  have best := recovers_leastReads (I := I) (Y := Y) hr h0 h1 hδ (by linarith)
  have tell := log_card_le_reads hr hd h0 h1 hδ h4 best
  have low := two_pow_le_reads hr hd h0 h1 hδ h4 best
  have T0 : (0 : ℝ) ≤ leastReads I Y r γ δ := Nat.cast_nonneg _
  have first : 2 ^ r * Real.log (1 / δ) / γ ≤ 2 * Real.log (1 / δ) * leastReads I Y r γ δ := by
    rw [div_le_iff₀ h0]
    nlinarith [mul_le_mul_of_nonneg_right low l.le, mul_nonneg (mul_nonneg h0.le T0) l.le]
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
  unfold parentRate
  linarith

/-! ### Grouped arrays: the lower half and the easy half -/

/-- **The lower half for grouped arrays.** The least number of reads is at least a third of
`arrayCost + r log d`. -/
theorem grouped_lower [Nontrivial Y] (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4) :
    arrayCost I r γ δ + r * Real.log (Fintype.card I) ≤ 3 * (leastReads I Y r γ δ : ℝ) := by
  have best := recovers_leastReads (I := I) (Y := Y) hr h0 h1 hδ (by linarith)
  have tell := log_card_le_reads hr hd h0 h1 hδ h4 best
  have : (arrayCost I r γ δ : ℝ) ≤ leastReads I Y r γ δ :=
    Nat.cast_le.mpr (arrayCost_le_reads hr hd h0 h1 hδ (by linarith) best)
  linarith

/-- **The easy half for grouped arrays.** If `arrayCost` is at least `1/K` of the first term of the
rate, then the search with exploration already makes at most `20 K (arrayCost + r log d)` reads. -/
theorem grouped_upper {K : ℝ} (hK : 1 ≤ K) (hr : 1 ≤ r) (hd : r ≤ Fintype.card I) (h0 : 0 < γ)
    (h1 : γ ≤ 1) (hδ : 0 < δ) (h4 : δ ≤ 1 / 4)
    (many : 2 ^ r * Real.log (1 / δ) / γ ≤ K * arrayCost I r γ δ) :
    leastReads I Y r γ δ ≤ 20 * K * (arrayCost I r γ δ + r * Real.log (Fintype.card I)) := by
  have up := leastReads_le_rate (I := I) (Y := Y) hr hd h0 h1 hδ h4
  have d1 : (1 : ℝ) ≤ Fintype.card I := by exact_mod_cast hr.trans hd
  have pos : 0 ≤ r * Real.log (Fintype.card I) :=
    mul_nonneg (Nat.cast_nonneg r) (Real.log_nonneg d1)
  unfold parentRate at up
  nlinarith

end WhichStep.Parents
