module

public import WhichStep.Parents.ParentExploreRun
public import WhichStep.Parents.ParentStageTimeouts

/-! # Sixty-four switches, at most five true inputs

There are `d = 64` binary inputs and at most `r = 5` of them are parents. Each parent is pivotal on
at least half of the units, and any mistake may have probability at most `5%`. Then `p = 1/64`, and
a bisection takes at most `6` reads. The file proves all numbers of the comparison.

| procedure | attempts | reads |
|---|---|---|
| stage timeouts with a budget for six stages | `6 · 307` | 3714 |
| stage timeouts with a budget for five stages | `5 · 295` | 2980 |
| binomial tail | 584 | 1198 |
| waiting times of the stages | 390 | 810 |
| exploration with `η = 1/4` | 562 | 1359 |
-/

@[expose] public section

namespace WhichStep.Parents.Examples

open Finset Basic.Probability

universe u v w

/-! ### The waiting times of the stages -/

/-- One step of the recursion in units of `1/1024`, for one to five missing parents. -/
def budgetStep : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | (a, b, c, d, e) =>
    (1008 * a, 24 * a + 1000 * b, 28 * b + 996 * c, 30 * c + 994 * d, 31 * d + 993 * e)

/-- The recursion on integers computes the shortfall probabilities. -/
theorem shortfall_budgetStep (n : ℕ) :
    let s := budgetStep^[n] (1, 1, 1, 1, 1)
    let q := shortfall (stageChance 5 (1 / 2)) n
    q 1 * 1024 ^ n = s.1 ∧ q 2 * 1024 ^ n = s.2.1 ∧ q 3 * 1024 ^ n = s.2.2.1 ∧
      q 4 * 1024 ^ n = s.2.2.2.1 ∧ q 5 * 1024 ^ n = s.2.2.2.2 := by
  induction n with
  | zero => simp [shortfall]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    set s := budgetStep^[n] (1, 1, 1, 1, 1)
    obtain ⟨a, b, c, d, e⟩ := s
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih
    have c1 : stageChance 5 (1 / 2) 1 = 16 / 1024 := by norm_num [stageChance]
    have c2 : stageChance 5 (1 / 2) 2 = 24 / 1024 := by norm_num [stageChance]
    have c3 : stageChance 5 (1 / 2) 3 = 28 / 1024 := by norm_num [stageChance]
    have c4 : stageChance 5 (1 / 2) 4 = 30 / 1024 := by norm_num [stageChance]
    have c5 : stageChance 5 (1 / 2) 5 = 31 / 1024 := by norm_num [stageChance]
    simp only at h1 h2 h3 h4 h5
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [shortfall_step, shortfall_none, c1, budgetStep, pow_succ]
      push_cast
      rw [← h1]
      ring
    · rw [shortfall_step, c2, budgetStep, pow_succ]
      push_cast
      rw [← h1, ← h2]
      ring
    · rw [shortfall_step, c3, budgetStep, pow_succ]
      push_cast
      rw [← h2, ← h3]
      ring
    · rw [shortfall_step, c4, budgetStep, pow_succ]
      push_cast
      rw [← h3, ← h4]
      ring
    · rw [shortfall_step, c5, budgetStep, pow_succ]
      push_cast
      rw [← h4, ← h5]
      ring

/-- Comparing a shortfall probability with a fraction is a statement about integers. -/
theorem shortfall_le_iff (n a b : ℕ) (hb : 0 < b) :
    shortfall (stageChance 5 (1 / 2)) n 5 ≤ a / b ↔
      (budgetStep^[n] (1, 1, 1, 1, 1)).2.2.2.2 * b ≤ a * 1024 ^ n := by
  have h : shortfall (stageChance 5 (1 / 2)) n 5 * 1024 ^ n =
      ((budgetStep^[n] (1, 1, 1, 1, 1)).2.2.2.2 : ℕ) := (shortfall_budgetStep n).2.2.2.2
  have pos : (0 : ℝ) < 1024 ^ n := by positivity
  rw [le_div_iff₀ (by exact_mod_cast hb), ← mul_le_mul_iff_left₀ pos, ← Nat.cast_le (α := ℝ),
    Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← h]
  constructor <;> intro this <;> linarith

/-- **The mass after 390 attempts.** Start with mass one at five missing parents. In every attempt
move the fraction `stageChance 5 (1/2) k` of the mass at `k` to `k - 1`, for all `k` at once. After
390 attempts the mass above zero is `0.0499583042` to ten decimal places. -/
theorem mass_390 :
    |∑ k ∈ Icc 1 5, openStages (stageChance 5 (1 / 2)) 5 390 k - 0.0499583042| < 5 / 10 ^ 11 := by
  rw [sum_openStages]
  have up := (shortfall_le_iff 390 4995830424 (10 ^ 11) (by norm_num)).mpr (by decide +kernel)
  have low := mt (shortfall_le_iff 390 4995830416 (10 ^ 11) (by norm_num)).mp (by decide +kernel)
  rw [not_le] at low
  push_cast at up low
  rw [abs_lt]
  constructor <;> linarith

theorem shortfall_390 : shortfall (stageChance 5 (1 / 2)) 390 5 ≤ 1 / 20 := by
  have h := (shortfall_le_iff 390 1 20 (by norm_num)).mpr (by decide +kernel)
  exact_mod_cast h

theorem shortfall_389 : 1 / 20 < shortfall (stageChance 5 (1 / 2)) 389 5 := by
  have h := mt (shortfall_le_iff 389 1 20 (by norm_num)).mp (by decide +kernel)
  rw [not_le] at h
  exact_mod_cast h

/-- **390 is the smallest attempt limit** for which the sum of the five waiting times is larger with
probability at most `5%`. -/
theorem isLeast_waiting {chance : Fin 5 → unitInterval}
    (same : ∀ k : Fin 5, (chance k : ℝ) = 2 * (1 / 2 / 2 ^ 5) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) :
    IsLeast {n | waitingTail chance n ≤ 1 / 20} 390 := by
  have eq := waitingTail_eq (r := 5) (γ := 1 / 2) (by norm_num) same
  refine ⟨(eq 390).trans_le shortfall_390, fun n hn => ?_⟩
  by_contra less
  have anti := shortfall_antitone (p := stageChance 5 (1 / 2)) (r := 5)
    (fun j _ _ => stageChance_nonneg (by norm_num) 5 j)
    (fun j _ h => stageChance_le_one (by norm_num) (by norm_num) h) (le_refl 5)
    (show n ≤ 389 by omega)
  exact (shortfall_389.trans_le (anti.trans ((eq n).symm.trans_le hn))).false

/-- **390 is exact for the basic search.** It is the smallest number of attempts after which the
search has missed a parent with probability at most `5%` on every admissible population with binary
answers. -/
theorem isLeast_miss {I : Type u} [Fintype I] [DecidableEq I] (size : Fintype.card I = 64) :
    IsLeast {n | ∀ (U : Type) [Fintype U] (F : U → (I → Bool) → Bool) (w : U → ℝ) (S : Finset I),
      IsProbVec w → ParentSignal F w S (1 / 2) → #S ≤ 5 →
        miss (pairedPolicy 6) F w S n ∅ ≤ 1 / 20} 390 := by
  obtain ⟨chance, same⟩ := exists_chance (γ := 1 / 2) (by norm_num) (by norm_num) 5
  have least := isLeast_waiting same
  have worst (n : ℕ) := isGreatest_miss (I := I) (b := 6) (r := 5) (γ := 1 / 2)
    (by rw [size]; norm_num)
    (by rw [size]; norm_num) (by norm_num) (by norm_num) same n
  constructor
  · intro U _ F w S law signal small
    exact ((worst 390).2 ⟨U, _, F, w, S, law, signal, small, rfl⟩).trans least.1
  · intro n hn
    obtain ⟨U, _, F, w, S, law, signal, small, eq⟩ := (worst n).1
    exact least.2 (eq.symm.trans_le (hn U F w S law signal small))

/-! ### The binomial tail -/

/-- The integers behind the binomial tail with success probability `1/64`. -/
theorem binomial_le_iff (n : ℕ) (hn : 5 ≤ n) :
    ∑ j ∈ range 5, binomialMass n j (1 / 64) ≤ 1 / 20 ↔
      (∑ j ∈ range 5, n.choose j * 63 ^ (n - j)) * 20 ≤ 64 ^ n := by
  have each (j : ℕ) (hj : j ∈ range 5) :
      binomialMass n j (1 / 64) = ((n.choose j * 63 ^ (n - j) : ℕ) : ℝ) / 64 ^ n := by
    have le : j ≤ n := (mem_range.mp hj).le.trans hn
    rw [binomialMass_eq]
    push_cast
    rw [show (1 : ℝ) - 1 / 64 = 63 / 64 by norm_num, div_pow, div_pow, one_pow,
      ← Nat.add_sub_cancel' le, Nat.add_sub_cancel_left, pow_add]
    field_simp
  rw [sum_congr rfl each, ← sum_div, div_le_div_iff₀ (by positivity) (by norm_num), one_mul,
    ← Nat.cast_sum]
  exact_mod_cast Iff.rfl

theorem binomial_584 : ∑ j ∈ range 5, binomialMass 584 j (1 / 64) ≤ 1 / 20 :=
  (binomial_le_iff 584 (by norm_num)).mpr (by decide +kernel)

/-! ### Logarithms -/

private theorem lt_log {x : ℝ} (a b : ℕ) (hb : b ≠ 0) (hx : 0 < x)
    (h : (2.7182818286 : ℝ) ^ a < x ^ b) : (a / b : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt hx]
  refine lt_of_pow_lt_pow_left₀ b hx.le ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb), ← mul_one (a : ℝ),
    Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le a).trans_lt h

private theorem log_le {x : ℝ} (a b : ℕ) (hb : b ≠ 0) (hx : 0 < x)
    (h : x ^ b ≤ (2.7182818283 : ℝ) ^ a) : Real.log x ≤ (a / b : ℝ) := by
  rw [Real.log_le_iff_le_exp hx]
  refine le_of_pow_le_pow_left₀ hb (Real.exp_pos _).le ?_
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hb), ← mul_one (a : ℝ),
    Real.exp_nat_mul]
  exact h.trans (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le a)

/-- Attempts in a row for six timeouts. -/
theorem timeout_six : ⌈2 ^ 5 / (1 / 2) * Real.log ((6 : ℕ) / (1 / 20))⌉₊ = 307 := by
  have low := lt_log (x := 120) 67 14 (by norm_num) (by norm_num) (by norm_num)
  have up := log_le (x := 120) 91 19 (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.ceil_eq_iff (by norm_num), show ((6 : ℕ) : ℝ) / (1 / 20) = 120 by norm_num]
  norm_num at low up ⊢
  constructor <;> linarith

/-- Attempts in a row for five timeouts. -/
theorem timeout_five : ⌈2 ^ 5 / (1 / 2) * Real.log ((5 : ℕ) / (1 / 20))⌉₊ = 295 := by
  have low := lt_log (x := 100) 23 5 (by norm_num) (by norm_num) (by norm_num)
  have up := log_le (x := 100) 106 23 (by norm_num) (by norm_num) (by norm_num)
  rw [Nat.ceil_eq_iff (by norm_num), show ((5 : ℕ) : ℝ) / (1 / 20) = 100 by norm_num]
  norm_num at low up ⊢
  constructor <;> linarith

/-- The smaller number of attempts in `ExplorationCost`. -/
theorem attempts_540 : attempts 5 (1 / 4) (1 / 2) (1 / 20) = 540 := by
  have low := lt_log (x := 40) 59 16 (by norm_num) (by norm_num) (by norm_num)
  have up := log_le (x := 40) 107 29 (by norm_num) (by norm_num) (by norm_num)
  rw [attempts, Nat.ceil_eq_iff (by norm_num), show (2 : ℝ) / (1 / 20) = 40 by norm_num]
  norm_num at low up ⊢
  constructor <;> linarith

theorem probes_41 : probes 5 (1 / 4) = 41 := by
  have low := lt_log (x := 20) 53 18 (by norm_num) (by norm_num) (by norm_num)
  have up := log_le (x := 20) 3 1 (by norm_num) (by norm_num) (by norm_num)
  have e1 := Real.exp_one_gt_d9
  have e2 := Real.exp_one_lt_d9
  rw [probes, ite_eq_right (by norm_num), Nat.ceil_eq_iff (by norm_num),
    show ((5 : ℕ) : ℝ) / (1 / 4) = 20 by norm_num]
  norm_num at low up e1 e2 ⊢
  constructor <;> nlinarith

/-! ### The reads -/

section Reads

variable (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v)

/-- **Stage timeouts** with the budget for six stages. -/
theorem reads_timeouts_six (size : Fintype.card I = 64) :
    Recovers I Y 5 (1 / 2) (1 / 20) 3714 := by
  classical
  have h := timeoutCost (I := I) (Y := Y) (r := 5) (b := 6) (γ := 1 / 2) (δ := 1 / 20) (s := 6)
    (by rw [size]; norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rwa [timeout_six] at h

/-- **Stage timeouts** with the budget for five stages. -/
theorem reads_timeouts_five (size : Fintype.card I = 64) :
    Recovers I Y 5 (1 / 2) (1 / 20) 2980 := by
  classical
  have h := timeoutCost (I := I) (Y := Y) (r := 5) (b := 6) (γ := 1 / 2) (δ := 1 / 20) (s := 5)
    (by rw [size]; norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
  rwa [timeout_five] at h

/-- **810 reads suffice** to find every parent among 64 inputs, if at most five are parents, each is
pivotal on at least half of the units and any mistake may have probability `5%`. -/
theorem reads_waiting (size : Fintype.card I = 64) : Recovers I Y 5 (1 / 2) (1 / 20) 810 := by
  obtain ⟨chance, same⟩ := exists_chance (γ := 1 / 2) (by norm_num) (by norm_num) 5
  exact waitingCost I Y 6 5 390 (1 / 2) (1 / 20) chance (by rw [size]; norm_num) (by norm_num)
    (by norm_num) same (isLeast_waiting same).1

/-- The binomial tail leads to 1198 reads. -/
theorem reads_binomial (size : Fintype.card I = 64) : Recovers I Y 5 (1 / 2) (1 / 20) 1198 := by
  obtain ⟨chance, same⟩ := exists_chance (γ := 1 / 2) (by norm_num) (by norm_num) 5
  refine waitingCost I Y 6 5 584 (1 / 2) (1 / 20) chance (by rw [size]; norm_num) (by norm_num)
    (by norm_num) same ((waitingTail_le_binomial (by norm_num) (by norm_num) same 584).trans ?_)
  rw [show (1 : ℝ) / 2 / 2 ^ 5 = 1 / 64 by norm_num]
  exact binomial_584

/-- **Exploration** with `η = 1/4` takes at most 1315 reads, and so also at most
`2 · 562 + 5 · (41 + 6) = 1359`. -/
theorem reads_exploration (size : Fintype.card I = 64) :
    Recovers I Y 5 (1 / 2) (1 / 20) 1315 ∧ Recovers I Y 5 (1 / 2) (1 / 20) 1359 := by
  have h := explorationCost I Y 6 5 (1 / 4) (1 / 2) (1 / 20) (by rw [size]; norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [attempts_540, probes_41] at h
  exact ⟨h, h.mono le_rfl (by norm_num)⟩

end Reads

end WhichStep.Parents.Examples
