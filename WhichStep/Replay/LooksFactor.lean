module

public import WhichStep.Replay.Looks

/-! # The prices of one blame are close

`LooksEnough` pays about `log (2 / δ) / (2 * ε ^ 2)` times the least price of a mix that shows
`1 / α r` noises of every later step `r` to the history of the run. `NeededForSomeAgent` has the
factor `(1 - 2 δ) log ((1 - δ) / δ) / (21 * ε ^ 2)` and `(1 - α r) / α r` noises. For `δ = 0.05` the
first number is at most `15` times the second one if all later tokens were rare, and at most `30`
times if none had a probability above one half. `NeededIfUnknown` has the factor
`(1 - 2 δ) log ((1 - δ) / δ) / (14 * ε ^ 2)` and `1 / α r` noises, so there it is at most `10`.

* `mul_leastPrice_inv_le`: what `(1 - α r) / α r` noises cost, compared with `1 / α r` noises.
* `pricesClose`: the headline statement.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set Filter
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal Topology

universe w

variable {ι : Type w} [Fintype ι] {T : ℕ} {menu : ι → Look T} {c : ι → ℝ} {t : Fin T}
  {α : Fin T → ℝ}

/-- If no later token had a probability above `η`, the price for `(1 - α r) / α r` noises of every
later step is at least `1 - η` times the price for `1 / α r` noises. -/
theorem mul_leastPrice_inv_le (hα : ∀ r, t < r → 0 < α r) {η : ℝ} (hη : η < 1)
    (small : ∀ r, t < r → α r ≤ η) :
    ENNReal.ofReal (1 - η) *
        leastPrice c (fun w => (menu w).brings α) (fun r => if t < r then 1 / α r else 0) ≤
      leastPrice c (fun w => (menu w).brings α)
        (fun r => if t < r then (1 - α r) / α r else 0) := by
  rw [← leastPrice_mul (by linarith)]
  refine leastPrice_mono fun r => ?_
  split_ifs with h
  · rw [mul_one_div, div_le_div_iff_of_pos_right (hα r h)]
    linarith [small r h]
  · simp

/-- `log 40` is at most `34 / 27` times `log 19`. -/
theorem log_forty_le : 27 * Real.log 40 ≤ 34 * Real.log 19 := by
  have h : ((40 : ℝ) ^ 27) ≤ 19 ^ 34 := by norm_num
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow, Real.log_pow] at this

/-- Let one copy cost `X > 0`, let `δ = 0.05` and let `ε` be small. Then `log (2 / δ) / (2 * ε ^ 2)`
copies and a term of the order of the square root of their number cost at most `F` times the bound
`testingCost δ / (A * ε ^ 2) * (q * X)`, if `A * log 40 / 2 < F * testingCost δ * q`. -/
theorem eventually_le_mul {X : ℝ≥0∞} (hX : X ≠ 0) {A q F : ℝ} (hA : 0 < A) (hq : 0 < q)
    (hF : A * (Real.log 40 / 2) < F * (testingCost 0.05 * q)) (B : ℝ) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ⌈Real.log (2 / 0.05) / (2 * ε ^ 2)⌉₊ * X +
        ENNReal.ofReal (B * √⌈Real.log (2 / 0.05) / (2 * ε ^ 2)⌉₊) ≤
      ENNReal.ofReal F * (ENNReal.ofReal (testingCost 0.05 / (A * ε ^ 2)) *
        (ENNReal.ofReal q * X)) := by
  have log40 : 0 < Real.log 40 := Real.log_pos (by norm_num)
  have cost0 : 0 < testingCost 0.05 := testingCost_pos (by norm_num)
  have F0 : 0 < F := by
    by_contra h
    have : F * (testingCost 0.05 * q) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (not_lt.mp h) (mul_nonneg cost0.le hq.le)
    have := mul_pos hA (half_pos log40)
    linarith
  by_cases fin : X = ∞
  · -- no mix is enough
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have top : ENNReal.ofReal F * (ENNReal.ofReal (testingCost 0.05 / (A * ε ^ 2)) *
        (ENNReal.ofReal q * X)) = ∞ := by
      rw [fin, ENNReal.mul_top (by simpa using hq),
        ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity),
        ENNReal.mul_top (by simpa using F0)]
    rw [top]
    exact le_top
  set x := X.toReal with hx
  have x0 : 0 < x := ENNReal.toReal_pos hX fin
  have X_eq : X = ENNReal.ofReal x := (ENNReal.ofReal_toReal fin).symm
  set k := Real.log 40 / 2 with hk
  have k0 : 0 < k := by positivity
  -- both sides times `ε ^ 2` have limits
  have limit : Tendsto (fun ε : ℝ => (k + ε ^ 2) * x + |B| * (√k * ε + ε ^ 2)) (𝓝[>] 0)
      (𝓝 (k * x)) := by
    have cont : Continuous fun ε : ℝ => (k + ε ^ 2) * x + |B| * (√k * ε + ε ^ 2) := by fun_prop
    have h := (cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simpa using h
  have goal : k * x < F * (testingCost 0.05 / A) * (q * x) := by
    have h : k < F * (testingCost 0.05 * q) / A := by
      rw [lt_div_iff₀ hA]
      linarith
    calc k * x < F * (testingCost 0.05 * q) / A * x := mul_lt_mul_of_pos_right h x0
      _ = _ := by ring
  filter_upwards [limit.eventually_lt_const goal, self_mem_nhdsWithin] with ε small hε
  have hε' : 0 < ε := hε
  have sq0 : 0 < ε ^ 2 := by positivity
  have number : Real.log (2 / 0.05) / (2 * ε ^ 2) = k / ε ^ 2 := by
    rw [hk, show (2 : ℝ) / 0.05 = 40 by norm_num]
    field_simp
  rw [number]
  set N := ⌈k / ε ^ 2⌉₊ with hN
  have N_le : (N : ℝ) * ε ^ 2 ≤ k + ε ^ 2 := by
    have h := (Nat.ceil_lt_add_one (div_nonneg k0.le sq0.le)).le
    calc (N : ℝ) * ε ^ 2 ≤ (k / ε ^ 2 + 1) * ε ^ 2 := mul_le_mul_of_nonneg_right h sq0.le
      _ = _ := by field_simp
  have root : √(N : ℝ) * ε ^ 2 ≤ √k * ε + ε ^ 2 := by
    have h : √(N : ℝ) * ε ≤ √k + ε := by
      calc √(N : ℝ) * ε = √(N * ε ^ 2) := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hε'.le]
        _ ≤ √(k + ε ^ 2) := Real.sqrt_le_sqrt N_le
        _ ≤ √k + ε := by
            rw [Real.sqrt_le_iff]
            exact ⟨by positivity, by nlinarith [Real.sq_sqrt k0.le, Real.sqrt_nonneg k]⟩
    calc √(N : ℝ) * ε ^ 2 = √N * ε * ε := by ring
      _ ≤ (√k + ε) * ε := mul_le_mul_of_nonneg_right h hε'.le
      _ = _ := by ring
  have B_le : B * √(N : ℝ) * ε ^ 2 ≤ |B| * (√k * ε + ε ^ 2) := by
    calc B * √(N : ℝ) * ε ^ 2 = B * (√N * ε ^ 2) := by ring
      _ ≤ |B| * (√N * ε ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left root (abs_nonneg B)
  have real : N * x + |B| * √N ≤ F * (testingCost 0.05 / (A * ε ^ 2)) * (q * x) := by
    have B_le' : |B| * √(N : ℝ) * ε ^ 2 ≤ |B| * (√k * ε + ε ^ 2) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left root (abs_nonneg B)
    have : (N * x + |B| * √N) * ε ^ 2 ≤ F * (testingCost 0.05 / A) * (q * x) := by
      nlinarith [mul_le_mul_of_nonneg_right N_le x0.le]
    calc _ ≤ F * (testingCost 0.05 / A) * (q * x) / ε ^ 2 := (le_div_iff₀ sq0).mpr this
      _ = _ := by field_simp
  calc N * X + ENNReal.ofReal (B * √N) ≤ N * X + ENNReal.ofReal (|B| * √N) := by
        gcongr
        exact le_abs_self B
    _ = ENNReal.ofReal (N * x + |B| * √N) := by
        rw [X_eq, ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (F * (testingCost 0.05 / (A * ε ^ 2)) * (q * x)) :=
        ENNReal.ofReal_le_ofReal real
    _ = _ := by
        rw [X_eq, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul F0.le,
          ENNReal.ofReal_mul hq.le, mul_assoc]

/-- `21 * log 40 / 2` is less than `30 * 0.9 * log 19 / 2` and less than `15 * 0.9 * log 19 * 0.98`,
and `14 * log 40 / 2` is less than `10 * 0.9 * log 19`. -/
theorem factor_numbers :
    21 * (Real.log 40 / 2) < 30 * (testingCost 0.05 * (1 - 1 / 2)) ∧
      21 * (Real.log 40 / 2) < 15 * (testingCost 0.05 * (1 - 1 / 50)) ∧
      14 * (Real.log 40 / 2) < 10 * (testingCost 0.05 * 1) := by
  have h := log_forty_le
  have pos : 0 < Real.log 19 := Real.log_pos (by norm_num)
  have cost : testingCost 0.05 = 0.9 * Real.log 19 := by
    rw [testingCost]
    norm_num
  rw [cost]
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- **How far the prices are apart.** -/
theorem pricesClose : PricesClose.{w} := by
  intro ι _ T menu c hc t α hα enough needed copies
  have h0 (r : Fin T) (_ : t < r) : 0 < α r := (hα r).1
  have close {A q F : ℝ} {W : ℝ≥0∞} (hA : 0 < A) (hq : 0 < q)
      (hF : A * (Real.log 40 / 2) < F * (testingCost 0.05 * q))
      (le : ENNReal.ofReal q * enough ≤ W) (ht : ∃ r, t < r) (B : ℝ) :
      ∃ ε₀ > 0, ∀ ε ∈ Ioo (0 : ℝ) ε₀, copies ε * enough + ENNReal.ofReal (B * √(copies ε)) ≤
        ENNReal.ofReal F * (ENNReal.ofReal (testingCost 0.05 / (A * ε ^ 2)) * W) := by
    obtain ⟨r, hr⟩ := ht
    have pos : 0 < enough := leastPrice_pos hc
      (fun w r => (menu w).brings_nonneg (fun r => ⟨(hα r).1.le, (hα r).2⟩) r) (r := r) (by
        rw [ite_eq_left hr]
        exact one_div_pos.mpr (hα r).1)
    obtain ⟨ε₀, h0, h⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
      (eventually_le_mul pos.ne' hA hq hF B)
    exact ⟨ε₀, h0, fun ε hε => (h hε).trans (by gcongr)⟩
  refine ⟨leastPrice_mono fun r => ?_, fun hη small => mul_leastPrice_inv_le h0 hη small,
    fun ht B => ⟨fun small => ?_, fun small => ?_, ?_⟩⟩
  · split_ifs with h
    · exact div_le_div_of_nonneg_right (by linarith [h0 r h]) (h0 r h).le
    · exact le_rfl
  · simpa only [ENNReal.ofReal_ofNat] using close (by norm_num) (by norm_num) factor_numbers.1
      (mul_leastPrice_inv_le h0 (by norm_num) small) ht B
  · simpa only [ENNReal.ofReal_ofNat] using close (by norm_num) (by norm_num) factor_numbers.2.1
      (mul_leastPrice_inv_le h0 (by norm_num) small) ht B
  · simpa only [ENNReal.ofReal_ofNat] using close (W := enough) (by norm_num) one_pos
      factor_numbers.2.2 (by simp) ht B

end WhichStep.Replay
