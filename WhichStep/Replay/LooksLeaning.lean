module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.LooksTwoPart

/-! # Samplers that differ only in how far a coin leans

Every noise has a fair coin. On one side of the coin the answers to the unrecorded histories move in
a chosen direction `ψ`, and on the other side they move in the opposite direction. In a second
sampler the coin is also related to the answer to the history of the run at step `r`: on the good
side this answer is the token of the run a little more often, on the bad side a little less often.
The number `lam r` says by how much. The answers to unrecorded histories have the same law in both
samplers. But if a noise fits, its coin leans to the good side, so the replays move in the
direction `ψ`.

* `blame_leanLaw`: the blame is the expected outcome of plain reruns of an agent whose rows are
  moved by `lam r` in the direction `ψ` (`leanRows`).
* `sum_mul_log_le`, `sum_mul_neg_log_le`, `tells_lean`: one trial of step `r` tells at most
  `0.61 * lam r ^ 2 * α r / (1 - α r)`.
* `ofReal_testingCost_le_lean`: what a method pays that is right with and without the leaning.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Choice (abs_boolSign boolSign boolSign_false boolSign_sq boolSign_true)
open Basic.Probability (IsProbVec IsRowStochastic toMeasure toMeasure_apply_singleton
  toMeasure_real_singleton)
open Basic.Sampling (sharedNoiseTable)
open Basic.Sequence (TokenKernel before)
open Basic.Testing
open scoped ENNReal

universe u w z

/-! ### What one trial tells -/

/-- A quadratic lower bound for the logarithm near `1`. -/
theorem sub_sq_le_log {x : ℝ} (hx : |x| ≤ 1 / 4) : x - 61 / 100 * x ^ 2 ≤ Real.log (1 + x) := by
  have series := Real.abs_log_sub_add_sum_range_le (x := -x) (by rw [abs_neg]; linarith) 5
  rw [abs_neg, sub_neg_eq_add] at series
  have low := (abs_le.mp series).1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at low
  norm_num at low
  have even : |x| ^ 6 = x ^ 6 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  have tail : |x| ^ 6 / (1 - |x|) ≤ 4 / 3 * x ^ 6 := by
    rw [div_le_iff₀ (by linarith), even]
    nlinarith [show 0 ≤ x ^ 6 by positivity]
  obtain ⟨h1, h2⟩ := abs_le.mp hx
  have p2 : x ^ 2 ≤ 1 / 16 := by nlinarith
  have p3 : -(1 / 64) ≤ x ^ 3 := by nlinarith [sq_nonneg x]
  have p4 : x ^ 4 ≤ 1 / 256 := by nlinarith [sq_nonneg x, sq_nonneg (x ^ 2)]
  have inner : 0 ≤ 11 / 100 + x / 3 - x ^ 2 / 4 + x ^ 3 / 5 - 4 / 3 * x ^ 4 := by linarith
  have product := mul_nonneg (sq_nonneg x) inner
  have expand : x ^ 2 * (11 / 100 + x / 3 - x ^ 2 / 4 + x ^ 3 / 5 - 4 / 3 * x ^ 4) =
      11 / 100 * x ^ 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5 - 4 / 3 * x ^ 6 := by ring
  rw [expand] at product
  linarith

section Finite

variable {V : Type*} [Fintype V] {p x : V → ℝ}

/-- **What one answer tells.** Change the probabilities `p b` to `p b * (1 + x b)`, where the
numbers `x b > -1` have mean zero. The mean of `-log (1 + x b)` is the relative entropy of the first
law with respect to the second one. This is its dual form, with a function `Z ≥ 1`. -/
theorem sum_mul_log_le (hp : IsProbVec p) (pos : ∀ b, 0 < 1 + x b) (zero : ∑ b, p b * x b = 0)
    {Z : V → ℝ} (hZ : ∀ b, 1 ≤ Z b) :
    ∑ b, p b * Real.log (Z b) ≤
      ∑ b, p b * -Real.log (1 + x b) + Real.log (∑ b, p b * (1 + x b) * Z b) := by
  set A := ∑ b, p b * (1 + x b) * Z b with hA
  have big : 1 ≤ A := by
    calc (1 : ℝ) = ∑ b, p b * (1 + x b) := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, zero, hp.sum_eq_one, add_zero]
      _ ≤ A := Finset.sum_le_sum fun b _ =>
          le_mul_of_one_le_right (mul_nonneg (hp.nonneg b) (pos b).le) (hZ b)
  have hA0 : 0 < A := by linarith
  have term (b : V) : p b * Real.log (Z b) ≤ p b * (1 + x b) * Z b / A +
      (p b * (Real.log A - 1) + p b * -Real.log (1 + x b)) := by
    have hZb : 0 < Z b := by linarith [hZ b]
    have tangent := Real.log_le_sub_one_of_pos (div_pos (mul_pos (pos b) hZb) hA0)
    rw [Real.log_div (mul_pos (pos b) hZb).ne' hA0.ne',
      Real.log_mul (pos b).ne' hZb.ne'] at tangent
    have h : Real.log (Z b) ≤ (1 + x b) * Z b / A + (Real.log A - 1 + -Real.log (1 + x b)) := by
      linarith
    calc _ ≤ p b * ((1 + x b) * Z b / A + (Real.log A - 1 + -Real.log (1 + x b))) :=
          mul_le_mul_of_nonneg_left h (hp.nonneg b)
      _ = _ := by ring
  calc _ ≤ ∑ b, (p b * (1 + x b) * Z b / A +
          (p b * (Real.log A - 1) + p b * -Real.log (1 + x b))) :=
        Finset.sum_le_sum fun b _ => term b
    _ = A / A + ((∑ b, p b) * (Real.log A - 1) + ∑ b, p b * -Real.log (1 + x b)) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
    _ = _ := by
        rw [div_self hA0.ne', hp.sum_eq_one]
        ring

/-- For small `x b` of mean zero the relative entropy is at most `0.61` times the mean of
`x b ^ 2`. -/
theorem sum_mul_neg_log_le (hp : IsProbVec p) (hx : ∀ b, |x b| ≤ 1 / 4)
    (zero : ∑ b, p b * x b = 0) :
    ∑ b, p b * -Real.log (1 + x b) ≤ 61 / 100 * ∑ b, p b * x b ^ 2 := by
  calc ∑ b, p b * -Real.log (1 + x b) ≤ ∑ b, (61 / 100 * (p b * x b ^ 2) - p b * x b) :=
        Finset.sum_le_sum fun b _ => by
          have := mul_le_mul_of_nonneg_left (sub_sq_le_log (hx b)) (hp.nonneg b)
          linarith
    _ = _ := by rw [Finset.sum_sub_distrib, zero, sub_zero, ← Finset.mul_sum]

/-- `sum_mul_log_le` for measures on a finite set, with a bound `B` for the relative entropy. -/
theorem lintegral_elog_toMeasure_le [MeasurableSpace V] [MeasurableSingletonClass V] {q : V → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (eq : ∀ b, q b = p b * (1 + x b))
    (pos : ∀ b, 0 < 1 + x b) (zero : ∑ b, p b * x b = 0) {B : ℝ}
    (tell : ∑ b, p b * -Real.log (1 + x b) ≤ B) {Z : V → ℝ≥0∞} (hZ : ∀ b, 1 ≤ Z b)
    (fin : ∀ b, Z b ≠ ∞) :
    ∫⁻ b, elog (Z b) ∂toMeasure p hp ≤ ENNReal.ofReal B + elog (∫⁻ b, Z b ∂toMeasure q hq) := by
  have low (b : V) : 1 ≤ (Z b).toReal := by simpa using ENNReal.toReal_mono (fin b) (hZ b)
  have left : ∫⁻ b, elog (Z b) ∂toMeasure p hp =
      ENNReal.ofReal (∑ b, p b * Real.log (Z b).toReal) := by
    rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (hp.nonneg b) (Real.log_nonneg (low b))]
    exact Finset.sum_congr rfl fun b _ => by
      rw [toMeasure_apply_singleton, elog, ENNReal.ofReal_mul (hp.nonneg b), mul_comm]
  have right : ∫⁻ b, Z b ∂toMeasure q hq =
      ENNReal.ofReal (∑ b, p b * (1 + x b) * (Z b).toReal) := by
    have nonneg (b : V) : 0 ≤ p b * (1 + x b) := (eq b) ▸ hq.nonneg b
    rw [lintegral_fintype, ENNReal.ofReal_sum_of_nonneg fun b _ =>
      mul_nonneg (nonneg b) ENNReal.toReal_nonneg]
    exact Finset.sum_congr rfl fun b _ => by
      rw [toMeasure_apply_singleton, eq, ENNReal.ofReal_mul (nonneg b),
        ENNReal.ofReal_toReal (fin b), mul_comm]
  have total : 0 ≤ ∑ b, p b * (1 + x b) * (Z b).toReal :=
    Finset.sum_nonneg fun b _ => mul_nonneg ((eq b) ▸ hq.nonneg b) ENNReal.toReal_nonneg
  rw [left, right, elog, ENNReal.toReal_ofReal total]
  exact (ENNReal.ofReal_le_ofReal ((sum_mul_log_le hp pos zero low).trans
    (add_le_add_left tell _))).trans ENNReal.ofReal_add_le

end Finite

/-! ### The laws of the two parts -/

section Leaning

variable {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
  {ψ : List V → V → ℝ} {lam : ℕ → ℝ}

/-- A direction in which the rows of the agent can move: numbers `ψ h b` of size at most `1` whose
mean is zero in every row. -/
structure IsDirection (K : TokenKernel V) (ψ : List V → V → ℝ) : Prop where
  abs_le : ∀ h b, |ψ h b| ≤ 1
  mean : ∀ h, ∑ b, K h b * ψ h b = 0

/-- The coin may lean by `lam r` at step `r`. If step `r` was certain of its token, it cannot lean
there. -/
structure IsLean (K : TokenKernel V) (s : Fin T → V) (lam : ℕ → ℝ) : Prop where
  nonneg : ∀ r : Fin T, 0 ≤ lam r
  small : ∀ r : Fin T, lam r ≤ 1 / 4
  small' : ∀ r : Fin T, lam r * taken K s r ≤ (1 - taken K s r) / 4

/-- The rows of the agent, moved by `lam r` in the direction `ψ` at the histories of length `r`. -/
def leanRows (K : TokenKernel V) (ψ : List V → V → ℝ) (lam : ℕ → ℝ) : TokenKernel V :=
  fun h b => K h b * (1 + lam h.length * ψ h b)

omit [Fintype V] [DecidableEq V] in
theorem leanRows_zero : leanRows K ψ 0 = K := by
  funext h b
  simp [leanRows]

/-- The law of the answer to the history `h` on the side `y` of the coin. -/
def knownRow (K : TokenKernel V) (ψ : List V → V → ℝ) (y : Bool) (h : List V) (b : V) : ℝ :=
  K h b * (1 + boolSign y * ψ h b)

/-- By how much the answer `b` to the history of the run gains on the good side. If the token of the
run gains `1`, every other token loses `α / (1 - α)`, so that nothing is gained on average. -/
noncomputable def favour (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (b : V) : ℝ :=
  if b = s r then 1 else -(taken K s r / (1 - taken K s r))

/-- The law of the answer to the history of the run at step `r` on the side `y` of the coin. -/
noncomputable def hiddenRow (K : TokenKernel V) (s : Fin T → V) (lam : ℕ → ℝ) (r : Fin T) (y : Bool)
    (b : V) : ℝ :=
  K (before [] s r) b * (1 + boolSign y * lam r * favour K s r b)

omit [DecidableEq V] in
theorem isProbVec_knownRow (hK : IsRowStochastic K) (hψ : IsDirection K ψ) (y : Bool)
    (h : List V) : IsProbVec (knownRow K ψ y h) := by
  constructor
  · intro b
    refine mul_nonneg ((hK h).nonneg b) ?_
    have : |boolSign y * ψ h b| ≤ 1 := by
      rw [abs_mul, abs_boolSign, one_mul]
      exact hψ.abs_le h b
    linarith [(abs_le.mp this).1]
  · have : ∑ b, knownRow K ψ y h b = ∑ b, K h b + boolSign y * ∑ b, K h b * ψ h b := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun b _ => by rw [knownRow]; ring
    rw [this, (hK h).sum_eq_one, hψ.mean, mul_zero, add_zero]

omit [DecidableEq V] in
theorem taken_nonneg (hK : IsRowStochastic K) (s : Fin T → V) (r : Fin T) : 0 ≤ taken K s r := by
  rw [taken_fin]
  exact (hK _).nonneg _

omit [DecidableEq V] in
theorem isLean_zero (hK : IsRowStochastic K) (s : Fin T → V) : IsLean K s 0 :=
  ⟨fun _ => le_rfl, fun _ => by norm_num, fun r => by
    have := taken_le_one hK s r
    simp only [Pi.zero_apply, zero_mul]
    linarith⟩

variable (lean : IsLean K s lam)

include lean

omit [Fintype V] [DecidableEq V] in
/-- A certain step cannot lean. -/
theorem IsLean.eq_zero {r : Fin T} (h : taken K s r = 1) : lam r = 0 :=
  le_antisymm (by have := lean.small' r; rw [h] at this; linarith) (lean.nonneg r)

/-- No answer changes its probability by more than a quarter of it. -/
theorem IsLean.abs_le (hK : IsRowStochastic K) (r : Fin T) (y : Bool) (b : V) :
    |boolSign y * lam r * favour K s r b| ≤ 1 / 4 := by
  rw [abs_mul, abs_mul, abs_boolSign, one_mul, abs_of_nonneg (lean.nonneg r)]
  unfold favour
  split_ifs
  · rw [abs_one, mul_one]
    exact lean.small r
  · have h0 := taken_nonneg hK s r
    rcases (taken_le_one hK s r).eq_or_lt with h1 | h1
    · rw [lean.eq_zero h1]
      norm_num
    · have h2 : 0 < 1 - taken K s r := by linarith
      rw [abs_neg, abs_of_nonneg (div_nonneg h0 h2.le), ← mul_div_assoc, div_le_iff₀ h2]
      linarith [lean.small' r]

/-- On average nothing is gained. -/
theorem IsLean.mean (hK : IsRowStochastic K) (r : Fin T) (y : Bool) :
    ∑ b, K (before [] s r) b * (boolSign y * lam r * favour K s r b) = 0 := by
  rcases (taken_le_one hK s r).eq_or_lt with h1 | h1
  · simp [lean.eq_zero h1]
  · have h2 : 1 - taken K s r ≠ 0 := by linarith
    have total := (hK (before [] s r)).sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s r)), ← taken_fin K s r] at total
    have rest : ∑ b ∈ Finset.univ.erase (s r),
        K (before [] s r) b * (boolSign y * lam r * favour K s r b) =
          (1 - taken K s r) * (boolSign y * lam r * -(taken K s r / (1 - taken K s r))) := by
      refine Eq.trans ?_ (congrArg (· * _) (eq_sub_iff_add_eq'.mpr total))
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb => by
        rw [favour, ite_eq_right (Finset.ne_of_mem_erase hb)]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s r)), rest, favour, ite_eq_left rfl,
      ← taken_fin K s r]
    field_simp
    ring

/-- The mean square of the gain. -/
theorem IsLean.mean_sq (hK : IsRowStochastic K) (r : Fin T) (y : Bool) :
    ∑ b, K (before [] s r) b * (boolSign y * lam r * favour K s r b) ^ 2 =
      lam r ^ 2 * (taken K s r / (1 - taken K s r)) := by
  have sq : (boolSign y : ℝ) ^ 2 = 1 := boolSign_sq y
  rcases (taken_le_one hK s r).eq_or_lt with h1 | h1
  · simp [lean.eq_zero h1]
  · have h2 : 1 - taken K s r ≠ 0 := by linarith
    have total := (hK (before [] s r)).sum_eq_one
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s r)), ← taken_fin K s r] at total
    have rest : ∑ b ∈ Finset.univ.erase (s r),
        K (before [] s r) b * (boolSign y * lam r * favour K s r b) ^ 2 =
          (1 - taken K s r) * (lam r ^ 2 * (taken K s r / (1 - taken K s r)) ^ 2) := by
      refine Eq.trans ?_ (congrArg (· * _) (eq_sub_iff_add_eq'.mpr total))
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun b hb => by
        rw [favour, ite_eq_right (Finset.ne_of_mem_erase hb), mul_pow, mul_pow, sq, neg_sq, one_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (s r)), rest, favour, ite_eq_left rfl,
      ← taken_fin K s r, mul_one, mul_pow, sq]
    field_simp
    ring

theorem isProbVec_hiddenRow (hK : IsRowStochastic K) (r : Fin T) (y : Bool) :
    IsProbVec (hiddenRow K s lam r y) := by
  constructor
  · intro b
    exact mul_nonneg ((hK _).nonneg b) (by linarith [(abs_le.mp (lean.abs_le hK r y b)).1])
  · simp only [hiddenRow, mul_add, mul_one, Finset.sum_add_distrib]
    rw [(hK _).sum_eq_one, lean.mean hK r y, add_zero]

end Leaning

/-! ### The sampler -/

section Sampler

variable {V : Type u} [Fintype V] [DecidableEq V] [MeasurableSpace V] [DiscreteMeasurableSpace V]
  {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {ψ : List V → V → ℝ} {lam : ℕ → ℝ}

/-- The law of the noise if the coin leans by `lam`. The sampler is `twoPart s` for every `lam`. -/
noncomputable def leanLaw (hK : IsRowStochastic K) (hψ : IsDirection K ψ) (lean : IsLean K s lam) :
    Measure (KnownPart V × HiddenPart V T) :=
  (knownLaw fun y h => toMeasure (knownRow K ψ y h) (isProbVec_knownRow hK hψ y h)).prod
    (hiddenLaw fun r y => toMeasure (hiddenRow K s lam r y) (isProbVec_hiddenRow lean hK r y))

variable (hK : IsRowStochastic K) (hψ : IsDirection K ψ) (lean : IsLean K s lam)

instance : IsProbabilityMeasure (leanLaw hK hψ lean) := by
  unfold leanLaw
  infer_instance

/-- For every `lam` it is a sampler for the agent. -/
theorem isSampler_leanLaw : IsSampler K T (leanLaw hK hψ lean) (twoPart s) := by
  refine ⟨measurableFibres_twoPart, fun h _ b => ?_⟩
  by_cases run : ∃ r : Fin T, h = before [] s r
  · obtain ⟨r, rfl⟩ := run
    rw [leanLaw, twoPart_real_run]
    simp only [toMeasure_real_singleton, Fintype.sum_bool, hiddenRow, boolSign_true,
      boolSign_false]
    ring
  · push Not at run
    rw [leanLaw, twoPart_real_of_ne run]
    simp only [toMeasure_real_singleton, Fintype.sum_bool, knownRow, boolSign_true,
      boolSign_false]
    ring

/-- **The rows after the change.** Given that a noise of step `r` fits, its answer to a history that
the run does not have moves by `lam r` in the direction `ψ`. -/
theorem posteriorKernel_leanLaw (pos : ∀ r, 0 < K (before [] s r) (s r)) {h : List V}
    (hh : h.length < T) (run : ¬ h <+: List.ofFn s) :
    posteriorKernel (leanLaw hK hψ lean) (twoPart s) s (twoPart s) h = leanRows K ψ lam h := by
  have out (r : Fin T) : h ≠ before [] s r := by
    rintro rfl
    exact run (by simpa [before] using List.take_prefix r.1 (List.ofFn s))
  funext b
  rw [posteriorKernel_eq_div (isSampler_leanLaw hK hψ lean) s _ hh, sharedNoiseTable, leanLaw,
    twoPart_joint _ out]
  simp only [toMeasure_real_singleton, Fintype.sum_bool, knownRow, hiddenRow, boolSign_true,
    boolSign_false, favour, leanRows, ite_true]
  have := (pos ⟨h.length, hh⟩).ne'
  field_simp
  ring

/-- **The blame if the coin leans.** -/
theorem blame_leanLaw (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {t : Fin T} {a : V}
    (ha : a ≠ s t) : blame (leanLaw hK hψ lean) (twoPart s) g s t a =
      value (leanRows K ψ lam) g (T - (t + 1)) (before [] s t ++ [a]) :=
  blame_eq_value_of_rows (isSampler_leanLaw hK hψ lean) pos
    (fun _ hh run => posteriorKernel_leanLaw hK hψ lean pos hh run) g ha

/-- Without leaning the blame is the expected outcome of plain reruns. -/
theorem blame_leanLaw_zero (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {t : Fin T}
    {a : V} (ha : a ≠ s t) :
    blame (leanLaw hK hψ (isLean_zero hK s)) (twoPart s) g s t a = rerunBlame K g s t a := by
  rw [blame_leanLaw hK hψ _ pos g ha, leanRows_zero]
  rfl

/-- **What one trial tells about the leaning.** -/
theorem tells_lean (r : Fin T) (y : Bool) {Z : V → ℝ≥0∞} (one : ∀ b, 1 ≤ Z b)
    (fin : ∀ b, Z b ≠ ∞) :
    ∫⁻ b, elog (Z b) ∂toMeasure (hiddenRow K s 0 r y)
        (isProbVec_hiddenRow (isLean_zero hK s) hK r y) ≤
      ENNReal.ofReal (61 / 100 * (lam r ^ 2 * (taken K s r / (1 - taken K s r)))) +
        elog (∫⁻ b, Z b ∂toMeasure (hiddenRow K s lam r y) (isProbVec_hiddenRow lean hK r y)) := by
  have plain (b : V) : hiddenRow K s 0 r y b = K (before [] s r) b := by simp [hiddenRow]
  rw [← lean.mean_sq hK r y]
  have zero : ∑ b, hiddenRow K s 0 r y b * (boolSign y * lam r * favour K s r b) = 0 := by
    simp only [plain]
    exact lean.mean hK r y
  have law := isProbVec_hiddenRow (isLean_zero hK s) hK r y
  have tell := sum_mul_neg_log_le law (lean.abs_le hK r y) zero
  simp only [plain] at tell
  exact lintegral_elog_toMeasure_le law (isProbVec_hiddenRow lean hK r y)
    (fun b => by rw [plain, hiddenRow])
    (fun b => by linarith [(abs_le.mp (lean.abs_le hK r y b)).1]) zero
    (by simpa only [plain] using tell) one fin

variable {ι : Type w} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {menu : ι → Look T}

/-- **What a method pays that is right with and without the leaning.** The method may toss coins and
choose each look by what it has seen, it may pass over noises, and it knows the answers of all
noises to all unrecorded histories in advance. -/
theorem ofReal_testingCost_le_lean {b b' ε δ : ℝ} (far : 2 * ε < |b - b'|)
    (hδ : δ ∈ Ioo (0 : ℝ) (1 / 2)) {C : Type z} [MeasurableSpace C] {κ : Measure C}
    [IsProbabilityMeasure κ] {M : C → OffRecord s → LookMethod V T ι}
    (hM : ∀ x past, Measurable fun o => M x o past)
    (good : IsRight menu (twoPart s) s (leanLaw hK hψ (isLean_zero hK s)) κ M b ε δ)
    (good' : IsRight menu (twoPart s) s (leanLaw hK hψ lean) κ M b' ε δ) :
    ENNReal.ofReal (testingCost δ) ≤
      ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal (∑ r : Fin T, 61 / 100 *
          (lam r ^ 2 * (taken K s r / (1 - taken K s r))) *
            (menu w).brings (fun r => taken K s r) r) *
        asked (carryOut menu (twoPart s) s) (M x (offRecord (twoPart s) s ω)) (.inl w) ω
          ∂supply (leanLaw hK hψ (isLean_zero hK s)) T ∂κ := by
  have hα (r : Fin T) : taken K s r ∈ Icc (0 : ℝ) 1 := ⟨taken_nonneg hK s r, taken_le_one hK s r⟩
  have cost (r : Fin T) : 0 ≤ 61 / 100 * (lam r ^ 2 * (taken K s r / (1 - taken K s r))) :=
    mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg _)
      (div_nonneg (hα r).1 (sub_nonneg.mpr (hα r).2)))
  refine (ofReal_testingCost_le_twoPart
    (D := fun r => ENNReal.ofReal (61 / 100 * (lam r ^ 2 * (taken K s r / (1 - taken K s r)))))
    hα (fun r y => ?_) (fun r y Z one bound => ?_) far hδ hM
    good good').trans (le_of_eq ?_)
  · rw [toMeasure_apply_singleton, hiddenRow, taken_fin]
    simp
  · obtain ⟨B, hB, le⟩ := bound
    exact tells_lean hK lean r y one fun b => ((le b).trans_lt hB.lt_top).ne
  · refine lintegral_congr fun x => lintegral_congr fun ω => Finset.sum_congr rfl fun w _ => ?_
    congr 1
    rw [ENNReal.ofReal_sum_of_nonneg fun r _ => mul_nonneg (cost r) ((menu w).brings_nonneg hα r)]
    exact Finset.sum_congr rfl fun r _ => (ENNReal.ofReal_mul (cost r)).symm

end Sampler

end WhichStep.Replay
