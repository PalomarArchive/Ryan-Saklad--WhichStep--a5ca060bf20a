module

public import WhichStep.Replay.LooksLeaning
public import WhichStep.Replay.LooksMethod

/-! # The price of a blame if the agent is not known after the change

This file proves `NeededIfUnknown`. The tokens of the run are `false`, and the first one is changed
to `true`. Every noise of a step decides two answers: the first one goes to the histories without
the change, the second one to those with the change. If the first one is the token of the run, then
the second one is `true` with probability `(1 + D) * o r / (1 + o r)`. If not, the second one is a
fair coin. The replay succeeds if no later step gives `true`. So the blame is the product of the
numbers `(1 - D * o r) / (1 + o r)`. The first agent has `D = 0`, the second one a small `D > 0`.

* `doubtLaw`, `doubtNoise`, `doubtStep`, `doubtKernel`: the law of the two answers, the sampler and
  the agent.
* `blame_doubt`, `blame_gap`: the blame, and by how much it differs for the two agents.
* `tells_doubt`: one trial of step `r` tells at most `α r * o r * D ^ 2 / 2`.
* `exists_doubts`: numbers `o r` that sum to `1 / 2`, such that no look tells more than its price
  allows.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic toMeasure toMeasure_real_setOf)
open Basic.Sampling (IsCalibrated.isProbVec sharedNoiseTable)
open Basic.Sequence (TokenKernel before traceMass traceMass_prod)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe v w z

/-! ### Two inequalities -/

/-- The relative entropy of a coin of probability `o / (1 + o)` with respect to a coin of
probability `(1 + D) * o / (1 + o)`, times `1 + o`. -/
theorem neg_log_add_log_le {o D : ℝ} (ho : 0 ≤ o) (hD : 0 ≤ D) (small : (1 + D) * o < 1) :
    -(o * Real.log (1 + D) + Real.log (1 - D * o)) ≤ o * (1 + o) * D ^ 2 / 2 := by
  let φ : ℝ → ℝ := fun u =>
    o * (1 + o) * u ^ 2 / 2 + (o * Real.log (1 + u) + Real.log (1 - u * o))
  have pos {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ D) :
      0 < 1 + u ∧ 0 < 1 - u * o ∧ (1 + u) * o ≤ 1 := by
    have : u * o ≤ D * o := mul_le_mul_of_nonneg_right h1 ho
    exact ⟨by linarith, by linarith, by linarith⟩
  have der {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ D) :
      HasDerivAt φ (o * (1 + o) * u + (o * (1 / (1 + u)) + -o / (1 - u * o))) u := by
    obtain ⟨p1, p2, _⟩ := pos h0 h1
    have d1 : HasDerivAt (fun u : ℝ => o * (1 + o) * u ^ 2 / 2) (o * (1 + o) * u) u := by
      have h := ((hasDerivAt_pow 2 u).const_mul (o * (1 + o))).div_const 2
      have eq : o * (1 + o) * ((2 : ℕ) * u ^ (2 - 1)) / 2 = o * (1 + o) * u := by
        norm_num
        ring
      rwa [eq] at h
    have d2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) (1 / (1 + u)) u :=
      ((hasDerivAt_id u).const_add 1).log p1.ne'
    have d3 : HasDerivAt (fun u : ℝ => Real.log (1 - u * o)) (-o / (1 - u * o)) u := by
      have h := (((hasDerivAt_id u).mul_const o).const_sub 1).log p2.ne'
      simpa using h
    exact d1.add ((d2.const_mul o).add d3)
  have mono : MonotoneOn φ (Icc 0 D) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 D)
      (fun u hu => (der hu.1 hu.2).continuousAt.continuousWithinAt) (fun u hu => ?_)
      fun u hu => ?_
    · rw [interior_Icc] at hu
      exact (der hu.1.le hu.2.le).differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hu
      rw [(der hu.1.le hu.2.le).deriv]
      obtain ⟨p1, p2, p3⟩ := pos hu.1.le hu.2.le
      have eq : o * (1 + o) * u + (o * (1 / (1 + u)) + -o / (1 - u * o)) =
          o * (1 + o) * u ^ 2 * (1 - (1 + u) * o) / ((1 + u) * (1 - u * o)) := by
        have n1 := p1.ne'
        have n2 := p2.ne'
        rw [eq_div_iff (mul_ne_zero n1 n2), one_div]
        calc _ = o * (1 + o) * u * ((1 + u) * (1 - u * o)) +
              (o * ((1 + u)⁻¹ * (1 + u)) * (1 - u * o) - o * (1 + u) *
                ((1 - u * o)⁻¹ * (1 - u * o))) := by ring
          _ = _ := by
              rw [inv_mul_cancel₀ n1, inv_mul_cancel₀ n2]
              ring
      rw [eq]
      exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (mul_pos p1 p2).le
  have h := mono (left_mem_Icc.mpr hD) (right_mem_Icc.mpr hD) hD
  have start : φ 0 = 0 := by simp [φ]
  rw [start] at h
  simp only [φ] at h
  linarith

/-- For small `ε` the two blames differ by more than `2 ε`. -/
theorem blame_gap {m : ℕ} {o : Fin m → ℝ} (ho : ∀ r, 0 ≤ o r) (total : ∑ r, o r = 1 / 2) {ε : ℝ}
    (h0 : 0 < ε) (h1 : ε ≤ 1 / 16) :
    2 * ε < ∏ r, (1 - 0 * o r) / (1 + o r) - ∏ r, (1 - 187 / 25 * ε * o r) / (1 + o r) := by
  have half (r : Fin m) : o r ≤ 1 / 2 :=
    total ▸ Finset.single_le_sum (fun r _ => ho r) (Finset.mem_univ r)
  simp only [Finset.prod_div_distrib, zero_mul, sub_zero, Finset.prod_const_one]
  set P := ∏ r, (1 + o r) with hP
  have P0 : 0 < P := Finset.prod_pos fun r _ => by linarith [ho r]
  have root : Real.exp (1 / 2) ≤ 1.6488 := by
    refine le_of_sq_le_sq ?_ (by norm_num)
    rw [← Real.exp_nat_mul]
    norm_num
    linarith [Real.exp_one_lt_d9]
  have high : P ≤ 1.6488 := by
    calc P ≤ ∏ r, Real.exp (o r) := Finset.prod_le_prod₀ (fun r _ => by linarith [ho r])
          fun r _ => by linarith [Real.add_one_le_exp (o r)]
      _ = Real.exp (1 / 2) := by rw [← Real.exp_sum, total]
      _ ≤ _ := root
  set y := 187 / 50 * ε with hy
  have low : ∏ r, (1 - 187 / 25 * ε * o r) ≤ Real.exp (-y) := by
    calc _ ≤ ∏ r, Real.exp (-(187 / 25 * ε * o r)) :=
          Finset.prod_le_prod₀ (fun r _ => by nlinarith [ho r, half r])
            fun r _ => Real.one_sub_le_exp_neg _
      _ = _ := by
          rw [← Real.exp_sum, Finset.sum_neg_distrib, ← Finset.mul_sum, total, hy]
          congr 1
          ring
  have y0 : 0 ≤ y := by positivity
  have tail : Real.exp (-y) ≤ 1 - y + y ^ 2 / 2 := by
    rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos y)]
    have grow := Real.quadratic_le_exp_of_nonneg y0
    have pos : 0 ≤ 1 - y + y ^ 2 / 2 := by nlinarith [sq_nonneg (y - 1)]
    calc (1 : ℝ) ≤ (1 - y + y ^ 2 / 2) * (1 + y + y ^ 2 / 2) := by nlinarith [sq_nonneg (y ^ 2)]
      _ ≤ _ := mul_le_mul_of_nonneg_left grow pos
  rw [← sub_div, lt_div_iff₀ P0]
  calc 2 * ε * P ≤ 2 * ε * 1.6488 := mul_le_mul_of_nonneg_left high (by linarith)
    _ < y - y ^ 2 / 2 := by
        rw [hy]
        nlinarith
    _ ≤ _ := by linarith

/-! ### The two agents -/

/-- The law of the two answers of one noise. The first answer is `false`, the token of the run, with
probability `α`. Then the second one is `true` with probability `(1 + D) * o / (1 + o)`. If the
first one is `true`, the second one is a fair coin. -/
noncomputable def doubtLaw (α o D : ℝ) (p : Bool × Bool) : ℝ :=
  if p.1 then (1 - α) / 2 else α * ((if p.2 then (1 + D) * o else 1 - D * o) / (1 + o))

variable {n : ℕ} {α o : Fin n → ℝ} {D : ℝ}

/-- Numbers for which the laws `doubtLaw (α r) (o r) D` make sense. -/
structure IsDoubt (α o : Fin n → ℝ) (D : ℝ) : Prop where
  chance : ∀ r, α r ∈ Ioc (0 : ℝ) 1
  nonneg : ∀ r, 0 ≤ o r
  half : ∀ r, o r ≤ 1 / 2
  lean : D ∈ Icc (0 : ℝ) (1 / 2)

theorem IsDoubt.small (h : IsDoubt α o D) (r : Fin n) : (1 + D) * o r < 1 ∧ 0 < 1 - D * o r := by
  have h0 := h.nonneg r
  have h1 := h.half r
  obtain ⟨h2, h3⟩ := h.lean
  constructor <;> nlinarith

theorem IsDoubt.isProbVec (h : IsDoubt α o D) (r : Fin n) :
    IsProbVec (doubtLaw (α r) (o r) D) := by
  obtain ⟨h0, h1⟩ := h.chance r
  have h2 := h.nonneg r
  have h3 := (h.small r).2
  have h4 := h.lean.1
  constructor
  · rintro ⟨b, b'⟩
    cases b <;> cases b' <;> simp only [doubtLaw, Bool.false_eq_true, ite_true, ite_false]
    · exact mul_nonneg h0.le (div_nonneg h3.le (by linarith))
    · exact mul_nonneg h0.le (div_nonneg (mul_nonneg (by linarith) h2) (by linarith))
    · linarith
    · linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubtLaw, Bool.false_eq_true, ite_true,
      ite_false]
    field_simp
    ring

/-- The law of the noise. The two answers of different steps are independent. -/
noncomputable def doubtNoise (h : IsDoubt α o D) : Measure (Fin n → Bool × Bool) :=
  Measure.pi fun r => toMeasure (doubtLaw (α r) (o r) D) (h.isProbVec r)

instance (h : IsDoubt α o D) : IsProbabilityMeasure (doubtNoise h) := by
  unfold doubtNoise
  infer_instance

/-- The sampler answers a history that begins with the change `true` by the second number of the
noise, and every other history by the first number. -/
def doubtStep (l : List Bool) (z : Fin n → Bool × Bool) : Bool :=
  if hl : l.length < n then
    if [true] <+: l then (z ⟨l.length, hl⟩).2 else (z ⟨l.length, hl⟩).1
  else false

/-- The next-token law of the agent. -/
noncomputable def doubtKernel (h : IsDoubt α o D) : TokenKernel Bool :=
  fun l b => (doubtNoise h).real {z | doubtStep l z = b}

theorem isSampler_doubt (h : IsDoubt α o D) :
    IsSampler (doubtKernel h) n (doubtNoise h) doubtStep :=
  ⟨fun _ _ => .of_discrete, fun _ _ _ => rfl⟩

theorem isRowStochastic_doubt (h : IsDoubt α o D) : IsRowStochastic (doubtKernel h) :=
  fun _ => IsCalibrated.isProbVec (μ := doubtNoise h) (fun _ => .of_discrete) fun _ => rfl

theorem doubtNoise_real (h : IsDoubt α o D) (r : Fin n) (P : Bool × Bool → Prop)
    [DecidablePred P] :
    (doubtNoise h).real {z | P (z r)} = ∑ p, if P p then doubtLaw (α r) (o r) D p else 0 := by
  rw [← toMeasure_real_setOf (h.isProbVec r) P]
  exact (measurePreserving_eval (fun r => toMeasure (doubtLaw (α r) (o r) D) (h.isProbVec r))
    r).measureReal_preimage (MeasurableSet.of_discrete (s := {p | P p})).nullMeasurableSet

/-- Without the change step `r` gives `false` with probability `α r`. -/
theorem doubtKernel_out (h : IsDoubt α o D) {l : List Bool} (hl : l.length < n)
    (out : ¬ [true] <+: l) (b : Bool) :
    doubtKernel h l b = if b then 1 - α ⟨l.length, hl⟩ else α ⟨l.length, hl⟩ := by
  have h2 := h.nonneg ⟨l.length, hl⟩
  simp only [doubtKernel, doubtStep, dite_eq_left hl, ite_eq_right out]
  rw [doubtNoise_real h ⟨l.length, hl⟩ fun p => p.1 = b]
  cases b
  · simp [Fintype.sum_prod_type, doubtLaw]
    field_simp
    ring
  · simp [Fintype.sum_prod_type, doubtLaw]
    ring

/-- The two agents differ only after the change. -/
theorem doubtKernel_congr {D' : ℝ} (h : IsDoubt α o D) (h' : IsDoubt α o D') {l : List Bool}
    (out : ¬ [true] <+: l) : doubtKernel h l = doubtKernel h' l := by
  funext b
  by_cases hl : l.length < n
  · rw [doubtKernel_out h hl out, doubtKernel_out h' hl out]
  · cases b <;> simp [doubtKernel, doubtStep, hl]

theorem not_prefix_before (r : Fin n) : ¬ [true] <+: before [] (fun _ : Fin n => false) r := by
  intro start
  have mem : true ∈ before [] (fun _ : Fin n => false) r := start.subset (by simp)
  simp [before] at mem

theorem doubtKernel_run (h : IsDoubt α o D) (r : Fin n) :
    doubtKernel h (before [] (fun _ => false) r) false = α r := by
  have len := length_before_nil (fun _ : Fin n => false) r
  rw [doubtKernel_out h (by rw [len]; exact r.2) (not_prefix_before r)]
  simp only [Bool.false_eq_true, ite_false, len, Fin.eta]

/-- After the change step `r` gives `false` with probability `(1 - D * o r) / (1 + o r)`, given that
the noise fits. -/
theorem posteriorKernel_doubt (h : IsDoubt α o D) {l : List Bool} (hl : l.length < n)
    (start : [true] <+: l) :
    posteriorKernel (doubtNoise h) doubtStep (fun _ : Fin n => false) doubtStep l false =
      (1 - D * o ⟨l.length, hl⟩) / (1 + o ⟨l.length, hl⟩) := by
  set r : Fin n := ⟨l.length, hl⟩ with hr
  have len := length_before_nil (fun _ : Fin n => false) r
  have hb : (before [] (fun _ : Fin n => false) r).length < n := by
    rw [len]
    exact r.2
  have same : (⟨(before [] (fun _ : Fin n => false) r).length, hb⟩ : Fin n) = r := Fin.ext len
  have joint : {z : Fin n → Bool × Bool | doubtStep (before [] (fun _ : Fin n => false) r) z =
      false ∧ doubtStep l z = false} = {z | (z r).1 = false ∧ (z r).2 = false} := by
    ext z
    simp only [doubtStep, dite_eq_left hb, ite_eq_right (not_prefix_before r), same,
      dite_eq_left hl, ite_eq_left start, Set.mem_ofPred_eq, ← hr]
  rw [posteriorKernel_eq_div (isSampler_doubt h) _ _ hl, sharedNoiseTable, joint,
    doubtNoise_real h r fun p => p.1 = false ∧ p.2 = false, doubtKernel_run]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubtLaw, Bool.true_eq_false,
    Bool.false_eq_true, false_and, and_false, and_self, ite_true, ite_false, zero_add]
  exact mul_div_cancel_left₀ _ (h.chance r).1.ne'

/-- The outcome is `1` if the first step was changed and every later step gave `false`. -/
def onlyChange (m : ℕ) (l : List Bool) : ℝ := if l = true :: List.replicate m false then 1 else 0

/-- **The blame of the first step.** -/
theorem blame_doubt {m : ℕ} {α o : Fin (m + 1) → ℝ} (h : IsDoubt α o D) :
    blame (doubtNoise h) doubtStep (onlyChange m) (fun _ : Fin (m + 1) => false) 0 true =
      ∏ r : Fin m, (1 - D * o r.succ) / (1 + o r.succ) := by
  rw [blame_eq_value (isSampler_doubt h) fun r => by
    rw [doubtKernel_run]
    exact (h.chance r).1]
  set c := posteriorKernel (doubtNoise h) doubtStep (fun _ : Fin (m + 1) => false) doubtStep
  change value c (onlyChange m) m [true] = _
  have path : value c (onlyChange m) m [true] = traceMass c [true] m fun _ => false := by
    rw [value, expectation, Finset.sum_eq_single fun _ => false]
    · simp [onlyChange, List.ofFn_const]
    · intro y _ ne
      have other : [true] ++ List.ofFn y ≠ true :: List.replicate m false := by
        intro eq
        rw [← List.ofFn_const, List.singleton_append, List.cons_inj_right] at eq
        exact ne (List.ofFn_injective eq)
      rw [onlyChange, ite_eq_right other, mul_zero]
    · simp
  rw [path, traceMass_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have len : (before [true] (fun _ : Fin m => false) r).length = r + 1 := by
    simp [before]
  have hl : (before [true] (fun _ : Fin m => false) r).length < m + 1 := by
    rw [len]
    omega
  have same : (⟨(before [true] (fun _ : Fin m => false) r).length, hl⟩ : Fin (m + 1)) = r.succ :=
    Fin.ext len
  exact (posteriorKernel_doubt h hl (List.prefix_append _ _)).trans (by rw [same])

/-! ### What one trial tells -/

/-- **What one trial tells about which of the two agents it is.** -/
theorem tells_doubt (h₀ : IsDoubt α o 0) (h : IsDoubt α o D) (r : Fin n) {Z : Bool × Bool → ℝ≥0∞}
    (one : ∀ p, 1 ≤ Z p) (fin : ∀ p, Z p ≠ ∞) :
    ∫⁻ p, elog (Z p) ∂toMeasure (doubtLaw (α r) (o r) 0) (h₀.isProbVec r) ≤
      ENNReal.ofReal (α r * o r * D ^ 2 / 2) +
        elog (∫⁻ p, Z p ∂toMeasure (doubtLaw (α r) (o r) D) (h.isProbVec r)) := by
  have h0 := h.nonneg r
  obtain ⟨h1, h2⟩ := h.small r
  have h3 := h.lean.1
  have h4 : 0 < 1 + o r := by linarith
  refine lintegral_elog_toMeasure_le
    (x := fun p : Bool × Bool => if p.1 then 0 else if p.2 then D else -(D * o r))
    (h₀.isProbVec r) (h.isProbVec r) ?_ ?_ ?_ ?_ one fin
  · rintro ⟨b, b'⟩
    cases b <;> cases b' <;> simp [doubtLaw]
    · ring
    · ring
  · rintro ⟨b, b'⟩
    cases b <;> cases b' <;> simp <;> linarith
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubtLaw, Bool.false_eq_true, ite_true,
      ite_false]
    ring
  · have small := mul_le_mul_of_nonneg_left (neg_log_add_log_le h0 h3 h1)
      (div_nonneg (h.chance r).1.le h4.le)
    calc _ = α r / (1 + o r) * -(o r * Real.log (1 + D) + Real.log (1 - D * o r)) := by
          simp only [Fintype.sum_prod_type, Fintype.sum_bool, doubtLaw, Bool.false_eq_true,
            ite_true, ite_false, add_zero, Real.log_one, neg_zero, mul_zero, ← sub_eq_add_neg,
            zero_mul, sub_zero, one_mul]
          ring
      _ ≤ α r / (1 + o r) * (o r * (1 + o r) * D ^ 2 / 2) := small
      _ = _ := by field_simp

/-- What a trial of step `r` shows depends on the two answers of step `r` only. -/
theorem tableOf_doubt (r : Fin n) (z : Fin n → Bool × Bool) :
    tableOf doubtStep r z = ⟨r, fun l => if [true] <+: l.1 then (z r).2 else (z r).1⟩ := by
  refine Sigma.ext rfl (heq_of_eq (funext fun (l : List.Vector Bool r) => ?_))
  have len : l.1.length < n := by
    rw [l.2]
    exact r.2
  have same : (⟨l.1.length, len⟩ : Fin n) = r := Fin.ext l.2
  change doubtStep l.1 z = _
  simp only [doubtStep, dite_eq_left len, same]

theorem tellAtMost_doubt (h₀ : IsDoubt α o 0) (h : IsDoubt α o D) :
    TellAtMost (fun _ : Unit => supply (doubtNoise h₀) n) (fun _ : Unit => supply (doubtNoise h) n)
      (tryNext doubtStep) fun r => ENNReal.ofReal (α r * o r * D ^ 2 / 2) := by
  rintro _ r Z one ⟨B, hB, bound⟩
  have through {D' : ℝ} (h' : IsDoubt α o D') (G : Table Bool n → ℝ≥0∞) :
      ∫⁻ ω, G (tryNext doubtStep r ω).1 ∂supply (doubtNoise h') n =
        ∫⁻ p, G ⟨r, fun l => if [true] <+: l.1 then p.2 else p.1⟩
          ∂toMeasure (doubtLaw (α r) (o r) D') (h'.isProbVec r) := by
    simp only [tryNext, tableOf_doubt]
    exact ((measurePreserving_eval (fun r => toMeasure (doubtLaw (α r) (o r) D')
      (h'.isProbVec r)) r).comp (measurePreserving_next (doubtNoise h') r)).lintegral_comp
        (Measurable.of_discrete
          (f := fun p : Bool × Bool => G ⟨r, fun l => if [true] <+: l.1 then p.2 else p.1⟩))
  rw [through h₀ fun τ => elog (Z τ), through h Z]
  exact tells_doubt h₀ h r (fun p => one _) fun p => ((bound _).trans_lt hB.lt_top).ne

/-! ### Where to put the doubt -/

/-- **Where to put the doubt.** Let `Λ` be the least price of a mix that brings `1 / α r` units of
every `r` in `S`. There are numbers `o r ≥ 0` on `S` with sum `1 / 2` such that every piece `w` has
`2 * Λ * ∑ r, α r * o r * e w r ≤ c w`. If no mix brings enough, some `r` is in no piece, and
`o r = 1 / 2` there. -/
theorem exists_doubts {ι : Type w} {R : Type v} [Fintype ι] [Fintype R] {c : ι → ℝ}
    {e : ι → R → ℝ} {α : R → ℝ} (hc : ∀ w, 0 < c w) (he : ∀ w r, 0 ≤ e w r) (hα : ∀ r, 0 < α r)
    {S : R → Prop} [DecidablePred S] (nonempty : ∃ r, S r) :
    ∃ o : R → ℝ, (∀ r, 0 ≤ o r) ∧ (∀ r, ¬ S r → o r = 0) ∧ ∑ r, o r = 1 / 2 ∧
      ∀ w, 2 * (leastPrice c e fun r => if S r then 1 / α r else 0) *
        ENNReal.ofReal (∑ r, α r * o r * e w r) ≤ ENNReal.ofReal (c w) := by
  classical
  set ρ : R → ℝ := fun r => if S r then 1 / α r else 0 with hρ
  have ρ0 (r : R) : 0 ≤ ρ r := by
    simp only [hρ]
    split_ifs
    · exact (one_div_pos.mpr (hα r)).le
    · exact le_rfl
  by_cases fin : leastPrice c e ρ = ∞
  · obtain ⟨r₀, hr₀, never⟩ : ∃ r, S r ∧ ∀ w, e w r = 0 := by
      by_contra none
      push Not at none
      choose pick hpick using none
      have pos (r : R) (hr : S r) : 0 < e (pick r hr) r := (he _ _).lt_of_ne (hpick r hr).symm
      set x : R → ℝ := fun r => if hr : S r then 1 / α r / e (pick r hr) r else 0 with hx
      have x0 (r : R) : 0 ≤ x r := by
        simp only [hx]
        split_ifs with hr
        · exact div_nonneg (one_div_pos.mpr (hα r)).le (pos r hr).le
        · exact le_rfl
      have enough : leastPrice c e ρ ≤ ∑ w, ENNReal.ofReal (c w) * ENNReal.ofReal (∑ r, x r) := by
        refine leastPrice_le_sum hc he fun r => ?_
        by_cases hr : S r
        · refine le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
            (Finset.mem_univ (pick r hr)))
          rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun r _ => x0 r)]
          refine ENNReal.ofReal_le_ofReal ?_
          calc ρ r = x r * e (pick r hr) r := by
                simp only [hρ, hx, ite_eq_left hr, dite_eq_left hr]
                exact (div_mul_cancel₀ _ (pos r hr).ne').symm
            _ ≤ _ := mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun r _ => x0 r) (Finset.mem_univ r)) (pos r hr).le
        · simp [hρ, hr]
      rw [fin, top_le_iff] at enough
      exact (ENNReal.sum_lt_top.mpr fun w _ =>
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne enough
    refine ⟨Pi.single r₀ (1 / 2), fun r => ?_, fun r hr => ?_, by simp, fun w => ?_⟩
    · by_cases h : r = r₀
      · subst h
        simp
      · simp [h]
    · have : r ≠ r₀ := fun h => hr (h ▸ hr₀)
      simp [this]
    · have : ∑ r, α r * (Pi.single r₀ (1 / 2) : R → ℝ) r * e w r = 0 :=
        Finset.sum_eq_zero fun r _ => by
          by_cases h : r = r₀
          · subst h
            simp [never w]
          · simp [h]
      rw [this, ENNReal.ofReal_zero, mul_zero]
      exact zero_le
  · obtain ⟨y, val, worth⟩ := exists_isValues_eq_leastPrice hc fin
    obtain ⟨r₁, hr₁⟩ := nonempty
    have pos : 0 < leastPrice c e ρ := leastPrice_pos hc he (r := r₁) (by
      simp only [hρ, ite_eq_left hr₁]
      exact one_div_pos.mpr (hα r₁))
    set L := ∑ r, y r * ρ r with hL
    have L0 : 0 < L := by rwa [← worth, ENNReal.ofReal_pos] at pos
    refine ⟨fun r => y r * ρ r / (2 * L),
      fun r => div_nonneg (mul_nonneg (val.1 r) (ρ0 r)) (by linarith), fun r hr => by simp [hρ, hr],
      ?_, fun w => ?_⟩
    · rw [← Finset.sum_div, ← hL]
      field_simp
    · rw [← worth, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
        ← ENNReal.ofReal_mul (by linarith)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc 2 * L * ∑ r, α r * (y r * ρ r / (2 * L)) * e w r ≤
            2 * L * ∑ r, y r * e w r / (2 * L) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ => ?_) (by linarith)
            have h := mul_nonneg (val.1 r) (he w r)
            by_cases hr : S r
            · have := (hα r).ne'
              simp only [hρ, ite_eq_left hr]
              exact le_of_eq (by field_simp)
            · simp only [hρ, ite_eq_right hr, mul_zero, zero_div, zero_mul]
              exact div_nonneg h (by linarith)
        _ = ∑ r, y r * e w r := by
            rw [← Finset.sum_div]
            field_simp
        _ ≤ c w := val.2 w

/-! ### The headline statement -/

/-- **Needed if the agent is not known after the change.** -/
theorem neededIfUnknown : NeededIfUnknown.{w, z} := by
  intro m α hα ι _ menu c hc
  classical
  let _ : MeasurableSpace (Table Bool (m + 1)) := ⊤
  let _ : MeasurableSpace (List (Table Bool (m + 1))) := ⊤
  have hα' (r : Fin (m + 1)) : α r ∈ Icc (0 : ℝ) 1 := ⟨(hα r).1.le, (hα r).2⟩
  set Λ := leastPrice c (fun w => (menu w).brings α) (fun r => if 0 < r then 1 / α r else 0)
    with hΛ
  obtain ⟨o, ho, half, ho0, key⟩ : ∃ o : Fin (m + 1) → ℝ, (∀ r, 0 ≤ o r) ∧ (∀ r, o r ≤ 1 / 2) ∧
      o 0 = 0 ∧ (Λ ≠ 0 → ∑ r, o r = 1 / 2 ∧ ∀ w,
        2 * Λ * ENNReal.ofReal (∑ r, α r * o r * (menu w).brings α r) ≤ ENNReal.ofReal (c w)) := by
    by_cases zero : Λ = 0
    · exact ⟨0, fun _ => le_rfl, fun _ => by norm_num, rfl, fun h => (h zero).elim⟩
    · have later : ∃ r : Fin (m + 1), 0 < r := by
        by_contra none
        push Not at none
        refine zero (le_antisymm ?_ zero_le)
        have mix : IsMix (fun w => (menu w).brings α)
            (fun r : Fin (m + 1) => if 0 < r then 1 / α r else 0) (0 : ι → ℝ) :=
          ⟨fun _ => le_rfl, fun r => by simp [(none r).not_gt]⟩
        have le := mix.leastPrice_le (c := c)
        rw [← hΛ] at le
        simpa using le
      obtain ⟨o, h1, h2, h3, h4⟩ := exists_doubts hc (fun w r => (menu w).brings_nonneg hα' r)
        (fun r => (hα r).1) later
      exact ⟨o, h1, fun r => h3 ▸ Finset.single_le_sum (fun r _ => h1 r) (Finset.mem_univ r),
        h2 0 (lt_irrefl _), fun _ => ⟨h3, h4⟩⟩
  have h₀ : IsDoubt α o 0 := ⟨hα, ho, half, by norm_num⟩
  refine ⟨doubtKernel h₀, onlyChange m, fun _ => false, true, _, inferInstance, doubtNoise h₀,
    doubtStep, isRowStochastic_doubt h₀, doubtKernel_run h₀, fun l => ?_, ?_, by simp,
    inferInstance, isSampler_doubt h₀, ?_⟩
  · unfold onlyChange
    split_ifs <;> simp
  · simp [onlyChange, List.ofFn_const]
  intro ε hε hε'
  have h₁ : IsDoubt α o (187 / 25 * ε) := ⟨hα, ho, half, by constructor <;> linarith⟩
  refine ⟨doubtKernel h₁, isRowStochastic_doubt h₁, fun l out => doubtKernel_congr h₁ h₀ out, ?_⟩
  intro δ hδ C _ κ _ M right
  by_cases zero : Λ = 0
  · simp [zero]
  obtain ⟨sum, worth⟩ := key zero
  let s : Fin (m + 1) → Bool := fun _ => false
  have far : 2 * ε < |blame (doubtNoise h₀) doubtStep (onlyChange m) s 0 true -
      blame (doubtNoise h₁) doubtStep (onlyChange m) s 0 true| := by
    rw [blame_doubt, blame_doubt]
    rw [Fin.sum_univ_succ, ho0, zero_add] at sum
    exact (blame_gap (fun r => ho r.succ) sum hε hε').trans_le (le_abs_self _)
  have fib := (isSampler_doubt h₀).fibres
  have trialP := isRenewing_plain (T := m + 1) (μ := doubtNoise h₀) fib
  have trialQ := isRenewing_plain (T := m + 1) (μ := doubtNoise h₁) fib
  have fit (_ : Unit) (r : Fin (m + 1)) : supply (doubtNoise h₀) (m + 1)
      {ω | doubtStep (before [] s r) (ω r 0) = s r} = ENNReal.ofReal (α r) := by
    rw [supply_fits (isSampler_doubt h₀) r, taken_fin, doubtKernel_run]
  have tells := tellAtMost_carryOut (s := s) trialP trialQ fib hα' fit (tellAtMost_doubt h₀ h₁) menu
  have price := ofReal_testingCost_le_of_tellAtMost
    (isRenewing_carryOut (s := s) trialP fib menu) (isRenewing_carryOut (s := s) trialQ fib menu)
    tells () far hδ
    (right (Or.inl (isSampler_doubt h₀))) (right (Or.inr (isSampler_doubt h₁)))
  have D2 : (0 : ℝ) ≤ (187 / 25 * ε) ^ 2 / 2 := by positivity
  -- what a look tells is worth at most its price
  have look (w : ι) : 2 * Λ * ∑ r, ENNReal.ofReal (α r * o r * (187 / 25 * ε) ^ 2 / 2) *
      ENNReal.ofReal ((menu w).brings α r) ≤
        ENNReal.ofReal ((187 / 25 * ε) ^ 2 / 2) * ENNReal.ofReal (c w) := by
    have eq : ∑ r, ENNReal.ofReal (α r * o r * (187 / 25 * ε) ^ 2 / 2) *
        ENNReal.ofReal ((menu w).brings α r) = ENNReal.ofReal ((187 / 25 * ε) ^ 2 / 2) *
          ENNReal.ofReal (∑ r, α r * o r * (menu w).brings α r) := by
      have pos (r : Fin (m + 1)) : 0 ≤ α r * o r := mul_nonneg (hα r).1.le (ho r)
      rw [ENNReal.ofReal_sum_of_nonneg fun r _ =>
        mul_nonneg (pos r) ((menu w).brings_nonneg hα' r), Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← ENNReal.ofReal_mul (by have := pos r; positivity), ← ENNReal.ofReal_mul D2]
      congr 1
      ring
    calc _ = ENNReal.ofReal ((187 / 25 * ε) ^ 2 / 2) *
          (2 * Λ * ENNReal.ofReal (∑ r, α r * o r * (menu w).brings α r)) := by
          rw [eq]
          ring
      _ ≤ _ := by
          gcongr
          exact worth w
  have total : 2 * Λ * ENNReal.ofReal (testingCost δ) ≤
      ENNReal.ofReal ((187 / 25 * ε) ^ 2 / 2) *
        meanPrice menu c doubtStep s (doubtNoise h₀) κ fun x _ => M x := by
    rw [meanPrice, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right price _).trans ((lintegral_const_mul_le _ _).trans
      (lintegral_mono fun x => ?_))
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (lintegral_const_mul_le _ _).trans (lintegral_mono fun ω => ?_)
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero,
      add_zero, pays, Finset.mul_sum (s := (Finset.univ : Finset ι))]
    refine Finset.sum_le_sum fun w _ => ?_
    rw [← mul_assoc, ← mul_assoc]
    exact mul_le_mul' (look w) le_rfl
  have sq0 : 0 < ε ^ 2 := by positivity
  have cost := (testingCost_pos hδ).le
  calc ENNReal.ofReal (testingCost δ / (14 * ε ^ 2)) * Λ =
        ENNReal.ofReal (1 / (28 * ε ^ 2)) * (2 * Λ * ENNReal.ofReal (testingCost δ)) := by
        rw [show testingCost δ / (14 * ε ^ 2) = 1 / (28 * ε ^ 2) * (2 * testingCost δ) by
          field_simp
          ring, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_ofNat]
        ring
    _ ≤ ENNReal.ofReal (1 / (28 * ε ^ 2)) * (ENNReal.ofReal ((187 / 25 * ε) ^ 2 / 2) *
          meanPrice menu c doubtStep s (doubtNoise h₀) κ fun x _ => M x) := by
        gcongr
    _ ≤ 1 * meanPrice menu c doubtStep s (doubtNoise h₀) κ fun x _ => M x := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        gcongr
        rw [ENNReal.ofReal_le_one, one_div_mul_eq_div, div_le_one (by positivity)]
        nlinarith
    _ = _ := one_mul _

end WhichStep.Replay
