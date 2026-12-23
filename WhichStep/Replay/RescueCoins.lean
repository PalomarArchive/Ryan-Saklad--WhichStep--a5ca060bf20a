module

public import WhichStep.Replay.LastTwoSteps

/-! # Rescue with coins at fixed later steps

A replay needs all its requested coins to show heads. The least probability of a rescue depends
on the number of coins in the replay and the number of distinct steps requested across both runs.
The bound applies to history-dependent samplers. A common coin at each step attains it.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel)

universe u v

variable {V : Type u} [Fintype V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {f : List V → U → V} {g : List V → ℝ} {good : V → ℝ}

/-- Let every later token `b` multiply the outcome by `good b`. Let this factor have the mean `ρ i`
at the later step `i` of the second run. Let `κ i` bound the mean of the product of the factors of
the two runs at the step `i`. A bound from above gives a lower bound for the chance that the first
run fails and the second succeeds, and a bound from below gives an upper bound. -/
private theorem product_outcome (fibres : ∀ h, MeasurableFibres (f h))
    (step : ∀ h b, g (h ++ [b]) = g h * good b) (nonneg : ∀ h, 0 ≤ g h) (m : ℕ) :
    ∀ {h h' : List V} {ρ κ : ℕ → ℝ}, (∀ i, 0 ≤ κ i) →
      (∀ t : List V, t.length < m → ∫ z, good (f (h' ++ t) z) ∂μ = ρ t.length) →
      ((∀ t t' : List V, t.length = t'.length → t.length < m →
          ∫ z, good (f (h ++ t) z) * good (f (h' ++ t') z) ∂μ ≤ κ t.length) →
        g h' * ∏ i ∈ Finset.range m, ρ i - g h * g h' * ∏ i ∈ Finset.range m, κ i ≤
          pairMean μ f (rescues g) m h h') ∧
      ((∀ t t' : List V, t.length = t'.length → t.length < m →
          κ t.length ≤ ∫ z, good (f (h ++ t) z) * good (f (h' ++ t') z) ∂μ) →
        pairMean μ f (rescues g) m h h' ≤
          g h' * ∏ i ∈ Finset.range m, ρ i - g h * g h' * ∏ i ∈ Finset.range m, κ i) := by
  induction m with
  | zero =>
    intro h h' ρ κ _ _
    have eq : pairMean μ f (rescues g) 0 h h' = g h' - g h * g h' := by
      rw [pairMean_zero, rescues]
      ring
    simp [eq]
  | succ m ih =>
    intro h h' ρ κ nonneg_κ mean
    obtain ⟨P, hP⟩ : ∃ P, ∏ i ∈ Finset.range m, ρ (i + 1) = P := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, ∏ i ∈ Finset.range m, κ (i + 1) = Q := ⟨_, rfl⟩
    have nonneg_Q : 0 ≤ g h * g h' * Q :=
      mul_nonneg (mul_nonneg (nonneg h) (nonneg h'))
        (hQ ▸ Finset.prod_nonneg fun i _ => nonneg_κ _)
    have int : Integrable (fun z => good (f h' z)) μ :=
      integrable_comp_of_measurableFibres (fibres h') good
    have int₂ : Integrable (fun z => good (f h z) * good (f h' z)) μ :=
      integrable_comp_of_measurableFibres (MeasurableFibres.prodMk (fibres h) (fibres h'))
        fun b => good b.1 * good b.2
    have intL : Integrable (fun z => g h' * P * good (f h' z) -
        g h * g h' * Q * (good (f h z) * good (f h' z))) μ :=
      (int.const_mul _).sub (int₂.const_mul _)
    have meanL : ∫ z, (g h' * P * good (f h' z) -
        g h * g h' * Q * (good (f h z) * good (f h' z))) ∂μ =
          g h' * P * ρ 0 - g h * g h' * Q * ∫ z, good (f h z) * good (f h' z) ∂μ := by
      have zero := mean [] (by simp)
      rw [List.append_nil, List.length_nil] at zero
      rw [integral_sub (int.const_mul _) (int₂.const_mul _), integral_const_mul,
        integral_const_mul, zero]
    have point (z : U) := ih (h := h ++ [f h z]) (h' := h' ++ [f h' z])
      (ρ := fun i => ρ (i + 1)) (κ := fun i => κ (i + 1)) (fun i => nonneg_κ _)
      fun t ht => by simpa using mean (f h' z :: t) (by simpa using ht)
    rw [pairMean_succ fibres, Finset.prod_range_succ', Finset.prod_range_succ', hP, hQ]
    constructor
    · intro bound
      have le (z : U) : g h' * P * good (f h' z) -
          g h * g h' * Q * (good (f h z) * good (f h' z)) ≤
            pairMean μ f (rescues g) m (h ++ [f h z]) (h' ++ [f h' z]) := by
        have key := (point z).1 fun t t' eq lt => by
          simpa using bound (f h z :: t) (f h' z :: t') (by simpa using eq) (by simpa using lt)
        rw [step, step] at key
        simp only [hP, hQ] at key
        linarith
      have key := integral_mono intL (integrable_pairMean fibres (rescues g) m h h') le
      rw [meanL] at key
      have start := mul_le_mul_of_nonneg_left (bound [] [] rfl (by simp)) nonneg_Q
      simp only [List.append_nil, List.length_nil] at start
      linarith
    · intro bound
      have le (z : U) : pairMean μ f (rescues g) m (h ++ [f h z]) (h' ++ [f h' z]) ≤
          g h' * P * good (f h' z) -
            g h * g h' * Q * (good (f h z) * good (f h' z)) := by
        have key := (point z).2 fun t t' eq lt => by
          simpa using bound (f h z :: t) (f h' z :: t') (by simpa using eq) (by simpa using lt)
        rw [step, step] at key
        simp only [hP, hQ] at key
        linarith
      have key := integral_mono (integrable_pairMean fibres (rescues g) m h h') intL le
      rw [meanL] at key
      have start := mul_le_mul_of_nonneg_left (bound [] [] rfl (by simp)) nonneg_Q
      simp only [List.append_nil, List.length_nil] at start
      linarith

variable {m : ℕ} {h h' : List V} {p : ℝ} {A B : Finset ℕ}

private theorem prod_coins (hA : A ⊆ Finset.range m) (p : ℝ) :
    ∏ i ∈ Finset.range m, (if i ∈ A then p else 1) = p ^ #A := by
  rw [Finset.prod_ite_mem, Finset.prod_const, Finset.inter_eq_right.mpr hA]

/-- **Coins at fixed later steps, for every sampler.** Two runs read one noise and have `m` steps
left. Every later token `b` multiplies the outcome `g` by a number `good b` in `[0, 1]`. The mean of
this number is `p` at the steps in `A` of the first run and at the steps in `B` of the second run,
and `1` at all other steps. For instance, a coin that shows heads with probability `p` is tossed at
these steps, and tails means failure. Then the chance that the first run fails and the second
succeeds is at least `g h' * p ^ |B| - g h * g h' * p ^ |A ∪ B|`. If no step is in both sets, it is
equal to this number. -/
theorem rescue_coins [DecidableEq V] {K : TokenKernel V} {T : ℕ} (hf : IsSampler K T μ f)
    (step : ∀ h b, g (h ++ [b]) = g h * good b) (nonneg : ∀ h, 0 ≤ g h)
    (unit : ∀ b, good b ∈ Icc (0 : ℝ) 1) (hp : p ∈ Icc (0 : ℝ) 1) (hA : A ⊆ Finset.range m)
    (hB : B ⊆ Finset.range m) (len : h.length + m ≤ T) (len' : h'.length + m ≤ T)
    (coins : ∀ t : List V, t.length < m →
      ∑ b, K (h ++ t) b * good b = if t.length ∈ A then p else 1)
    (coins' : ∀ t : List V, t.length < m →
      ∑ b, K (h' ++ t) b * good b = if t.length ∈ B then p else 1) :
    g h' * p ^ #B - g h * g h' * p ^ #(A ∪ B) ≤ pairMean μ f (rescues g) m h h' ∧
      (Disjoint A B →
        pairMean μ f (rescues g) m h h' = g h' * p ^ #B - g h * g h' * p ^ #(A ∪ B)) := by
  have int (t : List V) : Integrable (fun z => good (f t z)) μ :=
    integrable_comp_of_measurableFibres (hf.fibres t) good
  have int₂ (t t' : List V) : Integrable (fun z => good (f t z) * good (f t' z)) μ :=
    integrable_comp_of_measurableFibres (MeasurableFibres.prodMk (hf.fibres t) (hf.fibres t'))
      fun b => good b.1 * good b.2
  have mean (t : List V) (lt : t.length < T) : ∫ z, good (f t z) ∂μ = ∑ b, K t b * good b := by
    rw [integral_comp_eq_sum_fibres (hf.fibres t)]
    exact Finset.sum_congr rfl fun b _ => by rw [hf.law t lt b]
  have first (t : List V) (lt : t.length < m) :
      ∫ z, good (f (h ++ t) z) ∂μ = if t.length ∈ A then p else 1 := by
    rw [mean _ (by rw [List.length_append]; omega), coins t lt]
  have second (t : List V) (lt : t.length < m) :
      ∫ z, good (f (h' ++ t) z) ∂μ = if t.length ∈ B then p else 1 := by
    rw [mean _ (by rw [List.length_append]; omega), coins' t lt]
  have key := product_outcome (μ := μ) hf.fibres step nonneg m (h := h) (h' := h')
    (ρ := fun i => if i ∈ B then p else 1) (κ := fun i => if i ∈ A ∪ B then p else 1)
    (fun i => by split_ifs; exacts [hp.1, zero_le_one]) second
  simp only [prod_coins hB, prod_coins (Finset.union_subset hA hB)] at key
  have low := key.1 fun t t' eq lt => by
    have left := integral_mono (int₂ (h ++ t) (h' ++ t')) (int (h ++ t)) fun z =>
      mul_le_of_le_one_right (unit _).1 (unit _).2
    have right := integral_mono (int₂ (h ++ t) (h' ++ t')) (int (h' ++ t')) fun z =>
      mul_le_of_le_one_left (unit _).1 (unit _).2
    rw [first t lt] at left
    rw [second t' (eq ▸ lt), ← eq] at right
    by_cases ha : t.length ∈ A <;> by_cases hb : t.length ∈ B <;>
      simp only [ha, hb, Finset.mem_union, or_true, or_false, ↓reduceIte] at left right ⊢ <;>
      assumption
  refine ⟨low, fun disjoint => le_antisymm (key.2 fun t t' eq lt => ?_) low⟩
  have below := integral_mono (((int (h ++ t)).add (int (h' ++ t'))).sub (integrable_const 1))
    (int₂ (h ++ t) (h' ++ t')) fun z => by
      have := mul_nonneg (sub_nonneg.mpr (unit (f (h ++ t) z)).2)
        (sub_nonneg.mpr (unit (f (h' ++ t') z)).2)
      simp only [Pi.add_apply, Pi.sub_apply]
      linarith
  rw [integral_sub' ((int _).add (int _)) (integrable_const 1), integral_add' (int _) (int _),
    first t lt, second t' (eq ▸ lt), ← eq, integral_const, probReal_univ, one_smul] at below
  have no : ¬(t.length ∈ A ∧ t.length ∈ B) := fun both => Finset.disjoint_left.mp disjoint both.1
    both.2
  refine le_trans (le_of_eq ?_) below
  by_cases ha : t.length ∈ A <;> by_cases hb : t.length ∈ B
  · exact (no ⟨ha, hb⟩).elim
  all_goals simp [ha, hb]

/-- **Coins at fixed later steps, one coin for all histories.** The setting is that of
`rescue_coins`, but at every step all histories read their coin from the same bit `β z` of the
noise, which is `1` with probability `p`. Then the chance that the first run fails and the second
succeeds is equal to `g h' * p ^ |B| - g h * g h' * p ^ |A ∪ B|`. So it is `0` if every coin of the
first run falls at a step with a coin of the second. -/
theorem rescue_common_coin (fibres : ∀ h, MeasurableFibres (f h))
    (step : ∀ h b, g (h ++ [b]) = g h * good b) (nonneg : ∀ h, 0 ≤ g h)
    (hA : A ⊆ Finset.range m) (hB : B ⊆ Finset.range m) {β : U → Bool} (fib : MeasurableFibres β)
    (law : μ.real {z | β z = true} = p)
    (coins : ∀ t : List V, t.length < m → ∀ z,
      good (f (h ++ t) z) = if t.length ∈ A ∧ β z = false then 0 else 1)
    (coins' : ∀ t : List V, t.length < m → ∀ z,
      good (f (h' ++ t) z) = if t.length ∈ B ∧ β z = false then 0 else 1) :
    pairMean μ f (rescues g) m h h' = g h' * p ^ #B - g h * g h' * p ^ #(A ∪ B) := by
  have mean (C : Finset ℕ) (i : ℕ) :
      ∫ z, (if i ∈ C ∧ β z = false then (0 : ℝ) else 1) ∂μ = if i ∈ C then p else 1 := by
    by_cases mem : i ∈ C
    · rw [integral_comp_eq_sum_fibres fib fun b => if i ∈ C ∧ b = false then (0 : ℝ) else 1,
        Fintype.sum_bool, law]
      simp [mem]
    · simp [mem]
  have both (t t' : List V) (eq : t.length = t'.length) (lt : t.length < m) :
      ∫ z, good (f (h ++ t) z) * good (f (h' ++ t') z) ∂μ =
        if t.length ∈ A ∪ B then p else 1 := by
    rw [← mean (A ∪ B) t.length]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [coins t lt, coins' t' (eq ▸ lt), ← eq, Finset.mem_union]
    by_cases ha : t.length ∈ A <;> by_cases hb : t.length ∈ B <;> cases β z <;> simp [ha, hb]
  have key := product_outcome (μ := μ) fibres step nonneg m (h := h) (h' := h')
    (ρ := fun i => if i ∈ B then p else 1) (κ := fun i => if i ∈ A ∪ B then p else 1)
    (fun i => by split_ifs; exacts [law ▸ measureReal_nonneg, zero_le_one])
    fun t lt => by simp only [coins' t lt]; exact mean B _
  simp only [prod_coins hB, prod_coins (Finset.union_subset hA hB)] at key
  exact le_antisymm (key.2 fun t t' eq lt => (both t t' eq lt).ge)
    (key.1 fun t t' eq lt => (both t t' eq lt).le)

end WhichStep.Replay
