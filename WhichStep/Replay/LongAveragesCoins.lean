module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Replay.LongAveragesStatement
public import WhichStep.Replay.ReplayKernel

/-! # Averages over long runs: the agent that tosses coins

The samplers here answer with the noise of the step and the first token of the run. So a replay with
another first token can be written down (`rollout_changed_of_first`), and the blame is a sum of one
chance for every step (`blame_coin`).

The lower bound uses the number of heads minus the number of tails in `T` tosses. The mean of its
square is `T`, and the mean of its fourth power is `3 * T ^ 2 - 2 * T`. So its square is at least
`T / 4` with probability at least `3 / 16` (`signs_spread`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Choice (boolSign boolSign_false boolSign_true)
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic bernoulliVec bernoulliVec_apply_false
  bernoulliVec_apply_true eventMass eventMass_def eventMass_mono
  expectation_uniformVec_abs_sign_sum_le fairCoin fairCoin_apply isProbVec_bernoulliVec
  isProbVec_fairCoin isProbVec_pushMass measureReal_cond_eq_div pushMass pushMass_integral
  sqrt_half_le_expectation_abs_sign_sum toMeasure toMeasure_real toMeasure_real_singleton
  uniformVec)
open Basic.Sampling (IsCalibrated MeasurableFibres)
open Basic.Sequence (before rollout rollout_eq_iff sum_cons traceMass traceMass_cons
  traceMass_nonneg traceMass_prod traceMass_sum)
open Basic.Processes (HasCommonState IsLongAverage isLongAverage_of_poisson)

universe u v

/-! ### Samplers that read the step and the first token -/

section FirstToken

variable {V : Type u} {U : Type v} {G : ℕ → Option V → U → V} {f : List V → U → V} {T : ℕ}

/-- The runs of a sampler that reads the step, the first token and the noise. -/
theorem rollout_of_first (read : ∀ h, f h = G h.length h.head?) (u : Fin (T + 1) → U)
    (s : Fin (T + 1) → V) :
    rollout f [] (T + 1) u = s ↔
      G 0 none (u 0) = s 0 ∧ ∀ i : Fin T, G (i + 1) (some (s 0)) (u i.succ) = s i.succ := by
  rw [rollout_eq_iff, Fin.forall_fin_succ]
  simp [read, before, List.ofFn_succ]

/-- The replays of such a sampler with another first token. -/
theorem rollout_changed_of_first (read : ∀ h, f h = G h.length h.head?) (a : V)
    (u : Fin (T + 1) → U) :
    rollout (changed f 0 a) [] (T + 1) u =
      Fin.cons a fun i : Fin T => G (i + 1) (some a) (u i.succ) := by
  rw [rollout_eq_iff, Fin.forall_fin_succ]
  refine ⟨by simp [changed, before], fun i => ?_⟩
  simp [changed, read, before, List.ofFn_succ]

end FirstToken

/-! ### The blame of coins -/

section Coins

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {T : ℕ}

/-- The average score after the first token is the share of heads. -/
theorem averageScore_coin (a : Bool) (y : Fin T → Bool) :
    averageScore coinState headsScore 2 T (List.ofFn (Fin.cons a y : Fin (T + 1) → Bool)) =
      (∑ i, if y i = true then 1 else 0) / T := by
  rw [averageScore, Finset.sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  have last : (List.take (2 + i) (List.ofFn (Fin.cons a y : Fin (T + 1) → Bool))).getLast? =
      some (y i) := by
    rw [List.getLast?_take, ite_eq_right (by omega), show 2 + (i : ℕ) - 1 = i + 1 by omega,
      List.getElem?_ofFn, dite_eq_left (by omega)]
    rfl
  simp only [headsScore, coinState, last, Option.some.injEq]

/-- **The blame of coins.** For a sampler that reads the step, the first token and the noise, the
blame of the first step is a sum over the later steps. The summand of a step is the chance that the
replay shows heads, given the token of the run. -/
theorem blame_coin {G : ℕ → Option Bool → U → Bool} {f : List Bool → U → Bool}
    (hf : IsSampler (fun _ => fairCoin) (T + 1) μ f) (read : ∀ h, f h = G h.length h.head?)
    (s : Fin (T + 1) → Bool) (a : Bool) :
    blame μ f (averageScore coinState headsScore 2 T) s 0 a =
      (∑ i : Fin T, 2 * μ.real ({x | G (i + 1) (some (s 0)) x = s i.succ} ∩
        {x | G (i + 1) (some a) x = true})) / T := by
  have pos (r : Fin (T + 1)) : 0 < (fun _ : List Bool => fairCoin) (before [] s r) (s r) := by simp
  have replay (u : Fin (T + 1) → U) : averageScore coinState headsScore 2 T
      (List.ofFn (rollout (changed f (0 : Fin (T + 1)) a) [] (T + 1) u)) =
        (∑ i : Fin T, {x | G (i + 1) (some a) x = true}.indicator 1 (u i.succ)) / T := by
    rw [Fin.val_zero, rollout_changed_of_first read, averageScore_coin]
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
  have fibre (i : Fin T) (z b : Bool) : MeasurableSet {x | G (i + 1) (some z) x = b} := by
    have := hf.fibres (z :: List.replicate i true) b
    rwa [read, List.length_cons, List.length_replicate, List.head?_cons] at this
  have mass (i : Fin T) (z b : Bool) : μ.real {x | G (i + 1) (some z) x = b} = 1 / 2 := by
    have := hf.law (z :: List.replicate i true) (by simp) b
    rwa [read, List.length_cons, List.length_replicate, List.head?_cons] at this
  have (r : Fin (T + 1)) : IsProbabilityMeasure (noiseGiven μ f s r) :=
    isProbabilityMeasure_noiseGiven hf pos r
  rw [blame, cond_tapeLaw_eq_pi μ hf.fibres s]
  simp only [replay]
  rw [integral_div, integral_finsetSum]
  · congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have eval := measurePreserving_eval (fun r : Fin (T + 1) => noiseGiven μ f s r) i.succ
    have event : (fun u : Fin (T + 1) → U =>
        {x | G (i + 1) (some a) x = true}.indicator (1 : U → ℝ) (u i.succ)) =
          (Function.eval i.succ ⁻¹' {x | G (i + 1) (some a) x = true}).indicator 1 := rfl
    rw [event, integral_indicator_one (eval.measurable (fibre i a true)),
      eval.measureReal_preimage (fibre i a true).nullMeasurableSet]
    have given : noiseGiven μ f s i.succ =
        ProbabilityTheory.cond μ {x | G (i + 1) (some (s 0)) x = s i.succ} := by
      rw [noiseGiven, dite_eq_left i.succ.isLt]
      simp only [read, before, List.nil_append, List.ofFn_succ, Fin.val_succ, List.take_succ_cons,
        List.length_cons, List.length_take, List.length_ofFn, List.head?_cons,
        min_eq_left i.isLt.le]
      rfl
    rw [given, measureReal_cond_eq_div _ (fibre i _ _), mass]
    ring
  · intro i _
    have eval := measurePreserving_eval (fun r : Fin (T + 1) => noiseGiven μ f s r) i.succ
    exact (integrable_const (1 : ℝ)).indicator (eval.measurable (fibre i a true))

/-- The number of heads as a real number. -/
theorem headCount_eq (s : Fin (T + 1) → Bool) :
    (headCount s : ℝ) = ∑ i : Fin T, if s i.succ = true then 1 else 0 := by
  rw [headCount, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i.succ <;> simp

/-- Twice the number of heads minus the number of tosses is a sum of signs. -/
theorem sum_boolSign_eq (s : Fin (T + 1) → Bool) :
    ∑ i : Fin T, (boolSign (s i.succ) : ℝ) = 2 * headCount s - T := by
  have : (T : ℝ) = ∑ _i : Fin T, 1 := by simp
  rw [headCount_eq, Finset.mul_sum, this, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases s i.succ <;> norm_num

end Coins

/-! ### The agent satisfies the conditions -/

/-- The two states of the coins after the first token `a`. -/
private def coinStates (a : Bool) : Set (Option Bool × Option Bool) :=
  {z | ∃ b, z = (some a, some b)}

private theorem coin_commonState (a : Bool) :
    HasCommonState (stepLaw (fun _ => fairCoin) coinNext) (coinStates a) (some a, some true) := by
  have next (b c : Bool) :
      0 < stepLaw (fun _ => fairCoin) coinNext (some a, some b) (some a, some c) := by
    cases c <;> simp [stepLaw, pushMass, coinNext]
  refine ⟨⟨_, true, rfl⟩, ?_, ?_⟩
  · rintro z ⟨b, rfl⟩ w pos
    by_contra out
    refine pos.ne' ?_
    rw [stepLaw, pushMass]
    refine Finset.sum_eq_zero fun c _ => ite_eq_right fun eq => out ⟨c, ?_⟩
    rw [← eq]
    rfl
  · rintro z ⟨b, rfl⟩
    exact Relation.ReflTransGen.single (next b true)

private theorem coin_longAverage (a : Bool) {z : Option Bool × Option Bool}
    (hz : z ∈ coinStates a) :
    IsLongAverage (stepLaw (fun _ => fairCoin) coinNext) headsScore z (1 / 2) := by
  have rows : IsRowStochastic (stepLaw (fun _ : Option Bool × Option Bool => fairCoin) coinNext) :=
    fun z => isProbVec_pushMass _ isProbVec_fairCoin
  refine isLongAverage_of_poisson rows (coin_commonState a) (h := headsScore) (fun z _ => ?_) hz
  have mean : ∑ w, stepLaw (fun _ => fairCoin) coinNext z w * headsScore w = 1 / 2 := by
    rw [stepLaw, pushMass_integral, Fintype.sum_bool]
    simp [headsScore, coinNext]
  rw [mean]
  ring

/-! ### Samplers with one table -/

/-- Two coins of one step: a fair one, and one that shows `true` with probability `θ`. -/
private noncomputable def twoCoins (θ : ℝ) (x : Bool × Bool) : ℝ :=
  fairCoin x.1 * bernoulliVec θ x.2

private theorem isProbVec_twoCoins {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    IsProbVec (twoCoins θ) := by
  have h := isProbVec_bernoulliVec hθ.1 hθ.2
  refine ⟨fun x => mul_nonneg (isProbVec_fairCoin.nonneg _) (h.nonneg _), ?_⟩
  simp only [twoCoins, Fintype.sum_prod_type, Fintype.sum_bool, fairCoin_apply,
    bernoulliVec_apply_true, bernoulliVec_apply_false]
  ring

/-- The answer of the sampler for `θ`: the fair coin, turned around if the first token is `false`
and the second coin shows `false`. -/
private def mixed (z : Option Bool) (x : Bool × Bool) : Bool :=
  if z = some false ∧ x.2 = false then !x.1 else x.1

/-- **A sampler for every `θ`.** -/
private theorem exists_coin_sampler {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (F : Option Bool × Option Bool → U → Bool),
      (∀ z, MeasurableFibres (F z)) ∧ (∀ z, IsCalibrated μ (F z) fairCoin) ∧
        ∀ (T : ℕ) (s : Fin (T + 1) → Bool), 0 < T →
          blame μ (fun h => F (coinState h)) (averageScore coinState headsScore 2 T) s 0 (!s 0) =
            1 / 2 + (2 * θ - 1) * (headCount s / T - 1 / 2) := by
  classical
  have prob := isProbVec_twoCoins hθ
  have read (E : Set (Bool × Bool)) : (toMeasure (twoCoins θ) prob).real E =
      ∑ x, if x ∈ E then twoCoins θ x else 0 := by
    rw [toMeasure_real, eventMass_def]
  have fibres (z : Option Bool × Option Bool) : MeasurableFibres (mixed z.1) := fun _ =>
    MeasurableSet.of_discrete
  have calibrated (z : Option Bool × Option Bool) :
      IsCalibrated (toMeasure (twoCoins θ) prob) (mixed z.1) fairCoin := by
    intro b
    rw [read]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.mem_ofPred_eq, mixed, twoCoins,
      fairCoin_apply, bernoulliVec_apply_true, bernoulliVec_apply_false]
    by_cases hz : z.1 = some false <;> cases b <;> simp [hz] <;> ring
  refine ⟨Bool × Bool, inferInstance, toMeasure (twoCoins θ) prob, inferInstance,
    fun z => mixed z.1, fibres, calibrated, fun T s hT => ?_⟩
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  rw [blame_coin (G := fun _ z => mixed z) ⟨fun h => fibres _, fun h _ => calibrated _⟩
    (fun h => rfl) s]
  have term (i : Fin T) : 2 * (toMeasure (twoCoins θ) prob).real
      ({x | mixed (some (s 0)) x = s i.succ} ∩ {x | mixed (some (!s 0)) x = true}) =
        (1 - θ) + (2 * θ - 1) * if s i.succ = true then 1 else 0 := by
    rw [read]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Set.mem_inter_iff, Set.mem_ofPred_eq,
      mixed, twoCoins, fairCoin_apply, bernoulliVec_apply_true, bernoulliVec_apply_false]
    cases s 0 <;> cases s i.succ <;> simp <;> ring
  simp only [term]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← headCount_eq, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp
  ring

/-- **One coin for all states.** If all states read the same coin, then every replay has the later
tokens of the run, and the blame is the share of heads in the run. -/
private theorem blame_same_coin (T : ℕ) (s : Fin (T + 1) → Bool) (a : Bool) :
    blame (toMeasure fairCoin isProbVec_fairCoin) (fun _ x => x)
      (averageScore coinState headsScore 2 T) s 0 a = headCount s / T := by
  classical
  have calibrated : IsCalibrated (toMeasure fairCoin isProbVec_fairCoin) (fun x => x) fairCoin :=
    fun b => toMeasure_real_singleton isProbVec_fairCoin b
  rw [blame_coin (G := fun _ _ x => x) ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ => calibrated⟩
    (fun _ => rfl) s, headCount_eq]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toMeasure_real, eventMass_def, Fintype.sum_bool]
  cases s i.succ <;> simp

/-! ### New tables at every step -/

/-- **A new table at every step.** Every run has a sampler with the blame `1` and one with the
blame `0`. -/
private theorem exists_changing_sampler {T : ℕ} (hT : 0 < T) (s : Fin (T + 1) → Bool) (v : Bool) :
    ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (_ : IsProbabilityMeasure μ)
      (F : ℕ → Option Bool × Option Bool → U → Bool),
      IsSampler (fun _ => fairCoin) (T + 1) μ (fun h => F h.length (coinState h)) ∧
        blame μ (fun h => F h.length (coinState h)) (averageScore coinState headsScore 2 T) s 0
          (!s 0) = if v then 1 else 0 := by
  classical
  let same (n : ℕ) : Bool := if hn : n < T + 1 then s ⟨n, hn⟩ == v else true
  let G (n : ℕ) (z : Option Bool) (x : Bool) : Bool :=
    if z = some false ∧ same n = false then !x else x
  have calibrated (n : ℕ) (z : Option Bool) :
      IsCalibrated (toMeasure fairCoin isProbVec_fairCoin) (G n z) fairCoin := by
    intro b
    have shape : G n z = if z = some false ∧ same n = false then (fun x => !x) else fun x => x := by
      funext x
      simp only [G]
      split <;> rfl
    rw [toMeasure_real, eventMass_def, Fintype.sum_bool, shape]
    by_cases c : z = some false ∧ same n = false
    · rw [ite_eq_left c]
      cases b <;> simp
    · rw [ite_eq_right c]
      cases b <;> simp
  have sampler : IsSampler (fun _ => fairCoin) (T + 1) (toMeasure fairCoin isProbVec_fairCoin)
      (fun h => G h.length (coinState h).1) :=
    ⟨fun _ _ => MeasurableSet.of_discrete, fun _ _ => calibrated _ _⟩
  refine ⟨Bool, inferInstance, toMeasure fairCoin isProbVec_fairCoin, inferInstance,
    fun n z => G n z.1, sampler, ?_⟩
  rw [blame_coin (G := G) sampler (fun _ => rfl) s]
  have term (i : Fin T) : 2 * (toMeasure fairCoin isProbVec_fairCoin).real
      ({x | G (i + 1) (some (s 0)) x = s i.succ} ∩ {x | G (i + 1) (some (!s 0)) x = true}) =
        if v then 1 else 0 := by
    have here : same (i + 1) = (s i.succ == v) := by
      simp only [same]
      rw [dite_eq_left (by omega)]
      rfl
    rw [toMeasure_real, eventMass_def, Fintype.sum_bool]
    simp only [G, here, Set.mem_inter_iff, Set.mem_ofPred_eq, fairCoin_apply]
    cases s 0 <;> cases s i.succ <;> cases v <;> simp
  simp only [term]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ (Nat.cast_pos.mpr hT).ne']

/-! ### The spread of the number of heads -/

/-- The mean square of a number plus the signs of `n` coins. -/
theorem sum_coins_sq (h : List Bool) (n : ℕ) (x : ℝ) :
    ∑ y : Fin n → Bool, traceMass (fun _ => fairCoin) h n y * (x + ∑ i, boolSign (y i)) ^ 2 =
      x ^ 2 + n := by
  induction n generalizing h x with
  | zero => simp
  | succ n ih =>
    have step (v : Bool) : ∑ y : Fin n → Bool, traceMass (fun _ => fairCoin) h (n + 1)
        (Fin.cons v y) * (x + ∑ i, boolSign ((Fin.cons v y : Fin (n + 1) → Bool) i)) ^ 2 =
          1 / 2 * ((x + boolSign v) ^ 2 + n) := by
      rw [← ih (h ++ [v]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [traceMass_cons, fairCoin_apply, Fin.sum_univ_succ, mul_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]
    rw [sum_cons, Fintype.sum_bool, step, step, boolSign_true, boolSign_false]
    push_cast
    ring

/-- The mean fourth power of a number plus the signs of `n` coins. -/
theorem sum_coins_four (h : List Bool) (n : ℕ) (x : ℝ) :
    ∑ y : Fin n → Bool, traceMass (fun _ => fairCoin) h n y * (x + ∑ i, boolSign (y i)) ^ 4 =
      x ^ 4 + 6 * x ^ 2 * n + 3 * n ^ 2 - 2 * n := by
  induction n generalizing h x with
  | zero => simp
  | succ n ih =>
    have step (v : Bool) : ∑ y : Fin n → Bool, traceMass (fun _ => fairCoin) h (n + 1)
        (Fin.cons v y) * (x + ∑ i, boolSign ((Fin.cons v y : Fin (n + 1) → Bool) i)) ^ 4 =
          1 / 2 * ((x + boolSign v) ^ 4 + 6 * (x + boolSign v) ^ 2 * n + 3 * n ^ 2 - 2 * n) := by
      rw [← ih (h ++ [v]), Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [traceMass_cons, fairCoin_apply, Fin.sum_univ_succ, mul_assoc]
      simp only [Fin.cons_zero, Fin.cons_succ, add_assoc]
    rw [sum_cons, Fintype.sum_bool, step, step, boolSign_true, boolSign_false]
    push_cast
    ring

private theorem spread_pointwise {n p : ℝ} (hn : 0 < n) (hp : 0 ≤ p) (S : ℝ) :
    p * S ^ 2 ≤ p * (n / 4) + 1 / (8 * n) * (p * S ^ 4) +
      2 * n * if n / 4 ≤ S ^ 2 then p else 0 := by
  have amgm : S ^ 2 ≤ 1 / (8 * n) * S ^ 4 + 2 * n := by
    rw [← sub_nonneg]
    have : 1 / (8 * n) * S ^ 4 + 2 * n - S ^ 2 = 1 / (8 * n) * (S ^ 2 - 4 * n) ^ 2 := by
      field_simp
      ring
    rw [this]
    positivity
  have fourth : 0 ≤ 1 / (8 * n) * (p * S ^ 4) := by positivity
  split_ifs with far
  · have := mul_le_mul_of_nonneg_left amgm hp
    nlinarith [mul_nonneg hp hn.le]
  · have := mul_le_mul_of_nonneg_left (not_le.mp far).le hp
    linarith

/-- **The number of heads spreads.** For `n` coins the square of the number of heads minus the
number of tails is at least `n / 4` with probability at least `3 / 16`. -/
theorem signs_spread (h : List Bool) {n : ℕ} (hn : 0 < n) :
    3 / 16 ≤ eventMass (traceMass (fun _ => fairCoin) h n)
      {y | (n : ℝ) / 4 ≤ (∑ i, boolSign (y i)) ^ 2} := by
  classical
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have nonneg := traceMass_nonneg (fun _ : List Bool => fairCoin)
    (fun _ => isProbVec_fairCoin.nonneg) h n
  have one := sum_coins_sq h n 0
  have four := sum_coins_four h n 0
  have total : ∑ y : Fin n → Bool, traceMass (fun _ => fairCoin) h n y = 1 :=
    traceMass_sum (fun _ => isProbVec_fairCoin.sum_eq_one) h n
  simp only [zero_add] at one four
  have pointwise (y : Fin n → Bool) : traceMass (fun _ => fairCoin) h n y *
      (∑ i, (boolSign (y i) : ℝ)) ^ 2 ≤ traceMass (fun _ => fairCoin) h n y * (n / 4) +
        1 / (8 * n) * (traceMass (fun _ => fairCoin) h n y * (∑ i, boolSign (y i)) ^ 4) +
        2 * n * if y ∈ {y : Fin n → Bool | (n : ℝ) / 4 ≤ (∑ i, boolSign (y i)) ^ 2} then
          traceMass (fun _ => fairCoin) h n y else 0 :=
    spread_pointwise hn' (nonneg y) _
  have sum := Finset.sum_le_sum fun y (_ : y ∈ Finset.univ) => pointwise y
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
    ← Finset.mul_sum, total, one, four, ← eventMass_def] at sum
  have simple : 1 / (8 * (n : ℝ)) * (0 ^ 4 + 6 * 0 ^ 2 * n + 3 * n ^ 2 - 2 * n) ≤ 3 * n / 8 := by
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    nlinarith
  have : (n : ℝ) * (3 / 8) ≤ n * (2 * eventMass (traceMass (fun _ => fairCoin) h n)
      {y | (n : ℝ) / 4 ≤ (∑ i, boolSign (y i)) ^ 2}) := by
    linarith
  linarith [le_of_mul_le_mul_left this hn']

/-- All sequences of coins are equally likely. -/
private theorem traceMass_coins (h : List Bool) {n : ℕ} (y : Fin n → Bool) :
    traceMass (fun _ => fairCoin) h n y = uniformVec (Fin n → Bool) y := by
  rw [traceMass_prod]
  simp

/-- The mean of a function of the later coins does not depend on the first token. -/
private theorem sum_later_coins (T : ℕ) (F : (Fin T → Bool) → ℝ) :
    ∑ s : Fin (T + 1) → Bool, traceMass (fun _ => fairCoin) [] (T + 1) s * F (Fin.tail s) =
      expectation (uniformVec (Fin T → Bool)) F := by
  have step (v : Bool) : ∑ y : Fin T → Bool, traceMass (fun _ => fairCoin) [] (T + 1)
      (Fin.cons v y) * F (Fin.tail (Fin.cons v y : Fin (T + 1) → Bool)) =
        1 / 2 * expectation (uniformVec (Fin T → Bool)) F := by
    rw [expectation, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [traceMass_cons, fairCoin_apply, traceMass_coins, Fin.tail_cons, mul_assoc]
  rw [sum_cons, Fintype.sum_bool, step, step]
  ring

/-- **The mean length of the interval.** -/
private theorem mean_length {T : ℕ} (hT : 0 < T) :
    ∑ s : Fin (T + 1) → Bool, traceMass (fun _ => fairCoin) [] (T + 1) s *
      (|2 * (headCount s : ℝ) - T| / T) ∈ Set.Icc (0.7 / √(T : ℝ)) (0.8 / √T + 1 / T) := by
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have root : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT'
  have shape (s : Fin (T + 1) → Bool) : |2 * headCount s - (T : ℝ)| / T =
      (fun y : Fin T → Bool => |∑ i, 1 / (T : ℝ) * boolSign (y i)|) (Fin.tail s) := by
    simp only [Fin.tail]
    rw [← Finset.mul_sum, sum_boolSign_eq, abs_mul, abs_of_pos (one_div_pos.mpr hT'),
      div_eq_inv_mul, one_div]
  simp only [shape]
  rw [sum_later_coins T fun y => |∑ i, 1 / (T : ℝ) * boolSign (y i)|]
  have squares : ∑ _i : Fin T, (1 / (T : ℝ)) ^ 2 = 1 / (T : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  constructor
  · refine le_trans ?_ (sqrt_half_le_expectation_abs_sign_sum fun _ : Fin T => 1 / (T : ℝ))
    rw [squares]
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, Real.sq_sqrt hT'.le, div_div, div_le_div_iff₀ hT' (by positivity)]
    nlinarith
  · refine (expectation_uniformVec_abs_sign_sum_le (fun _ : Fin T => 1 / (T : ℝ))
      (one_div_pos.mpr hT').le fun _ => (abs_of_pos (one_div_pos.mpr hT')).le).trans ?_
    rw [squares, Real.sqrt_div zero_le_one, Real.sqrt_one, mul_one_div]
    refine add_le_add_left (div_le_div_of_nonneg_right ?_ root.le) _
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [Real.pi_gt_d2]

/-- **Coins.** -/
theorem longAveragesCoins : LongAveragesCoins := by
  classical
  refine ⟨fun a => ⟨coinStates a, _, coin_commonState a, ?_, fun z hz => coin_longAverage a hz⟩,
    fun θ hθ => exists_coin_sampler hθ, fun T hT => mean_length hT,
    ⟨Bool, inferInstance, toMeasure fairCoin isProbVec_fairCoin, inferInstance, fun _ x => x,
      fun _ _ => MeasurableSet.of_discrete,
      fun _ b => toMeasure_real_singleton isProbVec_fairCoin b, fun T a hT => ?_⟩,
    fun T s hT v hv => ?_⟩
  · exact ⟨a, rfl⟩
  · have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr hT
    have root : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT'
    have square : √(T : ℝ) ^ 2 = T := Real.sq_sqrt hT'.le
    have nonneg := traceMass_nonneg (fun _ : List Bool => fairCoin)
      (fun _ => isProbVec_fairCoin.nonneg) [] (T + 1)
    have spread := signs_spread [] hT
    have eq : eventMass (traceMass (fun _ => fairCoin) [] T)
        {y | (T : ℝ) / 4 ≤ (∑ i, boolSign (y i)) ^ 2} =
          eventMass (traceMass (fun _ => fairCoin) [] (T + 1))
            {s | (T : ℝ) / 4 ≤ (∑ i, boolSign (Fin.tail s i)) ^ 2} := by
      have later := sum_later_coins T fun y =>
        if (T : ℝ) / 4 ≤ (∑ i, boolSign (y i)) ^ 2 then 1 else 0
      rw [eventMass_def, eventMass_def]
      simp only [Set.mem_ofPred_eq, traceMass_coins, expectation, mul_ite, mul_one,
        mul_zero] at later ⊢
      exact later.symm
    rw [eq] at spread
    refine spread.trans (eventMass_mono nonneg fun s hs => ?_)
    simp only [Set.mem_ofPred_eq, blame_same_coin, Fin.tail, sum_boolSign_eq] at hs ⊢
    have half : √(T : ℝ) / 2 ≤ |2 * (headCount s : ℝ) - T| := by
      by_contra! small
      have product := mul_self_lt_mul_self (abs_nonneg _) small
      rw [abs_mul_abs_self] at product
      have quarter : √(T : ℝ) / 2 * (√T / 2) = T / 4 := by
        rw [div_mul_div_comm, ← sq, square]
        norm_num
      rw [quarter, ← sq] at product
      exact absurd hs product.not_ge
    have share : |(headCount s : ℝ) / T - 1 / 2| = |2 * (headCount s : ℝ) - T| / (2 * T) := by
      rw [show (headCount s : ℝ) / T - 1 / 2 = (2 * headCount s - T) / (2 * T) by field_simp,
        abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * T)]
    rw [share, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · rcases hv with rfl | rfl
    · simpa using exists_changing_sampler hT s false
    · simpa using exists_changing_sampler hT s true

end WhichStep.Replay
