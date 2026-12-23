module

public import WhichStep.Replay.LooksMethod

/-! # One copy can cost more than the linear program says

Step `0` is changed, and one step comes after it. It took a token of probability `1 / 2`. A call
that returns two tokens for the history of this step costs `1`. So one call shows two noises, and on
average one of them fits. The linear program therefore charges `1` per copy. But with probability
`1 / 4` neither of the two noises fits, and then a method that needs one copy has to call again. So
one copy costs `4 / 3` on average. No method that almost surely finds a fitting noise pays less
(`oneCopy_le`), and the method that calls again until a noise fits pays no more
(`oneCopy_attained`).

* `lintegral_no_fit`: the chance that none of `k` noises fits is `(1 - α) ^ k`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory ProbabilityTheory Set
open Basic.Sequence (TokenKernel before)
open Basic.Feasibility
open Basic.Testing
open scoped ENNReal

universe u v

variable {V : Type u} {U : Type v} [Fintype V] [DecidableEq V] [MeasurableSpace U]
  {K : TokenKernel V} {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- The chance that none of the `k` noises of one call fits. -/
theorem lintegral_no_fit {T : ℕ} {s : Fin T → V} (sampler : IsSampler K T μ f) (r : Fin T) (k : ℕ) :
    ∫⁻ ω, (if fitCount s r ((Look.tokens r k).read f s ω).1 = 0 then 1 else 0) ∂supply μ T =
      ENNReal.ofReal ((1 - taken K s r) ^ k) := by
  let _ : MeasurableSpace (Table V T) := ⊤
  let _ : MeasurableSpace (List (Table V T)) := ⊤
  have fib := sampler.fibres
  have hα := taken_mem_Icc (s := s) sampler r
  induction k with
  | zero => simp [Look.tokens, Look.read, fitCount]
  | succ k ih =>
    have first := lintegral_read_trial (S := Unit) (P := fun _ => supply μ T)
      (step := fun _ _ => ()) (s := s) (isRenewing_plain fib) fib
      (G := fun p => if fitCount s r p.1 = 0 then 1 else 0)
      ((Measurable.of_discrete (f := fun l : List (Table V T) =>
        if fitCount s r l = 0 then (1 : ℝ≥0∞) else 0)).comp measurable_fst) r
      (fun _ => Look.tokens r k) ()
    refine first.trans ?_
    have next : Measurable fun ω : Fin T → ℕ → U => ω r 0 :=
      (measurable_pi_apply 0).comp (measurable_pi_apply r)
    have event : MeasurableSet {ω : Fin T → ℕ → U | f (before [] s r) (ω r 0) = s r} :=
      next (fib (before [] s r) (s r))
    have inner (ω : Fin T → ℕ → U) : ∫⁻ ω', (if fitCount s r (tableOf f r (ω r 0) ::
        ((Look.tokens r k).read f s ω').1) = 0 then (1 : ℝ≥0∞) else 0) ∂supply μ T =
        {ω : Fin T → ℕ → U | f (before [] s r) (ω r 0) = s r}ᶜ.indicator
          (fun _ => ENNReal.ofReal ((1 - taken K s r) ^ k)) ω := by
      by_cases h : f (before [] s r) (ω r 0) = s r
      · rw [indicator_of_notMem (by simpa using h)]
        simp [fitCount, tableOf, recorded, h]
      · rw [indicator_of_mem (by simpa using h), ← ih]
        refine lintegral_congr fun ω' => ?_
        simp [fitCount, tableOf, recorded, h]
    simp only [inner]
    rw [lintegral_indicator_const event.compl, prob_compl_eq_one_sub event,
      supply_fits sampler r, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hα.1,
      ← ENNReal.ofReal_mul (pow_nonneg (sub_nonneg.mpr hα.2) k), pow_succ]

/-- **The linear program charges `1` per copy.** -/
theorem leastPrice_two_tokens {α : Fin 2 → ℝ} (h : α 1 = 1 / 2) :
    leastPrice (fun _ : Unit => (1 : ℝ)) (fun _ => (Look.tokens (1 : Fin 2) 2).brings α)
      (fun r => if 0 < r then 1 / α r else 0) = 1 := by
  have mix : IsMix (fun _ : Unit => (Look.tokens (1 : Fin 2) 2).brings α)
      (fun r => if 0 < r then 1 / α r else 0) fun _ => 1 := by
    refine ⟨fun _ => zero_le_one, fun r => ?_⟩
    fin_cases r <;> simp [Look.brings_tokens, h]
  have values : IsValues (fun _ : Unit => (1 : ℝ)) (fun _ => (Look.tokens (1 : Fin 2) 2).brings α)
      ![0, 1 / 2] := by
    refine ⟨fun r => ?_, fun _ => ?_⟩
    · fin_cases r <;> simp
    · simp [Look.brings_tokens]
  rw [leastPrice_eq_of_values values mix]
  · simp
  · simp [h]

variable {s : Fin 2 → V}

/-- **One copy costs at least `4 / 3`.** The only look for sale is a call that returns two tokens
for the history of step `1`, at the price `1`. A method that almost surely finds a fitting noise of
step `1` pays on average at least `4 / 3`. -/
theorem oneCopy_le (sampler : IsSampler K 2 μ f) (h : taken K s (1 : Fin 2) = 1 / 2)
    {M : LookMethod V 2 Unit}
    (enough : ∀ᵐ ω ∂supply μ 2, ∃ n, 1 ≤ fitCount s 1
      ((seen (carryOut (fun _ => Look.tokens 1 2) f s) M [] ω n).flatMap Prod.snd)) :
    ENNReal.ofReal (4 / 3) ≤
      ∫⁻ ω, pays (fun _ => Look.tokens 1 2) (fun _ => 1) f s M ω ∂supply μ 2 := by
  let _ : MeasurableSpace (Table V 2) := ⊤
  let _ : MeasurableSpace (List (Table V 2)) := ⊤
  have fib := sampler.fibres
  set menu : Unit → Look 2 := fun _ => Look.tokens 1 2 with hmenu
  let φ (l : List (Table V 2)) : ℝ≥0∞ := if fitCount s 1 l = 0 then 0 else 1
  have chance : ∫⁻ ω, φ ((Look.tokens (1 : Fin 2) 2).read f s ω).1 ∂supply μ 2 =
      ENNReal.ofReal (3 / 4) := by
    have none := lintegral_no_fit (s := s) sampler 1 2
    have both : ∫⁻ ω, φ ((Look.tokens (1 : Fin 2) 2).read f s ω).1 ∂supply μ 2 +
        ∫⁻ ω, (if fitCount s 1 ((Look.tokens (1 : Fin 2) 2).read f s ω).1 = 0 then 1 else 0)
          ∂supply μ 2 = 1 := by
      have meas : Measurable fun ω : Fin 2 → ℕ → U =>
          φ ((Look.tokens (1 : Fin 2) 2).read f s ω).1 :=
        (Measurable.of_discrete (f := φ)).comp (measurable_read fib _).fst
      rw [← lintegral_add_left meas]
      calc _ = ∫⁻ _, 1 ∂supply μ 2 := lintegral_congr fun ω => by
            simp only [φ]
            split_ifs <;> simp
        _ = 1 := by simp
    rw [none, h, show (1 - 1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num] at both
    have quarter : ENNReal.ofReal (3 / 4) + ENNReal.ofReal (1 / 4) = 1 := by
      rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp (both.trans quarter.symm)
  have mean := meanOfTotal (isRenewing_carryOut (s := s) (isRenewing_plain (μ := μ) fib) fib menu)
    (φ := fun _ l => φ l) (m := Sum.elim (fun _ => ENNReal.ofReal (3 / 4)) fun _ => 0) (by
      rintro _ (_ | r)
      · exact chance
      · simp [carryOut, φ, fitCount]) () M
  rw [Fintype.sum_sum_type] at mean
  simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
    Finset.univ_unique, Finset.sum_singleton] at mean
  have one : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 4) *
      ∫⁻ ω, asked (carryOut menu f s) M (.inl ()) ω ∂supply μ 2 := by
    refine le_trans ?_ mean.le
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂supply μ 2 := by simp
      _ ≤ _ := lintegral_mono_ae (enough.mono fun ω ⟨n, hn⟩ => ?_)
    refine le_trans ?_ (le_iSup _ n)
    obtain ⟨τ, hτ, fit⟩ := List.countP_pos_iff.mp hn
    obtain ⟨p, hp, hτp⟩ := List.mem_flatMap.mp hτ
    have big : φ p.2 = 1 := ite_eq_right (List.countP_pos_iff.mpr ⟨τ, hτp, fit⟩).ne'
    calc (1 : ℝ≥0∞) = φ p.2 := big.symm
      _ ≤ _ := List.single_le_sum (fun _ _ => zero_le) _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  have price : ∫⁻ ω, pays menu (fun _ => 1) f s M ω ∂supply μ 2 =
      ∫⁻ ω, asked (carryOut menu f s) M (.inl ()) ω ∂supply μ 2 := by
    simp [pays]
  rw [price]
  calc ENNReal.ofReal (4 / 3) = ENNReal.ofReal (4 / 3) * 1 := (mul_one _).symm
    _ ≤ ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (3 / 4) *
          ∫⁻ ω, asked (carryOut menu f s) M (.inl ()) ω ∂supply μ 2) := by gcongr
    _ = _ := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- The method that calls again until a noise of step `1` has fitted. -/
noncomputable def callAgain (s : Fin 2 → V) : LookMethod V 2 Unit := fun past =>
  if fitCount s 1 (past.flatMap Prod.snd) = 0 then .inl (.inl ()) else .inr 0

/-- **One copy costs no more than `4 / 3`.** The method that calls again until a noise has fitted
finds a fitting noise almost surely, and it pays on average at most `4 / 3`. -/
theorem oneCopy_attained (sampler : IsSampler K 2 μ f) (h : taken K s (1 : Fin 2) = 1 / 2) :
    (∀ᵐ ω ∂supply μ 2, ∃ n, 1 ≤ fitCount s 1
      ((seen (carryOut (fun _ => Look.tokens 1 2) f s) (callAgain s) [] ω n).flatMap Prod.snd)) ∧
    ∫⁻ ω, pays (fun _ => Look.tokens 1 2) (fun _ => 1) f s (callAgain s) ω ∂supply μ 2 ≤
      ENNReal.ofReal (4 / 3) := by
  let _ : MeasurableSpace (Table V 2) := ⊤
  let _ : MeasurableSpace (List (Table V 2)) := ⊤
  have fib := sampler.fibres
  set menu : Unit → Look 2 := fun _ => Look.tokens 1 2 with hmenu
  have renew := isRenewing_carryOut (s := s) (isRenewing_plain (μ := μ) fib) fib menu
  let G (past : List ((Unit ⊕ Fin 2) × List (Table V 2))) : ℝ≥0∞ :=
    if fitCount s 1 (past.flatMap Prod.snd) = 0 then ENNReal.ofReal (4 / 3) else 0
  have bound := lintegral_sum_mul_asked_le (P := fun _ : Unit => supply μ 2) (M := callAgain s)
    renew (cost := fun _ => 1) (G := G) (by
      rintro _ past j ask
      by_cases none : fitCount s 1 (past.flatMap Prod.snd) = 0
      · obtain rfl : Sum.inl () = j := by
          rw [callAgain, ite_eq_left none] at ask
          exact Sum.inl_injective ask
        have new (ω : Fin 2 → ℕ → U) : G ((.inl (), (carryOut menu f s (.inl ()) ω).1) :: past) =
            ENNReal.ofReal (4 / 3) *
              if fitCount s 1 ((Look.tokens (1 : Fin 2) 2).read f s ω).1 = 0 then 1 else 0 := by
          simp only [G, List.flatMap_cons, fitCount_append, none, add_zero, carryOut, hmenu,
            mul_ite, mul_one, mul_zero]
        simp only [new]
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_no_fit sampler, h,
          ← ENNReal.ofReal_mul (by norm_num)]
        simp only [G, none, ite_true]
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal (by norm_num)
      · rw [callAgain, ite_eq_right none] at ask
        exact absurd ask Sum.inr_ne_inl) ()
  have start : G [] = ENNReal.ofReal (4 / 3) := by simp [G, fitCount]
  simp only [one_mul, start] at bound
  constructor
  · filter_upwards [ae_exists_stop (P := fun _ : Unit => supply μ 2) (σ := ()) renew
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top bound)] with ω stop
    obtain ⟨n, x, stop⟩ := stop
    refine ⟨n, Nat.one_le_iff_ne_zero.mpr fun none => ?_⟩
    rw [callAgain, ite_eq_left none] at stop
    exact Sum.inl_ne_inr stop
  · refine le_trans (lintegral_mono fun ω => ?_) bound
    rw [Fintype.sum_sum_type]
    simp [pays]

end WhichStep.Replay.Examples
