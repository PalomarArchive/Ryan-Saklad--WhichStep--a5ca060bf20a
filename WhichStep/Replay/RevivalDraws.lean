module

public import WhichStep.Replay.BlameCorollaries
public import WhichStep.Replay.Revival

/-! # How many draws a lost run takes: all steps at once, and on average over the runs

`Revival` brings a lost run back one step at a time. It draws noises for step `r` until the answer
to the recorded history is the recorded token, and this takes `1 / α r` draws on average, where
`α r` is the probability of the token.

* `integral_attempts`: one can also rerun all steps after the first `m` at once, until the whole
  rest of the run comes back. This takes `1 / Π` reruns on average, where `Π` is the product of the
  probabilities of the later tokens.
* `attempts_and_draws_half`, `attempts_and_draws_twenty`: for `n` later tokens of probability `1/2`
  these are `2 ^ n` reruns, but step by step `2 * n` draws are enough. For `20` tokens this is
  about a million against `40`.
* `integral_draws_over_runs`: a rare token costs many draws, but it is rare. On average over the
  runs, a step costs as many draws as it has possible tokens. If every token is always possible,
  this is the size of the vocabulary (`integral_draws_over_runs_eq_card`).

The tool for the last part is `sum_traceMass_mul_step`: in the mean over all runs, the token of a
step can be replaced by the mean over its next-token law. Everything is exact real arithmetic.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open scoped Finset
open Basic.Decision (integral_comp_eq_sum_fibres)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before before_succ before_zero measurableFibres_rollout rollout
  sum_cons tapeLaw traceMass traceMass_cons traceMass_prod traceMass_sum)

universe u v

/-! ### Means over all runs -/

section Runs

variable {V : Type u} {K : TokenKernel V} {n : ℕ}

/-- **The mean over all runs of a function of one step.** The token of step `r` is drawn from the
next-token law at the history before it. So a function of this history and this token has the same
mean as its mean over the next-token law. -/
theorem sum_traceMass_mul_step [Fintype V] (hK : IsRowStochastic K) (F : List V → V → ℝ)
    (h : List V) (r : Fin n) :
    ∑ x, traceMass K h n x * F (before h x r) (x r) =
      ∑ x, traceMass K h n x * ∑ b, K (before h x r) b * F (before h x r) b := by
  induction n generalizing h with
  | zero => exact r.elim0
  | succ n ih =>
    rw [sum_cons, sum_cons]
    simp only [traceMass_cons, mul_assoc, ← Finset.mul_sum]
    refine Fin.cases ?_ (fun r => ?_) r
    · have total (g : List V) : ∑ w, traceMass K g n w = 1 :=
        traceMass_sum (fun h => (hK h).sum_eq_one) g n
      simp only [before_zero, Fin.cons_zero, ← Finset.sum_mul, total, one_mul,
        (hK h).sum_eq_one]
    · refine Finset.sum_congr rfl fun v _ => congrArg _ ?_
      simpa only [before_succ, Fin.cons_zero, Fin.tail_cons, Fin.cons_succ] using ih (h ++ [v]) r

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {T : ℕ} {h : List V}

/-- A run of a sampler that starts after `h` has the law that the kernel gives it. -/
theorem IsSampler.run_law (hf : IsSampler K T μ f) (fits : h.length + n ≤ T) (x : Fin n → V) :
    (tapeLaw μ n).real {w | rollout f h n w = x} = traceMass K h n x := by
  have box := tapeLaw_real_rollouts μ (fun _ : Unit => f) (fun _ => h) n fun _ => x
  simp only [forall_const] at box
  rw [box, traceMass_prod]
  refine Finset.prod_congr rfl fun r _ => hf.law _ ?_ _
  simp only [before, List.length_append, List.length_take, List.length_ofFn]
  omega

/-- The mean of a function of a run is a sum over all paths. -/
theorem IsSampler.integral_rollout [Fintype V] (hf : IsSampler K T μ f) (fits : h.length + n ≤ T)
    (F : (Fin n → V) → ℝ) :
    ∫ w, F (rollout f h n w) ∂tapeLaw μ n = ∑ x, traceMass K h n x * F x := by
  rw [integral_comp_eq_sum_fibres (measurableFibres_rollout f hf.fibres h n) F]
  exact Finset.sum_congr rfl fun x _ => by rw [hf.run_law fits x]

end Runs

/-! ### What a kept noise shows -/

/-- **The answers of a kept noise.** Bring the noise of a step of a run of positive probability
back, and show it to any other history `h` at this step. The answer has the law that the lost noise
gives it: the law of the answer to `h`, given that the same noise gives the run its token. -/
theorem measureReal_kept_answer {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V}
    {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (hf : IsSampler K T μ f) {h : List V}
    (hh : h.length < T) (b : V) :
    (tapeLaw (freshNoise μ) T).real {ω | f h (kept f s ω ⟨h.length, hh⟩) = b} =
      posteriorKernel μ f s f h b := by
  have : IsProbabilityMeasure (freshNoise μ) := inferInstance
  have prob (r : Fin T) : IsProbabilityMeasure (noiseGiven μ f s r) :=
    isProbabilityMeasure_noiseGiven hf pos r
  have cell : MeasurableSet {u : Fin T → U | f h (u ⟨h.length, hh⟩) = b} :=
    (hf.fibres h b).preimage (measurable_pi_apply (⟨h.length, hh⟩ : Fin T))
  have moved := map_measureReal_apply (μ := tapeLaw (freshNoise μ) T)
    (measurable_kept hf.fibres s) cell
  rw [map_kept pos hf, cond_tapeLaw_eq_pi μ hf.fibres s] at moved
  refine moved.symm.trans ?_
  have one := map_measureReal_apply (μ := Measure.pi fun r : Fin T => noiseGiven μ f s r)
    (measurable_pi_apply (⟨h.length, hh⟩ : Fin T)) (hf.fibres h b)
  rw [(measurePreserving_eval (fun r : Fin T => noiseGiven μ f s r) ⟨h.length, hh⟩).map_eq] at one
  exact one.symm

/-! ### All later steps at once -/

section Attempts

variable {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V} {U : Type v}
  [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- The transcript of a rerun that keeps the first `m` tokens of the run `s` and draws all later
tokens afresh, with the noises `w`. -/
def rerunFrom (f : List V → U → V) (s : Fin T → V) (m : ℕ) (w : Fin (T - m) → U) : List V :=
  (List.ofFn s).take m ++ List.ofFn (rollout f ((List.ofFn s).take m) (T - m) w)

omit [MeasurableSpace U] in
/-- A rerun is the run again if its new tokens are those of the run. -/
private theorem rerunFrom_eq_iff (m : ℕ) (w : Fin (T - m) → U) :
    rerunFrom f s m w = List.ofFn s ↔
      rollout f ((List.ofFn s).take m) (T - m) w =
        fun i : Fin (T - m) => s ⟨m + i, by omega⟩ := by
  have rest : (List.ofFn s).drop m = List.ofFn fun i : Fin (T - m) => s ⟨m + i, by omega⟩ := by
    apply List.ext_getElem <;> simp
  rw [rerunFrom, ← List.ofFn_injective.eq_iff, ← rest]
  refine Iff.trans ?_ (List.append_right_inj ((List.ofFn s).take m))
  rw [List.take_append_drop]

/-- The chance that a rerun that keeps `m` tokens is the run again is the product of the
probabilities of the later tokens. -/
theorem measureReal_rerunFrom_eq (hf : IsSampler K T μ f) (s : Fin T → V) (m : ℕ) :
    (tapeLaw μ (T - m)).real {w | rerunFrom f s m w = List.ofFn s} =
      ∏ r ∈ Finset.Ico m T, taken K s r := by
  rcases le_total T m with le | le
  · have empty : T - m = 0 := by omega
    have all : {w : Fin (T - m) → U | rerunFrom f s m w = List.ofFn s} = Set.univ := by
      ext w
      simp only [rerunFrom_eq_iff, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact funext fun i => absurd i.isLt (by omega)
    rw [all, Finset.Ico_eq_empty (by omega), Finset.prod_empty, probReal_univ]
  · simp only [rerunFrom_eq_iff]
    have fits : ((List.ofFn s).take m).length + (T - m) ≤ T := by
      simp only [List.length_take, List.length_ofFn]
      omega
    rw [hf.run_law fits, traceMass_prod, Finset.prod_Ico_eq_prod_range, Finset.prod_range]
    refine Finset.prod_congr rfl fun i _ => ?_
    have lt : m + i.val < T := by omega
    have past : before ((List.ofFn s).take m) (fun i : Fin (T - m) => s ⟨m + i, by omega⟩) i =
        before [] s ⟨m + i, lt⟩ := by
      have rest : (List.ofFn fun i : Fin (T - m) => s ⟨m + i, by omega⟩) =
          (List.ofFn s).drop m := by
        apply List.ext_getElem <;> simp
      simp only [before, rest, List.nil_append, List.take_add]
    rw [taken, dite_eq_left lt, past]

/-- **Waiting until the whole rest comes back.** Let the run have positive probability. Keep its
first `m` tokens and rerun all later steps on fresh noise, until the whole rest of the run comes
back at once. This takes `1 / Π` reruns on average, where `Π` is the product of the probabilities of
the later tokens. -/
theorem integral_attempts (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (m : ℕ) :
    ∫ ω, (((sInf {n | rerunFrom f s m (ω n) = List.ofFn s} : ℕ) : ℝ) + 1)
        ∂freshNoise (tapeLaw μ (T - m)) = 1 / ∏ r ∈ Finset.Ico m T, taken K s r := by
  have meas : MeasurableSet {w | rerunFrom f s m w = List.ofFn s} := by
    simp only [rerunFrom_eq_iff]
    exact measurableFibres_rollout f hf.fibres _ _ _
  have chance := measureReal_rerunFrom_eq hf s m
  have possible : tapeLaw μ (T - m) {w | rerunFrom f s m w = List.ofFn s} ≠ 0 := by
    intro zero
    rw [measureReal_def, zero, ENNReal.toReal_zero] at chance
    exact (Finset.prod_pos fun r _ => taken_pos pos r).ne chance
  rw [← chance]
  exact integral_firstIndex _ meas possible

/-- **All at once or step by step.** Let the run have `n` more tokens after the first `m`, each of
probability `1 / 2`. The whole rest comes back after `2 ^ n` reruns on average. Step by step all
noises come back after `2 * n` draws on average. -/
theorem attempts_and_draws_half (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {m n : ℕ} (hT : T = m + n)
    (half : ∀ r : Fin T, m ≤ r.val → K (before [] s r) (s r) = 1 / 2) :
    ∫ ω, (((sInf {n | rerunFrom f s m (ω n) = List.ofFn s} : ℕ) : ℝ) + 1)
        ∂freshNoise (tapeLaw μ (T - m)) = 2 ^ n ∧
      ∫ ω, ∑ r : Fin T with m ≤ r.val, ((firstFit f s ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T =
        2 * n := by
  subst hT
  constructor
  · rw [integral_attempts hf pos m,
      Finset.prod_congr rfl (g := fun _ => (1 / 2 : ℝ)) fun r hr => ?_]
    · simp
    · obtain ⟨low, high⟩ := Finset.mem_Ico.mp hr
      rw [taken, dite_eq_left high, half ⟨r, high⟩ low]
  · rw [meanDraws pos hf, Finset.sum_congr rfl (g := fun _ => (2 : ℝ)) fun r hr => ?_]
    · rw [Finset.sum_filter, Fin.sum_univ_add, Finset.sum_eq_zero fun i _ => ite_eq_right (by simp)]
      simp [mul_comm]
    · rw [half r (Finset.mem_filter.mp hr).2]
      norm_num

/-- **A million reruns or forty draws.** For twenty later tokens of probability `1 / 2` the whole
rest comes back after `2 ^ 20 = 1048576` reruns on average, and step by step after `40` draws. -/
theorem attempts_and_draws_twenty (hf : IsSampler K T μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) {m : ℕ} (hT : T = m + 20)
    (half : ∀ r : Fin T, m ≤ r.val → K (before [] s r) (s r) = 1 / 2) :
    ∫ ω, (((sInf {n | rerunFrom f s m (ω n) = List.ofFn s} : ℕ) : ℝ) + 1)
        ∂freshNoise (tapeLaw μ (T - m)) = 1048576 ∧
      ∫ ω, ∑ r : Fin T with m ≤ r.val, ((firstFit f s ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T =
        40 := by
  obtain ⟨once, steps⟩ := attempts_and_draws_half hf pos hT half
  exact ⟨once.trans (by norm_num), steps.trans (by norm_num)⟩

end Attempts

/-! ### On average over the runs -/

section OverRuns

variable {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {U : Type v} [MeasurableSpace U]
  {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

open Classical in
/-- **A step costs as many draws as it has possible tokens.** Let the sampler draw a run, and then
bring back the noise of step `r` from fresh noises. The number of draws, on average over the runs
and over the fresh noises, is the mean number of tokens that are possible at this step. -/
theorem integral_draws_over_runs (hK : IsRowStochastic K) (hf : IsSampler K T μ f) (r : Fin T) :
    ∫ u, ∫ ω, ((firstFit f (rollout f [] T u) ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T
        ∂tapeLaw μ T =
      ∫ u, (#{b | K (before [] (rollout f [] T u) r) b ≠ 0} : ℝ) ∂tapeLaw μ T := by
  have fits : ([] : List V).length + T ≤ T := by simp
  rw [hf.integral_rollout fits fun x => ∫ ω, ((firstFit f x ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T,
    hf.integral_rollout fits fun x => (#{b | K (before [] x r) b ≠ 0} : ℝ)]
  calc _ = ∑ x, traceMass K [] T x * (1 / K (before [] x r) (x r)) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        by_cases zero : traceMass K [] T x = 0
        · rw [zero, zero_mul, zero_mul]
        · rw [traceMass_prod] at zero
          have pos (r : Fin T) : 0 < K (before [] x r) (x r) :=
            ((hK _).nonneg _).lt_of_ne (Finset.prod_ne_zero_iff.mp zero r (Finset.mem_univ r)).symm
          have mean := meanDraws pos hf {r}
          simp only [Finset.sum_singleton] at mean
          rw [mean]
    _ = ∑ x, traceMass K [] T x * ∑ b, K (before [] x r) b * (1 / K (before [] x r) b) :=
        sum_traceMass_mul_step hK (fun h b => 1 / K h b) [] r
    _ = _ := by simp only [sum_mul_one_div_eq_card]

/-- **The size of the vocabulary.** If every token is possible after every history, then on average
over the runs every step costs as many draws as there are tokens. -/
theorem integral_draws_over_runs_eq_card (hK : IsRowStochastic K) (hf : IsSampler K T μ f)
    (possible : ∀ h b, K h b ≠ 0) (r : Fin T) :
    ∫ u, ∫ ω, ((firstFit f (rollout f [] T u) ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T
        ∂tapeLaw μ T = Fintype.card V := by
  classical
  rw [integral_draws_over_runs hK hf r]
  simp [possible]

end OverRuns

end WhichStep.Replay
