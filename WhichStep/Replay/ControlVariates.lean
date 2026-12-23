module

public import WhichStep.Basic.Sensitivity
public import WhichStep.Replay.RevivalDraws

/-! # Reruns with less noise

Reruns estimate the expected outcome, and the luck of the draws makes them noisy. Take any guess
`G h` of the expected outcome after the history `h`. For every token of a rerun subtract from its
outcome the guess after this token minus the mean guess over all tokens that the agent could have
drawn at this step. This is the outcome without the luck that the guess can see (`corrected`).

* *A good guess leaves little noise.* If the guess is never wrong by more than `η`, the variance of
  the corrected outcome of `n` steps is at most `n * η ^ 2` (`variance_corrected_le`). If the guess
  is the expected outcome itself, no noise is left: every rerun shows the expected outcome
  (`corrected_of_exact`).
* *Not on a kept copy.* The tokens of a replay on kept noises do not follow the kernel. With the
  exact guess the corrected outcome of every such replay is the mean outcome of plain reruns, and
  not the blame (`corrected_kept`).

The corrected outcome is the estimator of the chance tree of the draws
(`WhichStep.Basic.Sensitivity.Luck.ChanceTree.estimate`), with the guess as its baseline
(`corrected_eq_estimate`). The method is known from games: M. Zinkevich, M. Bowling, N. Bard,
M. Kan and D. Billings, *Optimal unbiased estimators for evaluating agent performance*, AAAI 2006,
and N. Burch, M. Schmid, M. Moravčík, D. Morrill and M. Bowling, *AIVAT: A new variance reduction
technique for agent evaluation in imperfect information games*, AAAI 2018.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Decision (expectation integrable_comp_of_measurableFibres variance)
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before before_succ before_zero measurableFibres_rollout rollout
  tapeLaw traceMass traceMass_nonneg traceMass_sum)
open Basic.Sensitivity (kernelChanceTree kernelChanceTree_expect kernelChanceTree_value kernelPath)

universe u v

variable {V : Type u} [Fintype V] {K : TokenKernel V} {n : ℕ}

/-! ### The corrected outcome -/

/-- The luck of drawing the token `a` after the history `h`, as the guess `G` sees it: the guess
after this token minus the mean guess over all tokens that the agent could have drawn. -/
noncomputable def stepLuck (K : TokenKernel V) (G : List V → ℝ) (h : List V) (a : V) : ℝ :=
  G (h ++ [a]) - ∑ b, K h b * G (h ++ [b])

/-- The luck in all tokens `x` that are drawn after `h`, as the guess `G` sees it. -/
noncomputable def guessedLuck (K : TokenKernel V) (G : List V → ℝ) (h : List V) (x : Fin n → V) :
    ℝ :=
  ∑ r, stepLuck K G (before h x r) (x r)

/-- The outcome `g` of the run that continues `h` with the tokens `x`, without the luck that the
guess `G` sees. -/
noncomputable def corrected (K : TokenKernel V) (G g : List V → ℝ) (h : List V) (x : Fin n → V) :
    ℝ :=
  g (h ++ List.ofFn x) - guessedLuck K G h x

/-- The guess that is never wrong: the expected outcome after `h`, for runs of `T` tokens. -/
noncomputable def exactGuess (K : TokenKernel V) (g : List V → ℝ) (T : ℕ) (h : List V) : ℝ :=
  value K g (T - h.length) h

private theorem guessedLuck_succ (G : List V → ℝ) (h : List V) (x : Fin (n + 1) → V) :
    guessedLuck K G h x = stepLuck K G h (x 0) + guessedLuck K G (h ++ [x 0]) (Fin.tail x) := by
  rw [guessedLuck, Fin.sum_univ_succ, before_zero]
  simp only [before_succ]
  rfl

/-! ### The mean stays -/

/-- **Each correction has mean zero.** This holds for every guess and at every step. -/
theorem mean_guessedLuck_step (hK : IsRowStochastic K) (G : List V → ℝ) (h : List V) (r : Fin n) :
    expectation (traceMass K h n) (fun x => stepLuck K G (before h x r) (x r)) = 0 := by
  rw [expectation, sum_traceMass_mul_step hK (stepLuck K G)]
  refine Finset.sum_eq_zero fun x _ => ?_
  simp only [stepLuck, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hK _).sum_eq_one,
    one_mul, sub_self, mul_zero]

/-- All corrections of a rerun together have mean zero. -/
theorem mean_guessedLuck (hK : IsRowStochastic K) (G : List V → ℝ) (h : List V) :
    expectation (traceMass K h n) (guessedLuck K G h) = 0 := by
  have swap := Basic.Decision.expectation_sum Finset.univ (traceMass K h n)
    fun r x => stepLuck K G (before h x r) (x r)
  exact swap.trans (Finset.sum_eq_zero fun r _ => mean_guessedLuck_step hK G h r)

/-- **The mean outcome stays the same**, whatever the guess is. -/
theorem mean_corrected (hK : IsRowStochastic K) (G g : List V → ℝ) (h : List V) :
    expectation (traceMass K h n) (corrected K G g h) = value K g n h := by
  have split := Basic.Decision.expectation_sub (traceMass K h n)
    (fun x => g (h ++ List.ofFn x)) (guessedLuck K G h)
  rw [mean_guessedLuck hK, sub_zero] at split
  exact split

/-! ### What is left of the noise -/

/-- **No noise is left.** If the guess is the expected outcome itself, then every rerun has the same
corrected outcome, the expected outcome after `h`. This holds for every path, also for one that the
agent never draws. -/
theorem corrected_of_exact (K : TokenKernel V) (g : List V → ℝ) (h : List V) (x : Fin n → V) :
    corrected K (exactGuess K g (h.length + n)) g h x = value K g n h := by
  induction n generalizing h with
  | zero => simp [corrected, guessedLuck, value_at_end]
  | succ n ih =>
    have next (b : V) :
        exactGuess K g (h.length + (n + 1)) (h ++ [b]) = value K g n (h ++ [b]) := by
      rw [exactGuess, List.length_append, List.length_singleton]
      congr 1
      omega
    have later := ih (h ++ [x 0]) (Fin.tail x)
    rw [List.length_append, List.length_singleton, add_assoc, add_comm 1 n] at later
    have path : h ++ List.ofFn x = h ++ [x 0] ++ List.ofFn (Fin.tail x) := by
      rw [List.ofFn_succ, List.append_assoc, List.singleton_append]
      rfl
    rw [corrected, guessedLuck_succ, stepLuck, path, value_one_step]
    simp only [next]
    rw [corrected] at later
    linarith

/-- The corrected outcome is the estimator of the chance tree of the draws, with the guess as the
baseline at every node. -/
theorem corrected_eq_estimate (hK : IsRowStochastic K) (G g : List V → ℝ) (h : List V)
    (x : Fin n → V) :
    corrected K G g h x =
      (kernelChanceTree K hK (fun h a => G (h ++ [a])) g h n).estimate
        (kernelPath K hK (fun h a => G (h ++ [a])) g h n x) := by
  induction n generalizing h with
  | zero => simp [corrected, guessedLuck, kernelChanceTree, kernelPath,
      Basic.Sensitivity.Luck.ChanceTree.estimate]
  | succ n ih =>
    have path : h ++ List.ofFn x = h ++ [x 0] ++ List.ofFn (Fin.tail x) := by
      rw [List.ofFn_succ, List.append_assoc, List.singleton_append]
      rfl
    change _ = (kernelChanceTree K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n).estimate
      (kernelPath K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n (Fin.tail x)) -
        stepLuck K G h (x 0)
    rw [← ih, corrected, corrected, guessedLuck_succ, path]
    ring

/-- The squared errors of the guess in the single steps are the residual energy of the chance
tree. -/
private theorem residualEnergy_eq (hK : IsRowStochastic K) (G g : List V → ℝ) (h : List V)
    (x : Fin n → V) :
    (kernelChanceTree K hK (fun h a => G (h ++ [a])) g h n).residualEnergy
        (kernelPath K hK (fun h a => G (h ++ [a])) g h n x) =
      ∑ r, (stepLuck K (exactGuess K g (h.length + n)) (before h x r) (x r) -
        stepLuck K G (before h x r) (x r)) ^ 2 := by
  induction n generalizing h with
  | zero => simp [kernelChanceTree, kernelPath,
      Basic.Sensitivity.Luck.ChanceTree.residualEnergy]
  | succ n ih =>
    have next (b : V) :
        exactGuess K g (h.length + (n + 1)) (h ++ [b]) = value K g n (h ++ [b]) := by
      rw [exactGuess, List.length_append, List.length_singleton]
      congr 1
      omega
    have later := ih (h ++ [x 0]) (Fin.tail x)
    rw [List.length_append, List.length_singleton, add_assoc, add_comm 1 n] at later
    have node : (kernelChanceTree K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n).value -
        (kernelChanceTree K hK (fun h a => G (h ++ [a])) g h (n + 1)).value =
          stepLuck K (exactGuess K g (h.length + (n + 1))) h (x 0) := by
      simp only [kernelChanceTree_value, stepLuck, next]
      exact congrArg (_ - ·) (value_one_step K g n h)
    change ((kernelChanceTree K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n).value -
        (kernelChanceTree K hK (fun h a => G (h ++ [a])) g h (n + 1)).value -
          stepLuck K G h (x 0)) ^ 2 +
        (kernelChanceTree K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n).residualEnergy
          (kernelPath K hK (fun h a => G (h ++ [a])) g (h ++ [x 0]) n (Fin.tail x)) = _
    rw [node, later, Fin.sum_univ_succ, before_zero]
    simp only [before_succ]
    rfl

/-- **The noise that is left.** The variance of the corrected outcome is the mean of the sum of the
squares of the errors that the guess makes in the single steps. -/
theorem variance_corrected (hK : IsRowStochastic K) (G g : List V → ℝ) (h : List V) :
    variance (traceMass K h n) (corrected K G g h) =
      expectation (traceMass K h n) fun x =>
        ∑ r, (stepLuck K (exactGuess K g (h.length + n)) (before h x r) (x r) -
          stepLuck K G (before h x r) (x r)) ^ 2 := by
  have key := (kernelChanceTree K hK (fun h a => G (h ++ [a])) g h n).residual_variance
  rw [kernelChanceTree_expect, kernelChanceTree_expect] at key
  simp only [residualEnergy_eq, ← corrected_eq_estimate, kernelChanceTree_value] at key
  refine Eq.trans ?_ key
  simp only [variance, Basic.Decision.centered, mean_corrected hK]
  rfl

/-- **A good guess leaves little noise.** If the guess is never wrong by more than `η`, the variance
of the corrected outcome after `n` steps is at most `n * η ^ 2`. -/
theorem variance_corrected_le (hK : IsRowStochastic K) {G g : List V → ℝ} {h : List V} {η : ℝ}
    (good : ∀ h', h <+: h' → |exactGuess K g (h.length + n) h' - G h'| ≤ η) :
    variance (traceMass K h n) (corrected K G g h) ≤ n * η ^ 2 := by
  have mass := traceMass_nonneg K (fun h => (hK h).nonneg) h n
  rw [variance_corrected hK, Basic.Decision.expectation_sum]
  have step (r : Fin n) : expectation (traceMass K h n) (fun x =>
      (stepLuck K (exactGuess K g (h.length + n)) (before h x r) (x r) -
        stepLuck K G (before h x r) (x r)) ^ 2) ≤ η ^ 2 := by
    rw [expectation, sum_traceMass_mul_step hK fun h' a =>
      (stepLuck K (exactGuess K g (h.length + n)) h' a - stepLuck K G h' a) ^ 2]
    calc _ ≤ ∑ x, traceMass K h n x * η ^ 2 := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (mass x)
          let p := K (before h x r)
          let D (b : V) := exactGuess K g (h.length + n) (before h x r ++ [b]) -
            G (before h x r ++ [b])
          have error (b : V) : stepLuck K (exactGuess K g (h.length + n)) (before h x r) b -
              stepLuck K G (before h x r) b = Basic.Decision.centered p D b := by
            simp only [stepLuck, Basic.Decision.centered, expectation, D, p, mul_sub,
              Finset.sum_sub_distrib]
            ring
          simp only [error]
          change variance p D ≤ η ^ 2
          rw [Basic.Decision.variance_eq_sub (hK _).sum_eq_one]
          have square : expectation p (fun b => D b ^ 2) ≤ expectation p fun _ => η ^ 2 := by
            refine Basic.Decision.expectation_mono (hK _).nonneg fun b => ?_
            have near := good (before h x r ++ [b])
              ((List.prefix_append h _).trans (List.prefix_append _ _))
            exact sq_le_sq' (by linarith [(abs_le.mp near).1]) (abs_le.mp near).2
          rw [Basic.Decision.expectation_const_of_sum (hK _).sum_eq_one] at square
          nlinarith [sq_nonneg (expectation p D)]
      _ = η ^ 2 := by
          rw [← Finset.sum_mul, traceMass_sum (fun h => (hK h).sum_eq_one), one_mul]
  calc _ ≤ ∑ _r : Fin n, η ^ 2 := Finset.sum_le_sum fun r _ => step r
    _ = n * η ^ 2 := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-! ### Reruns and pairs of runs on fresh noises -/

section Samplers

variable {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {f : List V → U → V} {T : ℕ} {h h' : List V}

/-- **Pairs of runs on common fresh noises.** Take any question `c` about two runs that start after
`h` and `h'` and read the same fresh noises, for instance whether the first fails and the second
succeeds. The luck of both runs can be subtracted, with any two guesses, and the mean stays. -/
theorem integral_pair_sub_guessedLuck (hK : IsRowStochastic K) (hf : IsSampler K T μ f)
    (fits : h.length + n ≤ T) (fits' : h'.length + n ≤ T) (c : List V → List V → ℝ)
    (G G' : List V → ℝ) :
    ∫ u, (c (h ++ List.ofFn (rollout f h n u)) (h' ++ List.ofFn (rollout f h' n u)) -
        guessedLuck K G h (rollout f h n u) - guessedLuck K G' h' (rollout f h' n u))
        ∂tapeLaw μ n = pairMean μ f c n h h' := by
  have one (h : List V) : MeasurableFibres (rollout f h n) :=
    measurableFibres_rollout f hf.fibres h n
  have both : MeasurableFibres fun u : Fin n → U => (rollout f h n u, rollout f h' n u) := by
    rintro ⟨x, y⟩
    have eq : {u : Fin n → U | (rollout f h n u, rollout f h' n u) = (x, y)} =
        {u | rollout f h n u = x} ∩ {u | rollout f h' n u = y} := by
      ext u
      simp [Prod.ext_iff]
    rw [eq]
    exact (one h x).inter (one h' y)
  have int : Integrable (fun u =>
      c (h ++ List.ofFn (rollout f h n u)) (h' ++ List.ofFn (rollout f h' n u))) (tapeLaw μ n) :=
    integrable_comp_of_measurableFibres both
      fun xy => c (h ++ List.ofFn xy.1) (h' ++ List.ofFn xy.2)
  have luck := integrable_comp_of_measurableFibres (μ := tapeLaw μ n) (one h) (guessedLuck K G h)
  have luck' := integrable_comp_of_measurableFibres (μ := tapeLaw μ n) (one h')
    (guessedLuck K G' h')
  have less : Integrable (fun u =>
      c (h ++ List.ofFn (rollout f h n u)) (h' ++ List.ofFn (rollout f h' n u)) -
        guessedLuck K G h (rollout f h n u)) (tapeLaw μ n) := int.sub luck
  rw [integral_sub less luck', integral_sub int luck, hf.integral_rollout fits,
    hf.integral_rollout fits']
  have zero := mean_guessedLuck (n := n) hK G h
  have zero' := mean_guessedLuck (n := n) hK G' h'
  rw [expectation] at zero zero'
  rw [zero, zero', sub_zero, sub_zero]
  rfl

end Samplers

/-! ### Replays on a kept copy -/

section Kept

variable {T : ℕ} {s : Fin T → V} {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {f : List V → U → V}

/-- **The correction does not serve replays on a kept copy.** Bring the noises of a run of positive
probability back, and replay the change to `a` at step `t` on them. The mean outcome of these
replays is the blame. But with the exact guess the corrected outcome of every single replay is the
mean outcome of plain reruns after the change. So the correction replaces the blame by the answer
of reruns. The reason is that the tokens of such a replay do not follow the kernel. -/
theorem corrected_kept (hf : IsSampler K T μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (g : List V → ℝ) (t : Fin T) (a : V) :
    ∫ ω, lateReplay f g s t a (kept f s ω) ∂tapeLaw (freshNoise μ) T = blame μ f g s t a ∧
      ∀ ω : Fin T → ℕ → U,
        corrected K (exactGuess K g T) g (before [] s t ++ [a])
          (rollout f (before [] s t ++ [a]) (T - (t + 1))
            fun i => kept f s ω ⟨t + 1 + i, by omega⟩) = rerunBlame K g s t a := by
  refine ⟨(revivedBlame pos hf g t a).2 _ fun _ _ _ => rfl, fun ω => ?_⟩
  have len : (before [] s t ++ [a]).length + (T - (t + 1)) = T := by
    have := t.isLt
    rw [List.length_append, List.length_singleton, length_before_nil]
    omega
  have key := corrected_of_exact (n := T - (t + 1)) K g (before [] s t ++ [a])
    (rollout f (before [] s t ++ [a]) (T - (t + 1)) fun i => kept f s ω ⟨t + 1 + i, by omega⟩)
  rw [len] at key
  exact key

end Kept

end WhichStep.Replay
