module

public import WhichStep.Replay.Examples.FourStepsNotExact
public import WhichStep.Replay.RankedAnswers
public import WhichStep.Replay.RunsThatDifferStatement
public import WhichStep.Replay.TwoChangesClasses

/-! # Two changes in one run: unlikely tokens off the run do not help

In the example of `FourStepsNotExact.lean` the recursion gives the lower bound `0` for the chance
that the first correction fails and the second succeeds, given the run. Every sampler gives at least
`1/8`. For one change such a gap closes once the tokens have enough copies (`copiesMakeExact`), and
in `TwoWordings.lean` two wordings of one message are enough. For two changes in one run, copies of
the tokens off the run do not close it.

Here a token is a message together with one of `N` wordings. The messages have the kernel of that
example (`isClassKernel_copiedKernel`), and only the messages matter for the outcome. On the run
every message has one wording. After every other history all `N` wordings are equally likely. So off
the run no single token has a probability above `1 / N` (`copiedKernel_le`).

| the chance that only the second correction saves the run | least |
|---|---|
| in the recursion (`copies_recursion`) | `0` |
| under a sampler (`le_copies_mean`) | at least `1/8` |

*Why.* The second replay repeats the run before the second change. So its history before step 3
is the same whatever the first replay drew at step 2. Given the run, its bit `z'` at step 3 has one
law, and the fair bit `z` of the first replay is independent of `z'`. They differ with probability
one half, and then the chance is at least `1/4`.
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic bernoulliVec bernoulliVec_apply_false
  bernoulliVec_apply_true pushMass pushMass_integral pushMass_sum)
open Basic.Sequence (TokenKernel before coupledTrace)

universe v

section Tools

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If the second token is certain, a mean over a joint law is a mean over the first token. -/
private theorem mean_of_single_right {p : V → ℝ} {b₀ : V} {J : V → V → ℝ}
    (hJ : IsCoupling p (Pi.single b₀ 1) J) (w : V → V → ℝ) :
    ∑ b, ∑ b', J b b' * w b b' = ∑ b, p b * w b b₀ := by
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← hJ.row b, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases eq : b' = b₀
  · rw [eq]
  · rw [hJ.eq_zero_of_right_eq_zero (Pi.single_eq_of_ne eq 1) b, zero_mul, zero_mul]

end Tools

/-! ### The run and the kernel -/

variable {N : ℕ} [NeZero N]

/-- The run: five times the message `0` in its first wording. -/
def copiedRun (N : ℕ) [NeZero N] : Fin 5 → Bool × Fin N := fun _ => (false, 0)

/-- The kernel on pairs of a message and a wording. The message has the law of the example with four
later steps. On the run it has one wording, and after every other history all `N` wordings are
equally likely. -/
noncomputable def copiedKernel (N : ℕ) [NeZero N] : TokenKernel (Bool × Fin N) := fun h x =>
  if h <+: List.ofFn (copiedRun N) then
    if x.2 = 0 then bitKernel fourChance (h.map Prod.fst) x.1 else 0
  else bitKernel fourChance (h.map Prod.fst) x.1 / N

/-- The outcome reads the last message. -/
noncomputable def copiedOutcome (h : List (Bool × Fin N)) : ℝ := (lastBit (h.map Prod.fst) : ℝ)

/-- After every history the message has the law that the example gives to it. -/
theorem isClassKernel_copiedKernel :
    IsClassKernel Prod.fst (copiedKernel N) (bitKernel fourChance) := by
  intro h
  funext b
  rw [pushMass, Fintype.sum_prod_type,
    Finset.sum_eq_single b (fun x _ ne => by simp [ne]) (by simp)]
  have hN : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
  by_cases on : h <+: List.ofFn (copiedRun N)
  · simp only [copiedKernel, on, ite_true]
    simp
  · simp only [copiedKernel, on, ite_true, ite_false, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-- The kernel gives a probability vector after every history. -/
theorem isRowStochastic_copiedKernel : IsRowStochastic (copiedKernel N) := by
  intro h
  constructor
  · intro x
    have nonneg := (fourKernel_stochastic (h.map Prod.fst)).nonneg x.1
    unfold copiedKernel
    split_ifs
    · exact nonneg
    · exact le_rfl
    · positivity
  · rw [← pushMass_sum Prod.fst, isClassKernel_copiedKernel h]
    exact (fourKernel_stochastic _).sum_eq_one

/-- Off the run no single token has a probability above `1 / N`. -/
theorem copiedKernel_le {h : List (Bool × Fin N)} (off : ¬ h <+: List.ofFn (copiedRun N))
    (x : Bool × Fin N) : copiedKernel N h x ≤ 1 / N := by
  rw [copiedKernel, ite_eq_right off]
  exact div_le_div_of_nonneg_right ((fourKernel_stochastic _).le_one _) (Nat.cast_nonneg N)

/-- The tokens before a step of the run are an initial piece of it, and their messages are the bits
of the run in the example. -/
private theorem before_copiedRun (r : Fin 5) :
    before [] (copiedRun N) r <+: List.ofFn (copiedRun N) ∧
      (before [] (copiedRun N) r).map Prod.fst = before [] fourRun r := by
  constructor
  · rw [before, List.nil_append]
    exact List.take_prefix _ _
  · rw [before, before, List.nil_append, List.nil_append, List.map_take, List.map_ofFn]
    rfl

/-- Each token of the run has the whole probability of its message. -/
private theorem copiedKernel_run (r : Fin 5) :
    copiedKernel N (before [] (copiedRun N) r) (copiedRun N r) =
      bitKernel fourChance (before [] fourRun r) (fourRun r) := by
  obtain ⟨on, eq⟩ := before_copiedRun (N := N) r
  rw [copiedKernel, ite_eq_left on, eq]
  exact ite_eq_left rfl

/-- The run has positive probability. -/
theorem copiedRun_pos (r : Fin 5) :
    0 < copiedKernel N (before [] (copiedRun N) r) (copiedRun N r) := by
  rw [copiedKernel_run]
  exact fourRun_pos r

/-- Each token of the run has the probability of its bit in the example. -/
private theorem taken_copiedRun (r : ℕ) :
    taken (copiedKernel N) (copiedRun N) r = taken (bitKernel fourChance) fourRun r := by
  unfold taken
  split
  · exact copiedKernel_run _
  · rfl

/-- Counted from `0`, the bits `1`, `3` and `4` of the run in the example are certain. -/
private theorem taken_fourRun : taken (bitKernel fourChance) fourRun 1 = 1 ∧
    taken (bitKernel fourChance) fourRun 3 = 1 ∧ taken (bitKernel fourChance) fourRun 4 = 1 := by
  have chance : ∀ r : Fin 5,
      fourChance (before [] fourRun r) = if r = 0 ∨ r = 2 then 1 / 2 else 0 := by
    decide +kernel
  have value (r : Fin 5) : taken (bitKernel fourChance) fourRun r =
      1 - ((if r = 0 ∨ r = 2 then 1 / 2 else 0 : ℚ) : ℝ) := by
    rw [taken, dite_eq_left r.isLt, ← chance r]
    exact bernoulliVec_apply_false _
  refine ⟨(value 1).trans ?_, (value 3).trans ?_, (value 4).trans ?_⟩ <;> norm_num

/-! ### The recursion -/

/-- **The recursion gives `0`.** It needs only the messages, so it gives the same as in the example
with one wording. -/
theorem copies_recursion : pairLow (replayRows (copiedKernel N) (copiedRun N) 0 (true, 0))
    (replayRows (copiedKernel N) (copiedRun N) 1 (true, 0)) (rescues copiedOutcome) 5 [] [] = 0 :=
  (pairLow_replayRows_classes isRowStochastic_copiedKernel isClassKernel_copiedKernel
    (s := copiedRun N) (fun r => (taken_copiedRun r).symm) 0 1 (true, 0) (true, 0)
    (rescues fun h => (lastBit h : ℝ)) 5 [] []).trans fourSteps_recursion.1

/-! ### Every sampler -/

/-- The chances of the example lie between `0` and `1`. -/
private theorem fourChance_mem_Icc (h : List Bool) : fourChance h ∈ Icc (0 : ℚ) 1 := by
  unfold fourChance
  split <;> first
    | norm_num; done
    | rename_i b; cases b <;> norm_num

/-- After different bits `z` and `z'` the last two steps give at least the chance `1/4`. -/
private theorem last_two_steps {h h' : List (Bool × Fin N)} {z z' : Bool}
    (hh : h.map Prod.fst = [true, z, false]) (hh' : h'.map Prod.fst = [false, true, z']) :
    (if z = z' then 0 else 1 / 4 : ℝ) ≤ pairLow (fun g => {copiedKernel N g})
      (fun g => {copiedKernel N g}) (rescues copiedOutcome) 2 h h' := by
  have low : ∀ z z' : Bool, (if z = z' then 0 else 1 / 4 : ℚ) ≤
      bitLow fourChance (fun h h' => (1 - lastBit h) * lastBit h') 2 [true, z, false]
        [false, true, z'] := by
    decide +kernel
  refine le_trans ?_ (pairLow_classes isRowStochastic_copiedKernel isClassKernel_copiedKernel
    (rescues fun h => (lastBit h : ℝ)) 2 h h').ge
  rw [hh, hh', rescues_cast, pairLow_bits fourChance_mem_Icc]
  refine le_trans ?_ ((Rat.cast_le (K := ℝ)).mpr (low z z'))
  split <;> simp

/-- **Every sampler gives at least `1/8`.** This holds for every number `N` of wordings. -/
theorem le_copies_mean {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
    {f : List (Bool × Fin N) → U → Bool × Fin N} (hf : IsSampler (copiedKernel N) 5 μ f) :
    1 / 8 ≤ pairBlame μ f (rescues copiedOutcome) (copiedRun N) 0 (true, 0) 1 (true, 0) := by
  let s := copiedRun N
  let a : Bool × Fin N := (true, 0)
  let c := rescues (copiedOutcome (N := N))
  let R := posteriorPair μ f s (replayed f s 0 a) (replayed f s 1 a)
  let W (n : ℕ) (h h' : List (Bool × Fin N)) : ℝ := ∑ x, ∑ y, coupledTrace R h h' n x y *
    c (h ++ List.ofFn x) (h' ++ List.ofFn y)
  have hK := isRowStochastic_copiedKernel (N := N)
  have step (n : ℕ) (h h' : List (Bool × Fin N)) :
      W (n + 1) h h' = ∑ b, ∑ b', R h h' b b' * W n (h ++ [b]) (h' ++ [b']) :=
    coupledTrace_mean_succ R c n h h'
  have rows {h h' : List (Bool × Fin N)} (len : h.length = h'.length) :
      IsCoupling (posteriorKernel μ f s (replayed f s 0 a) h)
        (posteriorKernel μ f s (replayed f s 1 a) h') (R h h') :=
    isCoupling_posteriorPair μ f s (measurableFibres_replayed hf.fibres s 0 a h)
      (measurableFibres_replayed hf.fibres s 1 a h') len
  have mem (t : Fin 5) (h : List (Bool × Fin N)) (hh : h.length < 5) :
      posteriorKernel μ f s (replayed f s t a) h ∈ replayRows (copiedKernel N) s t a h :=
    posteriorKernel_mem_replayRows hK hf copiedRun_pos t a hh
  have same (r : ℕ) : taken (copiedKernel N) s r = taken (bitKernel fourChance) fourRun r :=
    taken_copiedRun r
  obtain ⟨taken₁, taken₃, taken₄⟩ := taken_fourRun
  -- the rows of the last two steps are those of the kernel
  have late (t : Fin 5) (ht : t.val ≤ 1) (h : List (Bool × Fin N))
      (hh : h.length = 3 ∨ h.length = 4) :
      posteriorKernel μ f s (replayed f s t a) h = copiedKernel N h := by
    have row := mem t h (by omega)
    have one : taken (copiedKernel N) s h.length = 1 := by
      rw [same]
      rcases hh with e | e <;> rw [e] <;> assumption
    rwa [replayRows, dite_eq_right (by omega), ite_eq_right (by omega), one, rowEnvelope_one (hK h),
      mem_singleton_iff] at row
  have last {h h' : List (Bool × Fin N)} (len : h.length = 3) (len' : h'.length = 3) :
      pairLow (fun g => {copiedKernel N g}) (fun g => {copiedKernel N g}) c 2 h h' ≤ W 2 h h' :=
    (coupledTrace_mean_mem_Icc (fun g _ _ p hp => by rw [mem_singleton_iff.mp hp]; exact hK g)
      (fun g g' hg hg' short same => ⟨_, rfl, _, rfl, by
        have := hg.length_le
        have joint := rows (h := g) (h' := g') (by omega)
        rwa [late 0 (by simp) g (by omega), late 1 (by simp) g' (by omega)] at joint⟩) c).1
  -- the first two steps are certain or fair
  have one : W 5 [] [] = W 4 [a] [s 0] := by
    have joint := rows (h := []) (h' := []) rfl
    have left : posteriorKernel μ f s (replayed f s 0 a) [] = Pi.single a 1 := by
      simpa [replayRows] using mem 0 [] (by simp)
    have right : posteriorKernel μ f s (replayed f s 1 a) [] = Pi.single (s 0) 1 := by
      simpa [replayRows] using mem 1 [] (by simp)
    rw [left, right] at joint
    rw [step, mean_of_single_right joint fun b b' => W 4 ([] ++ [b]) ([] ++ [b']),
      Finset.sum_eq_single a (fun b _ ne => by rw [Pi.single_eq_of_ne ne, zero_mul]) (by simp),
      Pi.single_eq_same, one_mul]
    rfl
  have two : W 4 [a] [s 0] = ∑ b, copiedKernel N [a] b * W 3 [a, b] [s 0, a] := by
    have joint := rows (h := [a]) (h' := [s 0]) rfl
    have left : posteriorKernel μ f s (replayed f s 0 a) [a] = copiedKernel N [a] := by
      have row := mem 0 [a] (by simp)
      rwa [replayRows, dite_eq_right (by simp), ite_eq_right (by simp), List.length_singleton,
        same, taken₁, rowEnvelope_one (hK [a]), mem_singleton_iff] at row
    have right : posteriorKernel μ f s (replayed f s 1 a) [s 0] = Pi.single a 1 := by
      simpa [replayRows] using mem 1 [s 0] (by simp)
    rw [left, right] at joint
    rw [step, mean_of_single_right joint fun b b' => W 3 ([a] ++ [b]) ([s 0] ++ [b'])]
    rfl
  -- given the run, the third token of the second replay has one law
  let ρ := posteriorKernel μ f s (replayed f s 1 a) [s 0, a]
  have hρ : IsProbVec ρ := isProbVec_of_mem_replayRows (mem 1 [s 0, a] (by simp))
  have three (b : Bool × Fin N) :
      ∑ y, ρ y * (if b.1 = y.1 then 0 else 1 / 4) ≤ W 3 [a, b] [s 0, a] := by
    have joint := rows (h := [a, b]) (h' := [s 0, a]) rfl
    have none (x : Bool × Fin N) (hx : x.1 = true) :
        posteriorKernel μ f s (replayed f s 0 a) [a, b] x = 0 := by
      have row := mem 0 [a, b] (by simp)
      have kernel : copiedKernel N [a, b] x = 0 := by
        have chance : fourChance [true, b.1] = 0 := by cases b.1 <;> rfl
        have zero : bitKernel fourChance ([a, b].map Prod.fst) x.1 = 0 := by
          rw [hx]
          change bernoulliVec (fourChance [true, b.1] : ℝ) true = 0
          rw [chance, bernoulliVec_apply_true, Rat.cast_zero]
        unfold copiedKernel
        rw [zero]
        split_ifs <;> simp
      rw [replayRows, dite_eq_right (by simp), ite_eq_right (by simp)] at row
      refine le_antisymm ?_ (row.1 x).1
      simpa [kernel] using (row.1 x).2
    calc
      _ = ∑ x, ∑ y, R [a, b] [s 0, a] x y * (if b.1 = y.1 then 0 else 1 / 4) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← Finset.sum_mul, joint.col]
      _ ≤ _ := by
        rw [step]
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => ?_
        by_cases hx : x.1 = true
        · rw [joint.eq_zero_of_left_eq_zero (none x hx), zero_mul, zero_mul]
        · refine mul_le_mul_of_nonneg_left (le_trans ?_ (last (by simp) (by simp)))
            (joint.nonneg x y)
          exact last_two_steps (by simp [a, Bool.eq_false_of_not_eq_true hx])
            (by simp [a, s, copiedRun])
  -- the fair bit of the first replay differs from the other one half of the time
  have fair (z : Bool) :
      ∑ b, copiedKernel N [a] b * (if b.1 = z then 0 else 1 / 4) = 1 / 8 := by
    have chance : fourChance [true] = 1 / 2 := rfl
    have law := pushMass_integral Prod.fst (copiedKernel N [a]) fun x : Bool =>
      (if x = z then 0 else 1 / 4 : ℝ)
    rw [← law, isClassKernel_copiedKernel [a]]
    change ∑ x : Bool, bernoulliVec (fourChance [true] : ℝ) x * (if x = z then 0 else 1 / 4 : ℝ) =
      1 / 8
    rw [chance, Fintype.sum_bool, bernoulliVec_apply_true, bernoulliVec_apply_false]
    cases z <;> norm_num
  have start : pairBlame μ f c s 0 a 1 a = W 5 [] [] := by
    rw [pairBlame_eq_sum μ hf.fibres]
    rfl
  change 1 / 8 ≤ pairBlame μ f c s 0 a 1 a
  rw [start, one, two]
  calc
    (1 / 8 : ℝ) = ∑ y, ρ y * (1 / 8) := by rw [← Finset.sum_mul, hρ.sum_eq_one, one_mul]
    _ = ∑ y, ρ y * ∑ b, copiedKernel N [a] b * (if b.1 = y.1 then 0 else 1 / 4) :=
      Finset.sum_congr rfl fun y _ => by rw [fair]
    _ = ∑ b, copiedKernel N [a] b * ∑ y, ρ y * (if b.1 = y.1 then 0 else 1 / 4) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun y _ => by ring
    _ ≤ _ := Finset.sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (three b) ((hK _).nonneg b)

/-- **Unlikely tokens off the run do not help for two changes in one run.** For every `N > 0` there
are a kernel, an outcome with the values `0` and `1`, a failed run of five tokens and two changes of
it, such that off the run no single token has a probability above `1 / N`. The recursion gives the
lower bound `0`, and every sampler with this kernel gives at least `1/8`. -/
theorem twoChangesWithUnlikelyTokens : TwoChangesWithUnlikelyTokens.{v} := by
  intro N pos
  have _ : NeZero N := ⟨pos.ne'⟩
  refine ⟨copiedKernel N, copiedOutcome, copiedRun N, (true, 0), isRowStochastic_copiedKernel,
    fun h => lastBit_eq_zero_or_one (h.map Prod.fst), copiedRun_pos, ?_, by simp [copiedRun],
    by simp [copiedRun], fun h off b => copiedKernel_le off b, copies_recursion,
    fun hf => le_copies_mean hf⟩
  simp [copiedOutcome, copiedRun, lastBit]

end WhichStep.Replay.Examples
