module

public import WhichStep.Joint.BackwardPass
public import WhichStep.Joint.RowMean

/-! # Equal ranges at the children, different minima at the parent

Take the tokens `0`, `1` and `2`, three steps, the recorded run `000`, and edits at the first step
only. A fair trial follows the first token `1`, and another one follows the first token `2`. The
edit succeeds if one of the two trials gives `1`.

* If both trials happen at the second step, one sampler can align them. The smallest probability
  of a success is `1 / 2`.
* If the second trial happens at the third step, the trials are independent. The probability is
  `3 / 4` for every sampler.

In both systems the probability of a success after `1` is `1 / 2`, and so is the one after `2`. So
the exact ranges for the children do not determine the smallest value at the parent.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace TwoTrials

/-! ### Two systems -/

/-- The recorded run `000`. -/
def zeros : Fin 3 → Fin 3 := fun _ => 0

/-- The token `0` for sure. -/
noncomputable def sure (a : Fin 3) : ℝ := if a = 0 then 1 else 0

/-- A fair choice between the tokens `0` and `1`. -/
noncomputable def fair (a : Fin 3) : ℝ := if a = 2 then 0 else 1 / 2

/-- Both trials happen at the second step: after `1` and after `2`. All other answers are `0`. -/
noncomputable def sameStep : TokenKernel (Fin 3) :=
  fun h => if h = [1] ∨ h = [2] then fair else sure

/-- One trial happens at the second step after `1`, and the other one at the third step after `20`.
All other answers are `0`. -/
noncomputable def twoSteps : TokenKernel (Fin 3) :=
  fun h => if h = [1] ∨ h = [2, 0] then fair else sure

/-- Success in the first system: the second token is `1` after a first token `1` or `2`. -/
def sameStepGrade (h : List (Fin 3)) : Bool :=
  (h.getD 0 0 == 1 || h.getD 0 0 == 2) && h.getD 1 0 == 1

/-- Success in the second system: after `1` the second token is `1`, after `2` the third one. -/
def twoStepsGrade (h : List (Fin 3)) : Bool :=
  (h.getD 0 0 == 1 && h.getD 1 0 == 1) || (h.getD 0 0 == 2 && h.getD 2 0 == 1)

/-- The group that consists of the first step. -/
abbrev first : Finset (Fin 3) := {0}

/-- A success can be reached from the history `h` with recorded and natural tokens only. -/
def FromHere (g : List (Fin 3) → Bool) (h : List (Fin 3)) (u : List (Fin 3) → Fin 3) : Prop :=
  Play u zeros g first (3 - h.length) h 0

end TwoTrials

open TwoTrials in
/-- **Equal children, different parents.** In both systems the run `000` has positive probability
and fails. For every sampler with independent steps the probability of a success after the first
token `0` is `0`, after `1` it is `1 / 2`, and after `2` it is `1 / 2`. But the smallest
probability that editing the first step succeeds is `1 / 2` if both trials share a step, and
`3 / 4` if they happen at different steps. The backward pass returns the same two numbers. -/
def EqualChildren : Prop :=
  (Observed sameStep zeros ∧ sameStepGrade (List.ofFn zeros) = false) ∧
  (Observed twoSteps zeros ∧ twoStepsGrade (List.ofFn zeros) = false) ∧
  (∀ a : Fin 3,
    attainable sameStep zeros (FromHere sameStepGrade [a]) = {if a = 0 then 0 else 1 / 2} ∧
    attainable twoSteps zeros (FromHere twoStepsGrade [a]) = {if a = 0 then 0 else 1 / 2}) ∧
  IsLeast (attainable sameStep zeros (Pass sameStepGrade first)) (1 / 2) ∧
  IsLeast (attainable twoSteps zeros (Pass twoStepsGrade first)) (3 / 4) ∧
  IsLeast (rootEntries (passVectors sameStep zeros sameStepGrade first 0)) (1 / 2) ∧
  IsLeast (rootEntries (passVectors twoSteps zeros twoStepsGrade first 0)) (3 / 4)

namespace TwoTrials

/-! ### Basic facts -/

theorem isProbVec_sure : IsProbVec sure :=
  ⟨fun a => by unfold sure; split_ifs <;> norm_num, by simp [sure]⟩

theorem isProbVec_fair : IsProbVec fair :=
  ⟨fun a => by unfold fair; split_ifs <;> norm_num, by
    rw [Fin.sum_univ_three]
    norm_num [fair]⟩

theorem sameStep_stochastic : IsRowStochastic sameStep := fun h => by
  unfold sameStep
  split_ifs
  exacts [isProbVec_fair, isProbVec_sure]

theorem twoSteps_stochastic : IsRowStochastic twoSteps := fun h => by
  unfold twoSteps
  split_ifs
  exacts [isProbVec_fair, isProbVec_sure]

theorem before_nil (x : Fin 3 → Fin 3) : before [] x 0 = [] := before_zero [] x

theorem before_one (x : Fin 3 → Fin 3) : before [] x 1 = [x 0] := by
  simp [before, List.ofFn_succ]

theorem before_two (x : Fin 3 → Fin 3) : before [] x 2 = [x 0, x 1] := by
  simp [before, List.ofFn_succ]

/-- The recorded histories are neither `1`, nor `2`, nor `20`. -/
theorem recorded_history (r : Fin 3) :
    before [] zeros r ≠ [1] ∧ before [] zeros r ≠ [2] ∧ before [] zeros r ≠ [2, 0] := by
  have known : before [] zeros r = [] ∨ before [] zeros r = [0] ∨ before [] zeros r = [0, 0] := by
    fin_cases r
    exacts [.inl (before_nil zeros), .inr (.inl (before_one zeros)),
      .inr (.inr (before_two zeros))]
  rcases known with h | h | h <;> simp [h]

/-- Every recorded token was certain in the first system. -/
theorem sameStep_certain (r : Fin 3) : sameStep (before [] zeros r) (zeros r) = 1 := by
  simp [sameStep, recorded_history r, zeros, sure]

/-- Every recorded token was certain in the second system. -/
theorem twoSteps_certain (r : Fin 3) : twoSteps (before [] zeros r) (zeros r) = 1 := by
  simp [twoSteps, recorded_history r, zeros, sure]

theorem sameStep_observed : Observed sameStep zeros := fun r => by
  rw [sameStep_certain]
  exact one_pos

theorem twoSteps_observed : Observed twoSteps zeros := fun r => by
  rw [twoSteps_certain]
  exact one_pos

/-! ### Which answers matter -/

/-- A success from the first token `a` needs a second and a third token, each of them recorded or
natural. -/
theorem fromHere_iff (g : List (Fin 3) → Bool) (a : Fin 3) (u : List (Fin 3) → Fin 3) :
    FromHere g [a] u ↔
      ∃ b c, (b = 0 ∨ b = u [a]) ∧ (c = 0 ∨ c = u [a, b]) ∧ g [a, b, c] = true := by
  simp only [FromHere, Play, List.length_singleton, Nat.reduceSub, backward]
  simp [Fin.exists_fin_succ, zeros, or_and_right, exists_or]

/-- The first step passes if a success can be reached after some first token. -/
theorem pass_iff_exists {K : TokenKernel (Fin 3)} {g : List (Fin 3) → Bool}
    {u : List (Fin 3) → Fin 3} (legal : Legal K zeros u) (fail : g (List.ofFn zeros) = false) :
    Pass g first u ↔ ∃ a, FromHere g [a] u := by
  rw [pass_iff legal fail]
  simp only [fromHere_iff]
  constructor
  · rintro ⟨x, win, path⟩
    have second := path 1
    have third := path 2
    rw [before_one] at second
    rw [before_two] at third
    refine ⟨x 0, x 1, x 2, by simpa [zeros] using second, by simpa [zeros] using third, ?_⟩
    simpa [List.ofFn_succ] using win
  · rintro ⟨a, b, c, hb, hc, win⟩
    refine ⟨![a, b, c], by simpa [List.ofFn_succ] using win, fun i => ?_⟩
    fin_cases i
    · simp
    · simpa [before_one, zeros] using hb
    · simpa [before_two, zeros] using hc

/-- In the first system a success after `a` needs the answer `1` to `a`, for `a` not `0`. -/
theorem fromHere_sameStep (a : Fin 3) (u : List (Fin 3) → Fin 3) :
    FromHere sameStepGrade [a] u ↔ a ≠ 0 ∧ u [a] = 1 := by
  rw [fromHere_iff]
  fin_cases a <;> simp [sameStepGrade, @eq_comm _ (1 : Fin 3)]

/-- The answer to `2` in the second system is `0`. -/
theorem answer_two {u : List (Fin 3) → Fin 3} (legal : Legal twoSteps zeros u) : u [2] = 0 := by
  by_contra other
  have := (legal.1 [2] (by simp)).1
  simp [twoSteps, sure, other] at this

/-- In the second system a success after `1` needs the answer `1` to `1`, and a success after `2`
needs the answer `1` to `20`. -/
theorem fromHere_twoSteps (a : Fin 3) {u : List (Fin 3) → Fin 3}
    (legal : Legal twoSteps zeros u) :
    FromHere twoStepsGrade [a] u ↔ (a = 1 ∧ u [1] = 1) ∨ (a = 2 ∧ u [2, 0] = 1) := by
  rw [fromHere_iff]
  fin_cases a <;> simp [twoStepsGrade, answer_two legal, @eq_comm _ (1 : Fin 3)]

/-- In the first system the first step passes if one of the answers to `1` and `2` is `1`. -/
theorem pass_sameStep {u : List (Fin 3) → Fin 3} (legal : Legal sameStep zeros u) :
    Pass sameStepGrade first u ↔ u [1] = 1 ∨ u [2] = 1 := by
  rw [pass_iff_exists legal rfl]
  simp [fromHere_sameStep, Fin.exists_fin_succ]

/-- In the second system the first step passes if one of the answers to `1` and `20` is `1`. -/
theorem pass_twoSteps {u : List (Fin 3) → Fin 3} (legal : Legal twoSteps zeros u) :
    Pass twoStepsGrade first u ↔ u [1] = 1 ∨ u [2, 0] = 1 := by
  rw [pass_iff_exists legal rfl]
  simp [fromHere_twoSteps _ legal, exists_or]

/-! ### The ranges for the children -/

/-- A property with the same probability for all possible row laws has just this value. -/
theorem attainable_eq_singleton {K : TokenKernel (Fin 3)} (hK : IsRowStochastic K)
    (hs : Observed K zeros) {P : (List (Fin 3) → Fin 3) → Prop} {p : ℝ}
    (value : ∀ q : (r : Fin 3) → StepRow (Fin 3) r → ℝ, (∀ r, PosteriorRow K zeros r (q r)) →
      rowMean q P = p) : attainable K zeros P = {p} := by
  obtain ⟨q, hq⟩ := exists_posteriorRow hK hs
  rw [attainable_eq_image hK hs]
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨⟨q, hq, value q hq⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact value q hq

/-- The history `1`. -/
def one : Fin (1 : Fin 3) → Fin 3 := fun _ => 1

/-- The history `2`. -/
def two : Fin (1 : Fin 3) → Fin 3 := fun _ => 2

/-- The history `20`. -/
def twoZero : Fin (2 : Fin 3) → Fin 3 := ![2, 0]

/-- In the first system a success after `1` or `2` has probability `1 / 2` for every sampler. -/
theorem sameStep_children (a : Fin 3) :
    attainable sameStep zeros (FromHere sameStepGrade [a]) = {if a = 0 then 0 else 1 / 2} := by
  rw [attainable_congr fun u _ => fromHere_sameStep a u]
  refine attainable_eq_singleton sameStep_stochastic sameStep_observed fun q hq => ?_
  have after_one : rowMean q (fun u => u [1] = 1) = sameStep [1] 1 :=
    rowMean_answer sameStep_stochastic hq (sameStep_certain 1) one 1
  have after_two : rowMean q (fun u => u [2] = 1) = sameStep [2] 1 :=
    rowMean_answer sameStep_stochastic hq (sameStep_certain 1) two 1
  fin_cases a
  · simp [rowMean]
  · simpa [sameStep, fair] using after_one
  · simpa [sameStep, fair] using after_two

/-- In the second system the probabilities after the first tokens are the same. -/
theorem twoSteps_children (a : Fin 3) :
    attainable twoSteps zeros (FromHere twoStepsGrade [a]) = {if a = 0 then 0 else 1 / 2} := by
  rw [attainable_congr fun u legal => fromHere_twoSteps a legal]
  refine attainable_eq_singleton twoSteps_stochastic twoSteps_observed fun q hq => ?_
  have after_one : rowMean q (fun u => u [1] = 1) = twoSteps [1] 1 :=
    rowMean_answer twoSteps_stochastic hq (twoSteps_certain 1) one 1
  have after_two : rowMean q (fun u => u [2, 0] = 1) = twoSteps [2, 0] 1 :=
    rowMean_answer twoSteps_stochastic hq (twoSteps_certain 2) twoZero 1
  fin_cases a
  · simp [rowMean]
  · simpa [twoSteps, fair] using after_one
  · simpa [twoSteps, fair] using after_two

/-! ### Trials at two steps -/

/-- Trials at different steps are independent for every sampler. -/
theorem twoSteps_parent : attainable twoSteps zeros (Pass twoStepsGrade first) = {3 / 4} := by
  rw [attainable_congr fun u legal => pass_twoSteps legal]
  refine attainable_eq_singleton twoSteps_stochastic twoSteps_observed fun q hq => ?_
  have either : rowMean q (fun u => u [1] = 1 ∨ u [2, 0] = 1) =
      1 - (1 - twoSteps [1] 1) * (1 - twoSteps [2, 0] 1) :=
    rowMean_or twoSteps_stochastic hq (show (1 : Fin 3) ≠ 2 by decide) (twoSteps_certain 1)
      (twoSteps_certain 2) one twoZero 1 1
  rw [either]
  norm_num [twoSteps, fair]

/-! ### Both trials at one step -/

/-- The rows if one coin decides both trials. -/
def aligned (r : ℕ) (c : Bool) : StepRow (Fin 3) r := fun x =>
  if (List.ofFn x = [1] ∨ List.ofFn x = [2]) ∧ c = true then 1 else 0

theorem isProbVec_coin : IsProbVec fun _ : Bool => (1 / 2 : ℝ) :=
  ⟨fun _ => by norm_num, by norm_num⟩

/-- Sharing the coin is possible. -/
theorem posteriorRow_aligned (r : Fin 3) :
    PosteriorRow sameStep zeros r (seededRow (aligned r) fun _ => 1 / 2) := by
  refine posteriorRow_seeded isProbVec_coin (fun c => ?_) fun x a => ?_
  · simp [aligned, ofFn_past, recorded_history r, zeros]
  · rw [sameStep_certain, one_mul, Finset.sum_filter, Fintype.sum_bool]
    by_cases special : List.ofFn x = [1] ∨ List.ofFn x = [2]
    · simp only [aligned, sameStep, special, ite_true, fair]
      fin_cases a <;> norm_num
    · simp only [aligned, sameStep, special, ite_false, sure]
      fin_cases a <;> norm_num

/-- Sharing the coin gives the smallest probability. -/
theorem sameStep_parent :
    IsLeast (attainable sameStep zeros (Pass sameStepGrade first)) (1 / 2) := by
  rw [attainable_congr fun u legal => pass_sameStep legal,
    attainable_eq_image sameStep_stochastic sameStep_observed]
  constructor
  · refine ⟨fun r => seededRow (aligned r) fun _ => 1 / 2, posteriorRow_aligned, ?_⟩
    refine (rowMean_seeded (fun r => (posteriorRow_aligned r).law) (r := 1) rfl
      fun z => z one = 1 ∨ z two = 1).trans ?_
    rw [Finset.sum_filter, Fintype.sum_bool]
    simp [aligned, one, two]
  · rintro _ ⟨q, hq, rfl⟩
    have after_one : rowMean q (fun u => u [1] = 1) = sameStep [1] 1 :=
      rowMean_answer sameStep_stochastic hq (sameStep_certain 1) one 1
    have half : sameStep [1] 1 = 1 / 2 := by simp [sameStep, fair]
    rw [← half, ← after_one]
    exact rowMean_mono (fun r => (hq r).law) fun u => Or.inl

end TwoTrials

open TwoTrials in
/-- **Equal children, different parents.** -/
theorem equalChildren : EqualChildren := by
  have second : IsLeast (attainable twoSteps zeros (Pass twoStepsGrade first)) (3 / 4) := by
    rw [twoSteps_parent]
    exact isLeast_singleton
  refine ⟨⟨sameStep_observed, rfl⟩, ⟨twoSteps_observed, rfl⟩,
    fun a => ⟨sameStep_children a, twoSteps_children a⟩, sameStep_parent, second, ?_, ?_⟩
  · obtain ⟨lo, root, least⟩ := ((backwardPass sameStep_stochastic sameStep_observed
      (g := sameStepGrade) rfl first).2 _ prunedPass_passVectors).2
    rwa [least.unique sameStep_parent] at root
  · obtain ⟨lo, root, least⟩ := ((backwardPass twoSteps_stochastic twoSteps_observed
      (g := twoStepsGrade) rfl first).2 _ prunedPass_passVectors).2
    rwa [least.unique second] at root

end WhichStep.Joint
