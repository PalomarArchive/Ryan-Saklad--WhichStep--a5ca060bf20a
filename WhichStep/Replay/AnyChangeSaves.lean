module

public import WhichStep.Replay.ManyChanges

/-! # Would at least one of several changes have saved the run?

An agent draws two tokens, and its run failed. We may change the first token in all other ways. The
noise of the second step answers all these changes at once. Suppose that two samplers look the same
whenever a noise is shown to fewer histories than there are tokens. How far apart can they be on the
question whether at least one of the changes would have saved the run?

* `some_change_saves_sub`: with `m` changes, the two chances that at least one change saves the run
  differ by `1 / 2 ^ (m - 1)` times the difference of the chances that an odd number of changes
  does. So under samplers that look the same in this way only the parity can differ.
* `someChangeSaves`: for every `j ≥ 2` there are an agent with `j` tokens and two samplers that look
  the same when a noise is shown to fewer than `j` histories. Given the run, it is certain under the
  first sampler that at least one of the `j - 1` changes would have saved it. Under the second
  sampler this has probability `1 - 1 / 2 ^ (j - 2)`. For two changes this is one half
  (`someChangeSaves_three`).

The agent is the one of `ManyChanges`. In the proof the chance that no change saves the run and the
mean of the sign `(-1) ^ N`, where `N` is the number of changes that save it, are expanded into the
chances that all changes in a set `S` save the run. If `S` does not contain all changes, these
chances are the same under both samplers. What is left is one term.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory
open Basic.Probability (IsRowStochastic eventMass_def measureReal_cond_eq_div)
open Basic.Sampling (MeasurableFibres measureReal_mem_eq_eventMass)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_eq_iff tapeLaw
  tapeLaw_pi)

universe u v w

/-! ### Only the term for all changes is left -/

section Expansion

variable {V : Type u} {X : Type v} [Fintype X]

private theorem sum_mul_prod_one_add (π : X → ℝ) (Y : V → X → ℝ) (A : Finset V) (c : ℝ) :
    ∑ x, π x * ∏ a ∈ A, (1 + c * Y a x) =
      ∑ S ∈ A.powerset, c ^ S.card * ∑ x, π x * ∏ a ∈ S, Y a x := by
  simp only [Finset.prod_one_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun x _ => by ring

/-- Let the means of all products of fewer than all numbers `Y a` be the same under two weights.
Then the means of the products of all `1 - Y a` and of all `1 - 2 * Y a` differ in the same
proportion. -/
private theorem parity (π π' : X → ℝ) (Y : V → X → ℝ) (A : Finset V)
    (low : ∀ S ⊂ A, ∑ x, π x * ∏ a ∈ S, Y a x = ∑ x, π' x * ∏ a ∈ S, Y a x) :
    2 ^ A.card * (∑ x, π x * ∏ a ∈ A, (1 - Y a x) - ∑ x, π' x * ∏ a ∈ A, (1 - Y a x)) =
      ∑ x, π x * ∏ a ∈ A, (1 - 2 * Y a x) - ∑ x, π' x * ∏ a ∈ A, (1 - 2 * Y a x) := by
  have only (c : ℝ) : ∑ x, π x * ∏ a ∈ A, (1 + c * Y a x) - ∑ x, π' x * ∏ a ∈ A, (1 + c * Y a x) =
      c ^ A.card * (∑ x, π x * ∏ a ∈ A, Y a x - ∑ x, π' x * ∏ a ∈ A, Y a x) := by
    rw [sum_mul_prod_one_add, sum_mul_prod_one_add, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single_of_mem A (Finset.mem_powerset_self A), mul_sub]
    intro S hS ne
    rw [low S ((Finset.mem_powerset.mp hS).ssubset_of_ne ne), sub_self]
  have one := only (-1)
  have two := only (-2)
  simp only [neg_mul, one_mul, ← sub_eq_add_neg] at one two
  rw [one, two, ← mul_assoc, ← mul_pow]
  norm_num

end Expansion

/-! ### Two steps -/

section TwoSteps

variable {V : Type u} {K : TokenKernel V} {s : Fin 2 → V} {g : List V → ℝ} {U : Type v}
  [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- The answers of the noise of the second step to all first tokens. -/
private def seconds (f : List V → U → V) (u : Fin 2 → U) : V → V := fun a => f [a] (u 1)

omit [MeasurableSpace U] in
private theorem replay_eq (f : List V → U → V) (a : V) (u : Fin 2 → U) :
    List.ofFn (rollout (changed f 0 a) [] 2 u) = [a, seconds f u a] := by
  simp [rollout, changed, seconds, List.ofFn_succ, Fin.tail]

/-- Given the run, an event of the noise of the second step has the conditional probability that the
token of the run gives it. -/
private theorem real_second (hf : IsSampler K 2 μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (P : U → Prop) :
    (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real {u | P (u 1)} =
      μ.real {z | f [s 0] z = s 1 ∧ P z} / K [s 0] (s 1) := by
  have box (P : U → Prop) :
      (tapeLaw μ 2).real {u | f [] (u 0) = s 0 ∧ f [s 0] (u 1) = s 1 ∧ P (u 1)} =
        K [] (s 0) * μ.real {z | f [s 0] z = s 1 ∧ P z} := by
    have eq : {u : Fin 2 → U | f [] (u 0) = s 0 ∧ f [s 0] (u 1) = s 1 ∧ P (u 1)} =
        Set.univ.pi ![{z | f [] z = s 0}, {z | f [s 0] z = s 1 ∧ P z}] := by
      ext u
      simp [Set.mem_pi, Fin.forall_fin_two]
    rw [eq, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod, Fin.prod_univ_two]
    exact congrArg (· * _) (hf.law [] (by simp) (s 0))
  have run (u : Fin 2 → U) :
      rollout f [] 2 u = s ↔ f [] (u 0) = s 0 ∧ f [s 0] (u 1) = s 1 := by
    rw [rollout_eq_iff, Fin.forall_fin_two]
    exact Iff.rfl
  have second := hf.law [s 0] (by simp) (s 1)
  have whole := box fun _ => True
  have part := box P
  simp only [and_true] at whole
  rw [second] at whole
  have first : 0 < K [] (s 0) := pos 0
  rw [measureReal_cond_eq_div _ (measurableFibres_rollout f hf.fibres [] 2 s)]
  have joint : {u | rollout f [] 2 u = s} ∩ {u | P (u 1)} =
      {u | f [] (u 0) = s 0 ∧ f [s 0] (u 1) = s 1 ∧ P (u 1)} := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, run, and_assoc]
  rw [joint, part]
  simp only [run]
  rw [whole, mul_div_mul_left _ _ first.ne']

variable [Fintype V] [DecidableEq V]

omit [IsProbabilityMeasure μ] [DecidableEq V] in
private theorem fibres_seconds (hf : IsSampler K 2 μ f) : MeasurableFibres (seconds f) := by
  intro x
  have eq : {u : Fin 2 → U | seconds f u = x} = ⋂ a, {u | f [a] (u 1) = x a} := by
    ext u
    simp [seconds, funext_iff]
  rw [eq]
  exact MeasurableSet.iInter fun a => (hf.fibres [a] (x a)).preimage (measurable_pi_apply 1)

/-- The law of the answers of the second step, given the run. -/
private noncomputable def secondsLaw (μ : Measure U) (f : List V → U → V) (s : Fin 2 → V)
    (x : V → V) : ℝ :=
  (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real {u | seconds f u = x}

private theorem real_seconds_mem (hf : IsSampler K 2 μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (F : (V → V) → ℝ) (B : Set (V → V))
    (in_B : ∀ x ∈ B, F x = 1) (off_B : ∀ x ∉ B, F x = 0) :
    (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real {u | seconds f u ∈ B} =
      ∑ x, secondsLaw μ f s x * F x := by
  classical
  have _ := isProbabilityMeasure_cond_run hf pos
  rw [measureReal_mem_eq_eventMass _ (fibres_seconds hf), eventMass_def]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rw [in_B x hx, mul_one]
    rfl
  · rw [off_B x hx, mul_zero]

private theorem sum_secondsLaw (hf : IsSampler K 2 μ f)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) : ∑ x, secondsLaw μ f s x = 1 := by
  have _ := isProbabilityMeasure_cond_run hf pos
  have all := real_seconds_mem hf pos (fun _ => 1) Set.univ (fun _ _ => rfl)
    fun x hx => absurd (Set.mem_univ x) hx
  simp only [mul_one] at all
  rw [← all]
  simp

/-- The chance that at least one change saves the run. -/
private theorem real_some (hf : IsSampler K 2 μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (values : ∀ h, g h = 0 ∨ g h = 1) :
    (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1} =
      1 - ∑ x, secondsLaw μ f s x * ∏ a ∈ Finset.univ.erase (s 0), (1 - g [a, x a]) := by
  have key := real_seconds_mem hf pos
    (fun x => 1 - ∏ a ∈ Finset.univ.erase (s 0), (1 - g [a, x a]))
    {x | ∃ a, a ≠ s 0 ∧ g [a, x a] = 1} (fun x ⟨a, ne, one⟩ => by
      rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ne, Finset.mem_univ a⟩)
        (by rw [one, sub_self]), sub_zero]) fun x none => by
      rw [Finset.prod_eq_one, sub_self]
      intro a ha
      rcases values [a, x a] with zero | one
      · rw [zero, sub_zero]
      · exact absurd ⟨a, Finset.ne_of_mem_erase ha, one⟩ none
  simp only [replay_eq]
  refine key.trans ?_
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, sum_secondsLaw hf pos]

/-- The chance that an odd number of changes saves the run. -/
private theorem real_odd (hf : IsSampler K 2 μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (values : ∀ h, g h = 0 ∨ g h = 1) :
    2 * (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1}.ncard} =
      1 - ∑ x, secondsLaw μ f s x * ∏ a ∈ Finset.univ.erase (s 0), (1 - 2 * g [a, x a]) := by
  classical
  have sign (x : V → V) : ∏ a ∈ Finset.univ.erase (s 0), (1 - 2 * g [a, x a]) =
      (-1) ^ {a | a ≠ s 0 ∧ g [a, x a] = 1}.ncard := by
    have each (a : V) : 1 - 2 * g [a, x a] = if g [a, x a] = 1 then -1 else 1 := by
      rcases values [a, x a] with zero | one
      · simp [zero]
      · norm_num [one]
    have count : {a | a ≠ s 0 ∧ g [a, x a] = 1} =
        ↑((Finset.univ.erase (s 0)).filter fun a => g [a, x a] = 1) := by
      ext a
      simp
    rw [count, Set.ncard_coe_finset]
    simp only [each, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
  have key := real_seconds_mem hf pos
    (fun x => (1 - ∏ a ∈ Finset.univ.erase (s 0), (1 - 2 * g [a, x a])) / 2)
    {x | Odd {a | a ≠ s 0 ∧ g [a, x a] = 1}.ncard} (fun x odd => by
      rw [sign, Odd.neg_one_pow odd]
      norm_num) fun x even => by
      rw [sign, Even.neg_one_pow (Nat.not_odd_iff_even.mp even)]
      norm_num
  simp only [replay_eq]
  refine (congrArg (2 * ·) key).trans ?_
  have total := sum_secondsLaw hf pos
  rw [Finset.mul_sum]
  refine Eq.trans ?_ (congrArg (· - _) total)
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- The chance that all changes in `S` save the run. -/
private theorem real_all (hf : IsSampler K 2 μ f) (pos : ∀ r, 0 < K (before [] s r) (s r))
    (values : ∀ h, g h = 0 ∨ g h = 1) (S : Finset V) :
    ∑ x, secondsLaw μ f s x * ∏ a ∈ S, g [a, x a] =
      μ.real {z | f [s 0] z = s 1 ∧ ∀ a ∈ S, g [a, f [a] z] = 1} / K [s 0] (s 1) := by
  rw [← real_second hf pos fun z => ∀ a ∈ S, g [a, f [a] z] = 1]
  refine (real_seconds_mem hf pos (fun x => ∏ a ∈ S, g [a, x a])
    {x | ∀ a ∈ S, g [a, x a] = 1} (fun x all => Finset.prod_eq_one all) fun x some => ?_).symm
  simp only [Set.mem_ofPred_eq, not_forall] at some
  obtain ⟨a, ha, ne⟩ := some
  exact Finset.prod_eq_zero ha ((values _).resolve_right ne)

omit [IsProbabilityMeasure μ] [Fintype V] [DecidableEq V] in
private theorem fibres_answers (fibres : ∀ h, MeasurableFibres (f h)) (S : Finset V) :
    MeasurableFibres fun z => fun a : S => f [a.1] z := by
  intro x
  have eq : {z | (fun a : S => f [a.1] z) = x} = ⋂ a : S, {z | f [a.1] z = x a} := by
    ext z
    simp [funext_iff]
  rw [eq]
  exact MeasurableSet.iInter fun a => fibres _ _

/-- If two samplers look the same when a noise is shown to fewer histories than there are tokens,
then every event of the answers after the first tokens in a small set has the same probability. -/
private theorem real_answers_eq {U' : Type w} [MeasurableSpace U'] {μ' : Measure U'}
    [IsProbabilityMeasure μ'] {f' : List V → U' → V} (hf : IsSampler K 2 μ f)
    (hf' : IsSampler K 2 μ' f')
    (same : ∀ H : Finset (List V), H.card < Fintype.card V → ∀ y : List V → V,
      μ.real {z | ∀ h ∈ H, f h z = y h} = μ'.real {z | ∀ h ∈ H, f' h z = y h})
    (S : Finset V) (small : S.card < Fintype.card V) (B : Set (S → V)) :
    μ.real {z | (fun a : S => f [a.1] z) ∈ B} = μ'.real {z | (fun a : S => f' [a.1] z) ∈ B} := by
  classical
  rw [measureReal_mem_eq_eventMass μ (fibres_answers hf.fibres S) B,
    measureReal_mem_eq_eventMass μ' (fibres_answers hf'.fibres S) B]
  congr 1
  funext x
  rcases S.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · have all (y : (∅ : Finset V) → V) : y = x := funext fun a => absurd a.2 (Finset.notMem_empty _)
    simp [all]
  · let y : List V → V := fun h => match h with
      | [a] => if ha : a ∈ S then x ⟨a, ha⟩ else a₀
      | _ => a₀
    have few : (S.image fun a => [a]).card < Fintype.card V := Finset.card_image_le.trans_lt small
    have first : {z | (fun a : S => f [a.1] z) = x} =
        {z | ∀ h ∈ S.image fun a => [a], f h z = y h} := by
      ext z
      simp only [Set.mem_ofPred_eq, funext_iff, Subtype.forall, Finset.forall_mem_image]
      exact forall₂_congr fun a ha => by simp [y, ha]
    have second : {z | (fun a : S => f' [a.1] z) = x} =
        {z | ∀ h ∈ S.image fun a => [a], f' h z = y h} := by
      ext z
      simp only [Set.mem_ofPred_eq, funext_iff, Subtype.forall, Finset.forall_mem_image]
      exact forall₂_congr fun a ha => by simp [y, ha]
    rw [first, second]
    exact same _ few y

/-- **Only the parity can differ.** The agent draws two tokens, and the run has positive
probability. Suppose that two samplers have the same joint law of answers whenever a noise is shown
to fewer histories than there are tokens. Change the first token of the run in all other ways.
Given the run, the chances under the two samplers that at least one change saves it differ by
`2 / 2 ^ (#V - 1)` times the difference of the chances that an odd number of changes does. -/
theorem some_change_saves_sub {U' : Type w} [MeasurableSpace U'] {μ' : Measure U'}
    [IsProbabilityMeasure μ'] {f' : List V → U' → V} (hf : IsSampler K 2 μ f)
    (hf' : IsSampler K 2 μ' f') (pos : ∀ r, 0 < K (before [] s r) (s r))
    (values : ∀ h, g h = 0 ∨ g h = 1)
    (same : ∀ H : Finset (List V), H.card < Fintype.card V → ∀ y : List V → V,
      μ.real {z | ∀ h ∈ H, f h z = y h} = μ'.real {z | ∀ h ∈ H, f' h z = y h}) :
    2 ^ (Fintype.card V - 1) *
        ((cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
            {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1} -
          (cond (tapeLaw μ' 2) {u | rollout f' [] 2 u = s}).real
            {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1}) =
      2 * ((cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
          {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1}.ncard} -
        (cond (tapeLaw μ' 2) {u | rollout f' [] 2 u = s}).real
          {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1}.ncard}) := by
  have card : (Finset.univ.erase (s 0)).card = Fintype.card V - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have key := parity (secondsLaw μ f s) (secondsLaw μ' f' s) (fun a x => g [a, x a])
    (Finset.univ.erase (s 0)) fun S less => by
      rw [real_all hf pos values, real_all hf' pos values]
      congr 1
      have small : (insert (s 0) S).card < Fintype.card V := by
        have fewer := Finset.card_lt_card less
        rw [card] at fewer
        exact (Finset.card_insert_le _ _).trans_lt (by omega)
      exact real_answers_eq hf hf' same (insert (s 0) S) small
        {x | x ⟨s 0, Finset.mem_insert_self _ _⟩ = s 1 ∧
          ∀ a (ha : a ∈ S), g [a, x ⟨a, Finset.mem_insert_of_mem ha⟩] = 1}
  rw [card] at key
  have odd := real_odd hf pos values
  have odd' := real_odd hf' pos values
  rw [real_some hf pos values, real_some hf' pos values]
  linarith

end TwoSteps

/-! ### The agent -/

/-- **At least one of the changes.** For every `j ≥ 2` there are an agent with `j` tokens and two
steps, a failed run and two samplers `f` and `f'` with the same kernel on the same noise. If a noise
is shown to fewer than `j` histories, the joint law of the answers is the same under both. Now
change the first token of the run in all `j - 1` ways. Given the run, it is certain under `f` that
an odd number of these changes would have saved it, and so at least one. Under `f'` the number is
even, and it is at least one with probability `1 - 1 / 2 ^ (j - 2)`. -/
theorem someChangeSaves (j : ℕ) (hj : 2 ≤ j) :
    ∃ (K : TokenKernel (Fin j)) (g : List (Fin j) → ℝ) (s : Fin 2 → Fin j)
      (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f f' : List (Fin j) → U → Fin j),
      IsRowStochastic K ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧ IsSampler K 2 μ f' ∧
      (∀ H : Finset (List (Fin j)), H.card < j → ∀ y : List (Fin j) → Fin j,
        μ.real {z | ∀ h ∈ H, f h z = y h} = μ.real {z | ∀ h ∈ H, f' h z = y h}) ∧
      (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1}.ncard} = 1 ∧
      (cond (tapeLaw μ 2) {u | rollout f' [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1}.ncard} = 0 ∧
      (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1} = 1 ∧
      (cond (tapeLaw μ 2) {u | rollout f' [] 2 u = s}).real
        {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1} =
          1 - 1 / 2 ^ (j - 2) := by
  obtain ⟨K, g, s, U, mU, μ, f, f', hK, pos, values, fail, prob, hf, hf', same, odd, even⟩ :=
    manyChanges j hj
  have gap := some_change_saves_sub hf hf' pos values (by simpa using same)
  have _ := isProbabilityMeasure_cond_run hf pos
  have sure : (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
      {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1} = 1 := by
    refine le_antisymm measureReal_le_one (odd.symm.trans_le (measureReal_mono fun u hu => ?_))
    exact Set.nonempty_of_ncard_ne_zero hu.pos.ne'
  refine ⟨K, g, s, U, mU, μ, f, f', hK, pos, values, fail, prob, hf, hf', same, odd, even, sure, ?_⟩
  rw [odd, even, sure, Fintype.card_fin, show j - 1 = j - 2 + 1 by omega, pow_succ] at gap
  have ne : (2 : ℝ) ^ (j - 2) ≠ 0 := by positivity
  field_simp
  linarith

/-- **Two changes.** With three tokens there are two changes of the first token. Under one sampler
it is certain that exactly one of them would have saved the run. Under another one it is both or
none, and at least one of them would have saved the run with probability one half. A noise that is
shown to one or two histories looks the same under both. -/
theorem someChangeSaves_three :
    ∃ (K : TokenKernel (Fin 3)) (g : List (Fin 3) → ℝ) (s : Fin 2 → Fin 3)
      (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f f' : List (Fin 3) → U → Fin 3),
      IsRowStochastic K ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧ IsSampler K 2 μ f' ∧
      (∀ H : Finset (List (Fin 3)), H.card < 3 → ∀ y : List (Fin 3) → Fin 3,
        μ.real {z | ∀ h ∈ H, f h z = y h} = μ.real {z | ∀ h ∈ H, f' h z = y h}) ∧
      (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1}.ncard} = 1 ∧
      (cond (tapeLaw μ 2) {u | rollout f' [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1}.ncard} = 0 ∧
      (cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1} = 1 ∧
      (cond (tapeLaw μ 2) {u | rollout f' [] 2 u = s}).real
        {u | ∃ a, a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1} = 1 / 2 := by
  have key := someChangeSaves 3 (by norm_num)
  norm_num at key ⊢
  exact key

end WhichStep.Replay
