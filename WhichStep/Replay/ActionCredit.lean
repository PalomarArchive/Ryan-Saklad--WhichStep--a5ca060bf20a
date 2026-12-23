module

public import WhichStep.Basic.Sensitivity2
public import WhichStep.Replay.ActionCreditStatement
public import WhichStep.Replay.ReplayKernel

/-! # The Shapley credit of an action as one sum over the runs

The credit of an action is the Shapley value of the game in which a set of actions is worth the mean
outcome when these actions are kept and the others are drawn anew (`actionCredit_eq_shapleyValue`).

* `coalitionValue_eq_sum`: given the run, the second run is drawn step by step. A kept action has
  the token of the run, another action is drawn from the kernel, and the world answers with its law
  given the run (`posteriorKernel`).
* `actionCredit_eq_sum`, `actionCreditFormula`: only the product over the actions depends on the set
  of kept actions. The sum over all sets with the Shapley weights is one integral, so the credit is
  a sum over the runs with the weights `actionWeight`.
* `coalitionValue_all`, `actionCreditTotal`: the credits add up to the outcome of the run minus the
  mean outcome when no action is kept.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Sampling (MeasurableFibres sharedNoiseTable)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rollout_eq_iff tapeLaw
  traceMass_prod)
open Basic.Patching (shapleyValue_sum)
open Basic.Sensitivity.Pivotality (Shapley.shapleyValue Shapley.shapleyValue_coalitions_of_finset
  Shapley.sum_weight_mul_sub_prod)

universe u v

variable {V : Type u} {U : Type v} [MeasurableSpace U] {T : ℕ}

/-- **The credit is a Shapley value.** Let the players be the actions, the members of `A`, and let a
set of actions be worth its `coalitionValue`. Then the credit of an action is its Shapley value. -/
theorem actionCredit_eq_shapleyValue (μ : Measure U) (f : List V → U → V) (g : List V → ℝ)
    (A : Finset (Fin T)) (s : Fin T → V) {t : Fin T} (ht : t ∈ A) :
    actionCredit μ f g A s t = Shapley.shapleyValue (fun S : Finset {r // r ∈ A} =>
      coalitionValue μ f g A s (S.map (Function.Embedding.subtype _))) ⟨t, ht⟩ :=
  (Shapley.shapleyValue_coalitions_of_finset A (coalitionValue μ f g A s) ht).symm

/-! ### The second run, given the first -/

omit [MeasurableSpace U] in
/-- The step of the second run at the history of a path `x`. -/
theorem coalitionStep_before (f : List V → U → V) (A S : Finset (Fin T)) (s x : Fin T → V)
    (r : Fin T) (z : U × U) :
    coalitionStep f A S s (before [] x r) z =
      if r ∈ S then s r else if r ∈ A then f (before [] x r) z.2 else f (before [] x r) z.1 := by
  simp [coalitionStep, length_before_nil]

/-- The steps of the second run are measurable in the noise when the steps of the sampler are. -/
theorem measurableFibres_coalitionStep {f : List V → U → V} (fibres : ∀ h, MeasurableFibres (f h))
    (A S : Finset (Fin T)) (s : Fin T → V) (h : List V) :
    MeasurableFibres (coalitionStep f A S s h) := by
  intro b
  have first : MeasurableSet {z : U × U | f h z.1 = b} := measurable_fst (fibres h b)
  have second : MeasurableSet {z : U × U | f h z.2 = b} := measurable_snd (fibres h b)
  by_cases hr : h.length < T
  · by_cases hS : (⟨h.length, hr⟩ : Fin T) ∈ S
    · simp only [coalitionStep, dite_eq_left hr, ite_eq_left hS]
      exact MeasurableSet.const _
    · by_cases hA : (⟨h.length, hr⟩ : Fin T) ∈ A
      · simpa only [coalitionStep, dite_eq_left hr, ite_eq_right hS, ite_eq_left hA] using second
      · simpa only [coalitionStep, dite_eq_left hr, ite_eq_right hS, ite_eq_right hA] using first
  · simpa only [coalitionStep, dite_eq_right hr] using first

variable {K : TokenKernel V} {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}

/-- A sampler that reads only the first of two noises is a sampler for the same kernel. -/
theorem IsSampler.first_noise (hf : IsSampler K T μ f) :
    IsSampler K T (μ.prod μ) fun h z => f h z.1 :=
  ⟨fun h b => measurable_fst (hf.fibres h b), fun h hh =>
    (hf.law h hh).comp_measurePreserving measurePreserving_fst (hf.fibres h)⟩

variable [DecidableEq V]

/-- **The rows of the second run.** Given the run `s`, a kept action has the token of `s`, another
action has the law of the kernel, and a step of the world has the law of its answer given `s`. -/
theorem posteriorKernel_coalitionStep (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (A S : Finset (Fin T)) (x : Fin T → V) (r : Fin T) :
    posteriorKernel (μ.prod μ) (fun h z => f h z.1) s (coalitionStep f A S s) (before [] x r)
        (x r) =
      if r ∈ S then if x r = s r then 1 else 0
      else if r ∈ A then K (before [] x r) (x r)
      else posteriorKernel μ f s f (before [] x r) (x r) := by
  have len : (before [] x r).length = r := length_before_nil x r
  have hr : (before [] x r).length < T := by rw [len]; exact r.2
  have same : (⟨(before [] x r).length, hr⟩ : Fin T) = r := Fin.ext len
  have ne := (pos r).ne'
  have law := hf.law (before [] s r) (by rw [length_before_nil]; exact r.2) (s r)
  have law' := hf.law (before [] x r) hr (x r)
  rw [posteriorKernel_eq_div hf.first_noise s _ hr, posteriorKernel_eq_div hf s f hr, same]
  simp only [sharedNoiseTable, coalitionStep_before]
  by_cases hS : r ∈ S
  · simp only [ite_eq_left hS]
    by_cases hx : x r = s r
    · rw [ite_eq_left hx, hx]
      have all : {z : U × U | f (before [] s r) z.1 = s r ∧ s r = s r} =
          Prod.fst ⁻¹' {z | f (before [] s r) z = s r} := by ext z; simp
      rw [all, measurePreserving_fst.measureReal_preimage (hf.fibres _ _).nullMeasurableSet, law,
        div_self ne]
    · rw [ite_eq_right hx]
      have none : {z : U × U | f (before [] s r) z.1 = s r ∧ s r = x r} = ∅ := by
        ext z; simp [Ne.symm hx]
      rw [none, measureReal_empty, zero_div]
  · simp only [ite_eq_right hS]
    by_cases hA : r ∈ A
    · simp only [ite_eq_left hA]
      have box : {z : U × U | f (before [] s r) z.1 = s r ∧ f (before [] x r) z.2 = x r} =
          {z | f (before [] s r) z = s r} ×ˢ {z | f (before [] x r) z = x r} := by ext z; simp
      rw [box, measureReal_prod_prod, law, law', mul_div_cancel_left₀ _ ne]
    · simp only [ite_eq_right hA]
      congr 1
      have both : MeasurableSet {z | f (before [] s r) z = s r ∧ f (before [] x r) z = x r} :=
        (hf.fibres _ _).inter (hf.fibres _ _)
      exact measurePreserving_fst.measureReal_preimage both.nullMeasurableSet

variable [Fintype V]

/-- **The worth of a set of actions as a finite sum.** Let the run `s` have positive probability and
let `S` be a set of actions. The mean outcome when the actions in `S` are kept is the sum over all
runs `x` of the outcome of `x` and its probability: a kept action must have the token of `s`,
another action is drawn from the kernel, and the world answers with its law given `s`. -/
theorem coalitionValue_eq_sum (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {A S : Finset (Fin T)} (hS : S ⊆ A) :
    coalitionValue μ f g A s S = ∑ x : Fin T → V, g (List.ofFn x) *
      ((∏ r ∈ A, if r ∈ S then (if x r = s r then 1 else 0) else K (before [] x r) (x r)) *
        ∏ r ∈ Aᶜ, posteriorKernel μ f s f (before [] x r) (x r)) := by
  have sampler := hf.first_noise
  rw [coalitionValue, integral_comp_eq_sum _
    (measurableFibres_rollout _ (measurableFibres_coalitionStep hf.fibres A S s) [] T)
    fun x => g (List.ofFn x)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cond_tapeLaw_real_rollout _ sampler.fibres, traceMass_prod,
    ← Finset.prod_mul_prod_compl A]
  congr 2
  · refine Finset.prod_congr rfl fun r hr => ?_
    rw [posteriorKernel_coalitionStep hf pos]
    simp only [ite_eq_left hr]
  · refine Finset.prod_congr rfl fun r hr => ?_
    have out := Finset.mem_compl.mp hr
    rw [posteriorKernel_coalitionStep hf pos, ite_eq_right fun h => out (hS h), ite_eq_right out]

/-! ### The credit -/

/-- **The credit is one signed sum over the runs.** Let the run `s` have positive probability. The
credit of the action `t` is the sum over all runs `x` of the outcome of `x`, its weight `W_t(x)` and
the probabilities of the answers of the world, given the run `s`. -/
theorem actionCredit_eq_sum (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) {A : Finset (Fin T)} {t : Fin T}
    (ht : t ∈ A) :
    actionCredit μ f g A s t = ∑ x : Fin T → V, g (List.ofFn x) * actionWeight K A s t x *
      ∏ r ∈ Aᶜ, posteriorKernel μ f s f (before [] x r) (x r) := by
  have part (S : Finset (Fin T)) (hS : S ∈ (A.erase t).powerset) :
      coalitionValue μ f g A s (insert t S) - coalitionValue μ f g A s S =
        ∑ x : Fin T → V, g (List.ofFn x) *
          (∏ r ∈ Aᶜ, posteriorKernel μ f s f (before [] x r) (x r)) *
          ((∏ r ∈ A, if r ∈ insert t S then (if x r = s r then 1 else 0)
              else K (before [] x r) (x r)) -
            ∏ r ∈ A, if r ∈ S then (if x r = s r then 1 else 0) else K (before [] x r) (x r)) := by
    have sub : S ⊆ A := (Finset.mem_powerset.mp hS).trans (Finset.erase_subset t A)
    rw [coalitionValue_eq_sum hf pos g (Finset.insert_subset ht sub),
      coalitionValue_eq_sum hf pos g sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [actionCredit, Finset.sum_congr rfl fun S hS => by rw [part S hS, Finset.mul_sum],
    Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [actionWeight, ← Shapley.sum_weight_mul_sub_prod A ht (fun r => if x r = s r then 1 else 0)
    fun r => K (before [] x r) (x r), Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun S _ => by ring

/-- **The credit is one signed sum over the runs**, for every sampler with the kernel. -/
theorem actionCreditFormula : ActionCreditFormula.{u, v} := by
  intro V _ _ K _ g T A s pos U _ μ _ f hf t ht
  rw [actionCredit_eq_sum hf pos g ht]
  simp [posteriorKernel, noiseGiven, length_before_nil]

/-! ### The total -/

omit [Fintype V] [DecidableEq V] in
/-- If all actions are kept, then the second run is the first one. So its mean outcome is the
outcome of the run. -/
theorem coalitionValue_all (hf : IsSampler K T μ f) {s : Fin T → V}
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (g : List V → ℝ) (A : Finset (Fin T)) :
    coalitionValue μ f g A s A = g (List.ofFn s) := by
  have sampler := hf.first_noise
  have same : ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw (μ.prod μ) T)
      {w | rollout (fun h z => f h z.1) [] T w = s},
        g (List.ofFn (rollout (coalitionStep f A A s) [] T w)) = g (List.ofFn s) := by
    filter_upwards [ProbabilityTheory.ae_cond_mem
      (measurableFibres_rollout _ sampler.fibres [] T s)] with w hw
    congr 2
    rw [rollout_eq_iff]
    intro r
    have first := (rollout_eq_iff _ [] T w s).mp hw r
    rw [coalitionStep_before]
    split_ifs
    · rfl
    · exact first
  have _ (r : Fin T) : IsProbabilityMeasure (noiseGiven (μ.prod μ) (fun h z => f h z.1) s r) :=
    isProbabilityMeasure_noiseGiven sampler pos r
  rw [coalitionValue, integral_congr_ae same, cond_tapeLaw_eq_pi _ sampler.fibres]
  simp

/-- **The credits add up** to the outcome of the run minus the mean outcome when all actions are
drawn anew and the world answers with the noise of the run. -/
theorem actionCreditTotal : ActionCreditTotal.{u, v} := by
  intro V _ _ K _ g T A s pos U _ μ _ f hf
  rw [← Finset.sum_attach, ← coalitionValue_all hf pos g A]
  have total := shapleyValue_sum fun S : Finset {r // r ∈ A} =>
    coalitionValue μ f g A s (S.map (Function.Embedding.subtype _))
  have all : (Finset.univ : Finset {r // r ∈ A}).map (Function.Embedding.subtype _) = A := by
    ext r; simp
  rw [all, Finset.map_empty] at total
  rw [← total, Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun t _ => actionCredit_eq_shapleyValue μ f g A s t.2

end WhichStep.Replay
