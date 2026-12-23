module

public import WhichStep.Replay.AskingCost
public import WhichStep.Replay.BacktrackingSearchNoises
public import WhichStep.Replay.RevivalDraws

/-! # The searches with real reruns, and the agents behind the lower bounds

This file proves `SearchForAgents` and `SearchAgents`.

* For a sampler of an agent, the chance that a rerun on fresh noise succeeds is `rerunChance`
  (`measureReal_rerunWins`). So all bounds for searches hold for real reruns.
* Take the agents that write one random bit, at step `j`, and blanks otherwise. A rerun that keeps
  fewer than `j` blanks succeeds with probability `v`, and no other rerun can succeed
  (`value_oneChance`). So a search that is right for every agent is right for the cases of
  `SearchNeeds`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Decision (expectation_const_of_sum expectation_mono)
open Basic.Probability (bernoulliVec isProbVec_bernoulliVec)
open Basic.Sequence (TokenKernel measurableFibres_rollout measurePreserving_infinitePi_comp_fintype
  rollout tapeLaw traceMass_nonneg traceMass_sum)

universe u v

/-! ### Reruns of an agent -/

section Reruns

variable {V : Type u} {K : TokenKernel V} {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {T : ℕ} {f : List V → U → V} {g : List V → ℝ} {s : Fin T → V}

omit [MeasurableSpace U] in
/-- A rerun succeeds if the outcome of its transcript is `1`. It uses the noises of the steps after
the first `m`. -/
theorem rerunWins_eq_true_iff (m : ℕ) (z : Fin T → U) :
    rerunWins f g s m z = true ↔ g (rerunFrom f s m fun i => z ⟨m + i, by omega⟩) = 1 := by
  rw [rerunWins, decide_eq_true_eq, rerunFrom]

variable [Fintype V]

omit [IsProbabilityMeasure μ] in
private theorem measurableSet_success (hf : IsSampler K T μ f) (m : ℕ) :
    MeasurableSet {w | g (rerunFrom f s m w) = 1} :=
  (measurableFibres_rollout f hf.fibres _ _).measurableSet_preimage
    {y | g ((List.ofFn s).take m ++ List.ofFn y) = 1}

private theorem measurable_window (m : ℕ) :
    Measurable fun (z : Fin T → U) (i : Fin (T - m)) => z ⟨m + i, by omega⟩ :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

omit [IsProbabilityMeasure μ] in
theorem measurable_rerunWins (hf : IsSampler K T μ f) (m : ℕ) :
    Measurable (rerunWins f g s m) := by
  refine measurable_to_bool ?_
  have eq : rerunWins f g s m ⁻¹' {true} =
      (fun (z : Fin T → U) (i : Fin (T - m)) => z ⟨m + i, by omega⟩) ⁻¹'
        {w | g (rerunFrom f s m w) = 1} := by
    ext z
    exact rerunWins_eq_true_iff m z
  rw [eq]
  exact measurable_window m (measurableSet_success hf m)

/-- **The chance of a rerun.** For an outcome with the values `0` and `1`, a rerun on fresh noises
succeeds with the probability `rerunChance`. -/
theorem measureReal_rerunWins (hf : IsSampler K T μ f) (zero_one : ∀ h, g h = 0 ∨ g h = 1)
    (m : ℕ) : (tapeLaw μ T).real {z | rerunWins f g s m z = true} = rerunChance K g s m := by
  have fits : ((List.ofFn s).take m).length + (T - m) ≤ T := by
    simp only [List.length_take, List.length_ofFn]
    omega
  have inj : Function.Injective fun i : Fin (T - m) => (⟨m + i, by omega⟩ : Fin T) :=
    fun i j eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val eq))
  have window : MeasurePreserving (fun (z : Fin T → U) (i : Fin (T - m)) => z ⟨m + i, by omega⟩)
      (tapeLaw μ T) (tapeLaw μ (T - m)) := by
    have := measurePreserving_infinitePi_comp_fintype μ inj
    rwa [Measure.infinitePi_eq_pi] at this
  have eq : {z | rerunWins f g s m z = true} =
      (fun (z : Fin T → U) (i : Fin (T - m)) => z ⟨m + i, by omega⟩) ⁻¹'
        {w | g (rerunFrom f s m w) = 1} := by
    ext z
    exact rerunWins_eq_true_iff m z
  have meas := measurableSet_success (g := g) (s := s) hf m
  rw [eq, measureReal_def, window.measure_preimage meas.nullMeasurableSet, ← measureReal_def,
    ← integral_indicator_one meas]
  have outcome (w : Fin (T - m) → U) : ({w | g (rerunFrom f s m w) = 1}.indicator 1 w : ℝ) =
      g ((List.ofFn s).take m ++ List.ofFn (rollout f ((List.ofFn s).take m) (T - m) w)) := by
    rcases zero_one (rerunFrom f s m w) with zero | one
    · rw [indicator_of_notMem (by simp [zero])]
      exact zero.symm
    · rw [indicator_of_mem (by exact one)]
      exact one.symm
  simp only [outcome]
  exact hf.integral_rollout fits fun y => g ((List.ofFn s).take m ++ List.ofFn y)

end Reruns

/-- **Real reruns.** -/
theorem searchForAgents : SearchForAgents.{u, v} := by
  intro V _ K hK U _ μ _ T f hf g zero_one s pos v hv t lost early p supply
  have nonneg (h : List V) : 0 ≤ g h := by rcases zero_one h with h | h <;> simp [h]
  have le_one (h : List V) : g h ≤ 1 := by rcases zero_one h with h | h <;> simp [h]
  have lost' : rerunChance K g s t = 0 := lost
  have chance : (fun m => (tapeLaw μ T).real {z | rerunWins f g s m z = true}) = p :=
    funext fun m => measureReal_rerunWins hf zero_one m
  have le : t ≤ T := by
    by_contra late
    have zero := early T (not_le.mp late)
    change v ≤ rerunChance K g s T at zero
    rw [rerunChance_of_le le_rfl, ← rerunChance_of_le (K := K) (g := g) (s := s)
      (not_le.mp late).le, lost'] at zero
    exact absurd zero (not_le.mpr hv)
  refine ⟨le, ⟨fun m hm => ⟨early m hm, ?_⟩, fun m hm =>
    rerunChance_eq_zero_of_le hK nonneg pos lost' hm⟩, fun search n limit x => ?_, fun σ => ?_⟩
  · change value K g (T - m) ((List.ofFn s).take m) ≤ 1
    refine (expectation_mono (traceMass_nonneg K (fun h => (hK h).nonneg) _ _)
      fun y => le_one _).trans (le_of_eq ?_)
    exact expectation_const_of_sum (traceMass_sum (fun h => (hK h).sum_eq_one) _ _) 1
  · exact (measureReal_searchOn (measurable_rerunWins hf) search limit x).trans
      (congrArg (fun q => nameProb q x search) chance)
  · exact ⟨fun x => (measure_name_eq_openName (measurable_rerunWins hf) σ x).trans
      (congrArg (fun q => openName q x σ) chance),
      (lintegral_reruns_eq_openPrice (measurable_rerunWins hf) σ).trans
        (congrArg (fun q => openPrice q 1 σ) chance)⟩

/-! ### The agents behind the lower bounds -/

/-- After a bit `true` the outcome is settled. -/
private theorem value_of_mem (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1) (j n : ℕ) {h : List Bool}
    (mem : true ∈ h) :
    value (oneChance v j) (fun h => if true ∈ h then 1 else 0) n h = 1 := by
  have sum (h : List Bool) : ∑ b, oneChance v j h b = 1 := by
    rw [oneChance]
    split_ifs
    · exact (isProbVec_bernoulliVec hv.1 hv.2).sum_eq_one
    · exact (isProbVec_bernoulliVec le_rfl zero_le_one).sum_eq_one
  have one (y : Fin n → Bool) : (if true ∈ h ++ List.ofFn y then (1 : ℝ) else 0) = 1 :=
    ite_eq_left (List.mem_append_left _ mem)
  simp only [value, one]
  exact expectation_const_of_sum (traceMass_sum sum _ _) 1

/-- With `n` steps left after a history without a bit `true`, the agent succeeds with probability
`v` if step `j` is still to come. -/
theorem value_oneChance {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) (j n : ℕ) {h : List Bool}
    (none : true ∉ h) :
    value (oneChance v j) (fun h => if true ∈ h then 1 else 0) n h =
      if h.length < j ∧ j ≤ h.length + n then v else 0 := by
  induction n generalizing h with
  | zero =>
    rw [value_at_end, ite_eq_right none, ite_eq_right (by omega)]
  | succ n ih =>
    have yes : true ∈ h ++ [true] := by simp
    have no : true ∉ h ++ [false] := by simp [none]
    rw [value_one_step, Fintype.sum_bool, value_of_mem v hv j n yes, ih no]
    simp only [oneChance, bernoulliVec, ite_true, Bool.false_eq_true, ite_false, List.length_append,
      List.length_singleton]
    split_ifs <;> first | omega | ring

/-- **Agents for the lower bounds.** -/
theorem searchAgents : SearchAgents := by
  intro T v hv j hj
  obtain ⟨one, le⟩ := Finset.mem_Icc.mp hj
  have hv' : v ∈ Icc (0 : ℝ) 1 := ⟨hv.1, hv.2.le⟩
  refine ⟨fun h => ?_, fun r => ?_, fun m => ?_⟩
  · rw [oneChance]
    split_ifs
    · exact isProbVec_bernoulliVec hv.1 hv.2.le
    · exact isProbVec_bernoulliVec le_rfl zero_le_one
  · simp only [oneChance, bernoulliVec, Bool.false_eq_true, ite_false]
    split_ifs
    · linarith [hv.2]
    · norm_num
  · have blank : true ∉ (List.ofFn fun _ : Fin T => false).take m := fun mem => by
      have := List.mem_of_mem_take mem
      simp at this
    rw [value_oneChance hv' j _ blank, chanceUntil]
    simp only [List.length_take, List.length_ofFn]
    have same : (min m T < j ∧ j ≤ min m T + (T - m)) ↔ m < j := by omega
    simp only [same]

end WhichStep.Replay
