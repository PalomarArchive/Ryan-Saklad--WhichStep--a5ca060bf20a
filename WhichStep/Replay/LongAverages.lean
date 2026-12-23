module

public import WhichStep.Replay.LongRunTails
public import WhichStep.Replay.RescueFewStates
public import WhichStep.Replay.RevivalDraws

/-! # Averages over long runs hardly depend on the sampler: proof

`LongRunTails` bounds the mean of the average score of a replay, given any other observation on the
same probability space. Here the observation is the run of a sampler. The later steps of the replay
read later noises than the run up to the change, so they do not depend on the history before the
change (`tapeLaw_real_before_inter`). Hence the replay is a fresh run of the agent, also given this
history, and the bound holds among the runs that begin with it.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Decision (integral_comp_eq_sum_fibres)
open Basic.Probability (IsRowStochastic eventMass eventMass_def eventMass_mono eventMass_univ
  measureReal_cond_eq_div)
open Basic.Sampling (IsCalibrated MeasurableFibres measurableSet_mem_of_fibres)
open Basic.Sequence (TokenKernel before measurableFibres_rollout rollout rolloutList
  rolloutList_append rolloutList_ofFn tapeLaw tapeLaw_iIndepFun tapeLaw_map_eval traceMass
  traceMass_nonneg traceMass_sum)
open Basic.Processes (exists_poisson_range)

universe u v w

/-! ### The noises before and after the change -/

section Tape

variable {V : Type u} {U : Type v} [MeasurableSpace U] {f : List V → U → V} {N : ℕ}

/-- The later noises of a tape, those of the steps after step `t`. -/
def laterNoises (t : Fin N) (u : Fin N → U) : Fin (N - (t + 1)) → U :=
  fun i => u ⟨t + 1 + i, by omega⟩

theorem measurable_laterNoises (t : Fin N) : Measurable (laterNoises (U := U) t) :=
  measurable_pi_iff.mpr fun _ => measurable_pi_apply _

/-- The later noises have the law of fresh noises. -/
theorem map_laterNoises (μ : Measure U) [IsProbabilityMeasure μ] (t : Fin N) :
    (tapeLaw μ N).map (laterNoises t) = tapeLaw μ (N - (t + 1)) := by
  have inj : Function.Injective fun i : Fin (N - (t + 1)) => (⟨t + 1 + i, by omega⟩ : Fin N) := by
    intro i j hij
    have := congrArg Fin.val hij
    exact Fin.ext (by simpa using this)
  have ind := (tapeLaw_iIndepFun μ N).precomp inj
  have key := (ProbabilityTheory.iIndepFun_iff_map_fun_eq_pi_map
    fun i => (measurable_pi_apply _).aemeasurable).mp ind
  refine key.trans ?_
  simp only [tapeLaw_map_eval]

omit [MeasurableSpace U] in
/-- The tokens before step `t` are a run on the first `t` noises. -/
theorem before_rollout_eq (t : Fin N) (u : Fin N → U) :
    before [] (rollout f [] N u) t = List.ofFn (rollout f [] t fun i => u ⟨i, by omega⟩) := by
  have cut : (List.ofFn u).take t = List.ofFn fun i : Fin t => u ⟨i, by omega⟩ := by
    apply List.ext_getElem
    · simp only [List.length_take, List.length_ofFn]
      omega
    · intro i h₁ h₂
      simp
  have key := congrArg (List.take t)
    (rolloutList_append f [] ((List.ofFn u).take t) ((List.ofFn u).drop t))
  rw [List.take_append_drop, rolloutList_ofFn, List.take_append_of_le_length (by simp),
    List.take_of_length_le (l := rolloutList f [] ((List.ofFn u).take t)) (by simp), cut,
    rolloutList_ofFn] at key
  exact key

/-- **The replay after the change does not depend on the history before it.** The history before
step `t` reads the first noises, and the tokens after step `t` read the later noises. -/
theorem tapeLaw_real_before_inter (μ : Measure U) [IsProbabilityMeasure μ]
    (fibres : ∀ h, MeasurableFibres (f h)) (t : Fin N) (h h' : List V)
    (y : Fin (N - (t + 1)) → V) :
    (tapeLaw μ N).real ({u | before [] (rollout f [] N u) t = h} ∩
        {u | rollout f h' (N - (t + 1)) (laterNoises t u) = y}) =
      (tapeLaw μ N).real {u | before [] (rollout f [] N u) t = h} *
        (tapeLaw μ (N - (t + 1))).real {u | rollout f h' (N - (t + 1)) u = y} := by
  have apart : Disjoint (Finset.Iio t) (Finset.Ioi t) :=
    Finset.disjoint_left.mpr fun i hi hi' =>
      lt_asymm (Finset.mem_Iio.mp hi) (Finset.mem_Ioi.mp hi')
  have ind := (tapeLaw_iIndepFun μ N).indepFun_finset (Finset.Iio t) (Finset.Ioi t) apart
    fun i => measurable_pi_apply i
  let A : Set (Finset.Iio t → U) := {w | List.ofFn (rollout f [] t fun i : Fin t =>
    w ⟨⟨i, by omega⟩, Finset.mem_Iio.mpr i.isLt⟩) = h}
  let B : Set (Finset.Ioi t → U) := {w | rollout f h' (N - (t + 1)) (fun i =>
    w ⟨⟨t + 1 + i, by omega⟩, Finset.mem_Ioi.mpr (Fin.lt_def.mpr (by simp only []; omega))⟩) = y}
  have hA : MeasurableSet A := by
    by_cases len : h.length = t
    · have eq : A = {w | rollout f [] t (fun i : Fin t =>
          w ⟨⟨i, by omega⟩, Finset.mem_Iio.mpr i.isLt⟩) = fun i => h[i]'(by omega)} := by
        ext w
        simp only [A, Set.mem_ofPred_eq]
        constructor
        · intro eq
          funext i
          simp [← eq]
        · intro eq
          rw [eq]
          exact List.ext_getElem (by simp [len]) fun i _ _ => by simp
      rw [eq]
      exact measurableFibres_rollout f fibres [] t _ |>.preimage
        (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
    · have eq : A = ∅ := by
        ext w
        simp only [A, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro eq
        exact len (by rw [← eq, List.length_ofFn])
      rw [eq]
      exact MeasurableSet.empty
  have hB : MeasurableSet B := (measurableFibres_rollout f fibres h' _ y).preimage
    (measurable_pi_iff.mpr fun i => measurable_pi_apply _)
  have key := ind.measure_inter_preimage_eq_mul A B hA hB
  have first : {u : Fin N → U | before [] (rollout f [] N u) t = h} =
      (fun (u : Fin N → U) (i : Finset.Iio t) => u i) ⁻¹' A := by
    ext u
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage, before_rollout_eq]
  have second : {u : Fin N → U | rollout f h' (N - (t + 1)) (laterNoises t u) = y} =
      (fun (u : Fin N → U) (i : Finset.Ioi t) => u i) ⁻¹' B := rfl
  have fresh : (tapeLaw μ N).real {u | rollout f h' (N - (t + 1)) (laterNoises t u) = y} =
      (tapeLaw μ (N - (t + 1))).real {u | rollout f h' (N - (t + 1)) u = y} := by
    rw [← map_laterNoises μ t, map_measureReal_apply (measurable_laterNoises t)
      (measurableFibres_rollout f fibres h' _ y)]
    rfl
  rw [← fresh, first, second, measureReal_def, key, ENNReal.toReal_mul]
  rfl

end Tape

/-! ### The blame -/

section Blame

variable {V Z : Type u} [Fintype V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
  [IsProbabilityMeasure μ] {K : TokenKernel V} {f : List V → U → V} {N : ℕ}

/-- The probability that a run begins with the history `h`. -/
theorem IsSampler.real_before (hf : IsSampler K N μ f) (t : Fin N) (h : List V) :
    (tapeLaw μ N).real {u | before [] (rollout f [] N u) t = h} =
      eventMass (traceMass K [] N) {s | before [] s t = h} := by
  classical
  have fibres := measurableFibres_rollout f hf.fibres [] N
  have key := integral_comp_eq_sum_fibres (μ := tapeLaw μ N) fibres
    fun s => if before [] s t = h then (1 : ℝ) else 0
  have indicator : (fun u => if before [] (rollout f [] N u) t = h then (1 : ℝ) else 0) =
      {u | before [] (rollout f [] N u) t = h}.indicator 1 := by
    funext u
    simp [Set.indicator_apply]
  have meas : MeasurableSet {u | before [] (rollout f [] N u) t = h} :=
    measurableSet_mem_of_fibres fibres {s | before [] s t = h}
  rw [indicator, integral_indicator_one meas] at key
  rw [key, eventMass_def]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [hf.run_law (by simp) s]
  simp only [Set.mem_ofPred_eq]
  split <;> simp

variable [Fintype Z] [DecidableEq Z] {state : List V → Z} {P : Matrix Z Z ℝ} {S : Set Z}
  {r φ : Z → ℝ} {ρ lo D : ℝ}

/-- **The blame among the runs that begin with `h`.** Let `φ` solve the Poisson equation on `S`, and
let its values lie in an interval of length `D`. If the change after `h` leads to a state in `S`,
then the runs that begin with `h` and whose blame differs from `ρ` by more than
`D * (1 + c * √T) / T` have a share of at most `2 * exp (-2 * c ^ 2)`. -/
theorem IsSampler.eventMass_before_blame_lt (hf : IsSampler K N μ f) (rows : IsRowStochastic K)
    (rowsP : IsRowStochastic P) (law : HasStepLaw K state P)
    (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) (hD : 0 ≤ D)
    (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) (t : Fin N) {a : V} {h : List V}
    (start : state (h ++ [a]) ∈ S) {m T : ℕ} (low : t < m) (high : m + T ≤ N + 1) (hT : 0 < T)
    {c : ℝ} (hc : 0 ≤ c) :
    eventMass (traceMass K [] N) {s | before [] s t = h ∧
        D * (1 + c * √T) / T < |blame μ f (averageScore state r m T) s t a - ρ|} ≤
      2 * Real.exp (-2 * c ^ 2) * eventMass (traceMass K [] N) {s | before [] s t = h} := by
  classical
  have fibres := measurableFibres_rollout f hf.fibres [] N
  have mass (s : Fin N → V) : (tapeLaw μ N).real {u | rollout f [] N u = s} = traceMass K [] N s :=
    hf.run_law (by simp) s
  have nonneg := traceMass_nonneg K rows.nonneg [] N
  set B : Set (Fin N → U) := {u | before [] (rollout f [] N u) t = h} with hB
  have measB : MeasurableSet B := measurableSet_mem_of_fibres fibres {s | before [] s t = h}
  have share : (tapeLaw μ N).real B = eventMass (traceMass K [] N) {s | before [] s t = h} :=
    hf.real_before t h
  rw [← share]
  rcases (measureReal_nonneg (μ := tapeLaw μ N) (s := B)).eq_or_lt with zero | pos
  · rw [← zero, mul_zero, zero, share]
    exact eventMass_mono nonneg fun s hs => hs.1
  have len : h.length = t := by
    by_contra other
    have none : B = ∅ := by
      ext u
      simp only [hB, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro eq
      exact other (by rw [← eq, length_before_nil])
    rw [none, measureReal_empty] at pos
    exact lt_irrefl _ pos
  let ν := ProbabilityTheory.cond (tapeLaw μ N) B
  have : IsProbabilityMeasure ν := ProbabilityTheory.cond_isProbabilityMeasure fun none => pos.ne'
    (by rw [measureReal_def, none, ENNReal.toReal_zero])
  let replay (u : Fin N → U) : Fin (N - (t + 1)) → V :=
    rollout f (h ++ [a]) (N - (t + 1)) (laterNoises t u)
  have fresh : IsCalibrated ν replay (traceMass K (h ++ [a]) (N - (t + 1))) := by
    intro y
    have fits : (h ++ [a]).length + (N - (t + 1)) ≤ N := by
      simp only [List.length_append, List.length_singleton]
      omega
    rw [← hf.run_law fits y]
    simp only [ν]
    rw [measureReal_cond_eq_div _ measB, div_eq_iff pos.ne', mul_comm]
    exact tapeLaw_real_before_inter μ hf.fibres t h (h ++ [a]) y
  have key := eventMass_condMean_averageScore_lt (ν := ν) (run := rollout f [] N)
    (replay := replay) rows rowsP law closed hD poisson range fibres
    (fun y => (measurableFibres_rollout f hf.fibres _ _ y).preimage (measurable_laterNoises t))
    fresh start (m := m) (T := T) (by simp only [List.length_append, List.length_singleton]; omega)
    (by simp only [List.length_append, List.length_singleton]; omega) hT hc
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left key pos.le).trans_eq (mul_comm _ _))
  rw [eventMass_def, eventMass_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ => ?_
  by_cases begins : before [] s t = h
  swap
  · simp only [Set.mem_ofPred_eq, begins, false_and, ite_false]
    exact mul_nonneg pos.le (by split; exacts [measureReal_nonneg, le_rfl])
  have inside : B ∩ {u | rollout f [] N u = s} = {u | rollout f [] N u = s} := by
    refine Set.inter_eq_right.mpr fun u hu => ?_
    simp only [hB, Set.mem_ofPred_eq] at hu ⊢
    rw [hu, begins]
  have weight : (tapeLaw μ N).real B * ν.real {u | rollout f [] N u = s} =
      traceMass K [] N s := by
    simp only [ν]
    rw [measureReal_cond_eq_div _ measB, inside, mul_div_cancel₀ _ pos.ne', mass]
  have same : blame μ f (averageScore state r m T) s t a =
      ∫ u, averageScore state r m T (h ++ [a] ++ List.ofFn (replay u))
        ∂ProbabilityTheory.cond ν {u | rollout f [] N u = s} := by
    simp only [ν]
    rw [ProbabilityTheory.cond_cond_eq_cond_inter measB (fibres s), inside, blame]
    refine integral_congr_ae ?_
    filter_upwards [ProbabilityTheory.ae_cond_mem (fibres s)] with u hu
    rw [ofFn_rollout_changed hu, begins]
    rfl
  rw [mul_ite, mul_zero, weight]
  simp only [Set.mem_ofPred_eq, begins, true_and, same]
  exact le_rfl

/-- **The blame among all runs.** If the change leads to a state in `S` on every possible run, then
the runs whose blame differs from `ρ` by more than `D * (1 + c * √T) / T` have total probability at
most `2 * exp (-2 * c ^ 2)`. -/
theorem IsSampler.eventMass_blame_lt (hf : IsSampler K N μ f) (rows : IsRowStochastic K)
    (rowsP : IsRowStochastic P) (law : HasStepLaw K state P)
    (closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S) (hD : 0 ≤ D)
    (poisson : ∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w)
    (range : ∀ z, φ z ∈ Set.Icc lo (lo + D)) (t : Fin N) {a : V}
    (start : ∀ s, 0 < traceMass K [] N s → state (before [] s t ++ [a]) ∈ S) {m T : ℕ}
    (low : t < m) (high : m + T ≤ N + 1) (hT : 0 < T) {c : ℝ} (hc : 0 ≤ c) :
    eventMass (traceMass K [] N)
        {s | D * (1 + c * √T) / T < |blame μ f (averageScore state r m T) s t a - ρ|} ≤
      2 * Real.exp (-2 * c ^ 2) := by
  classical
  have nonneg := traceMass_nonneg K rows.nonneg [] N
  let H : Finset (List V) := Finset.univ.image fun s : Fin N → V => before [] s t
  have split (E : Set (Fin N → V)) : eventMass (traceMass K [] N) E =
      ∑ h ∈ H, eventMass (traceMass K [] N) {s | before [] s t = h ∧ s ∈ E} := by
    simp only [eventMass_def]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.sum_eq_single (before [] s t)]
    · simp
    · intro h _ other
      simp [other.symm]
    · intro out
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ s)) out
  have total : ∑ h ∈ H, eventMass (traceMass K [] N) {s | before [] s t = h} = 1 := by
    have all := split Set.univ
    simp only [Set.mem_univ, and_true, eventMass_univ] at all
    rw [← all, traceMass_sum rows.sum_eq_one]
  rw [split]
  calc _ ≤ ∑ h ∈ H, 2 * Real.exp (-2 * c ^ 2) *
        eventMass (traceMass K [] N) {s | before [] s t = h} := by
        refine Finset.sum_le_sum fun h _ => ?_
        by_cases good : state (h ++ [a]) ∈ S
        · exact hf.eventMass_before_blame_lt rows rowsP law closed hD poisson range t good low high
            hT hc
        · have none : eventMass (traceMass K [] N) {s | before [] s t = h} = 0 := by
            rw [eventMass_def]
            refine Finset.sum_eq_zero fun s _ => ?_
            split_ifs with hs
            · refine ((nonneg s).eq_or_lt.resolve_right fun pos => good ?_).symm
              have := start s pos
              rwa [show before [] s t = h from hs] at this
            · rfl
          rw [none, mul_zero, ← none]
          exact eventMass_mono nonneg fun s hs => hs.1
    _ = _ := by rw [← Finset.mul_sum, total, mul_one]

end Blame

/-! ### Agents that are given by states -/

section StateAgents

variable {V Z : Type u} [Fintype V] [DecidableEq Z]

/-- If the law of the next token depends only on the current state, and the token updates the state
in the same way at every step, then the states move by a step law. -/
theorem hasStepLaw_of_next {law : Z → V → ℝ} {next : Z → V → Z} {state : List V → Z}
    (update : ∀ h b, state (h ++ [b]) = next (state h) b) :
    HasStepLaw (fun h => law (state h)) state (stepLaw law next) := by
  intro h
  simp only [update, stepLaw]

/-- The states of a `StateAgent` move by a step law if its laws and its next states are the same at
every step. -/
theorem StateAgent.hasStepLaw (A : StateAgent V Z) {law : Z → V → ℝ} {next : Z → V → Z}
    (sameLaw : ∀ r, A.law r = law) (sameNext : ∀ r, A.next r = next) :
    HasStepLaw A.kernel A.state (stepLaw law next) := by
  have kernel : A.kernel = fun h => law (A.state h) := by
    funext h
    rw [StateAgent.kernel, sameLaw]
  rw [kernel]
  exact hasStepLaw_of_next fun h b => by rw [A.state_append, sameNext]

end StateAgents

/-- **Averages over long runs hardly depend on the sampler.** -/
theorem longAverages : LongAverages.{u, v} := by
  intro V Z _ _ _ K state P r S goal rows rowsP law common score
  obtain ⟨ρ, D, φ, average, greatest, hD, poisson, range⟩ :=
    exists_poisson_range rowsP common score
  refine ⟨ρ, D, average, greatest, ?_⟩
  intro U _ μ _ f N hf t a m T c low high hT hc
  exact ⟨fun h start => hf.eventMass_before_blame_lt rows rowsP law common.closed hD poisson range t
    start low high hT hc.le, fun start => hf.eventMass_blame_lt rows rowsP law common.closed hD
    poisson range t start low high hT hc.le⟩

end WhichStep.Replay
