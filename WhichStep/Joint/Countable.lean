module

public import WhichStep.Joint.CountableLoss

/-! # Certainty with countably many tokens: the proof

The upper bound for all samplers and the sampler that reaches the lower bound decide certainty.
The test for a possible pass is the finite one. Its winning play uses finitely many answers, and
independent answers at all histories give them positive probability.

* `chain_failure_given_run`: the chance of no passing subset given the run is at most one minus
  the value, divided by the probability of the run, for every sampler.
* `countable_certainty`: the theorem.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {g : List V → Bool}
  {D : Finset (Fin T)} {k : ℕ}

/-- Independent noises satisfy the chain condition from the first step on. -/
theorem looksRight_of_sampler {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : List V → Ω → V} (hf : IsSampler K T μ f) :
    LooksRight K 0 (tapeLaw μ T) f :=
  IsSampler.looksRight (n := 0) (by rwa [Nat.zero_add])

/-! ### The test for a possible pass -/

/-- Every history has an answer that is allowed given the run. -/
theorem exists_allowed_countable (hK : CountableRows K) (obs : Observed K s) (h : List V) :
    ∃ a, Allowed K s h a := by
  by_cases fact : ∃ i, h = before [] s i
  · obtain ⟨i, rfl⟩ := fact
    exact ⟨s i, obs i, fun j eq => by rw [before_step eq]⟩
  · obtain ⟨a, pos⟩ := hK.exists_pos h
    exact ⟨a, pos, fun i eq => (fact ⟨i, eq⟩).elim⟩

variable [Inhabited V]

/-- One legal table wins at every budget up to `B` at which a possible play wins. -/
theorem helping_table_countable (hK : CountableRows K) (obs : Observed K s) (g : List V → Bool)
    (D : Finset (Fin T)) (B : ℕ) :
    ∃ u, Legal K s u ∧ ∀ k ≤ B, Can K s g D T [] k → Play u s g D T [] k := by
  classical
  choose answer legal best using fun h => select_child (Allowed K s h)
    (fun a k => Can K s g D (T - (h.length + 1)) (h ++ [a]) k)
    (exists_allowed_countable hK obs h) (fun _ _ _ le => can_mono le) B
  let u := fun h : List V => if h.length < T then answer h else default
  have at_h {h : List V} (lt : h.length < T) : u h = answer h := ite_eq_left lt
  refine ⟨u, ⟨fun h lt => at_h lt ▸ legal h, fun _ le => ite_eq_right (not_lt.mpr le)⟩,
    fun k cap => ?_⟩
  refine compare_games _ _ _ _ _ B (fun h n j len cost ih reach => ih (u h) ?_)
    (Nat.zero_add _) cap
  have good := best h j cost
  rw [show T - (h.length + 1) = n by omega] at good
  rw [at_h (by omega)]
  exact good reach

/-- A possible play has positive probability for a sampler with independent steps. -/
theorem supported_possible_of_can (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (can : Can K s g D T [] k) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ (∀ h z, 0 < K h (f h z)) ∧
      ∃ A : Set (Fin T → Ω), MeasurableSet A ∧
        A ⊆ {w | rollout f [] T w = s} ∩ {w | Within g D k (response f w)} ∧
        0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} A := by
  classical
  obtain ⟨u, valid, wins⟩ := helping_table_countable hK obs g D k
  obtain ⟨C, sub, size, pass⟩ := (play_iff_within valid fail D k).mp (wins k le_rfl can)
  obtain ⟨x, win, path⟩ := (pass_iff valid fail C).mp pass
  obtain ⟨Ω, _, μ, f, prob, hf, support, spread⟩ := supported_spread_sampler hK T
  refine ⟨Ω, _, μ, f, prob, hf, support, ?_⟩
  -- the answers along one winning path suffice
  have some := spread s u valid (Finset.univ.image (before [] x))
  have run := measurableFibres_rollout f hf.fibres [] T s
  let H := Finset.univ.image (before [] x)
  let A : Set (Fin T → Ω) := {w | ∀ h ∈ H, response f w h = u h}
  have meas : MeasurableSet A := by
    simp only [A, Set.ofPred_forall]
    exact MeasurableSet.biInter (Finset.countable_toSet H)
      fun h _ => measurableSet_answer hf.fibres h (u h)
  refine ⟨{w | rollout f [] T w = s} ∩ A, run.inter meas, ?_, ?_⟩
  · rintro w ⟨record, answers⟩
    refine ⟨record, C, sub, size, (pass_iff (legal_of_run record) fail C).mpr ⟨x, win, fun i => ?_⟩⟩
    rw [answers _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))]
    exact path i
  · rw [ProbabilityTheory.cond_apply run] at some ⊢
    rwa [← Set.inter_assoc, Set.inter_self]

/-- A possible play has positive probability for a sampler with independent steps. -/
theorem possible_of_can [Countable V] (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (can : Can K s g D T [] k) :
    PossibleOnRun K s (Within g D k) := by
  obtain ⟨Ω, _, μ, f, prob, hf, _, A, _, sub, positive⟩ := supported_possible_of_can hK obs fail can
  exact ⟨Ω, _, μ, f, prob, hf, positive.trans_le (measure_mono (sub.trans Set.inter_subset_right))⟩

section Linked

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P]
  {f : List V → Ω → V}

/-- A pass of positive probability is a possible play, for every sampler that satisfies the chain
condition. -/
theorem can_of_possible [Countable V] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P] {f : List V → Ω → V}
    (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false)
    (pos : 0 < ProbabilityTheory.cond P {w | rollout f [] T w = s}
      {w | Within g D k (response f w)}) : Can K s g D T [] k := by
  by_contra none
  refine pos.ne' ?_
  have never : ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s},
      ¬ Within g D k (response f w) :=
    (chain_legal hK hP s).mono fun w valid within =>
      none ((play_between valid g D k).2 ((play_iff_within valid fail D k).mpr within))
  simpa only [not_not] using ae_iff.mp never

/-- **No sampler fails more often.** Given the run, the chance that no subset within the budget
passes is at most one minus the value, divided by the probability of the run. -/
theorem atomic_chain_failure_given_run (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) :
    (ProbabilityTheory.cond P {w | rollout f [] T w = s}).real
        {w | ¬ Within g D k (response f w)} ≤
      (1 - bestChance K s g D T [] k) / ∏ i, K (before [] s i) (s i) := by
  have run : P.real {w | rollout f [] T w = s} = ∏ i, K (before [] s i) (s i) := by
    rw [← hP.law [] rfl s s]
    congr 1
    ext w
    exact rollout_eq_iff _ _ _ _ _
  rw [measureReal_cond_eq_div _ (measurableFibres_rollout f hP.fibres [] T s), run]
  exact div_le_div_of_nonneg_right (atomic_chain_failure_le hK hP fail D k)
    (Finset.prod_nonneg fun i _ => hK.nonneg _ _)

theorem chain_failure_given_run [Countable V] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P] {f : List V → Ω → V}
    (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false) (D : Finset (Fin T)) (k : ℕ) :
    (ProbabilityTheory.cond P {w | rollout f [] T w = s}).real
        {w | ¬ Within g D k (response f w)} ≤
      (1 - bestChance K s g D T [] k) / ∏ i, K (before [] s i) (s i) :=
  atomic_chain_failure_given_run hK hP fail D k

/-- A value of one gives a pass almost surely, for every sampler that satisfies the chain
condition. -/
theorem atomic_chain_sure_of_one (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false) (one : bestChance K s g D T [] k = 1) :
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, Within g D k (response f w) := by
  have le := atomic_chain_failure_given_run hK hP fail D k
  rw [one, sub_self, zero_div] at le
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp
    (le_antisymm le measureReal_nonneg))

theorem chain_sure_of_one [Countable V] {Ω : Type} [MeasurableSpace Ω]
    {P : Measure (Fin T → Ω)} [IsProbabilityMeasure P] {f : List V → Ω → V}
    (hK : CountableRows K) (hP : LooksRight K 0 P f)
    (fail : g (List.ofFn s) = false) (one : bestChance K s g D T [] k = 1) :
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, Within g D k (response f w) :=
  atomic_chain_sure_of_one hK hP fail one

end Linked

/-- Certainty under all samplers with independent steps forces the value one. -/
theorem atomic_one_of_sure (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (sure : Sure K s (Within g D k)) :
    bestChance K s g D T [] k = 1 := by
  by_contra ne
  have pos : 0 < 1 - bestChance K s g D T [] k :=
    sub_pos.mpr (lt_of_le_of_ne (bestChance_mem hK s g D T [] k).2 ne)
  obtain ⟨Ω, _, μ, f, prob, hf, A, _, sub, bound⟩ := atomic_failing_sampler hK obs fail D k rfl pos
  have never : ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s} A = 0 :=
    measure_mono_null (sub.trans Set.inter_subset_right) (ae_iff.mp (sure hf))
  rw [measureReal_def, never, ENNReal.toReal_zero] at bound
  refine absurd bound (not_le.mpr (Finset.prod_pos fun i _ => ?_))
  exact lt_min zero_lt_one (div_pos pos (mul_pos (by exact_mod_cast i.pos) (obs i)))

theorem one_of_sure [Countable V] (hK : CountableRows K) (obs : Observed K s)
    (fail : g (List.ofFn s) = false) (sure : Sure K s (Within g D k)) :
    bestChance K s g D T [] k = 1 :=
  atomic_one_of_sure hK obs fail sure

/-- **Certainty with countably many tokens.** -/
theorem countable_certainty : CountableCertainty := by
  intro V _ _ T K hK s obs g fail D k
  have to_sure (chain : ChainSure K s (Within g D k)) : Sure K s (Within g D k) :=
    fun hf => chain (looksRight_of_sampler hf)
  have of_one (one : bestChance K s g D T [] k = 1) : ChainSure K s (Within g D k) :=
    fun hP => chain_sure_of_one hK hP fail one
  refine ⟨⟨one_of_sure hK obs fail, fun one => to_sure (of_one one)⟩,
    ⟨fun chain => one_of_sure hK obs fail (to_sure chain), of_one⟩,
    fun δ gap pos => failing_sampler hK obs fail D k gap pos, ⟨?_, possible_of_can hK obs fail⟩,
    ⟨?_, fun can => ?_⟩⟩
  · rintro ⟨Ω, _, μ, f, _, hf, pos⟩
    exact can_of_possible hK (looksRight_of_sampler hf) fail pos
  · rintro ⟨Ω, _, P, f, _, hP, pos⟩
    exact can_of_possible hK hP fail pos
  · obtain ⟨Ω, _, μ, f, _, hf, pos⟩ := possible_of_can hK obs fail can
    exact ⟨Ω, _, tapeLaw μ T, f, inferInstance, looksRight_of_sampler hf, pos⟩

end WhichStep.Joint
