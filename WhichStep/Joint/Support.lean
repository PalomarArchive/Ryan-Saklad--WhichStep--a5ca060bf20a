module

public import WhichStep.Joint.Statement
public import WhichStep.Replay.ReplayKernel

/-! # Conditional support of all response tables at once

The independent table law serves all the necessity proofs. The kernel can have
zero entries, including after a forced edit. There is no full-support premise.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Basic.Compatibility

variable {V : Type} {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

theorem factual_allowed (hs : Observed K s) (i : Fin T) :
    Allowed K s (before [] s i) (s i) := by
  refine ⟨hs i, fun j hj => congrArg s <| Fin.ext ?_⟩
  simpa only [length_before_nil] using congrArg List.length hj

variable [Fintype V]

theorem exists_allowed (hK : IsRowStochastic K) (hs : Observed K s) (h : List V) :
    ∃ a, Allowed K s h a := by
  by_cases fact : ∃ i, h = before [] s i
  · obtain ⟨i, rfl⟩ := fact
    exact ⟨s i, factual_allowed hs i⟩
  obtain ⟨a, ha⟩ := (hK h).exists_pos
  exact ⟨a, ha, fun i eq => (fact ⟨i, eq⟩).elim⟩

variable [Inhabited V]

/-- The set of lawful tables is nonempty whenever the run has positive probability. -/
theorem exists_legal (hK : IsRowStochastic K) (hs : Observed K s) :
    ∃ u, Legal K s u := by
  choose answer ok using exists_allowed hK hs
  refine ⟨fun h => if h.length < T then answer h else default, ?_, ?_⟩
  · intro h lt
    simpa only [ite_eq_left lt] using ok h
  · exact fun _ le => ite_eq_right (not_lt.mpr le)

omit [Fintype V] in
theorem Legal.factual {u : List V → V} (valid : Legal K s u) (i : Fin T) :
    u (before [] s i) = s i :=
  (valid.1 _ (by rw [length_before_nil]; exact i.isLt)).2 i rfl

section Realized

variable {Ω : Type} {f : List V → Ω → V}

omit [Fintype V] in
theorem response_at (w : Fin T → Ω) (x : Fin T → V) (i : Fin T) :
    response f w (before [] x i) = f (before [] x i) (w i) := by
  have lt : (before [] x i).length < T := (length_before_nil x i).trans_lt i.isLt
  rw [response, dite_eq_left lt, show (⟨_, lt⟩ : Fin T) = i from Fin.ext (length_before_nil x i)]

omit [Fintype V] in
theorem rollout_of_legal {w : Fin T → Ω} (valid : Legal K s (response f w)) :
    rollout f [] T w = s := by
  apply (rollout_eq_iff _ _ _ _ _).mpr
  exact fun i => (response_at w s i).symm.trans (valid.factual i)

variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A compatible sampler never selects a zero-probability answer, simultaneously
at every history, up to a single null set of tapes. -/
private theorem ae_supported (hf : IsSampler K T μ f) :
    ∀ᵐ w ∂tapeLaw μ T, ∀ h : List V, h.length < T → 0 < K h (response f w h) := by
  apply ae_all_iff.mpr
  intro h
  apply ae_all_iff.mpr
  intro lt
  have raw : ∀ᵐ z ∂μ, 0 < K h (f h z) := by
    have cells : ∀ᵐ z ∂μ, ∀ a : V, f h z = a → 0 < K h a := by
      apply ae_all_iff.mpr
      intro a
      by_cases pos : 0 < K h a
      · exact Filter.Eventually.of_forall fun _ _ => pos
      have zero : μ {z | f h z = a} = 0 := by
        apply (measureReal_eq_zero_iff (measure_ne_top _ _)).mp
        exact le_antisymm ((hf.law h lt a).trans_le (not_lt.mp pos)) measureReal_nonneg
      rw [ae_iff]
      simpa [pos] using zero
    exact cells.mono fun z hcell => hcell _ rfl
  simpa only [response, dite_eq_left lt] using
    (measurePreserving_tape_eval μ (⟨h.length, lt⟩ : Fin T)).quasiMeasurePreserving.ae raw

/-- After conditioning on the recorded run, every response at a factual
prefix equals its recorded token. Other entries still obey the kernel support. -/
theorem ae_legal (hf : IsSampler K T μ f) :
    ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s},
      Legal K s (response f w) := by
  have meas := measurableFibres_rollout f hf.fibres [] T s
  rw [ae_iff, ProbabilityTheory.cond_apply meas]
  suffices (tapeLaw μ T) ({w | rollout f [] T w = s} ∩
      {w | ¬ Legal K s (response f w)}) = 0 by rw [this, mul_zero]
  apply measure_mono_null _ (ae_iff.mp (ae_supported hf))
  rintro w ⟨eq, bad⟩ good
  refine bad ⟨fun h lt => ⟨good _ lt, ?_⟩, fun h le => ?_⟩
  · rintro i rfl
    rw [response_at]
    exact (rollout_eq_iff _ _ _ _ _).mp eq i
  · simp [response, not_lt.mpr le]

end Realized

/-- One sampler assigns strictly positive conditional probability to every
legal table. The sampler can be chosen independently of the observed run. -/
theorem full_sampler (hK : IsRowStochastic K) (T : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      ∀ (s : Fin T → V) (u : List V → V), Legal K s u →
        0 < ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}
          {w | response f w = u} := by
  classical
  let m := fun (i : Fin T) (row : List.Vector V i → V) => ∏ h, K h.val (row h)
  obtain ⟨Ω, inst, μ, f, prob, hf, masses⟩ := exists_sampler_of_tables hK T m
    (fun i => independent_mem_tablePolytope (fun h : List.Vector V i => K h.val) fun h => hK _)
  refine ⟨Ω, inst, μ, f, prob, hf, fun s u valid => ?_⟩
  let want := fun (i : Fin T) (h : List.Vector V i) => u h.val
  let cell := fun i : Fin T => {z | (fun h : List.Vector V i => f h.val z) = want i}
  have positive (i : Fin T) : 0 < μ.real (cell i) := by
    have eval := masses i (fun r => r = want i)
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] at eval
    change μ.real (cell i) = m i (want i) at eval
    rw [eval]
    exact Finset.prod_pos fun h _ => (valid.1 h.val (h.property.trans_lt i.isLt)).1
  have box : (tapeLaw μ T) (Set.univ.pi cell) ≠ 0 := by
    rw [tapeLaw_pi]
    exact Finset.prod_ne_zero_iff.mpr fun i _ =>
      mt (measureReal_eq_zero_iff (measure_ne_top _ _)).mpr (positive i).ne'
  apply ProbabilityTheory.cond_pos_of_inter_ne_zero (measurableFibres_rollout f hf.fibres [] T s)
  intro zero
  apply box
  refine measure_mono_null ?_ zero
  intro w hw
  have eq : response f w = u := by
    funext h
    by_cases lt : h.length < T
    · rw [response, dite_eq_left lt]
      exact congrFun (hw (⟨h.length, lt⟩ : Fin T) (Set.mem_univ _)) ⟨h, rfl⟩
    · simp [response, lt, valid.2 h (not_lt.mp lt)]
  exact ⟨rollout_of_legal (K := K) (by rwa [eq]), eq⟩

/-- Conditional certainty under all samplers is exactly pointwise truth for
all legal response tables, for any predicate of the finite table. -/
theorem sure_iff (hK : IsRowStochastic K) (s : Fin T → V) (P : (List V → V) → Prop) :
    Sure K s P ↔ ∀ u, Legal K s u → P u := by
  constructor
  · intro sure u valid
    obtain ⟨Ω, inst, μ, f, prob, hf, all⟩ := full_sampler hK T
    by_contra no
    apply (all s u valid).ne'
    apply measure_mono_null _ (ae_iff.mp (sure hf))
    exact fun w eq => show ¬ P (response f w) by rwa [show response f w = u from eq]
  · intro all _ _ _ _ _ hf
    exact (ae_legal hf).mono fun w law => all _ law

end WhichStep.Joint
