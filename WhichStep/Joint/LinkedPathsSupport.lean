module

public import WhichStep.Joint.LinkedPathsStatement
public import WhichStep.Joint.Support

/-! # Certain verdicts when the steps may share randomness

An answer outside its support has probability zero, whatever the steps share. There are finitely
many histories, so almost surely no such answer occurs anywhere in the table. In the other
direction a sampler with independent rows gives every legal table positive probability.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling (MeasurableFibres)
open Replay Basic.Compatibility Linked

variable {V : Type} [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

namespace Linked

section Sampler

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure (Fin T → Ω)} {f : List V → Ω → V}

/-- Given the recorded run, the table is almost surely legal. -/
theorem SupportedSampler.ae_legal [Countable V] (hP : SupportedSampler K P f) (s : Fin T → V) :
    ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, Legal K s (response f w) := by
  have all : ∀ᵐ w ∂P, ∀ h : List V, h.length < T → 0 < K h (response f w h) :=
    ae_all_iff.mpr fun h => ae_all_iff.mpr fun lt => hP.support h lt
  have meas := measurableFibres_rollout f hP.fibres [] T s
  rw [ae_iff, ProbabilityTheory.cond_apply meas]
  suffices P ({w | rollout f [] T w = s} ∩ {w | ¬ Legal K s (response f w)}) = 0 by
    rw [this, mul_zero]
  apply measure_mono_null _ (ae_iff.mp all)
  rintro w ⟨run, bad⟩ good
  refine bad ⟨fun h lt => ⟨good h lt, ?_⟩, fun h le => by simp [response, not_lt.mpr le]⟩
  rintro i rfl
  rw [response_at]
  exact (rollout_eq_iff _ _ _ _ _).mp run i

/-- If the rows are independent, every legal table has positive probability given the run. So a
property that is certain given the run holds at every legal table. -/
theorem IndependentRows.holds [Fintype V] [IsFiniteMeasure P] (hP : IndependentRows K P f)
    (fibres : ∀ h, MeasurableFibres (f h)) {E : (List V → V) → Prop}
    (sure : ∀ᵐ w ∂ProbabilityTheory.cond P {w | rollout f [] T w = s}, E (response f w))
    {u : List V → V} (valid : Legal K s u) : E u := by
  by_contra no
  have meas := measurableFibres_rollout f fibres [] T s
  have pos : 0 < P.real {w | ∀ h : List V, h.length < T → response f w h = u h} := by
    rw [hP u]
    exact Finset.prod_pos fun r _ => Finset.prod_pos fun h _ =>
      (valid.1 h.1 (h.2.trans_lt r.isLt)).1
  have table {w : Fin T → Ω} (same : ∀ h : List V, h.length < T → response f w h = u h) :
      response f w = u := by
    funext h
    by_cases lt : h.length < T
    · exact same h lt
    · rw [valid.2 h (not_lt.mp lt), response, dite_eq_right lt]
  refine (ENNReal.toReal_pos_iff.mp pos).1.ne' (measure_mono_null (t :=
    {w | rollout f [] T w = s} ∩ {w | ¬ E (response f w)}) (fun w same => ?_) ?_)
  · have eq := table same
    exact ⟨rollout_of_legal (K := K) (by rwa [eq]), by rwa [Set.mem_ofPred_eq, eq]⟩
  · by_contra some
    exact (ProbabilityTheory.cond_pos_of_inter_ne_zero meas some).ne' (ae_iff.mp sure)

/-- A linked sampler gives only supported answers, since every history lies on some path. -/
theorem _root_.WhichStep.Replay.LooksRight.supported [Fintype V]
    [IsProbabilityMeasure P] (hP : LooksRight K 0 P f) (hK : IsRowStochastic K) :
    SupportedSampler K P f where
  prob := inferInstance
  fibres := hP.fibres
  support h lt := by
    let x : Fin T → V := string h
    let i : Fin T := ⟨h.length, lt⟩
    have on : before [] x i = h := by
      apply List.ext_getElem
      · simp only [before, i, List.nil_append, List.length_take, List.length_ofFn]
        omega
      · intro j _ hj
        simp [before, x, string, hj]
    have here (w : Fin T → Ω) : response f w h = f (before [] x i) (w i) := by
      rw [← response_at (f := f) w x i, on]
    rw [ae_iff]
    refine measure_mono_null (t := ⋃ y : {y : Fin T → V // ¬ 0 < K h (y i)},
      {w | ∀ r, f (before [] x r) (w r) = y.1 r}) (fun w hw => ?_) (measure_iUnion_null fun y => ?_)
    · rw [Set.mem_ofPred_eq, here] at hw
      exact Set.mem_iUnion.mpr ⟨⟨fun r => f (before [] x r) (w r), hw⟩, fun r => rfl⟩
    · rw [← measureReal_eq_zero_iff, hP.law [] rfl x y.1]
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [on]
      exact le_antisymm (not_lt.mp y.2) (hK.nonneg h _)

end Sampler

/-- For every kernel there is a sampler with independent steps in which all rows are independent. -/
theorem exists_independentRows [Fintype V] (hK : IsRowStochastic K) (T : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ IndependentRows K (tapeLaw μ T) f := by
  classical
  obtain ⟨Ω, inst, μ, f, prob, hf, masses⟩ := exists_sampler_of_tables hK T
    (fun (r : Fin T) (row : List.Vector V r → V) => ∏ h, K h.1 (row h))
    (fun r => independent_mem_tablePolytope (fun h : List.Vector V r => K h.1) fun h => hK _)
  refine ⟨Ω, inst, μ, f, prob, hf, fun u => ?_⟩
  have box : {w : Fin T → Ω | ∀ h : List V, h.length < T → response f w h = u h} =
      Set.univ.pi fun r : Fin T => {z | (fun h : List.Vector V r => f h.1 z) = fun h => u h.1} := by
    ext w
    constructor
    · intro all r _
      funext h
      have lt : h.1.length < T := h.2.trans_lt r.isLt
      have row := all h.1 lt
      rwa [response, dite_eq_left lt, show (⟨_, lt⟩ : Fin T) = r from Fin.ext h.2] at row
    · intro all h lt
      rw [response, dite_eq_left lt]
      exact congrFun (all ⟨h.length, lt⟩ (Set.mem_univ _)) ⟨h, rfl⟩
  rw [box, measureReal_def, tapeLaw_pi, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have eval := masses r fun row => row = fun h => u h.1
  change μ.real _ = _
  simpa only [Finset.sum_ite_eq', Finset.mem_univ, ite_true] using eval

end Linked

/-- Certain verdicts are the same for every class of samplers that gives only supported answers and
contains a sampler with independent rows. -/
theorem shared_support : SharedSupport := by
  intro V _ _ T K hK s
  have main : ∀ C : SamplerClass V T,
      (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
        C Ω P f → SupportedSampler K P f) →
      (∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure (Fin T → Ω)) (f : List V → Ω → V),
        C Ω P f ∧ IndependentRows K P f) →
      ∀ E : (List V → V) → Prop, SureFor C s E ↔ ∀ u, Legal K s u → E u := by
    rintro C good ⟨Ω, _, P, f, mem, rows⟩ E
    constructor
    · intro sure u valid
      have _ := (good Ω P f mem).prob
      exact rows.holds (good Ω P f mem).fibres (sure Ω P f mem) valid
    · intro all Ω' _ P' f' mem'
      exact ((good Ω' P' f' mem').ae_legal s).mono fun w law => all _ law
  refine ⟨main, fun E => ?_⟩
  rw [sure_iff hK s E]
  obtain ⟨Ω, inst, μ, f, prob, hf, rows⟩ := exists_independentRows hK T
  have start : IsSampler K (0 + T) μ f := by rwa [Nat.zero_add]
  refine main _ (fun Ω' _ P' f' mem => ?_)
    ⟨Ω, inst, tapeLaw μ T, f, ⟨inferInstance, start.looksRight⟩, rows⟩ E
  have _ := mem.1
  exact mem.2.supported hK

/-- Both steps read the same fair bit. Every single history has the right law, and the two answers
are always equal. -/
theorem rows_are_not_enough : RowsAreNotEnough := by
  have fair : IsProbVec fun _ : Bool => (1 / 2 : ℝ) := ⟨fun _ => by norm_num, by norm_num⟩
  let copy (b : Bool) : Fin 2 → Bool := fun _ => b
  have meas : Measurable copy := measurable_from_top
  refine ⟨(toMeasure (fun _ : Bool => (1 / 2 : ℝ)) fair).map copy, fun _ b => b,
    (Measure.isProbabilityMeasure_map_iff meas.aemeasurable).mpr inferInstance,
    fun _ _ => trivial, fun h lt a => ?_, ?_, ?_⟩
  · have eq (w : Fin 2 → Bool) : response (fun _ b => b) w h = w ⟨h.length, lt⟩ := by
      rw [response, dite_eq_left lt]
    simp only [eq]
    rw [map_measureReal_apply meas MeasurableSet.of_discrete, toMeasure_real]
    exact eventMass_singleton _ a
  · have never : copy ⁻¹' {w | rollout (fun _ b => b) [] 2 w = ![false, true]} = ∅ := by
      ext b
      refine iff_of_false (fun run => ?_) id
      have both := (rollout_eq_iff _ _ _ _ _).mp run
      exact Bool.false_ne_true ((both 0).symm.trans (both 1))
    rw [map_measureReal_apply meas MeasurableSet.of_discrete, never, measureReal_empty]
  · rw [traceMass_prod]
    norm_num

end WhichStep.Joint
