module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.Probability.Kernel.CompProdEqIff
public import WhichStep.Joint.CountableChain
public import WhichStep.Joint.InfiniteRecordStatement
public import WhichStep.Joint.Single

/-! # A null exception at each real edit

A fresh uniform draw `z` at the second step lets exactly the edit to `z - 1` work when `z < p`.
Each fixed edit fails almost surely. Existence of a successful edit has probability `p`.
For an open set of successful edits a countable dense set suffices, ruling this out.

At a null record the joint law of the rollout and verdict permits arbitrary versions of the
posterior at that record. Continuity at a record in the support restores uniqueness there.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Basic.Sampling

namespace RealEdits

noncomputable section

theorem observed : Observed kernel zeros := by
  intro i
  simp [kernel, zeros]

theorem failure : success (List.ofFn zeros) = false := by
  change success [0, 0] = false
  simp [success]

/-- Every supported natural continuation ends at zero after the edit. -/
theorem cannot : ¬ Can kernel zeros success {0} 2 [] 1 := by
  rw [can_single observed failure]
  rintro ⟨a, -, i, -, hold | ⟨-, paid, -⟩ | ⟨b, ok, natural⟩⟩
  · have h : success [a, 0] = true := hold
    simp [success] at h
  · exact absurd paid (lt_irrefl 0)
  · have eq : b = 0 := by
      by_contra ne
      have pos := ok.1
      simp [kernel, ne] at pos
    have h : success [a, b] = true := natural
    simp [success, eq] at h

/-- At a fixed tape the first step is a cause exactly when some changed token works. -/
theorem cause_iff {Ω : Type} {f : List ℝ → Ω → ℝ} {w : Fin 2 → Ω}
    (run : rollout f [] 2 w = zeros) :
    SingleCause success (0 : Fin 2) (response f w) ↔
      ∃ a : ℝ, a ≠ 0 ∧ f [a] (w 1) ≠ 0 := by
  have fact (i : Fin 2) (P : ℝ → Prop) : P (response f w (before [] zeros i)) ↔ P (zeros i) := by
    rw [response_at, (rollout_eq_iff _ _ _ _ _).mp run i]
  rw [single_iff, ← within_all, Finset.card_singleton, ← play_of_run run failure]
  unfold Play
  rw [one_edit failure 0 fact]
  constructor
  · rintro ⟨a, ne, i, -, hold | ⟨-, paid, -⟩ | natural⟩
    · have h : success [a, 0] = true := hold
      simp [success] at h
    · exact absurd paid (lt_irrefl 0)
    · have h : success [a, f [a] (w 1)] = true := natural
      exact ⟨a, ne, by simpa [success] using h⟩
  · rintro ⟨a, ne, works⟩
    refine ⟨a, ne, 1, rfl, Or.inr (Or.inr ?_)⟩
    change success [a, f [a] (w 1)] = true
    simp [success, works]

/-- The exceptional response at a single edited token. -/
def draw (p : ℝ) : List ℝ → ℝ → ℝ
  | [a], z => if a = z - 1 ∧ z < p then 1 else 0
  | _, _ => 0

theorem joint (p : ℝ) : Measurable (fun x : ℝ × ℝ => draw p [x.1] x.2) := by
  simp only [draw]
  exact Measurable.ite ((measurableSet_eq_fun measurable_fst
    (measurable_snd.sub measurable_const)).inter (measurable_snd measurableSet_Iio))
    measurable_const measurable_const

theorem row_zero (p : ℝ) (h : List ℝ) : ∀ᵐ z ∂uniformRank, draw p h z = 0 := by
  match h with
  | [a] =>
    rw [ae_iff]
    refine measure_mono_null (t := {a + 1}) ?_ ?_
    · intro z hz
      by_contra ne
      have off : a ≠ z - 1 := fun eq => ne (show z = a + 1 by linarith)
      exact hz (by simp [draw, off])
    · unfold uniformRank
      exact measure_singleton _
  | [] | _ :: _ :: _ => exact Filter.Eventually.of_forall fun _ => rfl

theorem sampler (p : ℝ) : IsSampler kernel 2 uniformRank (draw p) := by
  constructor
  · intro h
    apply measurableFibres_of_measurable
    match h with
    | [a] => exact (joint p).comp (measurable_const.prodMk measurable_id)
    | [] | _ :: _ :: _ => exact measurable_const
  · intro h _
    have law : IsCalibrated uniformRank (fun _ : ℝ => (0 : ℝ)) (kernel h) := by
      intro a
      by_cases eq : a = 0
      · simp [kernel, eq]
      · simp [kernel, eq, Ne.symm eq]
    exact law.congr_ae (Filter.EventuallyEq.symm (row_zero p h))

theorem run {p : ℝ} (hp : p ≤ 1) (w : Fin 2 → ℝ) : rollout (draw p) [] 2 w = zeros := by
  rw [rollout_eq_iff]
  intro i
  fin_cases i
  · rfl
  · change draw p [0] (w 1) = 0
    rw [draw, ite_eq_right]
    rintro ⟨eq, lt⟩
    linarith

theorem rate {p : ℝ} (lo : 0 ≤ p) (hi : p ≤ 1) :
    onRun uniformRank (draw p) zeros (SingleCause success (0 : Fin 2)) = p := by
  have event : {w | SingleCause success (0 : Fin 2) (response (draw p) w)} =
      (fun w : Fin 2 → ℝ => w 1) ⁻¹' Set.Iio p := by
    ext w
    rw [Set.mem_ofPred_eq, cause_iff (run hi w)]
    change _ ↔ w 1 < p
    constructor
    · rintro ⟨a, -, works⟩
      by_contra ge
      exact works (by simp [draw, ge])
    · intro lt
      exact ⟨w 1 - 1, by linarith, by simp [draw, lt]⟩
  have full : {w | rollout (draw p) [] 2 w = zeros} = Set.univ := Set.eq_univ_of_forall (run hi)
  rw [onRun, full, ProbabilityTheory.cond_univ, event,
    (measurePreserving_tape_eval uniformRank (1 : Fin 2)).measureReal_preimage
      measurableSet_Iio.nullMeasurableSet, uniformRank_real_Iio lo hi]

end

end RealEdits

open RealEdits

theorem realEditRange : RealEditRange := by
  refine ⟨⟨fun h a => ?_, fun h => hasSum_ite_eq 0 1⟩, observed, failure, cannot, ?_⟩
  · unfold kernel
    split <;> norm_num
  · intro p lo hi
    refine ⟨RealEdits.draw p, sampler p, joint p, row_zero p, run hi, ?_, rate lo hi⟩
    have eq : Within success {(0 : Fin 2)} 1 = SingleCause success (0 : Fin 2) := by
      funext u
      apply propext
      simpa using (within_all success {(0 : Fin 2)} u).trans (single_iff success 0 u).symm
    rw [eq, rate lo hi]

theorem openEditsFail : OpenEditsFail := by
  intro Ω _ μ _ f hf op
  have zero (q : ℚ) : ∀ᵐ z ∂μ, f [(q : ℝ)] z = 0 := by
    apply (mem_ae_iff_prob_eq_one (hf.fibres _ _)).mpr
    rw [← ENNReal.toReal_eq_one_iff, ← measureReal_def, hf.law _ (by simp) 0]
    simp [kernel]
  have all : ∀ᵐ z ∂μ, ∀ a : ℝ, f [a] z = 0 := by
    filter_upwards [op, ae_all_iff.mpr zero] with z openSet dense
    intro a
    by_contra ne
    obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open openSet ⟨a, ne⟩
    exact hq (dense q)
  have tape := (measurePreserving_tape_eval μ (1 : Fin 2)).quasiMeasurePreserving.ae all
  filter_upwards [ProbabilityTheory.cond_absolutelyContinuous.ae_le tape,
    ProbabilityTheory.ae_cond_mem (measurableFibres_rollout f hf.fibres [] 2 zeros)] with w hw run
  rw [cause_iff (show rollout f [] 2 w = zeros from run)]
  rintro ⟨a, -, ne⟩
  exact ne (hw a)

open ProbabilityTheory in
/-- Disintegration fixes the verdict at each atom and permits a free choice at a null record. -/
theorem verdictAtRecord : VerdictAtRecord := by
  classical
  intro V Ω _ _ _ _ μ _ T f Y hX hY E hE s P ρ
  have mass : ρ.fst {s} = P {w | rollout f [] T w = s} := by
    rw [show ρ.fst = P.map (rollout f [] T) from Measure.fst_map_prodMk hX hY,
      Measure.map_apply hX (measurableSet_singleton s)]
    rfl
  constructor
  · intro pos κ hκ
    have ne : ρ.fst {s} ≠ 0 := mass ▸ pos
    have joint : ρ ({s} ×ˢ {true}) =
        P ({w | rollout f [] T w = s} ∩ {w | E (response f w)}) := by
      change P.map _ _ = _
      rw [Measure.map_apply (hX.prodMk hY)
        ((measurableSet_singleton _).prod (measurableSet_singleton _))]
      congr 1
      ext w
      exact and_congr_right fun _ => hE w
    have meas : MeasurableSet {w | rollout f [] T w = s} := hX (measurableSet_singleton s)
    rw [onRun, measureReal_def, measureReal_def, cond_apply meas,
      Measure.IsCondKernel.apply_of_ne_zero ρ κ ne, mass, joint]
  · intro null p
    let κ := Kernel.piecewise (measurableSet_singleton s)
      (Kernel.const _ (bernoulliMeasure true false p)) ρ.condKernel
    have off (t : Fin T → V) (ne : t ≠ s) : κ t = ρ.condKernel t := by
      simp [κ, Kernel.piecewise_apply, ne]
    refine ⟨κ, inferInstance, ⟨?_⟩, ?_, off⟩
    · have agree : κ =ᵐ[ρ.fst] ρ.condKernel := by
        have away : ∀ᵐ t ∂ρ.fst, t ≠ s := by
          rw [ae_iff]
          simpa using mass.trans null
        exact away.mono off
      rw [Measure.compProd_congr agree, Measure.disintegrate]
    · simp only [κ, Kernel.piecewise_apply, Set.mem_singleton_iff, ite_true, Kernel.const_apply]
      exact bernoulliMeasure_real_apply_of_mem_of_notMem p
        (measurableSet_singleton true) rfl (by simp)

open ProbabilityTheory in
/-- At any record in the support, even one of mass zero, two conditional laws of the verdict
agree on its probability if both probabilities are continuous there. Existence of such a
version is a separate assumption. -/
theorem verdict_eq_at_support {R : Type} [MeasurableSpace R] [TopologicalSpace R]
    {ρ : Measure (R × Bool)} [IsFiniteMeasure ρ] {s : R} (hs : s ∈ ρ.fst.support)
    {κ η : Kernel R Bool} [IsMarkovKernel κ] [IsMarkovKernel η]
    (hκ : ρ.IsCondKernel κ) (hη : ρ.IsCondKernel η)
    (ck : ContinuousAt (fun t => (κ t).real {true}) s)
    (ce : ContinuousAt (fun t => (η t).real {true}) s) :
    (κ s).real {true} = (η s).real {true} := by
  have agree : κ =ᵐ[ρ.fst] η :=
    Kernel.ae_eq_of_compProd_eq (hκ.disintegrate.trans hη.disintegrate.symm)
  refine tendsto_nhds_unique_of_frequently_eq ck ce ?_
  intro different
  have pos := (Measure.mem_support_iff_forall s).mp hs _ different
  refine pos.ne' (measure_mono_null ?_ (ae_iff.mp agree))
  intro t ne eq
  exact ne (congrArg (fun m : Measure Bool => m.real {true}) eq)

end WhichStep.Joint
