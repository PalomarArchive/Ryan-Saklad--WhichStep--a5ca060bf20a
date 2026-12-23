module

public import WhichStep.Joint.LinkedSamplesStatement
public import WhichStep.Replay.MixedNoises
public import WhichStep.Replay.RevivalCount

/-! # A finite confidence bound without storing the step inputs

The whole trial and the diagonal can be dependent. The signed difference of their two
indicators is a bounded statistic of one batch. Apply Hoeffding's inequality across batches.
-/

@[expose] public section

namespace WhichStep.Joint.LinkedExperiment

open MeasureTheory ProbabilityTheory Set
open Basic.Sequence (rollout_eq_iff tapeLaw tapeLaw_map_eval tapeLaw_iIndepFun)
open Basic.Probability (measureReal_abs_mean_sub_ge_le cond_pi_univ_pi measureReal_cond_eq_div)
open Replay (one_sub_le_measureReal_lt mixed measurable_mixed map_mixed)
open Basic.Testing (two_mul_exp_neg_le_of_log_div_le)

variable {T : ℕ} {U : Type} [MeasurableSpace U]

/-- The expected signed score compares the actual joint probability of a rectangle
with the value obtained by multiplying marginal probabilities. -/
theorem batch_mean (j : Fin T) (A : Fin T → Set U) (meas : ∀ r, MeasurableSet (A r))
    (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q] :
    let E := {u : Fin T → U | ∀ r, u r ∈ A r}
    Measurable (batchScore j A) ∧
      (∫ w, batchScore j A w ∂tapeLaw Q T) =
        Q.real E - (Measure.pi fun r => Q.map fun u => u r).real E := by
  intro E
  let B := (fun w : Fin T → Fin T → U => w j) ⁻¹' E
  let C := mixed (U := U) (id : Fin T → Fin T) ⁻¹' E
  have he : MeasurableSet E := by
    simp only [E, ofPred_forall]
    exact .iInter fun r => (measurable_pi_apply r) (meas r)
  have hb : MeasurableSet B := (measurable_pi_apply j) he
  have hc : MeasurableSet C := measurable_mixed id he
  change Measurable (fun w => B.indicator (1 : (Fin T → Fin T → U) → ℝ) w - C.indicator 1 w) ∧
    (∫ w, B.indicator (1 : (Fin T → Fin T → U) → ℝ) w - C.indicator 1 w ∂tapeLaw Q T) = _
  refine ⟨(measurable_one.indicator hb).sub (measurable_one.indicator hc), ?_⟩
  have ib : Integrable (B.indicator (1 : (Fin T → Fin T → U) → ℝ)) (tapeLaw Q T) :=
    (integrable_const (1 : ℝ)).indicator hb
  have ic : Integrable (C.indicator (1 : (Fin T → Fin T → U) → ℝ)) (tapeLaw Q T) :=
    (integrable_const (1 : ℝ)).indicator hc
  rw [integral_sub ib ic, integral_indicator_one hb, integral_indicator_one hc]
  unfold B C
  rw [← map_measureReal_apply (measurable_pi_apply j) he, tapeLaw_map_eval,
    ← map_measureReal_apply (measurable_mixed id) he, tapeLaw, map_mixed Function.injective_id]

private theorem signed_mean {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {F : Ω → ℝ} (mf : Measurable F)
    (range : ∀ w, F w ∈ Icc (-1 : ℝ) 1) {gap : ℝ} (mean : ∫ w, F w ∂P = gap)
    {N : ℕ} {ε δ : ℝ} (ep : 0 < ε) (dp : 0 < δ) (dl : δ < 1)
    (enough : 2 * Real.log (2 / δ) / ε ^ 2 ≤ N) :
    1 - δ ≤ (tapeLaw P N).real {w | |(∑ k, F (w k)) / N - gap| < ε} := by
  have pos : 0 < (N : ℝ) := lt_of_lt_of_le (by
    have : 0 < Real.log (2 / δ) := Real.log_pos ((one_lt_div dp).mpr (by linarith))
    positivity) enough
  have ind : iIndepFun (fun (i : Fin N) (w : Fin N → Ω) => F (w i))
      (tapeLaw P N) :=
    (tapeLaw_iIndepFun P N).comp (fun _ => F) fun _ => mf
  have avg (i : Fin N) : ∫ w, F (w i) ∂tapeLaw P N = gap := by
    have eq := integral_map (μ := tapeLaw P N) (φ := fun w => w i)
      (measurable_pi_apply i).aemeasurable mf.aestronglyMeasurable
    rw [tapeLaw_map_eval] at eq
    exact eq.symm.trans mean
  have bound := measureReal_abs_mean_sub_ge_le ind
    (fun i => (mf.comp (measurable_pi_apply i)).aemeasurable)
    (fun i => Filter.Eventually.of_forall fun w => range (w i)) ep.le
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_div_cancel_left₀ _ pos.ne'] at bound
  refine one_sub_le_measureReal_lt (bound.trans ?_)
  rw [show -2 * (N : ℝ) * ε ^ 2 / (1 - -1) ^ 2 = -2 * N * (ε / 2) ^ 2 by ring]
  apply two_mul_exp_neg_le_of_log_div_le (by positivity) dp
  rw [show Real.log (2 / δ) / (2 * (ε / 2) ^ 2) = 2 * Real.log (2 / δ) / ε ^ 2 by
    field_simp]
  exact enough

theorem transcript_sample_bound : TranscriptSampleBound := by
  intro T j ι U V _ _ f fib h x Q _ N ε δ ep dp dl enough E gap
  let A := transcriptTests f h x
  have meas (r) : MeasurableSet (A r) := by
    simp only [A, transcriptTests, ofPred_forall]
    exact .iInter fun i => fib i _ _
  have event : {u : Fin T → U | ∀ r, u r ∈ A r} = E := by
    ext u
    simp only [A, E, transcriptTests, mem_ofPred_eq, rollout_eq_iff]
    exact forall_comm
  obtain ⟨mf, mean⟩ := batch_mean j A meas Q
  rw [event] at mean
  let P := tapeLaw Q T
  let F := batchScore j A
  have range (w) : F w ∈ Icc (-1 : ℝ) 1 := by
    by_cases a : ∀ r, w j r ∈ A r <;> by_cases b : ∀ r, w r r ∈ A r <;>
      norm_num [F, batchScore, a, b]
  exact signed_mean P mf range mean ep dp dl enough

/-- Selecting one tape per step by its own factual answer realizes the independent
law conditioned on the whole record. No independence within a tape is assumed. -/
theorem retained_diagonal (Q : Measure (Fin T → U)) [IsProbabilityMeasure Q]
    (A B : Fin T → Set U) (ha : ∀ r, MeasurableSet (A r)) (hb : ∀ r, MeasurableSet (B r)) :
    (Measure.pi fun r => cond Q {u | u r ∈ B r}).real
      (mixed (id : Fin T → Fin T) ⁻¹' univ.pi A) =
      (cond (Measure.pi fun r => Q.map fun u => u r) (univ.pi B)).real (univ.pi A) := by
  let C := fun r => {u : Fin T → U | u r ∈ B r}
  have hc (r) : MeasurableSet (C r) := (measurable_pi_apply r) (hb r)
  have box : univ.pi C = mixed (id : Fin T → Fin T) ⁻¹' univ.pi B := by
    ext w
    simp [C, mixed]
  rw [← cond_pi_univ_pi (fun _ : Fin T => Q) C hc, box,
    measureReal_cond_eq_div _ (measurable_mixed id (MeasurableSet.univ_pi hb)),
    measureReal_cond_eq_div _ (MeasurableSet.univ_pi hb), ← preimage_inter,
    ← map_measureReal_apply (measurable_mixed id)
      ((MeasurableSet.univ_pi hb).inter (MeasurableSet.univ_pi ha)),
    ← map_measureReal_apply (measurable_mixed id) (MeasurableSet.univ_pi hb),
    map_mixed Function.injective_id]

theorem conditional_sample_bound : ConditionalSampleBound := by
  intro T U _ Q _ A B ha hb pos N ε δ ep dp dl enough P R I gap
  have pp : IsProbabilityMeasure P := cond_isProbabilityMeasure pos.ne'
  have each (r : Fin T) : IsProbabilityMeasure (cond Q {u | u r ∈ B r}) := by
    apply cond_isProbabilityMeasure
    exact (pos.trans_le (measure_mono (fun _ hw => hw r (mem_univ _)))).ne'
  have pr : IsProbabilityMeasure R := by unfold R; infer_instance
  let C := univ.pi A
  let D := mixed (id : Fin T → Fin T) ⁻¹' C
  have hc : MeasurableSet C := MeasurableSet.univ_pi ha
  have hd : MeasurableSet D := measurable_mixed id hc
  let E := C ×ˢ (univ : Set (Fin T → Fin T → U))
  let G := (univ : Set (Fin T → U)) ×ˢ D
  have he : MeasurableSet E := hc.prod MeasurableSet.univ
  have hg : MeasurableSet G := MeasurableSet.univ.prod hd
  have form : retainedScore A =
      fun w => E.indicator (1 : ((Fin T → U) × (Fin T → Fin T → U)) → ℝ) w - G.indicator 1 w := by
    funext w
    have e : w ∈ E ↔ w.1 ∈ univ.pi A := and_iff_left (mem_univ _)
    have g : w ∈ G ↔ (fun r => w.2 r r) ∈ univ.pi A := and_iff_right (mem_univ _)
    unfold retainedScore
    by_cases a : w ∈ E
    · rw [indicator_of_mem (e.mp a), indicator_of_mem a]
      by_cases b : w ∈ G
      · rw [indicator_of_mem (g.mp b), indicator_of_mem b]; rfl
      · rw [indicator_of_notMem (mt g.mpr b), indicator_of_notMem b]; rfl
    · rw [indicator_of_notMem (mt e.mpr a), indicator_of_notMem a]
      by_cases b : w ∈ G
      · rw [indicator_of_mem (g.mp b), indicator_of_mem b]; rfl
      · rw [indicator_of_notMem (mt g.mpr b), indicator_of_notMem b]
  apply signed_mean (P.prod R) _ _ _ ep dp dl enough
  · rw [form]
    exact (measurable_one.indicator he).sub (measurable_one.indicator hg)
  · intro w
    rw [form]
    by_cases a : w ∈ E <;> by_cases b : w ∈ G <;> norm_num [a, b]
  · have integ (S) (hs : MeasurableSet S) :
        Integrable (S.indicator (1 : ((Fin T → U) × (Fin T → Fin T → U)) → ℝ)) (P.prod R) :=
      (integrable_const (1 : ℝ)).indicator hs
    rw [form, integral_sub (integ E he) (integ G hg), integral_indicator_one he,
      integral_indicator_one hg]
    unfold E G
    rw [measureReal_prod_prod, measureReal_prod_prod, probReal_univ, probReal_univ,
      one_mul, mul_one]
    exact congrArg (fun a => P.real C - a) (retained_diagonal Q A B ha hb)

open Replay (map_first_eq_cond freshNoise measurable_first integrable_firstIndex
  integral_firstIndex)
open Basic.Sequence (measurePreserving_tape_eval)

theorem retained_cost : RetainedCost := by
  intro T U _ Q _ B hb pos C D J i take
  have hc : MeasurableSet C := MeasurableSet.univ_pi hb
  have hd (r) : MeasurableSet (D r) := (measurable_pi_apply r) (hb r)
  have hp (r) : Q (D r) ≠ 0 :=
    (pos.trans_le (measure_mono (fun _ hw => hw r (mem_univ _)))).ne'
  constructor
  · have ml : Measurable (take C) := measurable_first hc
    have mr : Measurable (fun (w : Fin T → ℕ → Fin T → U) r => take (D r) (w r)) :=
      measurable_pi_iff.mpr fun r => (measurable_first (hd r)).comp (measurable_pi_apply r)
    have left : (freshNoise Q).map (take C) = cond Q C := map_first_eq_cond Q hc pos.ne'
    have right (r) : (freshNoise Q).map (take (D r)) = cond Q (D r) :=
      map_first_eq_cond Q (hd r) (hp r)
    unfold J
    rw [← Measure.map_prod_map _ _ ml mr, left]
    have key := Measure.pi_map_pi (μ := fun _ : Fin T => freshNoise Q)
      (f := fun r => take (D r)) fun r => (measurable_first (hd r)).aemeasurable
    simp only [right] at key
    exact congrArg ((cond Q C).prod) key
  · let W := (ℕ → Fin T → U) × (Fin T → ℕ → Fin T → U)
    let cost := fun S (w : ℕ → Fin T → U) => (i S w : ℝ) + 1
    have left : MeasurePreserving Prod.fst J (freshNoise Q) := measurePreserving_fst
    have right (r : Fin T) :
        MeasurePreserving (fun w : W => w.2 r) J (freshNoise Q) :=
      (measurePreserving_tape_eval _ r).comp measurePreserving_snd
    have mean {g : W → ℕ → Fin T → U} (mg : MeasurePreserving g J (freshNoise Q))
        {S : Set (Fin T → U)} (ms : MeasurableSet S) (ps : Q S ≠ 0) :
        Integrable (fun w => cost S (g w)) J ∧
        (∫ w, cost S (g w) ∂J) = 1 / Q.real S := by
      have int : Integrable (cost S) (freshNoise Q) := integrable_firstIndex Q ms ps
      refine ⟨mg.integrable_comp_of_integrable int, ?_⟩
      have eq := integral_map mg.measurable.aemeasurable (f := cost S)
        (by rw [mg.map_eq]; exact int.aestronglyMeasurable)
      rw [mg.map_eq] at eq
      exact eq.symm.trans (integral_firstIndex Q ms ps)
    have l := mean left hc pos.ne'
    have r (k : Fin T) := mean (right k) (hd k) (hp k)
    change (∫ w, cost C w.1 + ∑ k, cost (D k) (w.2 k) ∂J) = _
    rw [integral_add l.1 (integrable_finsetSum _ fun k _ => (r k).1), l.2,
      integral_finsetSum _ fun k _ => (r k).1]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (r k).2)

end WhichStep.Joint.LinkedExperiment
