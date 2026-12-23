module

public import WhichStep.Replay.ExperimentsStatement

/-! # What experiments show

The transcript of an experiment is a rollout whose tokens are pairs of a history and an answer
(`experimentStep`). So `rollout_law` gives its law (`transcriptLaw`), and two samplers with the
same kernel look alike in every experiment (`experimentsShowKernel`).

A replay is not such an experiment, since it reads the noise of a finished run a second time. Reruns
are: the plan that shows the agent its own answers, with one token overwritten, gives the run with
this token (`rollout_experimentStep_changed`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (Transcript before length_before measurableFibres_rollout rollout rollout_apply
  rollout_eq_iff rollout_law tapeLaw traceMass_prod)

universe u v w

variable {V : Type u} {U : Type v}

/-- **The law of a transcript.** -/
theorem transcriptLaw : TranscriptLaw.{u, v} := by
  intro V K T U _ μ _ f hf plan short n x
  have law : (tapeLaw μ n).real {z | rollout (experimentStep plan f) [] n z = x} =
      ∏ r, μ.real {z | experimentStep plan f (before [] x r) z = x r} := by
    rw [rollout_law μ (experimentStep plan f)
      (fun seen q => μ.real {z | experimentStep plan f seen z = q}) (fun _ _ => rfl),
      traceMass_prod]
  rw [law]
  refine ⟨fun chosen => Finset.prod_congr rfl fun r _ => ?_, fun ⟨r, other⟩ =>
    Finset.prod_eq_zero (Finset.mem_univ r) ?_⟩
  · rw [← hf.law (x r).1 (chosen r ▸ short _) (x r).2]
    congr 1
    ext z
    simp only [experimentStep, mem_ofPred_eq, Prod.ext_iff, ← chosen r, true_and]
  · have none : {z | experimentStep plan f (before [] x r) z = x r} = ∅ :=
      eq_empty_of_forall_notMem fun z h => other (congrArg Prod.fst h).symm
    rw [none, measureReal_empty]

/-- The noises with a given entry of the transcript form a measurable set. -/
theorem experimentStep_measurableFibres [MeasurableSpace U] {f : List V → U → V}
    (hf : ∀ h, MeasurableFibres (f h)) (plan : Transcript (List V) V → List V)
    (seen : Transcript (List V) V) : MeasurableFibres (experimentStep plan f seen) := by
  rintro ⟨h, b⟩
  by_cases q : plan seen = h
  · have same : {z | experimentStep plan f seen z = (h, b)} = {z | f h z = b} := by
      ext z
      simp [experimentStep, q]
    rw [same]
    exact hf h b
  · have none : {z | experimentStep plan f seen z = (h, b)} = ∅ :=
      eq_empty_of_forall_notMem fun z e => q (congrArg Prod.fst e)
    rw [none]
    exact MeasurableSet.empty

/-- **Experiments show the kernel and nothing else.** -/
theorem experimentsShowKernel : ExperimentsShowKernel.{u, v, w} := by
  intro V _ K T U _ μ _ f hf U' _ μ' _ f' hf' plan short n A
  have point (x : Fin n → List V × V) :
      tapeLaw μ n (rollout (experimentStep plan f) [] n ⁻¹' {x}) =
        tapeLaw μ' n (rollout (experimentStep plan f') [] n ⁻¹' {x}) := by
    refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp ?_
    obtain ⟨yes, no⟩ := transcriptLaw hf plan short n x
    obtain ⟨yes', no'⟩ := transcriptLaw hf' plan short n x
    by_cases h : ∀ r, (x r).1 = plan (before [] x r)
    · exact (yes h).trans (yes' h).symm
    · rw [not_forall] at h
      exact (no h).trans (no' h).symm
  have sum := tsum_measure_preimage_singleton (μ := tapeLaw μ n)
    (f := rollout (experimentStep plan f) [] n) A.to_countable fun x _ =>
      measurableFibres_rollout _ (experimentStep_measurableFibres hf.fibres plan) [] n x
  have sum' := tsum_measure_preimage_singleton (μ := tapeLaw μ' n)
    (f := rollout (experimentStep plan f') [] n) A.to_countable fun x _ =>
      measurableFibres_rollout _ (experimentStep_measurableFibres hf'.fibres plan) [] n x
  exact congrArg ENNReal.toReal (sum.symm.trans ((tsum_congr fun x : A => point x.1).trans sum'))

/-- **Reruns are experiments.** The plan shows the agent its own answers, but it overwrites the
answer of step `t` with `a`. Then all other answers are the tokens of the run in which step `t` is
changed to `a`. -/
theorem rollout_experimentStep_changed (f : List V → U → V) (t : ℕ) (a : V) (n : ℕ)
    (z : Fin n → U) (r : Fin n) (hr : r.val ≠ t) :
    (rollout (experimentStep (fun seen => (seen.map Prod.snd).set t a) f) [] n z r).2 =
      rollout (changed f t a) [] n z r := by
  let plan : Transcript (List V) V → List V := fun seen => (seen.map Prod.snd).set t a
  let x := rollout (experimentStep plan f) [] n z
  let y : Fin n → V := fun r => if r.val = t then a else (x r).2
  have shown (i : Fin n) : plan (before [] x i) = before [] y i := by
    refine List.ext_getElem ?_ fun k h h' => ?_
    · simp [plan, before]
    · have hk : k < i.val := by simpa [before] using h'
      by_cases q : k = t
      · simp [plan, before, y, q]
      · simp [plan, before, y, q, Ne.symm q]
  have run : rollout (changed f t a) [] n z = y := by
    rw [rollout_eq_iff]
    intro i
    have len : (before [] y i).length = i.val := by rw [length_before, List.length_nil, zero_add]
    by_cases q : i.val = t
    · simp only [changed, len, q, ite_true, y]
    · have entry : x i = experimentStep plan f (before [] x i) (z i) := rollout_apply _ _ _ _ _
      simp only [changed, len, q, ite_false, y, entry, experimentStep, shown]
  rw [run]
  exact (ite_eq_right hr).symm

end WhichStep.Replay
