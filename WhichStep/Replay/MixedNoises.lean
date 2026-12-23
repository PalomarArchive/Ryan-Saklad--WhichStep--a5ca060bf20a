module

public import WhichStep.Replay.StepBlameStatement

/-! # Testing independence with stored noises

A replay on kept noises gives the blame only if the noises of different steps are independent. This
can be tested when the noises of fresh runs are stored. Take many trials, and store the noises of
each. Then build a new trial in which every step takes its noise from another one of the stored
trials (`mixed`).

* The noises of a new trial are independent, and each has the law that it has in a stored trial.
  This holds whether the noises within one trial are independent or not (`map_mixed`).
* So the new trials have the law of the stored ones exactly if the noises of the steps are
  independent (`map_mixed_eq_iff`).
* The new trials have to be built before the failures are selected. If the noises of different
  failures are mixed, the rate can change although all noises are independent
  (`Examples/TwoFairBits`).
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory
open Basic.Sequence (rollout)

universe u v w

variable {U : Type v} {ι : Type w} {T : ℕ}

/-- The noises of a new trial. Step `r` takes its noise from the stored trial `σ r`. -/
def mixed (σ : Fin T → ι) (trials : ι → Fin T → U) : Fin T → U := fun r => trials (σ r) r

variable [MeasurableSpace U]

/-- The noises of a new trial are a measurable function of the stored ones. -/
theorem measurable_mixed (σ : Fin T → ι) : Measurable (mixed (U := U) σ) :=
  measurable_pi_iff.mpr fun r => (measurable_pi_apply r).comp (measurable_pi_apply (σ r))

section Law

variable [Fintype ι] {σ : Fin T → ι} {P : Measure (Fin T → U)} [IsProbabilityMeasure P]

/-- **The noises of a new trial.** Take independent trials with the same law `P`, which need not
make the noises within a trial independent. Let every step take its noise from another trial. Then
the noises of the new trial are independent, and the noise of each step has the law that it has
under `P`. -/
theorem map_mixed (inj : Function.Injective σ) (P : Measure (Fin T → U)) [IsProbabilityMeasure P] :
    (Measure.pi fun _ : ι => P).map (mixed σ) = Measure.pi fun r => P.map fun u => u r := by
  have coordinate (r : Fin T) : Measurable fun u : Fin T → U => u r := measurable_pi_apply r
  have trials : iIndepFun (fun (i : ι) (w : ι → Fin T → U) => w i) (Measure.pi fun _ : ι => P) :=
    iIndepFun_pi (X := fun _ (x : Fin T → U) => x) fun _ => aemeasurable_id
  have steps : iIndepFun (fun (r : Fin T) (w : ι → Fin T → U) => w (σ r) r)
      (Measure.pi fun _ : ι => P) :=
    (trials.precomp inj).comp (fun r u => u r) coordinate
  have meas (r : Fin T) : Measurable fun w : ι → Fin T → U => w (σ r) r :=
    (coordinate r).comp (measurable_pi_apply (σ r))
  refine ((iIndepFun_iff_map_fun_eq_pi_map fun r => (meas r).aemeasurable).mp steps).trans ?_
  congr 1
  funext r
  exact (Measure.map_map (coordinate r) (measurable_pi_apply (σ r))).symm.trans
    (congrArg _ (measurePreserving_eval (fun _ : ι => P) (σ r)).map_eq)

/-- **What the test sees.** The new trials have the law of the stored ones exactly if the noises of
the steps are independent. -/
theorem map_mixed_eq_iff (inj : Function.Injective σ) :
    (Measure.pi fun _ : ι => P).map (mixed σ) = P ↔
      iIndepFun (fun (r : Fin T) (u : Fin T → U) => u r) P := by
  rw [map_mixed inj, iIndepFun_iff_map_fun_eq_pi_map fun r => (measurable_pi_apply r).aemeasurable]
  have whole : P.map (fun (u : Fin T → U) (r : Fin T) => u r) = P := Measure.map_id
  rw [whole]
  exact eq_comm

end Law

/-! ### Runs and their replays -/

section Rescue

variable {V : Type u}

/-- **The rate of rescue among failures.** The law `P` of the noises of a run is arbitrary. This is
the chance that the outcome of the replay with `a` at step `t` is `1`, given that the outcome of the
run on the same noises is `0`. -/
noncomputable def rescueShare (P : Measure (Fin T → U)) (f : List V → U → V) (g : List V → ℝ)
    (t : Fin T) (a : V) : ℝ :=
  (cond P {u | g (List.ofFn (rollout f [] T u)) = 0}).real
    {u | g (List.ofFn (rollout (changed f t a) [] T u)) = 1}

/-- **The same rate of rescue.** Let the noises of the steps be independent, each with any law. Then
the new trials have the same rate of rescue among failures as the stored ones. -/
theorem rescueShare_mixed [Fintype ι] {σ : Fin T → ι} (inj : Function.Injective σ)
    {P : Measure (Fin T → U)} [IsProbabilityMeasure P]
    (indep : iIndepFun (fun (r : Fin T) (u : Fin T → U) => u r) P) (f : List V → U → V)
    (g : List V → ℝ) (t : Fin T) (a : V) :
    rescueShare ((Measure.pi fun _ : ι => P).map (mixed σ)) f g t a = rescueShare P f g t a := by
  rw [(map_mixed_eq_iff inj).mpr indep]

/-- **What a difference shows.** If the new trials have another rate of rescue among failures than
the stored ones, then the noises of the steps are not independent. -/
theorem not_iIndepFun_of_rescueShare_ne [Fintype ι] {σ : Fin T → ι} (inj : Function.Injective σ)
    {P : Measure (Fin T → U)} [IsProbabilityMeasure P] {f : List V → U → V} {g : List V → ℝ}
    {t : Fin T} {a : V}
    (ne : rescueShare ((Measure.pi fun _ : ι => P).map (mixed σ)) f g t a ≠
      rescueShare P f g t a) :
    ¬ iIndepFun (fun (r : Fin T) (u : Fin T → U) => u r) P :=
  fun indep => ne (rescueShare_mixed inj indep f g t a)

end Rescue

end WhichStep.Replay
