module

public import WhichStep.Parents.ParentBisection
public import WhichStep.Parents.ParentExperiments

/-! # Functional parents that cancel under all hard interventions

In Janzing et al. (AISTATS 2024, arXiv:2007.00714, equations 22 and 23),
two independent fair bits provide the exogenous noise. The first variable reveals the first bit.
The second either reports its own bit or flips it when the first variable is true. Their ordinary
laws agree in every intervention. Two reads from one unit separate the mechanisms with certainty.

* `cancelling_law`: after any hard intervention the set variables have their set values, and the
  others are independent fair bits. This holds for both machines.
* `cancelling_uniform`, `cancelling_marginal`, `cancelling_set_all`: all four pairs are equally
  likely, a variable that is not set stays fair, and setting both leaves no randomness.
* `cancelling_empty_graph`: a machine without any arrow has the same observed law.
* `cancelling_same_unit`, `cancelling_parent`: on one unit the switch is visible.
-/

@[expose] public section

namespace WhichStep.Parents.Examples

open Basic.Probability Basic.Sequence Basic.Execution

/-- With the switch on, the second equation is exclusive-or. -/
def bitModel (enabled : Bool) :
    LocalProgram (ParentSets.complete 2) (fun _ => Bool) (fun _ => Bool) where
  mech i k u :=
    if h : 0 < i then
      if enabled && k ⟨0, ((ParentSets.complete 2).mem_parents).mpr h⟩ then !u else u
    else u

/-- In both machines every equation returns a fair bit, whatever its inputs are. -/
theorem bitKernel (enabled : Bool) (i : Fin 2)
    (k : (ParentSets.complete 2).Key (fun _ => Bool) i) :
    (bitModel enabled).kernels (fun _ => uniformPMF Bool) i k = uniformPMF Bool := by
  have flip : (uniformPMF Bool).map (!·) = uniformPMF Bool :=
    uniformPMF_map_equiv (⟨(!·), (!·), Bool.not_not, Bool.not_not⟩ : Equiv.Perm Bool)
  have keep : (uniformPMF Bool).map (fun u => u) = uniformPMF Bool :=
    uniformPMF_map_equiv (Equiv.refl Bool)
  simp only [LocalProgram.kernels, bitModel]
  by_cases hi : 0 < i
  · simp only [dite_eq_left hi]
    split <;> first | exact flip | exact keep
  · simp only [dite_eq_right hi]
    exact keep

/-- All hard interventions, including observation, have the same full joint law. -/
theorem cancelling_hard_laws (d : Intervention (fun _ : Fin 2 => Bool)) :
    (bitModel false).runLaw (fun _ => uniformPMF Bool) ((ParentSets.complete 2).intervene _ d) =
    (bitModel true).runLaw (fun _ => uniformPMF Bool) ((ParentSets.complete 2).intervene _ d) := by
  apply LocalProgram.run_law_eq_of_kernels_eq
  funext i k
  rw [bitKernel, bitKernel]

/-- **The law after a hard intervention.** The variables that it sets have their set values. The
others are independent fair bits. The switch does not matter. -/
theorem cancelling_law (enabled : Bool) (d : Intervention (fun _ : Fin 2 => Bool)) :
    (bitModel enabled).runLaw (fun _ => uniformPMF Bool) ((ParentSets.complete 2).intervene _ d) =
      FiniteProduct.law fun i => (d i).elim (uniformPMF Bool) PMF.pure := by
  ext a
  rw [LocalProgram.run_law, FiniteProduct.law_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold ParentSets.intervene
  cases d i with
  | none => exact congrArg (fun q : PMF Bool => q (a i)) (bitKernel enabled i _)
  | some b => rfl

/-- Without an intervention both machines produce all four pairs equally often. -/
theorem cancelling_uniform (enabled : Bool) (a : Fin 2 → Bool) :
    (bitModel enabled).runLaw (fun _ => uniformPMF Bool)
      ((ParentSets.complete 2).observe _) a = 1 / 4 := by
  rw [← ParentSets.intervene_observe, cancelling_law, FiniteProduct.law_apply, Fin.prod_univ_two]
  simp only [Intervention.observe, Option.elim_none, uniformPMF_apply, Fintype.card_bool]
  rw [← ENNReal.mul_inv (by simp) (by simp), one_div]
  norm_num

/-- After any hard intervention a variable that is set has its set value, and a variable that is not
set is fair. In particular the second variable is as fair as before after the first one is set, and
the law of the first variable is the same after the second one is set. -/
theorem cancelling_marginal (enabled : Bool) (d : Intervention (fun _ : Fin 2 => Bool))
    (i : Fin 2) :
    ((bitModel enabled).runLaw (fun _ => uniformPMF Bool)
      ((ParentSets.complete 2).intervene _ d)).map (fun a => a i) =
      (d i).elim (uniformPMF Bool) PMF.pure := by
  rw [cancelling_law, FiniteProduct.marginal]

/-- **The only child stays fair.** Setting the first variable does not change the law of the second
one, although the second equation reads it when the switch is on. -/
theorem cancelling_child_unchanged (enabled x : Bool) :
    ((bitModel enabled).runLaw (fun _ => uniformPMF Bool)
      ((ParentSets.complete 2).intervene _ ![some x, none])).map (fun a => a 1) =
      ((bitModel enabled).runLaw (fun _ => uniformPMF Bool)
        ((ParentSets.complete 2).observe _)).map (fun a => a 1) := by
  rw [← ParentSets.intervene_observe, cancelling_marginal, cancelling_marginal]
  rfl

/-- If both variables are set the result is deterministic. -/
theorem cancelling_set_all (enabled : Bool) (x : Fin 2 → Bool) :
    (bitModel enabled).runLaw (fun _ => uniformPMF Bool)
      ((ParentSets.complete 2).intervene _ fun i => some (x i)) = PMF.pure x := by
  classical
  ext a
  rw [cancelling_law, FiniteProduct.law_apply]
  simp only [Option.elim_some, PMF.pure_apply, Fin.prod_univ_two]
  by_cases h : a = x
  · simp [h]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    rw [ite_eq_right h]
    fin_cases i <;> simp_all

/-- The graph on `n` variables without any arrow. -/
def noArrows (n : ℕ) : ParentSets n where
  edge _ _ := False
  decEdge := fun _ _ => inferInstance
  lt_of_edge _ _ h := h.elim

/-- **The observed law admits the empty graph.** A machine in which no equation reads another
variable produces the same observed pairs. -/
theorem cancelling_empty_graph (enabled : Bool) :
    ∃ p : LocalProgram (noArrows 2) (fun _ => Bool) (fun _ => Bool),
      p.runLaw (fun _ => uniformPMF Bool) ((noArrows 2).observe _) =
        (bitModel enabled).runLaw (fun _ => uniformPMF Bool)
          ((ParentSets.complete 2).observe _) := by
  refine ⟨⟨fun _ _ u => u⟩, ?_⟩
  ext a
  rw [← ParentSets.intervene_observe (ParentSets.complete 2), cancelling_law, LocalProgram.run_law,
    FiniteProduct.law_apply]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact congrArg (fun q : PMF Bool => q (a i)) (uniformPMF_map_equiv (Equiv.refl Bool))

/-- One same-unit pair at two assignments identifies the switch exactly. -/
theorem cancelling_same_unit (enabled : Bool) (u : Fin 2 → Bool) :
    answer (bitModel enabled) 1 u (fun _ => false) ≠
      answer (bitModel enabled) 1 u (fun _ => true) ↔ enabled = true := by
  rw [answer_eq_mech, answer_eq_mech]
  cases enabled <;> simp [bitModel]

/-- Input zero is pivotal on precisely the units of the switched-on model. -/
theorem cancelling_parent (enabled : Bool) (u : Fin 2 → Bool) :
    Pivotal (answer (bitModel enabled) 1 u) 0 ↔ enabled = true := by
  constructor
  · intro h
    cases enabled
    · exfalso
      apply h
      intro x y _
      rw [answer_eq_mech, answer_eq_mech]
      simp [bitModel]
    · rfl
  · rintro rfl
    rw [pivotal_iff_essential]
    refine ⟨fun _ => false, true, ?_⟩
    rw [answer_eq_mech, answer_eq_mech]
    simp [bitModel]

/-- If only equal-input settings are legal, the two projections agree on every legal
query, yet changing just input zero distinguishes their parent sets. -/
theorem diagonal_edits_fail :
    ∃ f g : (Fin 2 → Bool) → Bool,
      (∀ x, x 0 = x 1 → f x = g x) ∧ Pivotal f 0 ∧ ¬ Pivotal g 0 := by
  refine ⟨fun x => x 0, fun x => x 1, fun _ h => h, ?_, ?_⟩
  · rw [pivotal_iff_essential]
    exact ⟨fun _ => false, true, by simp⟩
  · intro pivot
    exact pivot fun _ _ h => h 1 (by decide)

end WhichStep.Parents.Examples
