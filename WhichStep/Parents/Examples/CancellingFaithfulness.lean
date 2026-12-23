module

public import WhichStep.Parents.Examples.CancellingParents
public import WhichStep.Parents.ParentGraphSearch

/-! # The exclusive-or machine violates faithfulness

`X` and `U` are independent fair bits and `Y = X ⊕ U`. The graph of this machine is `X → Y`. A law
is faithful to a graph if every independence in the law comes from a separation in the graph. Here
`X` and `Y` are independent, and they are not separated (`cancelling_unfaithful`).

The baseline with an ideal independence oracle assumes faithfulness after a randomized intervention
on all variables except the target. This assumption fails as well: a randomized `X` is independent
of `Y`, so no correct oracle satisfies it (`cancelling_not_faithfulRead`).
-/

@[expose] public section

namespace WhichStep.Parents.Examples

open Basic.Probability Basic.Sequence

/-- The probability of a set of pairs `(X, Y)` when nobody intervenes. -/
noncomputable def observedMass (E : Set (Fin 2 → Bool)) : ENNReal :=
  ((bitModel true).runLaw (fun _ => uniformPMF Bool)
    ((ParentSets.complete 2).observe _)).toOuterMeasure E

/-- **Faithfulness fails.** In the observed law of the exclusive-or machine `X` and `Y` are
independent. In its graph they are joined by an arrow, so they are not separated. -/
theorem cancelling_unfaithful :
    (∀ x y : Bool, observedMass {a | a 0 = x ∧ a 1 = y} =
      observedMass {a | a 0 = x} * observedMass {a | a 1 = y}) ∧
      ¬ (programGraph (ParentSets.complete 2)).Separated 0 1 := by
  have single (i : Fin 2) (x : Bool) : observedMass {a | a i = x} = 2⁻¹ := by
    have h := congrArg (fun q : PMF Bool => q x) (cancelling_marginal true (.observe _) i)
    rw [ParentSets.intervene_observe] at h
    refine Eq.trans ?_ (h.trans ?_)
    · rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
      rfl
    · simp [Intervention.observe, uniformPMF_apply]
  refine ⟨fun x y => ?_, not_not.mpr ⟨0, .refl, .single (show (0 : Fin 2) < 1 by decide)⟩⟩
  have pair : {a : Fin 2 → Bool | a 0 = x ∧ a 1 = y} = {![x, y]} := by
    ext a
    simp [funext_iff, Fin.forall_fin_two]
  rw [single, single, pair, observedMass, PMF.toOuterMeasure_apply_singleton, cancelling_uniform,
    ← ENNReal.mul_inv (by simp) (by simp), one_div]
  norm_num

/-- **The oracle assumption fails too.** After `X` is randomized it is independent of `Y`. An
independence oracle that reports this is not faithful to the graph of the machine. -/
theorem cancelling_not_faithfulRead {independent : Set (Fin 2) → Fin 2 → Fin 2 → Prop}
    (correct : independent (leaveTarget 1) 0 1) :
    ¬ FaithfulRead (programGraph (ParentSets.complete 2)) independent := fun faithful =>
  (edge_iff_dependent (programGraph (ParentSets.complete 2)) (i := 0) (j := 1) (by decide)).mp
    (show (0 : Fin 2) < 1 by decide) ((faithful 0 1 (by decide)).mp correct)

end WhichStep.Parents.Examples
