module

public import WhichStep.Joint.ErrorsStatement
public import WhichStep.Structural.Errors

/-! # Small errors in the table: the proof

If the true model gives a different verdict, then it gives a different result for one of the
interventions in `WhichStep.Structural.yes_rests_on_two` or `WhichStep.Structural.no_rests_on_probes`. The bounds count these
interventions.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Structural

/-- If `A` happens whenever `B` does not, then the probability of `A` is at least one minus the
probability of `B`. The sets do not have to be measurable. -/
theorem one_sub_le_of_or {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Set Ω} (h : ∀ ω, ω ∉ B → ω ∈ A) : 1 - μ.real B ≤ μ.real A := by
  have all : (Set.univ : Set Ω) ⊆ B ∪ A := fun ω _ => or_iff_not_imp_left.mpr (h ω)
  have one := (measureReal_mono (μ := μ) all).trans (measureReal_union_le B A)
  rw [probReal_univ] at one
  linarith

open Classical in
/-- **Small errors.** See `SmallErrors`. -/
theorem small_errors : SmallErrors := by
  intro Ω U ι V _ μ _ M T u x y ε right
  let bad : Act V → Set Ω := fun d => {ω | ∃ k, (T ω).solve u d k ≠ M.solve u d k}
  have good : ∀ {d ω}, ω ∉ bad d → ∀ k, (T ω).solve u d k = M.solve u d k :=
    fun h k => Classical.byContradiction fun n => h ⟨k, n⟩
  constructor
  · intro h
    obtain ⟨d, rests⟩ := yes_rests_on_two h
    have bound := one_sub_le_of_or (μ := μ) (A := {ω | CauseAlone (T ω) u x y})
      (B := bad (fun _ => none) ∪ bad d) fun ω out =>
        rests (T ω) (good fun h => out (.inl h)) (good (fun h => out (.inr h)) y)
    have two := measureReal_union_le (μ := μ) (bad fun _ => none) (bad d)
    linarith [right (fun _ => none), right d]
  · intro _ D hD no
    -- one intervention for each subset of `D` and each nonactual value of `x`
    let I : Finset (Finset ι × V x) := D.powerset ×ˢ Finset.univ.erase (M.actual u x)
    have bound := one_sub_le_of_or (μ := μ) (A := {ω | ¬ CauseAlone (T ω) u x y})
      (B := bad (fun _ => none) ∪ ⋃ i ∈ I, bad (probe M u x (· ∈ i.1) i.2)) fun ω out => by
        refine no_rests_on_probes no (good fun h => out (.inl h)) fun S v ne sub => ?_
        have same : (· ∈ D.filter S) = S := by
          funext k
          exact propext ⟨fun h => (Finset.mem_filter.mp h).2,
            fun h => Finset.mem_filter.mpr ⟨(hD k).mpr (sub k h), h⟩⟩
        rw [← same]
        refine good fun h => out (.inr ?_)
        refine Set.mem_biUnion (x := (D.filter S, v)) ?_ h
        exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _),
          Finset.mem_erase.mpr ⟨ne, Finset.mem_univ v⟩⟩
    have card : (I.card : ℝ) = ((Fintype.card (V x) : ℝ) - 1) * 2 ^ D.card := by
      have pos : 0 < Fintype.card (V x) := Fintype.card_pos_iff.mpr ⟨M.actual u x⟩
      rw [Finset.card_product, Finset.card_powerset, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Nat.cast_mul, Nat.cast_pred pos]
      push_cast
      ring
    have all : μ.real (⋃ i ∈ I, bad (probe M u x (· ∈ i.1) i.2)) ≤ I.card * ε :=
      (measureReal_biUnion_finset_le I _).trans
        ((Finset.sum_le_card_nsmul I _ ε fun i _ => right _).trans_eq (nsmul_eq_mul _ _))
    have two := measureReal_union_le (μ := μ) (bad fun _ => none)
      (⋃ i ∈ I, bad (probe M u x (· ∈ i.1) i.2))
    rw [card] at all
    linarith [right fun _ => none]

end WhichStep.Joint
