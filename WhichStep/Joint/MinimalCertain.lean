module

public import WhichStep.Joint.Certainty
public import WhichStep.Joint.MinimalCertainStatement

/-! # Reading the minimal certain groups from the repeating table -/

@[expose] public section

namespace WhichStep.Joint

theorem cause_is_minimal : CauseIsMinimal := by
  classical
  intro V T g D u
  constructor
  · rintro ⟨_, pass, least⟩
    refine ⟨pass, fun C proper part => proper.2 fun i hi => ?_⟩
    refine least (group C) ?_ part (some i) hi
    rintro (_ | j) h
    · exact h
    · exact proper.1 h
  · rintro ⟨pass, least⟩
    refine ⟨id, pass, fun E sub part => ?_⟩
    let C := D.filter fun i => E (some i)
    have eq : E = group C := by
      funext i
      cases i with
      | none => exact propext ⟨fun h => sub none h, False.elim⟩
      | some i =>
        exact propext ⟨fun h => Finset.mem_filter.mpr ⟨sub (some i) h, h⟩,
          fun h => (Finset.mem_filter.mp h).2⟩
    have small : Pass g C u := by
      rw [eq] at part
      exact part
    have full : C = D := by
      by_contra ne
      exact least C ((Finset.filter_subset _ _).ssubset_of_ne ne) small
    intro k h
    rw [eq, full]
    exact h

theorem minimal_certain : MinimalCertain := by
  intro V _ _ T K hK s hs g fail supp
  obtain ⟨u, valid, same, test⟩ := (edit_test hK hs fail).2 supp
  refine ⟨u, valid, same, fun D => ?_⟩
  have certain (C : Finset (Fin T)) : Force K s g C T [] C.card ↔ Pass g C u :=
    (test C C.card).1.trans ((test C C.card).2.symm.trans (within_all g C u))
  rw [cause_is_minimal, certain D]
  exact and_congr_right fun _ => forall₂_congr fun C _ => not_congr (certain C)

end WhichStep.Joint
