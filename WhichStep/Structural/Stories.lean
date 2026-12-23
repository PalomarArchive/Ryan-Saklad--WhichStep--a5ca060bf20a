module

public import WhichStep.Structural.Detours
public import WhichStep.Structural.Older

/-! # The standard stories in all three versions

The three versions of the Halpern-Pearl definition agree about this story.

* Suzy's throw alone is a cause that the bottle shatters (`suzy_is_cause_in_all`), and Billy's
  throw belongs to no cause (`billy_not_blamed`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

/-! ## Suzy and Billy -/

/-- The actual values in the story of Suzy and Billy. Only Billy's hit does not happen. -/
theorem rock_actual (u : U) :
    (rock (U := U)).actual u .suzyHits = true ∧ (rock (U := U)).actual u .billyHits = false ∧
      (rock (U := U)).actual u .shatters = true := by
  have hit : (rock (U := U)).actual u .suzyHits = true :=
    (rock_suzyHits u _ rfl).trans (rock_suzy u _ rfl)
  have miss : (rock (U := U)).actual u .billyHits = false := by
    refine (rock_billyHits u _ rfl).trans ?_
    show (_ && !(rock (U := U)).actual u .suzyHits) = false
    rw [hit]
    exact Bool.and_false _
  refine ⟨hit, miss, (rock_shatters u _ rfl).trans ?_⟩
  show ((rock (U := U)).actual u .suzyHits || _) = true
  rw [hit]
  rfl

/-- Suzy's hit alone is a cause in all three versions. Hold Billy's miss. -/
theorem suzyHits_is_cause_in_all (v : Version) (u : U) :
    v.Cause (rock (U := U)) u (fun k => k = .suzyHits) .shatters := by
  obtain ⟨_, miss, whole⟩ := rock_actual u
  let d : Act (fun _ : Rock => Bool) := fun k => match k with
    | .suzyHits => some false | .billyHits => some false | _ => none
  refine (Version.single (by decide)).mpr (v.of_modified ⟨d, fun k => ?_, ?_⟩)
  · cases k with
    | suzyHits => exact .inl rfl
    | billyHits => exact .inr (.inr (congrArg some miss.symm))
    | _ => exact .inr (.inl rfl)
  · show ¬ ((rock (U := U)).solve u d .shatters = (rock (U := U)).actual u .shatters)
    rw [whole, rock_shatters u d rfl, Model.solve_set _ (show d .suzyHits = some false from rfl),
      Model.solve_set _ (show d .billyHits = some false from rfl)]
    decide

/-- **Billy is not blamed.** In all three versions, his throw belongs to no cause. -/
theorem billy_not_blamed (v : Version) (u : U) :
    ¬ v.Blames (rock (U := U)) u .billy .shatters := by
  rintro ⟨C, c, hb⟩
  obtain ⟨_, miss, whole⟩ := rock_actual u
  -- a cause with Billy's throw contains neither Suzy's throw nor her hit
  have hs : ¬ C .suzy := fun h => absurd ((iff_of_eq (congrFun
    (c.alone h (suzy_is_cause_in_all v u).2.1) .billy)).mp hb) (by decide)
  have hh : ¬ C .suzyHits := fun h => absurd ((iff_of_eq (congrFun
    (c.alone h (suzyHits_is_cause_in_all v u).2.1) .billy)).mp hb) (by decide)
  obtain ⟨w, h⟩ := Version.to_original c.2.1
  obtain ⟨x, hx⟩ := h.changes
  have wy : w .shatters = none := h.others _ (.inr rfl)
  rw [whole, rock_shatters u _ ((ite_eq_right c.1).trans wy)] at hx
  -- so under the contingency neither of the two hits
  obtain ⟨sh, bh⟩ := Bool.or_eq_false_iff.mp ((Bool.not_eq_true _).mp hx)
  -- the bottle stays whole when Billy's miss is held
  let D := reset (rock (U := U)) u C w (fun _ => True) (fun k => k = .billyHits)
  have safe : (rock (U := U)).solve u D .shatters = (rock (U := U)).actual u .shatters := h.safe _
  have free : ∀ k, ¬ C k → w k = none → k ≠ .billyHits → D k = none :=
    fun k hk hw ne => reset_free hk hw ne
  have sh' : (rock (U := U)).solve u D .suzyHits = false := by
    have e : setGroup C x w .suzyHits = w .suzyHits := ite_eq_right hh
    cases q : w .suzyHits with
    | some b =>
      rw [Model.solve_set _ (show D .suzyHits = some b from reset_set hh q trivial)]
      exact (Model.solve_set _ (e.trans q)).symm.trans sh
    | none =>
      rw [rock_suzyHits u _ (e.trans q)] at sh
      rw [rock_suzyHits u _ (free _ hh q (by decide))]
      have e : setGroup C x w .suzy = w .suzy := ite_eq_right hs
      cases q : w .suzy with
      | some b =>
        rw [Model.solve_set _ (show D .suzy = some b from reset_set hs q trivial)]
        exact (Model.solve_set _ (e.trans q)).symm.trans sh
      | none => exact absurd ((rock_suzy u _ (e.trans q)).symm.trans sh) (by decide)
  have bh' : (rock (U := U)).solve u D .billyHits = false := by
    by_cases g : C .billyHits
    · exact (Model.solve_set _ (show D .billyHits = _ from reset_group g)).trans miss
    · cases q : w .billyHits with
      | none =>
        exact (Model.solve_set _ (show D .billyHits = _ from
          reset_back (Z := fun k => k = .billyHits) g q rfl)).trans miss
      | some b =>
        have e : setGroup C x w .billyHits = w .billyHits := ite_eq_right g
        rw [Model.solve_set _ (show D .billyHits = some b from reset_set g q trivial)]
        exact (Model.solve_set _ (e.trans q)).symm.trans bh
  rw [whole, rock_shatters u D (free _ c.1 wy (by decide)), sh', bh'] at safe
  exact absurd safe (by decide)

/-! ## The boulder -/

/-- **One more variable, and the fall is blamed.** In all three versions, the fall alone is a
cause of the survival when the model says whether the boulder comes near. -/
theorem falls_is_cause_in_all (v : Version) (u : U) :
    v.Cause (boulder₁ (U := U)) u (fun k => k = .falls) .survives :=
  (Version.single (by decide)).mpr
    (v.of_modified ((ac2_iff_passes _ u _ _).mp (falls_cause u).2.1))

end WhichStep.Structural
