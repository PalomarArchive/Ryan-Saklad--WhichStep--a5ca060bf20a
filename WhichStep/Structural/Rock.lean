module

public import WhichStep.Structural.Main

/-! # Suzy and Billy

Suzy and Billy throw. Suzy's rock arrives first and shatters the bottle.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

inductive Rock | suzy | billy | suzyHits | billyHits | shatters
  deriving DecidableEq

def rock {U : Type} : Model U Rock (fun _ => Bool) where
  rank | .suzy => 0 | .billy => 1 | .suzyHits => 2 | .billyHits => 3 | .shatters => 4
  eqn _ i x := match i with
    | .suzy => true
    | .billy => true
    | .suzyHits => x .suzy (by decide)
    | .billyHits => x .billy (by decide) && !x .suzyHits (by decide)
    | .shatters => x .suzyHits (by decide) || x .billyHits (by decide)

section

variable {U : Type} (u : U) (d : Act (fun _ : Rock => Bool))

theorem rock_suzy (h : d .suzy = none) : (rock (U := U)).solve u d .suzy = true := by
  rw [Model.solve_free _ h]; rfl
theorem rock_billy (h : d .billy = none) : (rock (U := U)).solve u d .billy = true := by
  rw [Model.solve_free _ h]; rfl
theorem rock_suzyHits (h : d .suzyHits = none) :
    (rock (U := U)).solve u d .suzyHits = (rock (U := U)).solve u d .suzy := by
  rw [Model.solve_free _ h]; rfl
theorem rock_billyHits (h : d .billyHits = none) :
    (rock (U := U)).solve u d .billyHits =
      ((rock (U := U)).solve u d .billy && !(rock (U := U)).solve u d .suzyHits) := by
  rw [Model.solve_free _ h]; rfl
theorem rock_shatters (h : d .shatters = none) :
    (rock (U := U)).solve u d .shatters =
      ((rock (U := U)).solve u d .suzyHits || (rock (U := U)).solve u d .billyHits) := by
  rw [Model.solve_free _ h]; rfl

end

/-- Had Suzy not thrown, Billy's rock would have shattered the bottle. -/
theorem suzy_not_butFor {U : Type} (u : U) :
    ¬ CanChange (rock (U := U)) u (fun k => k = .suzy) .shatters := by
  have on : ∀ d : Act (fun _ : Rock => Bool), (∀ k, ¬ k = Rock.suzy → d k = none) →
      (rock (U := U)).solve u d .shatters = true := by
    intro d off
    rw [rock_shatters u d (off _ (by decide)), rock_billyHits u d (off _ (by decide)),
      rock_billy u d (off _ (by decide))]
    cases (rock (U := U)).solve u d .suzyHits <;> rfl
  rintro ⟨d, off, ne⟩
  exact ne ((on d off).trans (on _ (fun _ _ => rfl)).symm)

/-- Suzy's throw alone is a modified Halpern–Pearl cause: hold Billy's miss fixed. -/
theorem suzy_is_cause {U : Type} (u : U) :
    HPCause (rock (U := U)) u (Keeps rock u .shatters) (fun k => k = .suzy) := by
  have hit : (rock (U := U)).actual u .suzyHits = true := by
    unfold Model.actual; rw [rock_suzyHits u _ rfl, rock_suzy u _ rfl]
  have miss : (rock (U := U)).actual u .billyHits = false := by
    have := rock_billyHits (U := U) u (fun _ => none) rfl
    unfold Model.actual at hit ⊢
    rw [this, hit]; simp
  have act : (rock (U := U)).actual u .shatters = true := by
    have := rock_shatters (U := U) u (fun _ => none) rfl
    unfold Model.actual at hit ⊢
    rw [this, hit]; rfl
  refine ⟨rfl, ?_, ?_⟩
  · refine ⟨fun k => match k with
      | .suzy => some false | .billyHits => some false | _ => none, ?_, ?_, ?_⟩
    · rintro k rfl; exact ⟨false, rfl⟩
    · intro k hk
      cases k with
      | suzy => exact absurd rfl hk
      | billyHits => right; rw [miss]
      | billy => exact .inl rfl
      | suzyHits => exact .inl rfl
      | shatters => exact .inl rfl
    · show ¬ ((rock (U := U)).solve u _ .shatters = (rock (U := U)).actual u .shatters)
      rw [act, rock_shatters u _ rfl, rock_suzyHits u _ rfl,
        Model.solve_set (rock (U := U)) (i := .suzy) rfl,
        Model.solve_set (rock (U := U)) (i := .billyHits) rfl]
      simp
  · intro D sub p k hk
    refine Classical.byContradiction fun n => ?_
    have empty : ∀ j, ¬ D j := fun j hj => n (by rw [hk, ← sub j hj]; exact hj)
    exact passes_empty rock u (Keeps rock u .shatters) rfl
      (passes_mono rock u _ (fun j hj => empty j hj) ((ac2_iff_passes _ u _ _).mp p))

/-- Any score that spares bystanders gives Suzy zero in the model that keeps only
her throw and the bottle, and the full story refines that model. -/
theorem suzy_flip {U β : Type} {zero : β} (Δ : Rule U β) (sp : SparesBystanders zero Δ) (u : U) :
    Refines Subtype.val (rock (U := U)) (pairModel rock .suzy .shatters) ∧
    Δ _ _ (pairModel rock .suzy .shatters) u (fun k => k = ⟨.suzy, .inl rfl⟩)
      ⟨.shatters, .inr rfl⟩ = zero :=
  verdict_flips Δ sp rock u (by decide) (suzy_not_butFor u)

end WhichStep.Structural
