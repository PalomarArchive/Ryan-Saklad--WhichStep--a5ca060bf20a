module

public import WhichStep.Basic.Patching2
public import WhichStep.Joint.SharesStatement

/-! # Shares of blame among declared variables: proofs

A group of declared variables could have changed the outcome exactly if some row of the table says
so (`canChange_table`). In the lamp with three switches, a group could have changed the light
exactly if it contains both `a` and `b` (`threeSwitches_changes`). So the game is the unanimity game
of these two (`sharesOfBlame`).
-/

@[expose] public section

namespace WhichStep.Joint

open Structural Basic.Patching

/-- Whether a group of declared variables could have changed a declared outcome can be read off
the table. -/
theorem canChange_table {U ι : Type} {V : ι → Type} (A : Declared U ι V) (u : U) (C : ι → Prop)
    (y : ι) : CanChange A.model u (old C) (.inl y) ↔
      ∃ d : Act V, (∀ i, ¬ C i → d i = none) ∧ A.table u d y ≠ A.table u (fun _ => none) y := by
  have ref := A.model.refines_project (W := Sum.elim V A.V') (e := Sum.inl) inl_inj
  have table : A.table = (A.model.project (W := Sum.elim V A.V') (Sum.inl (α := ι))).solve :=
    table_eq_solve (V := V) ref
  rw [table]
  exact iff_of_eq (canChange_stable ι _ (Sum.elim V A.V') Sum.inl inl_inj A.model _ ref u C y)

/-- A group that does not contain the lamp could have changed the light exactly if it contains the
two switches `a` and `b`. -/
theorem threeSwitches_changes {U : Type} (u : U) (C : Switches → Prop) (hC : ¬ C .lit) :
    CanChange (threeSwitches (U := U)) u C .lit ↔ C .a ∧ C .b := by
  have lit : (threeSwitches (U := U)).actual u .lit = true := by
    refine (threeSwitches_lit u _ rfl).trans ?_
    rw [threeSwitches_on u _ (s := .a) (by decide) rfl, Bool.true_or]
  constructor
  · rintro ⟨d, off, change⟩
    rw [lit, threeSwitches_lit u d (off _ hC)] at change
    constructor <;> by_contra h
    · rw [threeSwitches_on u d (s := .a) (by decide) (off _ h), Bool.true_or] at change
      exact change rfl
    · rw [threeSwitches_on u d (s := .b) (by decide) (off _ h), Bool.or_true] at change
      exact change rfl
  · rintro ⟨ha, hb⟩
    let d : Act fun _ : Switches => Bool := fun | .a => some false | .b => some false | _ => none
    refine ⟨d, fun k hk => ?_, ?_⟩
    · cases k with
      | a => exact absurd ha hk
      | b => exact absurd hb hk
      | _ => rfl
    · rw [lit, threeSwitches_lit u d rfl, Model.solve_set _ (show d .a = some false from rfl),
        Model.solve_set _ (show d .b = some false from rfl)]
      decide

/-- In every model that refines the lamp with three switches, a group wins exactly if it contains
the two switches `a` and `b`. -/
theorem changeGame_switches {U : Type} (A : Declared U Switches (fun _ => Bool))
    (ref : Refines (W := Sum.elim (fun _ => Bool) A.V') Sum.inl A.model threeSwitches) (u : U) :
    changeGame A u .lit = fun S =>
      if ({⟨.a, nofun⟩, ⟨.b, nofun⟩} : Finset _) ⊆ S then 1 else 0 := by
  funext S
  have same : CanChange A.model u (old fun i => ∃ h : i ≠ .lit, ⟨i, h⟩ ∈ S) (.inl .lit) ↔
      ({⟨.a, nofun⟩, ⟨.b, nofun⟩} : Finset {i : Switches // i ≠ .lit}) ⊆ S := by
    refine (iff_of_eq (canChange_stable _ _ (Sum.elim (fun _ => Bool) A.V') Sum.inl inl_inj
      A.model _ ref u (fun i => ∃ h : i ≠ .lit, ⟨i, h⟩ ∈ S) .lit)).trans
      ((threeSwitches_changes u _ fun h => h.1 rfl).trans ?_)
    rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨fun h => ⟨h.1.2, h.2.2⟩, fun h => ⟨⟨_, h.1⟩, ⟨_, h.2⟩⟩⟩
  unfold changeGame
  by_cases h : ({⟨.a, nofun⟩, ⟨.b, nofun⟩} : Finset {i : Switches // i ≠ .lit}) ⊆ S
  · rw [ite_eq_left (same.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt same.mp h), ite_eq_right h]

/-- **Shares of blame.** See `SharesOfBlame`. -/
theorem sharesOfBlame : SharesOfBlame := by
  refine ⟨fun U ι V _ _ A B table u y x => ?_, fun U A ref u => ?_⟩
  · have same : changeGame A u y = changeGame B u y := by
      funext S
      unfold changeGame
      have : CanChange A.model u (old fun i => ∃ h : i ≠ y, ⟨i, h⟩ ∈ S) (.inl y) ↔
          CanChange B.model u (old fun i => ∃ h : i ≠ y, ⟨i, h⟩ ∈ S) (.inl y) := by
        rw [canChange_table, canChange_table, table]
      rw [propext this]
    unfold changeShare
    rw [same]
  · have game := changeGame_switches A ref u
    have two : ({⟨.a, nofun⟩, ⟨.b, nofun⟩} : Finset {i : Switches // i ≠ .lit}).card = 2 := rfl
    unfold changeShare
    rw [game]
    refine ⟨?_, ?_, shapleyValue_of_null _ (nullPlayer_of_support
      (N := {⟨.a, nofun⟩, ⟨.b, nofun⟩}) (fun S => ?_) (by decide))⟩
    · rw [shapleyValue_unanimity (by decide), two]; norm_num
    · rw [shapleyValue_unanimity (by decide), two]; norm_num
    · simp only [Finset.subset_inter_iff, subset_refl, and_true]

end WhichStep.Joint
