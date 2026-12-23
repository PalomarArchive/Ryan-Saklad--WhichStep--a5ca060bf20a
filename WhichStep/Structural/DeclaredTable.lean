module

public import WhichStep.Structural.DeclaredCauses
public import WhichStep.Structural.Merge

/-! # What the table of the declared variables can and cannot say

A rule for declared variables may look at the set of declared variables, and it must not look at
anything that substitution removes. So it only sees the table: what interventions on declared
variables do to declared variables.

* If all variables are declared, then the table determines the equations. Only the ranks can
  differ (`same_equations`).
* The table of the two throws and the bottle treats Suzy and Billy alike
  (`table_treats_throws_alike`).
* **The price.** Suppose that such a rule says what the but-for test says when a model contains
  only the group and the outcome. Then it does so in every model if just the group and the
  outcome are declared. So whenever its verdict differs from the but-for test, the verdict depends
  on the declared set (`price`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

/-! ## The equations and the table -/

/-- **The table determines the equations.** If every intervention has the same results in two
models with the same variables, then each variable has the same equation in both. So the two
models differ at most in their ranks. -/
theorem same_equations {ι : Type} {V : ι → Type} {M M' : Model U ι V}
    (same : ∀ u d k, M.solve u d k = M'.solve u d k) (u : U) (k : ι) (s : (j : ι) → V j) :
    M.eqn u k (fun j _ => s j) = M'.eqn u k (fun j _ => s j) := by
  rw [M.eqn_eq_solve, M'.eqn_eq_solve, same]

/-! ## Suzy and Billy in the table -/

/-- The two throws and the bottle stand for the two switches and the light. -/
def Lamp.inRock : Lamp → Rock
  | .a => .suzy | .b => .billy | .lit => .shatters

/-- The switches change places. -/
def Lamp.swap : Lamp → Lamp
  | .a => .b | .b => .a | .lit => .lit

/-- The story of Suzy and Billy refines the lamp. -/
theorem rock_refines_lamp : Refines Lamp.inRock (rock (U := U)) lamp := by
  have h : Lamp.inRock = fun i => Via.inRock (Lamp.inFirst i) := by funext i; cases i <;> rfl
  rw [h]
  exact Refines.trans (by intro i j; cases i <;> cases j <;> decide) rock_refines_via
    (lampVia_refines (.inl rfl))

/-- The lamp does not tell its switches apart. -/
theorem lamp_swap : Refines Lamp.swap (lamp (U := U)) lamp := by
  refine refines_of_equations (fun u D _ i free => ?_)
  refine (Model.solve_free _ free).trans ?_
  cases i with
  | lit => exact Bool.or_comm _ _
  | _ => rfl

/-- **The table treats the two throws alike.** Let `D` and `D'` be interventions on the two throws
and the bottle. Suppose that `D'` does to Suzy's throw what `D` does to Billy's, and to Billy's
what `D` does to Suzy's, and that both do the same to the bottle. Then the bottle ends up in the
same way, and the results for the two throws change places. -/
theorem table_treats_throws_alike (u : U) {D D' : Act (fun _ : Rock => Bool)}
    (hits : ∀ k, k = .suzyHits ∨ k = .billyHits → D k = none ∧ D' k = none)
    (suzy : D' .suzy = D .billy) (billy : D' .billy = D .suzy)
    (bottle : D' .shatters = D .shatters) :
    (rock (U := U)).solve u D' .suzy = (rock (U := U)).solve u D .billy ∧
    (rock (U := U)).solve u D' .billy = (rock (U := U)).solve u D .suzy ∧
    (rock (U := U)).solve u D' .shatters = (rock (U := U)).solve u D .shatters := by
  have inj : ∀ i j : Lamp, i.inRock = j.inRock → i = j := by
    intro i j; cases i <;> cases j <;> decide
  have swapped : Refines (fun i => Lamp.inRock (Lamp.swap i)) (rock (U := U)) lamp :=
    Refines.trans inj rock_refines_lamp lamp_swap
  have hit : ∀ k, (∀ i, Lamp.inRock i ≠ k) → k = .suzyHits ∨ k = .billyHits := by
    intro k h
    cases k with
    | suzy => exact absurd rfl (h .a)
    | billy => exact absurd rfl (h .b)
    | shatters => exact absurd rfl (h .lit)
    | suzyHits => exact .inl rfl
    | billyHits => exact .inr rfl
  have one := rock_refines_lamp u (fun i => D i.inRock) D
    ⟨fun _ => rfl, fun k h => (hits k (hit k h)).1⟩
  have two := swapped u (fun i => D i.inRock) D'
    ⟨fun i => by
      cases i with
      | a => exact billy
      | b => exact suzy
      | lit => exact bottle, fun k h => (hits k (hit k fun i q => h i.swap (by
        rw [← q]; cases i <;> rfl))).2⟩
  exact ⟨(two .b).trans (one .b).symm, (two .a).trans (one .a).symm,
    (two .lit).trans (one .lit).symm⟩

/-! ## The price -/

/-- A rule for models with **declared variables**. It gives a verdict on a group and an outcome in a
model and a context, and it may look at the set of declared variables. -/
abbrev DeclaredRule (U β : Type) :=
  (κ : Type) → (W : κ → Type) → Model U κ W → (κ → Prop) → U → (κ → Prop) → κ → β

/-- **Undeclared variables make no difference.** Let `N` refine `M`, and let every declared
variable of `N` be one of `M`. Then the verdict on declared variables is the same in both. -/
def DeclaredRule.Respects {β : Type} (Δ : DeclaredRule U β) : Prop :=
  ∀ (ι κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))), Refines e N M →
    ∀ (P : ι → Prop) (u : U) (C : ι → Prop) (y : ι), (∀ i, C i → P i) → P y → ¬ C y →
      Δ κ W N (fun k => ∃ i, P i ∧ e i = k) u (fun k => ∃ i, C i ∧ e i = k) (e y) =
        Δ ι _ M P u C y

/-- The rule says what the but-for test says in a model that contains only the group and the
outcome, all of them declared. -/
def DeclaredRule.Plain (Δ : DeclaredRule U Prop) : Prop :=
  ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ),
    ¬ C y → (∀ k, C k ∨ k = y) → (Δ κ W N (fun _ => True) u C y ↔ CanChange N u C y)

/-- **With the smallest declared set, only the but-for test is left.** Suppose that undeclared
variables make no difference, and that the rule is plain. If only the group and the outcome are
declared, then the rule says what the but-for test says, in every model. -/
theorem DeclaredRule.smallest (Δ : DeclaredRule U Prop) (respects : Δ.Respects) (plain : Δ.Plain)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) (hy : ¬ C y) :
    Δ κ W N (fun k => C k ∨ k = y) u C y ↔ CanChange N u C y := by
  let S := {k // C k ∨ k = y}
  let e : S → κ := Subtype.val
  have inj : ∀ i j : S, e i = e j → i = j := fun _ _ => Subtype.ext
  let y' : S := ⟨y, .inr rfl⟩
  let C' : S → Prop := fun i => C i.val
  have image : (fun k => ∃ i : S, C' i ∧ e i = k) = C := by
    funext k
    exact propext ⟨fun ⟨i, h, q⟩ => q ▸ h, fun h => ⟨⟨k, .inl h⟩, h, rfl⟩⟩
  have declared : (fun k => ∃ i : S, True ∧ e i = k) = fun k => C k ∨ k = y := by
    funext k
    exact propext ⟨fun ⟨i, _, q⟩ => q ▸ i.2, fun h => ⟨⟨k, h⟩, trivial, rfl⟩⟩
  have ref := N.refines_project inj
  have one := respects S κ W e inj N _ ref (fun _ => True) u C' y' (fun _ _ => trivial) trivial hy
  have two := canChange_stable (U := U) S κ W e inj N _ ref u C' y'
  rw [image, declared] at one
  rw [image] at two
  have small := plain S _ (N.project e) u C' y' hy (fun k => k.property.imp id Subtype.ext)
  exact (iff_of_eq one).trans (small.trans (iff_of_eq two).symm)

/-- **The price.** Suppose that undeclared variables make no difference, and that the rule is
plain. If its verdict on a group and an outcome differs from the but-for test in some model for
some declared set `P`, then it is another one for the same model, group and outcome when only the
group and the outcome are declared. So the verdict depends on the declared set. -/
theorem price (Δ : DeclaredRule U Prop) (respects : Δ.Respects) (plain : Δ.Plain) {κ : Type}
    {W : κ → Type} (N : Model U κ W) (P : κ → Prop) (u : U) (C : κ → Prop) (y : κ) (hy : ¬ C y)
    (beyond : ¬ (Δ κ W N P u C y ↔ CanChange N u C y)) :
    ¬ (Δ κ W N P u C y ↔ Δ κ W N (fun k => C k ∨ k = y) u C y) :=
  fun same => beyond (same.trans (Δ.smallest respects plain N u C y hy))

end WhichStep.Structural
