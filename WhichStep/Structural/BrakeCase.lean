module

public import WhichStep.Structural.Merge
public import WhichStep.Structural.Ness

/-! # Three models of the brake case

The brakes of a car are not repaired, and the driver does not apply them. Each of the two
omissions is enough for a pedestrian to be hit. Baldwin and Neufeld (2004, Section 7.3) wrote three
sets of equations for this case, each with one more variable about the brakes. The three models
agree about every intervention on the two omissions and the accident. In each of them, both
omissions are NESS causes of the accident, in the structural form of the test (`Ness`). This is
`brake_case`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- The brakes are repaired, the driver applies them, a variable about the brakes, and the
pedestrian is hit. What `brakes` says depends on the model. -/
inductive Brake | repaired | applied | brakes | hit

/-- The variables that the three models share. -/
inductive BrakeFacts | repaired | applied | hit

/-- The places of the shared variables. -/
def BrakeFacts.place : BrakeFacts → Brake
  | .repaired => .repaired | .applied => .applied | .hit => .hit

/-- The three sets of equations. -/
inductive BrakeVersion | first | second | third

section

variable {U : Type}

/-- **What the three models agree on.** The brakes are not repaired and not applied. The pedestrian
is hit unless the brakes are repaired and applied. -/
def brakeFacts : Model U BrakeFacts (fun _ => Bool) where
  rank | .repaired => 0 | .applied => 1 | .hit => 2
  eqn _ i a := match i with
    | .repaired => false
    | .applied => false
    | .hit => !a .repaired (by decide) || !a .applied (by decide)

/-- **The three models.**
* First: `brakes` says that the brakes do not work. This is so if they are not repaired or not
  applied. The pedestrian is hit if the brakes do not work.
* Second: `brakes` says that the brakes work. This is so if they are repaired and applied. The
  pedestrian is hit if they do not work.
* Third: `brakes` is as in the second model. The pedestrian is hit if the brakes do not work or if
  they are not applied. -/
def BrakeVersion.model (m : BrakeVersion) : Model U Brake (fun _ => Bool) where
  rank | .repaired => 0 | .applied => 1 | .brakes => 2 | .hit => 3
  eqn _ i a := match i with
    | .repaired => false
    | .applied => false
    | .brakes => match m with
      | .first => !a .repaired (by decide) || !a .applied (by decide)
      | .second => a .repaired (by decide) && a .applied (by decide)
      | .third => a .repaired (by decide) && a .applied (by decide)
    | .hit => match m with
      | .first => a .brakes (by decide)
      | .second => !a .brakes (by decide)
      | .third => !a .brakes (by decide) || !a .applied (by decide)

/-- **All three models predict the same** for every intervention on the two omissions and the
accident. -/
theorem brake_refines (m : BrakeVersion) :
    Refines BrakeFacts.place (m.model (U := U)) brakeFacts := by
  refine refines_of_equations (W := fun _ => Bool) fun u D new i free => ?_
  have mid := Model.solve_free (M := m.model) (u := u) (d := D) (i := .brakes)
    (new .brakes (by intro i; cases i <;> exact nofun))
  refine (Model.solve_free _ free).trans ?_
  cases i with
  | repaired => rfl
  | applied => rfl
  | hit =>
    have second : ∀ a b : Bool, (!(a && b)) = (!a || !b) := by decide
    have third : ∀ a b : Bool, (!(a && b) || !b) = (!a || !b) := by decide
    cases m with
    | first => exact mid
    | second => exact (congrArg (fun b => !b) mid).trans (second _ _)
    | third =>
      exact (congrArg (fun b => !b || !BrakeVersion.third.model.solve u D .applied) mid).trans
        (third _ _)

/-- If the value of `x` alone suffices for `v`, and the equation of `v` can give another value, then
`x` is a direct NESS cause of `v`. -/
theorem direct_of_enough {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x v : κ}
    (enough : ∀ s : (k : κ) → W k, s x = N.actual u x →
      N.eqn u v (fun j _ => s j) = N.actual u v)
    (s : (k : κ) → W k) (ne : N.eqn u v (fun j _ => s j) ≠ N.actual u v) :
    DirectNess N u x v :=
  ⟨fun k => k = x, rfl, fun s hs => enough s (hs x rfl), fun suf =>
    ne (suf s fun _ hk => absurd hk.1 hk.2)⟩

/-- **The brake case.** In each of the three models of Baldwin and Neufeld, the brakes are not
repaired and not applied, and the pedestrian is hit. Both omissions are NESS causes of the
accident. The three models refine one and the same model of the two omissions and the accident. -/
theorem brake_case (u : U) (m : BrakeVersion) :
    Refines BrakeFacts.place (m.model (U := U)) brakeFacts ∧
    (m.model.actual u .repaired = false ∧ m.model.actual u .applied = false ∧
      m.model.actual u .hit = true) ∧
    Ness m.model u .repaired .hit ∧ Ness m.model u .applied .hit := by
  have r : m.model.actual u .repaired = false := (actual_eqn _ u _).trans rfl
  have a : m.model.actual u .applied = false := (actual_eqn _ u _).trans rfl
  refine ⟨brake_refines m, ?_⟩
  cases m with
  | first =>
    have b : BrakeVersion.first.model.actual u .brakes = true :=
      (actual_eqn _ u _).trans
        (congrArg (fun b => !b || !BrakeVersion.first.model.actual u .applied) r)
    have h : BrakeVersion.first.model.actual u .hit = true := (actual_eqn _ u _).trans b
    have last : DirectNess BrakeVersion.first.model u .brakes .hit :=
      direct_of_enough (fun s hs => hs.trans (b.trans h.symm)) (fun _ => false)
        (by rw [h]; exact Bool.false_ne_true)
    refine ⟨⟨r, a, h⟩, ?_, ?_⟩ <;> refine Ness.trans (DirectNess.ness (direct_of_enough
      (fun s hs => ?_) (fun _ => true) (by rw [b]; exact Bool.false_ne_true))) last.ness
    · show (!s .repaired || !s .applied) = _
      rw [hs, r, b]
      rfl
    · show (!s .repaired || !s .applied) = _
      rw [hs, a, b]
      exact Bool.or_true _
  | second =>
    have b : BrakeVersion.second.model.actual u .brakes = false :=
      (actual_eqn _ u _).trans
        (congrArg (fun b => b && BrakeVersion.second.model.actual u .applied) r)
    have h : BrakeVersion.second.model.actual u .hit = true :=
      (actual_eqn _ u _).trans (congrArg (fun b => !b) b)
    have last : DirectNess BrakeVersion.second.model u .brakes .hit :=
      direct_of_enough (fun s hs => (congrArg (fun b => !b) (hs.trans b)).trans h.symm)
        (fun _ => true) (by rw [h]; exact Bool.false_ne_true)
    refine ⟨⟨r, a, h⟩, ?_, ?_⟩ <;> refine Ness.trans (DirectNess.ness (direct_of_enough
      (fun s hs => ?_) (fun _ => true) (by rw [b]; exact Bool.false_ne_true.symm))) last.ness
    · show (s .repaired && s .applied) = _
      rw [hs, r, b]
      rfl
    · show (s .repaired && s .applied) = _
      rw [hs, a, b]
      exact Bool.and_false _
  | third =>
    have b : BrakeVersion.third.model.actual u .brakes = false :=
      (actual_eqn _ u _).trans
        (congrArg (fun b => b && BrakeVersion.third.model.actual u .applied) r)
    have h : BrakeVersion.third.model.actual u .hit = true :=
      (actual_eqn _ u _).trans
        (congrArg (fun b => !b || !BrakeVersion.third.model.actual u .applied) b)
    have last : DirectNess BrakeVersion.third.model u .brakes .hit := by
      refine direct_of_enough (fun s hs => ?_) (fun _ => true)
        (by rw [h]; exact Bool.false_ne_true)
      show (!s .brakes || !s .applied) = _
      rw [hs, b, h]
      rfl
    refine ⟨⟨r, a, h⟩, ?_, ?_⟩ <;> refine Ness.trans (DirectNess.ness (direct_of_enough
      (fun s hs => ?_) (fun _ => true) (by rw [b]; exact Bool.false_ne_true.symm))) last.ness
    · show (s .repaired && s .applied) = _
      rw [hs, r, b]
      rfl
    · show (s .repaired && s .applied) = _
      rw [hs, a, b]
      exact Bool.and_false _

end

end WhichStep.Structural
