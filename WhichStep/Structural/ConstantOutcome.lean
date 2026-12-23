module

public import WhichStep.Structural.Ness

/-! # Rules that spare constant outcomes, and the NESS test

The theorem "no blame without but-for" uses its premise about bystanders only for models that
contain nothing but `x` and `y` and in which `y` keeps its actual value whatever `x` is. A rule
that does not blame `x` in these models **spares constant outcomes** (`SparesConstant`). If a stable
rule spares constant outcomes, then it blames a single variable only if the but-for test does
(`no_blame_of_constant`).

The NESS test blames some bystanders in larger models (`ness_blames_bystander`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U β : Type}

/-! ## A weaker premise -/

/-- A rule **spares constant outcomes** if it gives `x` the verdict `zero` in every model that
contains only `x` and `y`, whenever the equation of `y` gives the actual value of `y` for every
value of `x`. -/
def SparesConstant (zero : β) (Δ : Rule U β) : Prop :=
  ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (x y : κ), x ≠ y →
    (∀ k, k = x ∨ k = y) →
    (∀ s : (k : κ) → W k, N.eqn u y (fun j _ => s j) = N.actual u y) →
    Δ κ W N u (fun k => k = x) y = zero

/-- If `x` alone could not have changed `y`, then the equation of `y` is constant in the model
that keeps only `x` and `y`. -/
theorem pair_constant {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ}
    (cannot : ¬ CanChange N u (fun k => k = x) y)
    (s : (k : {k // k = x ∨ k = y}) → W k.val) :
    (pairModel N x y).eqn u ⟨y, .inr rfl⟩ (fun j _ => s j) =
      (pairModel N x y).actual u ⟨y, .inr rfl⟩ := by
  have ref := pair_refines N x y
  have inj : ∀ i j : {k // k = x ∨ k = y}, i.val = j.val → i = j := fun _ _ => Subtype.ext
  rw [Model.eqn_eq_solve, ← ref.actual]
  refine (ref u _ _ (push_lifts inj _) ⟨y, .inr rfl⟩).symm.trans ?_
  refine Classical.byContradiction fun change => cannot ⟨_, fun k hk => ?_, change⟩
  -- only `x` is set
  by_cases q : k = y
  · subst q
    exact (push_old inj _ ⟨k, .inr rfl⟩).trans (ite_eq_left rfl)
  · exact push_new _ fun i r =>
      i.2.elim (fun p => hk (r.symm.trans p)) fun p => q (r.symm.trans p)

/-- **No blame without but-for, from a weaker premise.** If a stable rule spares constant
outcomes, then it gives `zero` to every variable that could not have changed the outcome on its
own. -/
theorem no_blame_of_constant {zero : β} (Δ : Rule U β) (st : Stable Δ)
    (sp : SparesConstant zero Δ) {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (x y : κ)
    (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Δ κ W N u (fun k => k = x) y = zero := by
  have one := st _ κ W Subtype.val (fun _ _ => Subtype.ext) N _ (pair_refines N x y) u
    (fun k => k = ⟨x, .inl rfl⟩) ⟨y, .inr rfl⟩
  rw [image_single] at one
  refine one.trans (sp _ _ _ u _ _ (fun h => ne (Subtype.mk.inj h)) ?_ (pair_constant N u cannot))
  rintro ⟨k, rfl | rfl⟩
  · exact .inl rfl
  · exact .inr rfl

/-! ## The NESS test -/

/-- **The NESS test spares constant outcomes.** If the equation of `y` is constant, then the
empty set suffices for `y`. So no member of a set is ever needed. -/
theorem ness_sparesConstant :
    SparesConstant (U := U) False (fun _ _ N u C y => ∃ x, C x ∧ Ness N u x y) := by
  intro κ W N u x y _ _ constant
  have none_ : ∀ z, ¬ DirectNess N u z y := fun z ⟨_, _, _, need⟩ => need fun s _ => constant s
  refine eq_false fun ⟨z, _, h⟩ => ?_
  replace h : Relation.TransGen (DirectNess N u) z y := h
  cases h with
  | single h => exact none_ _ h
  | tail _ h => exact none_ _ h

/-- The variables of a model in which the NESS test blames a bystander. -/
inductive Faint | x | b | h | y
  deriving DecidableEq

/-- The variables `x` and `b` are off. The variable `h` is on if both are on. The outcome `y`
is on if `h` is on and `b` is off, which never happens. -/
def faint : Model U Faint (fun _ => Bool) where
  rank | .x => 0 | .b => 0 | .h => 1 | .y => 2
  eqn _ i a := match i with
    | .x => false
    | .b => false
    | .h => a .x (by decide) && a .b (by decide)
    | .y => a .h (by decide) && !a .b (by decide)

/-- Everything is off. -/
theorem faint_actual (u : U) (k : Faint) : (faint (U := U)).actual u k = false := by
  have x : (faint (U := U)).actual u .x = false := Model.solve_free _ rfl
  have h : (faint (U := U)).actual u .h = false := by
    refine (Model.solve_free _ rfl).trans ?_
    show ((faint (U := U)).actual u .x && _) = false
    rw [x, Bool.false_and]
  cases k with
  | x => exact x
  | b => exact Model.solve_free _ rfl
  | h => exact h
  | y =>
    refine (Model.solve_free _ rfl).trans ?_
    show ((faint (U := U)).actual u .h && _) = false
    rw [h, Bool.false_and]

/-- **The NESS test blames a bystander.** Nothing that is done to `x` ever changes `y`. But that
`x` is off is enough for `h` to be off, and that `h` is off is enough for `y` to be off. So `x`
is a NESS cause of `y`. -/
theorem ness_blames_bystander (u : U) :
    Bystander (faint (U := U)) u .x .y ∧ Ness (faint (U := U)) u .x .y := by
  constructor
  · intro d d' same
    have b : (faint (U := U)).solve u d .b = (faint (U := U)).solve u d' .b := by
      rw [Model.solve, Model.solve, same .b (by decide)]
      rfl
    cases hy : d' .y with
    | some v => rw [Model.solve_set _ ((same .y (by decide)).trans hy), Model.solve_set _ hy]
    | none =>
      rw [Model.solve_free _ ((same .y (by decide)).trans hy), Model.solve_free _ hy]
      show ((faint (U := U)).solve u d .h && !(faint (U := U)).solve u d .b) =
        ((faint (U := U)).solve u d' .h && !(faint (U := U)).solve u d' .b)
      cases hh : d' .h with
      | some v => rw [Model.solve_set _ ((same .h (by decide)).trans hh), Model.solve_set _ hh, b]
      | none =>
        rw [Model.solve_free _ ((same .h (by decide)).trans hh), Model.solve_free _ hh]
        show (((faint (U := U)).solve u d .x && (faint (U := U)).solve u d .b) && _) =
          (((faint (U := U)).solve u d' .x && (faint (U := U)).solve u d' .b) && _)
        rw [b]
        generalize (faint (U := U)).solve u d .x = p
        generalize (faint (U := U)).solve u d' .x = q
        generalize (faint (U := U)).solve u d' .b = r
        revert p q r
        decide
  · refine .tail (.single ⟨fun k => k = .x, rfl, fun s hs => ?_, fun suf => ?_⟩)
      ⟨fun k => k = .h, rfl, fun s hs => ?_, fun suf => ?_⟩
    · show (s .x && s .b) = _
      rw [hs .x rfl, faint_actual, faint_actual, Bool.false_and]
    · have := suf (fun _ => true) fun k hk => absurd hk.1 hk.2
      rw [faint_actual] at this
      exact absurd (show (true && true) = false from this) (by decide)
    · show (s .h && !s .b) = _
      rw [hs .h rfl, faint_actual, faint_actual, Bool.false_and]
    · have := suf (fun k => decide (k = .h)) fun k hk => absurd hk.1 hk.2
      rw [faint_actual] at this
      exact absurd (show (decide (Faint.h = .h) && !decide (Faint.b = .h)) = false from this)
        (by decide)

/-- **The NESS test is not stable.** It blames a variable that could not have changed the
outcome on its own, although it spares constant outcomes. -/
theorem ness_not_stable (u : U) :
    ¬ Stable (U := U) (fun _ _ N u C y => ∃ x, C x ∧ Ness N u x y) := by
  intro st
  have cannot : ¬ CanChange (faint (U := U)) u (fun k => k = .x) .y := fun ⟨d, off, change⟩ =>
    change ((ness_blames_bystander u).1 d _ off)
  have := no_blame_of_constant _ st ness_sparesConstant faint u .x .y (by decide) cannot
  exact (iff_of_eq this).mp ⟨.x, rfl, (ness_blames_bystander u).2⟩

end WhichStep.Structural
