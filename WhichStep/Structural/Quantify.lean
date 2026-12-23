module

public import WhichStep.Structural.Main

/-! # Quantifying over accurate models does not help

A common way to avoid relativity to a model is to count something as a cause when
it is one in at least one accurate model, or in every accurate model. Here a
model is accurate about `x` and `y` when it refines the model that keeps only
`x` and `y`, so that it gets every intervention on them right.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U : Type}

/-- Some accurate model blames `x` for `y`. -/
def SomeModel (Δ : Rule U Prop) {ι : Type} {V : ι → Type} (M : Model U ι V) (u : U)
    (x y : ι) : Prop :=
  ∃ (κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (hV : (fun i => W (e i)) = V) (N : Model U κ W),
    Refines e N (hV ▸ M) ∧ Δ κ W N u (fun k => k = e x) (e y)

/-- Every accurate model blames `x` for `y`. -/
def EveryModel (Δ : Rule U Prop) {ι : Type} {V : ι → Type} (M : Model U ι V) (u : U)
    (x y : ι) : Prop :=
  ∀ (κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (hV : (fun i => W (e i)) = V) (N : Model U κ W),
    Refines e N (hV ▸ M) → Δ κ W N u (fun k => k = e x) (e y)

/-- **At least one accurate model.** If a definition ever blames `x` for `y`
without but-for, then "blamed by some accurate model" holds of a bystander. -/
theorem some_model_blames_bystander (Δ : Rule U Prop) {κ : Type} {W : κ → Type}
    (N : Model U κ W) (u : U) {x y : κ} (ne : x ≠ y)
    (cannot : ¬ CanChange N u (fun k => k = x) y) (blamed : Δ κ W N u (fun k => k = x) y) :
    Bystander (pairModel N x y) u ⟨x, .inl rfl⟩ ⟨y, .inr rfl⟩ ∧
    SomeModel Δ (pairModel N x y) u ⟨x, .inl rfl⟩ ⟨y, .inr rfl⟩ :=
  ⟨pair_bystander N u ne cannot,
   κ, W, Subtype.val, fun _ _ => Subtype.ext, rfl, N, pair_refines N x y, blamed⟩

theorem refines_self {ι : Type} {V : ι → Type} (M : Model U ι V) :
    Refines (W := V) id M M := by
  intro u d D h i
  have : D = d := funext h.1
  rw [this]; rfl

/-- **Every accurate model.** For a definition that spares bystanders, "blamed by
every accurate model" never goes beyond but-for. -/
theorem every_model_butFor (Δ : Rule U Prop) (sp : SparesBystanders False Δ)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ} (ne : x ≠ y)
    (h : EveryModel Δ (pairModel N x y) u ⟨x, .inl rfl⟩ ⟨y, .inr rfl⟩) :
    CanChange N u (fun k => k = x) y := by
  refine Classical.byContradiction fun cannot => ?_
  have here := h _ (fun k : {k // k = x ∨ k = y} => W k.val) id (fun _ _ q => q) rfl
    (pairModel N x y) (refines_self _)
  exact (iff_of_eq (sp _ _ _ u _ _ (fun q => ne (congrArg Subtype.val q))
    (pair_bystander N u ne cannot))).mp here

end

section

variable {U ι : Type} {V : ι → Type}

/-- **Everything can be made a cause.** One refinement makes every variable, on its
own, a modified Halpern–Pearl cause of every later variable, in every context.
This includes variables with no influence at all in the original model. -/
theorem everything_a_cause (M : Model U ι V)
    (total : ∀ i j, M.rank i = M.rank j → i = j) {m : Nat} (bound : ∀ i, M.rank i < m)
    (two : ∀ i (v : V i), ∃ w, w ≠ v) :
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
      ∀ u x y, M.rank x < M.rank y →
        HPCause N u (Keeps N u (.inl y)) (fun k => k = .inl x) := by
  let F : U → ι → (ι → Prop) → Prop := fun _ z C => ∃ i, C i ∧ M.rank i < M.rank z
  have ch : Choice M F := by
    constructor
    · rintro v z C hz ⟨d, b, h⟩
      refine Classical.byContradiction fun none_ => ?_
      refine passes_empty M v (Keeps M v z) rfl (passes_mono M v _ ?_ (passes_before M v z hz b h))
      exact fun i hi => none_ ⟨i, hi.1, hi.2.2⟩
    · rintro v z C C' h ⟨i, hi, l⟩
      exact ⟨i, h i hi, l⟩
    · rintro v z C ⟨i, hi, l⟩
      exact ⟨i, ⟨hi, l⟩, l⟩
    · rintro v z ⟨i, hi, _⟩
      exact hi
  obtain ⟨ν, V', N, ref, eq⟩ := freedom M total bound two F ch
  refine ⟨ν, V', N, ref, fun u x y before => ⟨rfl, ?_, ?_⟩⟩
  · refine (ac2_iff_passes N u _ _).mpr ((eq u y (fun k => k = .inl x) ?_).mpr ⟨x, rfl, before⟩)
    intro h
    have := Sum.inl.inj h
    subst this
    exact Nat.lt_irrefl _ before
  · intro D sub p k hk
    refine Classical.byContradiction fun n => ?_
    have none_ : ∀ j, ¬ D j := fun j hj => n (by rw [hk, ← sub j hj]; exact hj)
    exact passes_empty N u (Keeps N u (.inl y)) rfl
      (passes_mono N u _ (fun j hj => none_ j hj) ((ac2_iff_passes N u _ _).mp p))

/-- A single variable that is a cause stays a cause in every refinement. So its
verdict can change at most once as variables are added, from no to yes. -/
theorem single_cause_persists {κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) (u : U) (x y : ι)
    (h : HPCause M u (Keeps M u y) (fun k => k = x)) :
    HPCause N u (Keeps N u (e y)) (fun k => k = e x) := by
  have p := passes_persists inj N M ref u y _ ((ac2_iff_passes M u _ _).mp h.2.1)
  refine ⟨rfl, (ac2_iff_passes N u _ _).mpr
    (passes_mono N u _ (fun k ⟨i, hi, q⟩ => by rw [← q, hi]) p), ?_⟩
  intro D sub q k hk
  refine Classical.byContradiction fun n => ?_
  have none_ : ∀ j, ¬ D j := fun j hj => n (by rw [hk, ← sub j hj]; exact hj)
  exact passes_empty N u (Keeps N u (e y)) rfl
    (passes_mono N u _ (fun j hj => none_ j hj) ((ac2_iff_passes N u _ _).mp q))

end

end WhichStep.Structural
