module

public import WhichStep.Structural.Model

/-! # Which definitions of blame survive added variables?

A *rule* is any way of assigning a verdict to a group of variables and an
outcome variable, in every model and context. The verdict can be a truth value,
a number or anything else. Nothing about the rule is assumed beyond what each
theorem states.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

variable {U : Type}

/-- A verdict on a group `C` and an outcome `y`, in any model and context. -/
abbrev Rule (U β : Type) :=
  (κ : Type) → (W : κ → Type) → Model U κ W → U → (κ → Prop) → κ → β

/-- A rule is **stable** when adding variables never changes a verdict: if `N`
refines `M`, then `N` and `M` agree about every group and outcome of `M`. -/
def Stable {β : Type} (Δ : Rule U β) : Prop :=
  ∀ (ι κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))), Refines e N M →
    ∀ (u : U) (C : ι → Prop) (y : ι),
      Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) = Δ ι _ M u C y

/-- The group `C` could have changed the outcome by its own actions alone. -/
def CanChange {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U)
    (C : κ → Prop) (y : κ) : Prop :=
  ∃ d : Act W, (∀ k, ¬ C k → d k = none) ∧ N.solve u d y ≠ N.actual u y

/-- `CanChange` is itself a stable rule. -/
theorem canChange_stable : Stable (U := U) (fun _ _ N u C y => CanChange N u C y) := by
  intro ι κ W e inj N M ref u C y
  apply propext
  have act := ref.actual u y
  constructor
  · rintro ⟨D, off, ne⟩
    refine ⟨fun i => D (e i), ?_, ?_⟩
    · intro i hi
      exact off _ (fun ⟨j, hj, q⟩ => hi (inj _ _ q ▸ hj))
    · have l : Lifts e (fun i => D (e i)) D :=
        ⟨fun _ => rfl, fun k h => off k (fun ⟨i, _, q⟩ => h i q)⟩
      rw [← ref u _ D l y, ← act]
      exact ne
  · rintro ⟨d, off, ne⟩
    refine ⟨push e d, ?_, ?_⟩
    · intro k hk
      by_cases t : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := t
        rw [push_old inj]
        exact off i (fun hi => hk ⟨i, hi, rfl⟩)
      · exact push_new d (fun i q => t ⟨i, q⟩)
    · rw [ref u d _ (push_lifts inj d) y, act]
      exact ne

/-- The rule gives the obvious answer when the model contains nothing except
the group and the outcome. -/
def Plain (Δ : Rule U Prop) : Prop :=
  ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ),
    ¬ C y → (∀ k, C k ∨ k = y) → (Δ κ W N u C y ↔ CanChange N u C y)

/-- **Uniqueness.** A stable rule that gives the obvious answer when only the
group and the outcome are modelled is the but-for test for groups, in every
model. -/
theorem unique (Δ : Rule U Prop) (st : Stable Δ) (pl : Plain Δ)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ)
    (hy : ¬ C y) : Δ κ W N u C y ↔ CanChange N u C y := by
  let S := {k // C k ∨ k = y}
  let e : S → κ := Subtype.val
  have inj : ∀ i j : S, e i = e j → i = j := fun _ _ => Subtype.ext
  let y' : S := ⟨y, .inr rfl⟩
  let C' : S → Prop := fun i => C i.val
  have image : (fun k => ∃ i : S, C' i ∧ e i = k) = C := by
    funext k
    apply propext
    exact ⟨fun ⟨i, h, q⟩ => q ▸ h, fun h => ⟨⟨k, .inl h⟩, h, rfl⟩⟩
  have ref := N.refines_project inj
  have one := st S κ W e inj N _ ref u C' y'
  have two := canChange_stable (U := U) S κ W e inj N _ ref u C' y'
  rw [image] at one two
  have small := pl S _ (N.project e) u C' y' hy (fun k => k.property.imp id Subtype.ext)
  exact (iff_of_eq one).trans (small.trans (iff_of_eq two).symm)

/-! ## Single variables, and scores instead of verdicts -/

/-- `x` is a **bystander** for `y`: whatever else is set, changing how `x` is set
never changes `y`. -/
def Bystander {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  ∀ d d' : Act W, (∀ k, k ≠ x → d k = d' k) → N.solve u d y = N.solve u d' y

/-- A score that gives bystanders `zero`. -/
def SparesBystanders {β : Type} (zero : β) (Δ : Rule U β) : Prop :=
  ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (x y : κ),
    x ≠ y → Bystander N u x y → Δ κ W N u (fun k => k = x) y = zero

/-- The model that keeps only `x` and `y`. -/
noncomputable def pairModel {κ : Type} {W : κ → Type} (N : Model U κ W) (x y : κ) :
    Model U {k // k = x ∨ k = y} (fun k => W k.val) :=
  N.project Subtype.val

theorem pair_refines {κ : Type} {W : κ → Type} (N : Model U κ W) (x y : κ) :
    Refines Subtype.val N (pairModel N x y) :=
  N.refines_project (fun _ _ => Subtype.ext)

/-- If `x` could not have changed `y` on its own, then `x` is a bystander in the
model that keeps only `x` and `y`. -/
theorem pair_bystander {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ}
    (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Bystander (pairModel N x y) u ⟨x, .inl rfl⟩ ⟨y, .inr rfl⟩ := by
  let S := {k // k = x ∨ k = y}
  let x' : S := ⟨x, .inl rfl⟩
  let y' : S := ⟨y, .inr rfl⟩
  have ne' : x' ≠ y' := fun h => ne (congrArg Subtype.val h)
  have image : (fun k => ∃ i : S, i = x' ∧ i.val = k) = fun k => k = x := by
    funext k
    apply propext
    exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h], fun h => ⟨x', rfl, h.symm⟩⟩
  have two := canChange_stable (U := U) S κ W Subtype.val (fun _ _ => Subtype.ext) N _
    (pair_refines N x y) u (fun k => k = x') y'
  rw [image] at two
  have cannot' : ¬ CanChange (pairModel N x y) u (fun k => k = x') y' := by
    intro h; exact cannot ((iff_of_eq two).mpr h)
  have fixed : ∀ d : Act (fun i : S => W i.val), d y' = none →
      (pairModel N x y).solve u d y' = (pairModel N x y).actual u y' := by
    intro d hd
    refine Classical.byContradiction fun h => cannot' ⟨d, ?_, h⟩
    intro k hk
    have : k = y' := by
      rcases k.property with q | q
      · exact absurd (Subtype.ext q) hk
      · exact Subtype.ext q
    rw [this, hd]
  intro d d' same
  have hy := same y' (Ne.symm ne')
  cases hd : d y' with
  | some v => rw [Model.solve_set _ hd, Model.solve_set _ (hy ▸ hd)]
  | none => rw [fixed d hd, fixed d' (hy ▸ hd)]

/-- **The flip.** Take any score that spares bystanders, and any variable `x` that
could not have changed `y` on its own. In the model with only `x` and `y` the
score of `x` is zero. The full model refines that one. So every rule that blames
such an `x` in the full model changes its verdict as variables are added. -/
theorem verdict_flips {β : Type} {zero : β} (Δ : Rule U β) (sp : SparesBystanders zero Δ)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ} (ne : x ≠ y)
    (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Refines Subtype.val N (pairModel N x y) ∧
    Δ _ _ (pairModel N x y) u (fun k => k = ⟨x, .inl rfl⟩) ⟨y, .inr rfl⟩ = zero :=
  ⟨pair_refines N x y, sp _ _ _ u _ _ (fun h => ne (congrArg Subtype.val h))
    (pair_bystander N u ne cannot)⟩

/-- **No blame without but-for.** A stable score that spares bystanders gives
zero to every variable that could not have changed the outcome on its own. -/
theorem no_blame {β : Type} {zero : β} (Δ : Rule U β) (st : Stable Δ)
    (sp : SparesBystanders zero Δ) {κ : Type} {W : κ → Type} (N : Model U κ W)
    (u : U) (x y : κ) (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Δ κ W N u (fun k => k = x) y = zero := by
  have ⟨ref, z⟩ := verdict_flips Δ sp N u ne cannot
  have one := st _ κ W Subtype.val (fun _ _ => Subtype.ext) N _ ref u
    (fun k => k = ⟨x, .inl rfl⟩) ⟨y, .inr rfl⟩
  have image : (fun k => ∃ i : {k // k = x ∨ k = y}, i = ⟨x, .inl rfl⟩ ∧ i.val = k) =
      fun k => k = x := by
    funext k
    apply propext
    exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h], fun h => ⟨⟨x, .inl rfl⟩, rfl, h.symm⟩⟩
  rw [image] at one
  exact one.trans z

/-- Verdicts that need no new blame: a cause in a detailed model was already a
cause in every coarser model it refines. -/
def NoNewBlame (Δ : Rule U Prop) : Prop :=
  ∀ (ι κ : Type) (W : κ → Type) (e : ι → κ) (_ : ∀ i j, e i = e j → i = j)
    (N : Model U κ W) (M : Model U ι (fun i => W (e i))), Refines e N M →
    ∀ (u : U) (C : ι → Prop) (y : ι),
      Δ κ W N u (fun k => ∃ i, C i ∧ e i = k) (e y) → Δ ι _ M u C y

/-- Half of stability already forces but-for. -/
theorem no_blame_of_noNew (Δ : Rule U Prop) (nn : NoNewBlame Δ)
    (sp : SparesBystanders False Δ) {κ : Type} {W : κ → Type} (N : Model U κ W)
    (u : U) (x y : κ) (ne : x ≠ y) (h : Δ κ W N u (fun k => k = x) y) :
    CanChange N u (fun k => k = x) y := by
  refine Classical.byContradiction fun cannot => ?_
  have ⟨ref, z⟩ := verdict_flips Δ sp N u ne cannot
  have image : (fun k => ∃ i : {k // k = x ∨ k = y}, i = ⟨x, .inl rfl⟩ ∧ i.val = k) =
      fun k => k = x := by
    funext k
    apply propext
    exact ⟨fun ⟨i, h, q⟩ => by rw [← q, h], fun h => ⟨⟨x, .inl rfl⟩, rfl, h.symm⟩⟩
  have one := nn _ κ W Subtype.val (fun _ _ => Subtype.ext) N _ ref u
    (fun k => k = ⟨x, .inl rfl⟩) ⟨y, .inr rfl⟩
  rw [image] at one
  exact (iff_of_eq z).mp (one h)

/-! ## The two-switch lamp -/

inductive Lamp | a | b | lit
  deriving DecidableEq

/-- Two switches are on, and the lamp is lit when either is on. -/
def lamp : Model U Lamp (fun _ => Bool) where
  rank | .a => 0 | .b => 1 | .lit => 2
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .lit => x .a (by decide) || x .b (by decide)

theorem lamp_overdetermined (u : U) (s : Lamp) (hs : s ≠ .lit) :
    ¬ CanChange (lamp (U := U)) u (fun k => k = s) .lit := by
  rintro ⟨d, off, ne⟩
  apply ne
  have other : ∃ t, t ≠ s ∧ t ≠ Lamp.lit ∧ (lamp (U := U)).solve u d t = true := by
    cases s with
    | a => exact ⟨.b, by decide, by decide, by rw [Model.solve_free _ (off _ (by decide))]; rfl⟩
    | b => exact ⟨.a, by decide, by decide, by rw [Model.solve_free _ (off _ (by decide))]; rfl⟩
    | lit => exact absurd rfl hs
  have act : (lamp (U := U)).actual u .lit = true := by
    unfold Model.actual
    rw [Model.solve_free _ rfl]
    show ((lamp (U := U)).solve u _ .a || _) = true
    rw [Model.solve_free _ rfl]; rfl
  rw [act, Model.solve_free _ (off .lit (Ne.symm hs))]
  show ((lamp (U := U)).solve u d .a || (lamp (U := U)).solve u d .b) = true
  obtain ⟨t, _, h2, h3⟩ := other
  cases t with
  | a => rw [h3]; rfl
  | b => rw [h3]; simp
  | lit => exact absurd rfl h2

/-- **Trilemma.** No rule is stable, spares bystanders and blames at least one
switch for the lit lamp. This covers truth values and scores alike. -/
theorem trilemma {β : Type} (zero : β) (u : U) :
    ¬ ∃ Δ : Rule U β, Stable Δ ∧ SparesBystanders zero Δ ∧
      ∃ s : Lamp, s ≠ .lit ∧ Δ _ _ lamp u (fun k => k = s) .lit ≠ zero := by
  rintro ⟨Δ, st, sp, s, hs, h⟩
  exact h (no_blame Δ st sp lamp u s .lit hs (lamp_overdetermined u s hs))

/-! ## Declaring the variables first -/

/-- A model with a fixed list of declared variables `ι` and any others `ν`. -/
structure Declared (U ι : Type) (V : ι → Type) where
  ν : Type
  V' : ν → Type
  model : Model U (ι ⊕ ν) (Sum.elim V V')

variable {ι : Type} {V : ι → Type}

/-- The model has nothing besides the declared variables. -/
def Declared.Bare (A : Declared U ι V) : Prop := A.ν → False

/-- Everything that interventions on declared variables do to declared variables. -/
noncomputable def Declared.table (A : Declared U ι V) :
    U → Act V → (i : ι) → V i :=
  fun u d i => A.model.solve u (push (W := Sum.elim V A.V') Sum.inl d) (.inl i)

/-- `A` refines `B` as a model of the declared variables. -/
def Declared.Refines (A B : Declared U ι V) : Prop := A.table = B.table

theorem inl_inj {ν : Type} : ∀ i j : ι, (Sum.inl i : ι ⊕ ν) = Sum.inl j → i = j :=
  fun _ _ h => Sum.inl.inj h

/-- Remove every undeclared variable by substitution. -/
noncomputable def Declared.reduce (A : Declared U ι V) : Declared U ι V where
  ν := Empty
  V' := Empty.elim
  model :=
    { rank := fun | .inl i => A.model.rank (.inl i)
      eqn := fun u i x => match i with
        | .inl i => (A.model.project (W := Sum.elim V A.V') (Sum.inl (α := ι))).eqn u i
            (fun j h => x (.inl j) h) }

theorem Declared.reduce_bare (A : Declared U ι V) : A.reduce.Bare := fun x => x.elim

theorem Declared.reduce_table (A : Declared U ι V) : A.reduce.table = A.table := by
  funext u d i
  have h := A.model.refines_project (W := Sum.elim V A.V') (e := Sum.inl (α := ι)) inl_inj
    u d (push (W := Sum.elim V A.V') Sum.inl d)
    (push_lifts (W := Sum.elim V A.V') (e := Sum.inl (α := ι)) inl_inj d) i
  refine Eq.trans ?_ h.symm
  let x : (i : ι) → V i := fun i => A.reduce.table u d i
  have : x = (A.model.project (W := Sum.elim V A.V') (Sum.inl (α := ι))).solve u d := by
    apply Model.solve_unique
    intro i
    show A.reduce.model.solve u _ (.inl i) = _
    rw [Model.solve]
    have := push_old (W := Sum.elim V A.reduce.V') inl_inj d i
    rw [this]
    rfl
  exact congrFun this i

/-- **No escape.** A rule never changes its verdict when undeclared variables
are removed if and only if the verdict is a function of the table of
interventions on the declared variables. -/
theorem stable_iff_table {β : Type} (Δ : Declared U ι V → β) :
    (∀ A B : Declared U ι V, B.Bare → A.Refines B → Δ A = Δ B) ↔
      ∀ A B : Declared U ι V, A.table = B.table → Δ A = Δ B := by
  constructor
  · intro st A B h
    exact (st A A.reduce A.reduce_bare A.reduce_table.symm).trans
      (st B A.reduce A.reduce_bare (h.symm.trans A.reduce_table.symm)).symm
  · intro f A B _ h
    exact f A B h

/-- **The repair.** Substituting out the undeclared variables first turns any
rule into a stable one, and changes no rule that was stable already. -/
theorem repair {β : Type} (Δ : Declared U ι V → β)
    (names : ∀ A B : Declared U ι V, A.Bare → B.Bare → A.table = B.table → Δ A = Δ B) :
    (∀ A B : Declared U ι V, A.table = B.table → Δ A.reduce = Δ B.reduce) ∧
    ((∀ A B : Declared U ι V, A.table = B.table → Δ A = Δ B) →
      ∀ A : Declared U ι V, Δ A.reduce = Δ A) :=
  ⟨fun A B h => names _ _ A.reduce_bare B.reduce_bare
      (A.reduce_table.trans (h.trans B.reduce_table.symm)),
   fun st A => st _ _ A.reduce_table⟩

end WhichStep.Structural
