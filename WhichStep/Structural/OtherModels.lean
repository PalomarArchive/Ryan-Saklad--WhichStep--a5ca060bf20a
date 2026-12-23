module

public import WhichStep.Structural.Names

/-! # Other classes of models

Three theorems about rules do not need recursive models. They hold for every class of models with
these properties: every intervention has a result, a variable that is set has the value to which it
is set, and every model has a projection to every set of its variables, which responds in the same
way to interventions on these variables. A `ModelClass` is such a class. The rules may look at the
names of the variables, as in `Names.lean`.

* `ModelClass.no_blame`: a stable rule that spares bystanders blames a single variable only if the
  but-for test does.
* `ModelClass.unique`: a stable and plain rule is the but-for test.
* `ModelClass.stable_iff_table`: undeclared variables make no difference for a rule exactly if the
  verdict depends only on the table of the declared variables.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-- A **class of models** with the contexts `U`. It has a type of models for every set of
variables. -/
structure ModelClass (U : Type) where
  /-- The models with the variables `κ`. The variable `k` has values in `W k`. -/
  Mod : (κ : Type) → (κ → Type) → Type
  /-- The values of all variables in a context after an intervention. -/
  solve : ∀ {κ : Type} {W : κ → Type}, Mod κ W → U → Act W → (k : κ) → W k
  /-- A variable that is set has the value to which it is set. -/
  solve_set : ∀ {κ : Type} {W : κ → Type} (N : Mod κ W) (u : U) (d : Act W) (k : κ) (v : W k),
    d k = some v → solve N u d k = v
  /-- **Projections exist and preserve interventions.** For every set `ι` of variables of a model
  there is a model with just these variables that responds in the same way to interventions on
  them. -/
  exists_projection : ∀ {ι κ : Type} {W : κ → Type} (e : ι → κ), (∀ i j, e i = e j → i = j) →
    ∀ N : Mod κ W, ∃ M : Mod ι (fun i => W (e i)),
      ∀ (u : U) (d : Act fun i => W (e i)) (D : Act W), Lifts e d D →
        ∀ i, solve N u D (e i) = solve M u d i

namespace ModelClass

/-! ## The notions -/

section

variable {U : Type} (F : ModelClass U) {ι κ : Type} {W : κ → Type}

/-- The values of the variables if nobody intervenes. -/
def actual (N : F.Mod κ W) (u : U) : (k : κ) → W k := F.solve N u fun _ => none

/-- `N` **refines** `M` along `e`: every intervention on the variables of `M` has the same effect
on them in both models. -/
def Refines (e : ι → κ) (N : F.Mod κ W) (M : F.Mod ι fun i => W (e i)) : Prop :=
  ∀ (u : U) (d : Act fun i => W (e i)) (D : Act W), Lifts e d D →
    ∀ i, F.solve N u D (e i) = F.solve M u d i

/-- The **but-for test**: some intervention on members of `C` alone changes `y`. -/
def CanChange (N : F.Mod κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  ∃ d : Act W, (∀ k, ¬ C k → d k = none) ∧ F.solve N u d y ≠ F.actual N u y

/-- `x` is a **bystander** for `y`: whatever else is done, what is done to `x` makes no
difference for `y`. -/
def Bystander (N : F.Mod κ W) (u : U) (x y : κ) : Prop :=
  ∀ d d' : Act W, (∀ k, k ≠ x → d k = d' k) → F.solve N u d y = F.solve N u d' y

/-- A **rule** for the models of the class. It may look at the names of the variables. The
variables of a model are the names in `S`, and the variable `k` has values in `W k`. In every model
and context, the rule gives a verdict on every group of variables and every outcome variable. -/
abbrev Rule (κ β : Type) :=
  (S : κ → Prop) → (W : {k // S k} → Type) → F.Mod {k // S k} W → U →
    ({k // S k} → Prop) → {k // S k} → β

end

section

variable {U : Type} {F : ModelClass U} {ι κ β : Type}

/-- A rule is **stable** if a model and its refinements have the same verdicts on the groups and
outcomes of the model. A refinement keeps the names of the old variables. -/
def Rule.Stable (Δ : F.Rule κ β) : Prop :=
  ∀ (S S' : κ → Prop) (sub : ∀ k, S k → S' k) (W : {k // S' k} → Type) (N : F.Mod {k // S' k} W)
    (M : F.Mod {k // S k} fun k => W (keep sub k)), F.Refines (keep sub) N M →
    ∀ (u : U) (C : {k // S k} → Prop) (y : {k // S k}), ¬ C y →
      Δ S' W N u (fun k => ∃ i, C i ∧ keep sub i = k) (keep sub y) = Δ S _ M u C y

/-- A rule **spares bystanders** if it gives them the verdict `zero`. -/
def Rule.SparesBystanders (zero : β) (Δ : F.Rule κ β) : Prop :=
  ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : F.Mod {k // S k} W) (u : U) (x y : {k // S k}),
    x ≠ y → F.Bystander N u x y → Δ S W N u (fun k => k = x) y = zero

/-- A rule is **plain** if it is the but-for test in every model that contains only the group and
the outcome. -/
def Rule.Plain (Δ : F.Rule κ Prop) : Prop :=
  ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : F.Mod {k // S k} W) (u : U)
    (C : {k // S k} → Prop) (y : {k // S k}), ¬ C y → (∀ k, C k ∨ k = y) →
      (Δ S W N u C y ↔ F.CanChange N u C y)

/-! ## No blame without but-for, and uniqueness -/

/-- A model and its refinements agree about the but-for test. -/
theorem canChange_refines {W : κ → Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {N : F.Mod κ W} {M : F.Mod ι fun i => W (e i)} (ref : F.Refines e N M) (u : U) (C : ι → Prop)
    (y : ι) : F.CanChange N u (fun k => ∃ i, C i ∧ e i = k) (e y) ↔ F.CanChange M u C y := by
  have act : F.actual N u (e y) = F.actual M u y :=
    ref u _ _ ⟨fun _ => rfl, fun _ _ => rfl⟩ y
  constructor
  · rintro ⟨D, off, change⟩
    refine ⟨fun i => D (e i), fun i hi => off _ fun ⟨j, hj, q⟩ => hi (inj _ _ q ▸ hj), ?_⟩
    rw [← ref u _ D ⟨fun _ => rfl, fun k h => off k fun ⟨i, _, q⟩ => h i q⟩ y, ← act]
    exact change
  · rintro ⟨d, off, change⟩
    refine ⟨push e d, fun k hk => ?_, ?_⟩
    · by_cases t : ∃ i, e i = k
      · obtain ⟨i, rfl⟩ := t
        rw [push_old inj]
        exact off i fun hi => hk ⟨i, hi, rfl⟩
      · exact push_new d fun i q => t ⟨i, q⟩
    · rw [ref u d _ (push_lifts inj d) y, act]
      exact change

/-- In a model with only the variables `x` and `y`, the variable `x` is a bystander for `y` if it
could not have changed `y` alone. -/
theorem bystander_of_two {W : κ → Type} {N : F.Mod κ W} {u : U} {x y : κ} (ne : x ≠ y)
    (only : ∀ k, k = x ∨ k = y) (cannot : ¬ F.CanChange N u (fun k => k = x) y) :
    F.Bystander N u x y := by
  have fixed : ∀ d : Act W, d y = none → F.solve N u d y = F.actual N u y := fun d hd =>
    Classical.byContradiction fun h => cannot
      ⟨d, fun k hk => by rw [(only k).resolve_left hk, hd], h⟩
  intro d d' same
  have own := same y ne.symm
  cases h : d' y with
  | some v => rw [F.solve_set N u d _ v (own.trans h), F.solve_set N u d' _ v h]
  | none => rw [fixed d (own.trans h), fixed d' h]

variable {S : κ → Prop} {W : {k // S k} → Type}

/-- **What survives is but-for.** In every class of models, a stable and plain rule is the but-for
test. -/
theorem unique (Δ : F.Rule κ Prop) (st : Δ.Stable) (pl : Δ.Plain) (N : F.Mod {k // S k} W) (u : U)
    (C : {k // S k} → Prop) (y : {k // S k}) (hy : ¬ C y) :
    Δ S W N u C y ↔ F.CanChange N u C y := by
  -- the names of the group and the outcome
  let S₁ : κ → Prop := fun k => ∃ h : S k, C ⟨k, h⟩ ∨ (⟨k, h⟩ : {k // S k}) = y
  have sub : ∀ k, S₁ k → S k := fun _ ⟨h, _⟩ => h
  let C' : {k // S₁ k} → Prop := fun i => C (keep sub i)
  let y' : {k // S₁ k} := ⟨y.val, y.property, .inr rfl⟩
  have image : (fun k => ∃ i, C' i ∧ keep sub i = k) = C := by
    funext k
    exact propext ⟨fun ⟨i, h, q⟩ => q ▸ h, fun h => ⟨⟨k.val, k.property, .inl h⟩, h, rfl⟩⟩
  obtain ⟨M, ref⟩ := F.exists_projection (keep sub) (keep_inj sub) N
  have one := st S₁ S sub W N M ref u C' y' hy
  have two := canChange_refines (keep_inj sub) (M := M) ref u C' y'
  rw [image] at one two
  have small := pl S₁ _ M u C' y' hy (fun ⟨_, _, h⟩ =>
    h.imp (fun c => c) (fun q => Subtype.ext (congrArg (fun z : {k // S k} => z.val) q)))
  exact (iff_of_eq one).trans (small.trans two.symm)

/-- **The verdict goes from no to yes.** Suppose that `x` alone could not have changed `y` in `N`.
Then a rule that spares bystanders gives `x` the verdict `zero` in every projection of `N` to `x`
and `y`. -/
theorem verdict_flips {zero : β} (Δ : F.Rule κ β) (sp : Δ.SparesBystanders zero)
    (N : F.Mod {k // S k} W) (u : U) {x y : {k // S k}} (ne : x ≠ y)
    (cannot : ¬ F.CanChange N u (fun k => k = x) y)
    (M : F.Mod {k // pairNames x y k} fun k => W (keep (pairNames_sub x y) k))
    (ref : F.Refines (keep (pairNames_sub x y)) N M) :
    Δ (pairNames x y) _ M u (fun k => k = ⟨x.val, .inl rfl⟩) ⟨y.val, .inr rfl⟩ = zero := by
  have two := canChange_refines (keep_inj _) ref u (fun k => k = ⟨x.val, .inl rfl⟩)
    ⟨y.val, .inr rfl⟩
  rw [image_single] at two
  have ne' : (⟨x.val, .inl rfl⟩ : {k // pairNames x y k}) ≠ ⟨y.val, .inr rfl⟩ :=
    fun q => ne (Subtype.ext (Subtype.mk.inj q))
  exact sp _ _ _ u _ _ ne' (bystander_of_two ne'
    (fun k => k.property.imp Subtype.ext Subtype.ext) fun h => cannot (two.mpr h))

/-- **No blame without but-for.** In every class of models, a stable rule that spares bystanders
gives `zero` to every variable that could not have changed the outcome alone. -/
theorem no_blame {zero : β} (Δ : F.Rule κ β) (st : Δ.Stable) (sp : Δ.SparesBystanders zero)
    (N : F.Mod {k // S k} W) (u : U) {x y : {k // S k}} (ne : x ≠ y)
    (cannot : ¬ F.CanChange N u (fun k => k = x) y) : Δ S W N u (fun k => k = x) y = zero := by
  obtain ⟨M, ref⟩ := F.exists_projection (keep (pairNames_sub x y)) (keep_inj _) N
  have one := st _ S (pairNames_sub x y) W N M ref u (fun k => k = ⟨x.val, .inl rfl⟩)
    ⟨y.val, .inr rfl⟩ fun q => ne (Subtype.ext (Subtype.mk.inj q).symm)
  rw [image_single] at one
  exact one.trans (verdict_flips Δ sp N u ne cannot M ref)

end

/-! ## Tables -/

section

variable {U : Type} {F : ModelClass U} {ι κ β : Type}

/-- A model that contains the declared variables `ι`, and any others `ν`. -/
structure Containing (F : ModelClass U) (ι : Type) (V : ι → Type) where
  ν : Type
  V' : ν → Type
  model : F.Mod (ι ⊕ ν) (Sum.elim V V')

variable {V : ι → Type}

/-- The model has no undeclared variables. -/
def Containing.Bare (A : F.Containing ι V) : Prop := A.ν → False

/-- The **table** lists what interventions on declared variables do to declared variables. -/
noncomputable def Containing.table (A : F.Containing ι V) : U → Act V → (i : ι) → V i :=
  fun u d i => F.solve A.model u (push (W := Sum.elim V A.V') Sum.inl d) (.inl i)

/-- What a model does stays the same if the types of the values are written in another way. -/
theorem solve_cast {W W' : κ → Type} (h : W = W') (N : F.Mod κ W) (u : U) {d : Act W}
    {d' : Act W'} (same : ∀ k, HEq (d k) (d' k)) (k : κ) :
    HEq (F.solve (cast (congrArg (F.Mod κ) h) N) u d' k) (F.solve N u d k) := by
  subst h
  rw [show d = d' from funext fun k => eq_of_heq (same k)]
  exact HEq.rfl

/-- The undeclared variables can be substituted out without any change of the table. -/
theorem exists_bare (A : F.Containing ι V) :
    ∃ B : F.Containing ι V, B.Bare ∧ A.table = B.table := by
  let e : ι ⊕ Empty → ι ⊕ A.ν := fun | .inl i => .inl i | .inr n => n.elim
  have inj : ∀ i j, e i = e j → i = j := by
    rintro (i | n) (j | m) q
    · rw [Sum.inl.inj q]
    · exact m.elim
    · exact n.elim
    · exact n.elim
  have h : (fun k => Sum.elim V A.V' (e k)) = Sum.elim V Empty.elim := by
    funext k
    cases k with
    | inl i => rfl
    | inr n => exact n.elim
  have one := fun d : Act V => push_old (W := Sum.elim V A.V') (e := Sum.inl)
    (fun _ _ => Sum.inl.inj) d
  have two := fun d : Act V => push_old (W := Sum.elim V Empty.elim) (e := Sum.inl)
    (fun _ _ => Sum.inl.inj) d
  obtain ⟨M, ref⟩ := F.exists_projection e inj A.model
  refine ⟨⟨Empty, Empty.elim, cast (congrArg (F.Mod _) h) M⟩, fun n => n.elim, ?_⟩
  funext u d i
  let D : Act (Sum.elim V A.V') := push Sum.inl d
  refine (ref u (fun k => D (e k)) D ⟨fun _ => rfl, fun k hk => ?_⟩ (.inl i)).trans
    (eq_of_heq (solve_cast h M u (fun k => ?_) (.inl i))).symm
  · cases k with
    | inl i => exact absurd rfl (hk (.inl i))
    | inr n =>
      exact push_new (W := Sum.elim V A.V') (e := Sum.inl) (k := .inr n) d fun _ => nofun
  · cases k with
    | inl i => exact heq_of_eq ((one d i).trans (two d i).symm)
    | inr n => exact n.elim

/-- **Tables.** Take any class of models and a rule for the models that contain the declared
variables. Its verdicts never change when the undeclared variables are substituted out if and only
if they depend only on the table. The type `β` can be a type of functions. So `Δ A` can stand for
all verdicts of a rule in the model `A`. -/
theorem stable_iff_table (Δ : F.Containing ι V → β) :
    (∀ A B : F.Containing ι V, B.Bare → A.table = B.table → Δ A = Δ B) ↔
      ∀ A B : F.Containing ι V, A.table = B.table → Δ A = Δ B := by
  refine ⟨fun st A B h => ?_, fun table A B _ h => table A B h⟩
  obtain ⟨R, bare, hR⟩ := exists_bare A
  exact (st A R bare hR).trans (st B R bare (h.symm.trans hR)).symm

end

end ModelClass

end WhichStep.Structural
