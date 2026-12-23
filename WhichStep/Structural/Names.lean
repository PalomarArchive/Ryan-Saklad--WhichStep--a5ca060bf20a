module

public import WhichStep.Structural.FinalVerdicts

/-! # Rules that look at names

A model has a set of variables, and every variable has a name. A definition of blame may look
at the names. For instance, it may never blame a variable called `rain`. In this file the
variables of all models have names in one type `κ`, a rule may use the names in any way, and a
refinement keeps the name of every old variable. The results on stable rules hold for these
rules as well.

* A stable and plain rule is the but-for test (`NamedRule.unique`).
* If a rule spares bystanders and blames a single variable that the but-for test does not
  blame, then its verdict changes when all variables but this one and the outcome are
  substituted out (`NamedRule.verdict_flips`). So a stable rule that spares bystanders goes no
  further than the but-for test (`NamedRule.no_blame`), and it blames neither switch of the lamp
  (`NamedRule.trilemma`). Any two of these three requirements can be met (`NamedRule.tight`).
* No stable rule is close to one of the three versions of the Halpern-Pearl definition
  (`NamedRule.stable_below`, `NamedRule.stable_above`).

Every rule in the sense of `Rule` gives a rule of this kind (`Rule.withNames`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Rules and refinements with names -/

section

variable {U κ β : Type}

/-- A **rule that may look at names**. The variables of a model are the names in `S`, and the
variable `k` has values in `W k`. In every model and context, the rule gives a verdict on every
group of variables and every outcome variable. -/
abbrev NamedRule (U κ β : Type) :=
  (S : κ → Prop) → (W : {k // S k} → Type) → Model U {k // S k} W → U →
    ({k // S k} → Prop) → {k // S k} → β

/-- A variable of a model, seen as a variable of a model with more variables. It keeps its
name. -/
def keep {S S' : κ → Prop} (sub : ∀ k, S k → S' k) (k : {k // S k}) : {k // S' k} :=
  ⟨k.val, sub _ k.property⟩

/-- Different variables have different names. -/
theorem keep_inj {S S' : κ → Prop} (sub : ∀ k, S k → S' k) :
    ∀ i j, keep sub i = keep sub j → i = j :=
  fun _ _ h => Subtype.ext (Subtype.mk.inj h)

/-- A rule is **stable** when adding variables never changes a verdict. The model `N` contains
the variables of `M`, under the same names, and refines `M`. Then both models get the same
verdict on every group and every outcome outside the group that `M` contains. -/
def NamedRule.Stable (Δ : NamedRule U κ β) : Prop :=
  ∀ (S S' : κ → Prop) (sub : ∀ k, S k → S' k) (W : {k // S' k} → Type)
    (N : Model U {k // S' k} W) (M : Model U {k // S k} (fun k => W (keep sub k))),
    Refines (keep sub) N M → ∀ (u : U) (C : {k // S k} → Prop) (y : {k // S k}), ¬ C y →
      Δ S' W N u (fun k => ∃ i, C i ∧ keep sub i = k) (keep sub y) = Δ S _ M u C y

/-- The rule gives bystanders the verdict `zero`. -/
def NamedRule.SparesBystanders (zero : β) (Δ : NamedRule U κ β) : Prop :=
  ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : Model U {k // S k} W) (u : U)
    (x y : {k // S k}), x ≠ y → Bystander N u x y → Δ S W N u (fun k => k = x) y = zero

/-- The rule is **plain**: it gives the obvious answer when the model contains nothing except
the group and the outcome. -/
def NamedRule.Plain (Δ : NamedRule U κ Prop) : Prop :=
  ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : Model U {k // S k} W) (u : U)
    (C : {k // S k} → Prop) (y : {k // S k}), ¬ C y → (∀ k, C k ∨ k = y) →
      (Δ S W N u C y ↔ CanChange N u C y)

/-- A rule in the sense of `Rule` gives a verdict on every model with names. -/
def Rule.withNames (Δ : Rule U β) : NamedRule U κ β :=
  fun S W N u C y => Δ {k // S k} W N u C y

/-- A stable rule is also stable as a rule with names. -/
theorem Stable.withNames {Δ : Rule U β} (st : Stable Δ) :
    NamedRule.Stable (κ := κ) Δ.withNames :=
  fun _ _ sub W N M ref u C y _ => st _ _ W (keep sub) (keep_inj sub) N M ref u C y

/-- A rule that spares bystanders also does so as a rule with names. -/
theorem SparesBystanders.withNames {zero : β} {Δ : Rule U β} (sp : SparesBystanders zero Δ) :
    NamedRule.SparesBystanders (κ := κ) zero Δ.withNames :=
  fun _ W N u x y ne hb => sp _ W N u x y ne hb

end

/-! ## Only but-for is stable -/

section

variable {U κ β : Type} {S : κ → Prop} {W : {k // S k} → Type}

/-- **Uniqueness.** A stable and plain rule is the but-for test for groups, in every model. The
rule may look at names. -/
theorem NamedRule.unique (Δ : NamedRule U κ Prop) (st : Δ.Stable) (pl : Δ.Plain)
    (N : Model U {k // S k} W) (u : U) (C : {k // S k} → Prop) (y : {k // S k}) (hy : ¬ C y) :
    Δ S W N u C y ↔ CanChange N u C y := by
  -- the names of the group and the outcome
  let S₁ : κ → Prop := fun k => ∃ h : S k, C ⟨k, h⟩ ∨ (⟨k, h⟩ : {k // S k}) = y
  have sub : ∀ k, S₁ k → S k := fun _ ⟨h, _⟩ => h
  let C' : {k // S₁ k} → Prop := fun i => C (keep sub i)
  let y' : {k // S₁ k} := ⟨y.val, y.property, .inr rfl⟩
  have image : (fun k => ∃ i, C' i ∧ keep sub i = k) = C := by
    funext k
    exact propext ⟨fun ⟨i, h, q⟩ => q ▸ h, fun h => ⟨⟨k.val, k.property, .inl h⟩, h, rfl⟩⟩
  have ref := N.refines_project (keep_inj sub)
  have one := st S₁ S sub W N _ ref u C' y' hy
  have two := canChange_stable (U := U) _ _ W (keep sub) (keep_inj sub) N _ ref u C' y'
  rw [image] at one two
  have small := pl S₁ _ (N.project (keep sub)) u C' y' hy (fun ⟨_, _, h⟩ =>
    h.imp (fun c => c) (fun q => Subtype.ext (congrArg (fun z : {k // S k} => z.val) q)))
  exact (iff_of_eq one).trans (small.trans (iff_of_eq two).symm)

/-! ## Single variables, and scores instead of verdicts -/

/-- In a model with only the variables `x` and `y`, the variable `x` is a **bystander** for `y`
if it could not have changed `y` on its own. -/
theorem bystander_of_two {ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {x y : ι}
    (ne : x ≠ y) (two : ∀ k, k = x ∨ k = y) (cannot : ¬ CanChange M u (fun k => k = x) y) :
    Bystander M u x y := by
  have fixed : ∀ d : Act V, d y = none → M.solve u d y = M.actual u y := fun d hd =>
    Classical.byContradiction fun h => cannot
      ⟨d, fun k hk => by rw [(two k).resolve_left hk, hd], h⟩
  intro d d' same
  have hy := same y (Ne.symm ne)
  cases hd : d y with
  | some v => rw [Model.solve_set _ hd, Model.solve_set _ (hy ▸ hd)]
  | none => rw [fixed d hd, fixed d' (hy ▸ hd)]

/-- The names of `x` and `y`. -/
def pairNames (x y : {k // S k}) : κ → Prop := fun k => k = x.val ∨ k = y.val

/-- The model contains `x` and `y`. -/
theorem pairNames_sub (x y : {k // S k}) : ∀ k, pairNames x y k → S k := by
  rintro k (rfl | rfl)
  · exact x.property
  · exact y.property

/-- If `x` could not have changed `y` on its own, then `x` is a bystander for `y` in the
projection to `x` and `y`. -/
theorem pairNames_bystander (N : Model U {k // S k} W) (u : U) {x y : {k // S k}} (ne : x ≠ y)
    (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Bystander (N.project (keep (pairNames_sub x y))) u ⟨x.val, .inl rfl⟩ ⟨y.val, .inr rfl⟩ := by
  have two := canChange_stable (U := U) _ _ W (keep (pairNames_sub x y)) (keep_inj _) N _
    (N.refines_project (keep_inj _)) u (fun k => k = ⟨x.val, .inl rfl⟩) ⟨y.val, .inr rfl⟩
  rw [image_single] at two
  exact bystander_of_two (fun q => ne (Subtype.ext (Subtype.mk.inj q)))
    (fun k => k.property.imp Subtype.ext Subtype.ext) (fun h => cannot ((iff_of_eq two).mpr h))

/-- **No blame without but-for.** Let a rule spare bystanders, and let `x` alone not have been
able to change `y` in the model `N`. Then the rule gives `x` the verdict `zero` in the projection
of `N` to `x` and `y`. So if it gives `x` another verdict in `N`, it is not stable. -/
theorem NamedRule.verdict_flips {zero : β} (Δ : NamedRule U κ β)
    (sp : Δ.SparesBystanders zero) (N : Model U {k // S k} W) (u : U) {x y : {k // S k}}
    (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Δ (pairNames x y) _ (N.project (keep (pairNames_sub x y))) u
        (fun k => k = ⟨x.val, .inl rfl⟩) ⟨y.val, .inr rfl⟩ = zero ∧
      (Δ S W N u (fun k => k = x) y ≠ zero → ¬ Δ.Stable) := by
  have ne' : (⟨x.val, .inl rfl⟩ : {k // pairNames x y k}) ≠ ⟨y.val, .inr rfl⟩ :=
    fun q => ne (Subtype.ext (Subtype.mk.inj q))
  have z := sp _ _ _ u _ _ ne' (pairNames_bystander N u ne cannot)
  refine ⟨z, fun blamed st => blamed ?_⟩
  have one := st _ S (pairNames_sub x y) W N _ (N.refines_project (keep_inj _)) u
    (fun k => k = ⟨x.val, .inl rfl⟩) ⟨y.val, .inr rfl⟩ (fun q => ne' q.symm)
  rw [image_single] at one
  exact one.trans z

/-- A stable rule that spares bystanders gives the verdict `zero` to every variable that could
not have changed the outcome on its own. -/
theorem NamedRule.no_blame {zero : β} (Δ : NamedRule U κ β) (st : Δ.Stable)
    (sp : Δ.SparesBystanders zero) (N : Model U {k // S k} W) (u : U) {x y : {k // S k}}
    (ne : x ≠ y) (cannot : ¬ CanChange N u (fun k => k = x) y) :
    Δ S W N u (fun k => k = x) y = zero :=
  Classical.byContradiction fun h => (Δ.verdict_flips sp N u ne cannot).2 h st

end

/-! ## Three requirements -/

section

variable {U κ β : Type} {S : κ → Prop}

/-- **Three requirements.** Let `N` be the lamp with two switches, both on, or a refinement of
it. The variables have any names. No rule is stable, spares bystanders and blames at least one
switch for the lit lamp. This covers truth values and scores alike. -/
theorem NamedRule.trilemma {f : Lamp → {k // S k}} (inj : ∀ i j, f i = f j → i = j)
    {N : Model U {k // S k} (fun _ => Bool)} (ref : Refines f N lamp) (zero : β) (u : U) :
    ¬ ∃ Δ : NamedRule U κ β, Δ.Stable ∧ Δ.SparesBystanders zero ∧
      ∃ s : Lamp, s ≠ .lit ∧ Δ S _ N u (fun k => k = f s) (f .lit) ≠ zero := by
  rintro ⟨Δ, st, sp, s, hs, h⟩
  refine h (Δ.no_blame st sp N u (fun q => hs (inj _ _ q)) fun c =>
    lamp_overdetermined u s hs ?_)
  have two := canChange_stable (U := U) _ _ _ f inj N _ ref u (fun k => k = s) .lit
  rw [image_single] at two
  exact (iff_of_eq two).mp c

/-- **Any two of the three requirements can be met**, whatever the names of the variables of the
lamp are. The but-for test is stable and spares bystanders. The rule that blames the members of
causes in the modified version spares bystanders and blames a switch. The rule that blames
everything is stable and blames a switch. -/
theorem NamedRule.tight {f : Lamp → {k // S k}} {N : Model U {k // S k} (fun _ => Bool)}
    (names : NewNames f N lamp) (u : U) :
    (∃ Δ : NamedRule U κ Prop, Δ.Stable ∧ Δ.SparesBystanders False) ∧
    (∃ Δ : NamedRule U κ Prop, Δ.SparesBystanders False ∧
      Δ S _ N u (fun k => k = f .a) (f .lit)) ∧
    ∃ Δ : NamedRule U κ Prop, Δ.Stable ∧ Δ S _ N u (fun k => k = f .a) (f .lit) := by
  obtain ⟨⟨_, sp⟩, ⟨sp', C, hy, cause, member⟩, _⟩ := Structural.tight u
  refine ⟨⟨Rule.withNames fun _ _ N u C y => CanChange N u C y, canChange_stable.withNames,
      sp.withNames⟩, ⟨Rule.withNames (PartOfCause U), sp'.withNames, ?_⟩,
    ⟨fun _ _ _ _ _ _ => True, fun _ _ _ _ _ _ _ _ _ _ _ => rfl, trivial⟩⟩
  have c := (names.cause .modified u (fun k => ∃ i, C i ∧ f i = k) .lit).mpr (by
    rw [names.group]
    exact (modified_cause_iff _ u C .lit).mpr ⟨hy, cause⟩)
  obtain ⟨hy', cause'⟩ := (modified_cause_iff _ u _ _).mp c
  exact ⟨_, hy', cause', fun k hk => ⟨.a, member _ rfl, hk.symm⟩⟩

end

/-! ## Giving names to the variables of a model -/

section

variable {U ι κ β : Type}

/-- **New names exist.** The variables of a model can be given any names, as long as different
variables get different names. -/
theorem exists_newNames {W : κ → Type} {f : ι → κ} (inj : ∀ i j, f i = f j → i = j)
    (onto : ∀ k, ∃ i, f i = k) (M : Model U ι (fun i => W (f i))) :
    ∃ N : Model U κ W, NewNames f N M := by
  let g : κ → ι := fun k => (onto k).choose
  have hg : ∀ k, f (g k) = k := fun k => (onto k).choose_spec
  have gf : ∀ i, g (f i) = i := fun i => inj _ _ (hg _)
  let N : Model U κ W :=
    { rank := fun k => M.rank (g k)
      eqn := fun u k a => hg k ▸ M.eqn u (g k) (fun j hj => a (f j) (by
        show M.rank (g (f j)) < M.rank (g k)
        rw [gf]
        exact hj)) }
  refine ⟨N, inj, onto, fun i => ?_, fun u i s => ?_⟩
  · show M.rank i = M.rank (g (f i))
    rw [gf]
  · have gen : ∀ (i' : ι) (q : f i' = f i),
        M.eqn u i (fun j _ => s (f j)) = q ▸ M.eqn u i' (fun j _ => s (f j)) := by
      intro i' q
      have := inj _ _ q
      subst this
      rfl
    exact gen _ (hg (f i))

/-- The types of the values can be carried over to the new names. -/
theorem values_along {f : ι → κ} (inj : ∀ i j, f i = f j → i = j) (V : ι → Type) :
    ∃ W : κ → Type, (fun i => W (f i)) = V := by
  refine ⟨fun k => if h : ∃ i, f i = k then V h.choose else Unit, funext fun i => ?_⟩
  have h : ∃ j, f j = f i := ⟨i, rfl⟩
  exact (dite_eq_left h).trans (congrArg V (inj _ _ h.choose_spec))

/-- A verdict does not change if the types of the values are written in another way. -/
theorem Rule.cast (Δ : Rule U β) {V V' : ι → Type} (h : V = V') (M : Model U ι V') (u : U)
    (C : ι → Prop) (y : ι) : Δ ι V (h ▸ M) u C y = Δ ι V' M u C y := by
  subst h
  rfl

/-- The same for a rule that may look at names. -/
theorem NamedRule.cast (Δ : NamedRule U κ β) {S : κ → Prop} {W W' : {k // S k} → Type}
    (h : W = W') (N : Model U {k // S k} W') (u : U) (C : {k // S k} → Prop) (y : {k // S k}) :
    Δ S W (h ▸ N) u C y = Δ S W' N u C y := by
  subst h
  rfl

end

/-! ## Nothing stable nearby -/

section

variable {U κ β : Type} {S : κ → Prop} {W : {k // S k} → Type}

/-- **Nothing stable nearby, part (a).** Take one of the three versions and a stable rule, and
look at verdicts on single variables before the outcome. If the rule blames a variable only when
the variable belongs to a cause in this version, then it blames a variable only when the but-for
test does. -/
theorem NamedRule.stable_below (v : Version) (Δ : NamedRule U κ Prop) (st : Δ.Stable)
    (only : ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : Model U {k // S k} W) (u : U)
      (x y : {k // S k}), N.rank x < N.rank y → Δ S W N u (fun k => k = x) y →
        v.Blames N u x y)
    (N : Model U {k // S k} W) (u : U) {x y : {k // S k}} (before : N.rank x < N.rank y)
    (h : Δ S W N u (fun k => k = x) y) : CanChange N u (fun k => k = x) y := by
  refine Classical.byContradiction fun cannot => ?_
  have ne : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ before)
  have one := st _ S (pairNames_sub x y) W N _ (N.refines_project (keep_inj _)) u
    (fun k => k = ⟨x.val, .inl rfl⟩) ⟨y.val, .inr rfl⟩
    (fun q => ne (Subtype.ext (Subtype.mk.inj q).symm))
  rw [image_single] at one
  exact Version.spares (pairNames_bystander N u ne cannot)
    (only _ _ (N.project _) u _ _ before ((iff_of_eq one).mp h))

/-- **Nothing stable nearby, part (b).** Take one of the three versions and a stable rule, and
look at verdicts on single variables before the outcome. If the rule blames every variable that
is a cause on its own in this version, then it blames every variable before the outcome. Both
variables need at least two values. The name `n` is one that the model does not use. -/
theorem NamedRule.stable_above (v : Version) (Δ : NamedRule U κ Prop) (st : Δ.Stable)
    (all : ∀ (S : κ → Prop) (W : {k // S k} → Type) (N : Model U {k // S k} W) (u : U)
      (x y : {k // S k}), N.rank x < N.rank y → v.Cause N u (fun k => k = x) y →
        Δ S W N u (fun k => k = x) y)
    (N : Model U {k // S k} W) {n : κ} (unused : ¬ S n) (u : U) {x y : {k // S k}}
    (before : N.rank x < N.rank y) (hx : ∀ a : W x, ∃ b, b ≠ a) (hy : ∀ a : W y, ∃ b, b ≠ a) :
    Δ S W N u (fun k => k = x) y := by
  obtain ⟨N', ref, h⟩ := one_variable_blames N before hx hy
  -- the added variable is called `n`
  let S₁ : κ → Prop := fun k => S k ∨ k = n
  have sub : ∀ k, S k → S₁ k := fun _ h => .inl h
  let f : {k // S k} ⊕ Unit → {k // S₁ k} := Sum.elim (keep sub) (fun _ => ⟨n, .inr rfl⟩)
  have inj : ∀ i j, f i = f j → i = j := by
    rintro (i | i) (j | j) q
    · exact congrArg Sum.inl (keep_inj sub _ _ q)
    · have q : i.val = n := congrArg Subtype.val q
      exact absurd (q ▸ i.property) unused
    · have q : n = j.val := congrArg Subtype.val q
      exact absurd (q ▸ j.property) unused
    · rfl
  have onto : ∀ k, ∃ i, f i = k := by
    rintro ⟨k, h | rfl⟩
    · exact ⟨.inl ⟨k, h⟩, rfl⟩
    · exact ⟨.inr (), rfl⟩
  obtain ⟨W₁, hW⟩ := values_along inj (Sum.elim W (fun _ : Unit => Bool))
  obtain ⟨N₁, names⟩ := exists_newNames inj onto (hW ▸ N')
  have hW' : (fun k => W₁ (keep sub k)) = W :=
    congrArg (fun (F : {k // S k} ⊕ Unit → Type) k => F (.inl k)) hW
  have ref₁ : Refines (keep sub) N₁ (hW' ▸ N) :=
    Refines.trans_cast inj hW rfl hW' names.refines ref
  have c : v.Cause N₁ u (fun k => k = keep sub x) (keep sub y) :=
    (iff_of_eq (((v.ignoresNames).verdict names u (.inl x) (.inl y)).trans
      (Rule.cast (fun _ _ N u C y => v.Cause N u C y) hW N' u _ _))).mpr (h v u)
  obtain ⟨k, hk, l, _⟩ := Version.member c.2.1 c.1
  have one := st S S₁ sub W₁ N₁ _ ref₁ u (fun k => k = x) y
    (fun q => Nat.lt_irrefl _ (q ▸ before))
  rw [image_single, Δ.cast hW' N] at one
  exact (iff_of_eq one).mp (all _ _ N₁ u _ _ (hk ▸ l) c)

end

end WhichStep.Structural
