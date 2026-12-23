module

public import WhichStep.Structural.OneRange

/-! # The exact range of the updated version, with groups

In the updated version a cause can have several members. This file says which families of
groups can be the causes. For every context `u` and every variable `y`, choose a family
`𝒜 u y` of nonempty groups of variables before `y`, none inside another (`CauseChoice`).
Some refinement has, for all `u` and `y` at once, exactly the groups in `𝒜 u y` as those
causes of `y` that contain an old variable, if and only if the following holds
(`updated_range_iff`). Every group of variables before `y` that passes for `y` in the
original model in the modified version has a member `i` such that the group with the only
member `i` is in `𝒜 u y`.

* The condition is necessary if ranks are distinct. Then only finitely many variables are
  before `y`, and a group that passes in the original model contains a cause in the modified
  version in every refinement. By a theorem of Halpern, each member of that cause is a cause
  on its own in the updated version (`updated_member_of_modified_cause`).
* The condition is sufficient (`updated_range`). This needs neither finitely many variables
  nor distinct ranks.

So a group of at least two variables before `y` is a cause of `y` in the updated version in
some refinement exactly if it does not pass for `y` in the original model in the modified
version (`updated_group`).

## The construction in words

Take the construction of `OneRange.lean`, and let `A u y` be the set of variables before `y`
that are not in `𝒜 u y` as groups with one member. Add a *switch* for every group `C` and
every variable `y`. A switch is off if nobody sets it. It can also be on or broken. While
some switch is not off, the old equations are suspended. Each of them then gives the actual
value, unless there is an alarm. The switches have three effects.

* *Alarm.* If the switch for `C` and `y` is on, with `C` in `𝒜 u y`, and some member of `C`
  does not have its actual value, then the equation of `y` gives a nonactual value.
* *Force.* If the switch for `C` and `y` is on, with `C` in `𝒜 u y`, then every member of `C`
  that is not set has a nonactual value.
* If some switch is broken, then every old variable that is not set has a nonactual value.

If only old variables are set, all switches are off. So the new model is a refinement. It
has finitely many variables if the original model does.

*Every group `C` in `𝒜 u y` passes for `y`.* Turn on the switch for `C` and `y`. If the
members of `C` are changed, the alarm changes `y`. If they have their actual values, there is
no alarm, and nothing outside `C` is forced. So `y` has its actual value.

*A group without `y` that contains no group in `𝒜 u y` does not pass for `y`*, unless it
contains a new variable that matters to `y`. Suppose that it has a contingency. In the
updated version, `y` must keep its actual value when only one switch of the contingency is
set. So no switch in the contingency is broken, and none forces `y`. None for `y` and a group
`C` in `𝒜 u y` is on either. Such a switch would force a member of `C` outside the group in
question, and this would raise the alarm. Now regard the settings of the switches as a part
of the context. For each setting, the other variables behave as in the construction of
`OneRange.lean`, applied to the old model or to the one with suspended equations, and the
forced values are a part of the contingency. In that construction the group has no
contingency.

*New variables.* Every switch, and every note that matters to `y`, passes for `y` on its own.
So a cause of `y` that contains one of them has no other member.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Members of a cause in the modified version -/

section

variable {U κ : Type} {W : κ → Type}

/-- **Halpern 2015, Theorem 2.3.** Each member of a cause of `y` in the modified version is a
cause of `y` on its own in the updated version. -/
theorem updated_member_of_modified_cause {N : Model U κ W} {u : U} {C : κ → Prop} {y : κ}
    (h : Version.modified.Cause N u C y) {x : κ} (hx : C x) :
    Version.updated.Cause N u (fun k => k = x) y := by
  obtain ⟨hy, ⟨d, b, hd⟩, least⟩ := h
  have hd : N.solve u d y ≠ N.actual u y := hd
  have xy : x ≠ y := fun q => hy (q ▸ hx)
  have dy : d y = none := by
    rcases b y with c | c | c
    · exact absurd c hy
    · exact c
    · exact absurd (N.solve_set c) hd
  -- the contingency sets what `d` sets, except `x`
  let w : Act W := fun k => if k = x then none else d k
  have wx : w x = none := ite_eq_left rfl
  have wk : ∀ k, k ≠ x → w k = d k := fun k q => ite_eq_right q
  -- if it changed `y` with `x` at its actual value, then the group would pass without `x`
  have safe : ∀ P Z : κ → Prop,
      N.solve u (reset N u (fun k => k = x) w P Z) y = N.actual u y := by
    intro P Z
    refine Classical.byContradiction fun ne => ?_
    refine (least (fun k => C k ∧ k ≠ x) (fun _ t => t.1) ⟨_, fun k => ?_, ne⟩ x hx).2 rfl
    by_cases kx : k = x
    · exact .inr (.inr (reset_group kx))
    · cases hw : w k with
      | none =>
        by_cases hZ : Z k
        · exact .inr (.inr (reset_back kx hw hZ))
        · exact .inr (.inl (reset_free kx hw hZ))
      | some v =>
        by_cases hP : P k
        · have e : reset N u (fun k => k = x) w P Z k = d k :=
            (reset_set (C := fun k => k = x) kx hw hP).trans (hw.symm.trans (wk k kx))
          rw [e]
          exact (b k).imp (fun c => ⟨c, kx⟩) id
        · exact .inr (.inl (reset_unset kx hw hP))
  refine (Version.single xy).mpr ⟨w, ⟨?_, ⟨N.solve u d, ?_⟩, safe _⟩, safe⟩
  · rintro k (rfl | rfl)
    · exact wx
    · exact (wk _ (Ne.symm xy)).trans dy
  · have same : N.solve u (setGroup (fun k => k = x) (N.solve u d) w) y = N.solve u d y := by
      apply N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ y trivial
      intro k _
      by_cases kx : k = x
      · exact .inr (ite_eq_left kx)
      · exact .inl ((ite_eq_right kx).trans (wk k kx))
    rw [same]; exact hd

end

/-! ## The condition is necessary -/

section

variable {U ι κ : Type} {W : κ → Type} {e : ι → κ}

/-- **The condition is necessary.** Let ranks be distinct, and let `C` be a group without `y`
that passes for `y` in the original model in the modified version. Then in every refinement
some member of `C` is a cause of `y` on its own in the updated version. -/
theorem updated_single_blamed (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M)
    (total : ∀ i j, M.rank i = M.rank j → i = j) (u : U) {y : ι} {C : ι → Prop} (hy : ¬ C y)
    (p : Passes M u (Keeps M u y) C) :
    ∃ i, C i ∧ Version.updated.Cause N u (fun k => k = e i) (e y) := by
  obtain ⟨i, hi, _, h, hG⟩ := someone_blamed inj N M ref total .modified u hy p
  exact ⟨i, hi, updated_member_of_modified_cause h hG⟩

/-- Let ranks be distinct, and let `C` be a group that passes for `y` in the original model in
the modified version. If `C` is a cause of `y` in the updated version in some refinement, then
`C` has exactly one member. -/
theorem updated_cause_of_passing (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M)
    (total : ∀ i j, M.rank i = M.rank j → i = j) (u : U) {y : ι} {C : ι → Prop}
    (p : Passes M u (Keeps M u y) C)
    (h : Version.updated.Cause N u (fun k => ∃ i, C i ∧ e i = k) (e y)) :
    ∃ i, C = fun k => k = i := by
  obtain ⟨i, hi, c⟩ := updated_single_blamed inj N M ref total u
    (fun c => h.1 ⟨y, c, rfl⟩) p
  have one := h.alone ⟨i, hi, rfl⟩ c.2.1
  refine ⟨i, funext fun k => propext ⟨fun hk => ?_, fun hk => by rw [hk]; exact hi⟩⟩
  exact inj _ _ ((iff_of_eq (congrFun one (e k))).mp ⟨k, hk, rfl⟩)

end

/-! ## Adding switches to a model with notes -/

/-- The values of a switch. -/
inductive SwitchSetting
  /-- The actual value of every switch. -/
  | off
  /-- The switch does what it is for. -/
  | on
  /-- The switch changes every old variable. -/
  | broken

/-- The added variables: notes, and one switch for every group `C` and every variable `y`. -/
inductive Added (ι : Type)
  | note (n : Extra ι)
  | switch (C : ι → Prop) (y : ι)

/-- The values of the added variables. -/
abbrev AddedVal {ι : Type} (V : ι → Type) : Added ι → Type
  | .note n => ExtraVal V n
  | .switch _ _ => SwitchSetting

/-- A setting for every switch. -/
abbrev Panel (ι : Type) := (ι → Prop) → ι → SwitchSetting

section

variable {U ι : Type} {V : ι → Type}

/-- Take a model with notes whose contexts have a second part, the settings of all switches.
Turn the switches into variables. They are off if nobody sets them. The settings can also
force old variables to have certain values. -/
noncomputable def wired (K : Model (U × Panel ι) (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)))
    (force : U → Panel ι → (i : ι) → Option (V i)) :
    Model U (ι ⊕ Added ι) (Sum.elim V (AddedVal V)) where
  rank
    | .inl i => K.rank (.inl i) + 1
    | .inr (.note n) => K.rank (.inr n) + 1
    | .inr (.switch _ _) => 0
  eqn u k x := match k, x with
    | .inl i, x =>
      (force u (fun C y => x (.inr (.switch C y)) (Nat.succ_pos _)) i).getD
        (K.eqn (u, fun C y => x (.inr (.switch C y)) (Nat.succ_pos _)) (.inl i)
          (fun j l => match j, l with
            | .inl j, l => x (.inl j) (Nat.succ_lt_succ l)
            | .inr n, l => x (.inr (.note n)) (Nat.succ_lt_succ l)))
    | .inr (.note n), x =>
      K.eqn (u, fun C y => x (.inr (.switch C y)) (Nat.succ_pos _)) (.inr n)
        (fun j l => match j, l with
          | .inl j, l => x (.inl j) (Nat.succ_lt_succ l)
          | .inr n, l => x (.inr (.note n)) (Nat.succ_lt_succ l))
    | .inr (.switch _ _), _ => .off

/-- The settings of the switches under the intervention `D`. -/
def panel (D : Act (Sum.elim V (AddedVal V))) : Panel ι :=
  fun C y => (D (.inr (.switch C y))).getD .off

/-- A switch has the setting that the intervention gives it. -/
theorem panel_some {D : Act (Sum.elim V (AddedVal V))} {C : ι → Prop} {y : ι} {s : SwitchSetting}
    (h : D (.inr (.switch C y)) = some s) : panel D C y = s :=
  congrArg (fun o : Option SwitchSetting => o.getD .off) h

/-- A switch that the intervention leaves alone is off. -/
theorem panel_none {D : Act (Sum.elim V (AddedVal V))} {C : ι → Prop} {y : ι}
    (h : D (.inr (.switch C y)) = none) : panel D C y = .off :=
  congrArg (fun o : Option SwitchSetting => o.getD .off) h

/-- A switch that has a setting other than off was set. -/
theorem set_of_panel {D : Act (Sum.elim V (AddedVal V))} {C : ι → Prop} {y : ι} {s : SwitchSetting}
    (h : panel D C y = s) (ne : s ≠ .off) : D (.inr (.switch C y)) = some s := by
  cases hd : D (.inr (.switch C y)) with
  | none => exact absurd (h.symm.trans (panel_none hd)) ne
  | some t => exact congrArg some ((panel_some hd).symm.trans h)

/-- What `D` does to the old variables and to the notes. An old variable that `D` leaves alone
can be forced to have a value. -/
def unwired (f : (i : ι) → Option (V i)) (D : Act (Sum.elim V (AddedVal V))) :
    Act (Sum.elim V (ExtraVal V))
  | .inl i => (D (.inl i)).or (f i)
  | .inr n => D (.inr (.note n))

/-- The old variables and the notes behave as in the model `K`, in the context that the
switches choose. -/
theorem wired_solve (K : Model (U × Panel ι) (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)))
    (force : U → Panel ι → (i : ι) → Option (V i)) (u : U)
    (D : Act (Sum.elim V (AddedVal V))) :
    (∀ i, (wired K force).solve u D (.inl i) =
      K.solve (u, panel D) (unwired (force u (panel D)) D) (.inl i)) ∧
    ∀ n, (wired K force).solve u D (.inr (.note n)) =
      K.solve (u, panel D) (unwired (force u (panel D)) D) (.inr n) := by
  let x : (k : ι ⊕ Extra ι) → Sum.elim V (ExtraVal V) k := fun k => match k with
    | .inl i => (wired K force).solve u D (.inl i)
    | .inr n => (wired K force).solve u D (.inr (.note n))
  have sw : (fun C y => (wired K force).solve u D (.inr (.switch C y))) = panel D := by
    funext C y
    rw [Model.solve]
    rfl
  have key : x = K.solve (u, panel D) (unwired (force u (panel D)) D) := by
    apply K.solve_unique
    intro k
    rw [← sw]
    cases k with
    | inl i =>
      show (wired K force).solve u D (.inl i) = ((D (.inl i)).or _).getD _
      rw [Model.solve]
      cases D (.inl i) with
      | some v => rfl
      | none =>
        show (force u _ i).getD _ = (force u _ i).getD _
        congr 2
        funext j l
        cases j <;> rfl
    | inr n =>
      show (wired K force).solve u D (.inr (.note n)) = (D (.inr (.note n))).getD _
      rw [Model.solve]
      refine congrArg (Option.getD _) (show K.eqn _ _ _ = K.eqn _ _ _ from ?_)
      congr 1
      funext j l
      cases j <;> rfl
  exact ⟨fun i => congrFun key (.inl i), fun n => congrFun key (.inr n)⟩

/-! ## The construction -/

/-- A choice, for every context `u` and every outcome `y`, of which groups are to be causes.
The groups are nonempty, their members are before `y`, and no group is inside another. -/
structure CauseChoice (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) : Prop where
  /-- The members of a group are before the outcome. -/
  before : ∀ u y C, 𝒜 u y C → ∀ i, C i → M.rank i < M.rank y
  /-- The groups are not empty. -/
  nonempty : ∀ u y C, 𝒜 u y C → ∃ i, C i
  /-- No group is inside another one. -/
  apart : ∀ u y C C', 𝒜 u y C → 𝒜 u y C' → (∀ i, C i → C' i) → ∀ i, C' i → C i

/-- The old model, with the settings of the switches as a second part of the context. If all
switches are off, the old equations hold. If not, every variable has its actual value, with
one exception: if, for some group `C` in `𝒜 u y`, the switch for `C` and `y` is on and some
member of `C` does not have its actual value, then `y` has a nonactual value, if there is
one. -/
noncomputable def alarmed (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) :
    Model (U × Panel ι) ι V where
  rank := M.rank
  eqn c y x :=
    if ∀ C z, c.2 C z = .off then M.eqn c.1 y x
    else if ∃ C, 𝒜 c.1 y C ∧ c.2 C y = .on ∧
        ∃ i, ∃ l : M.rank i < M.rank y, C i ∧ x i l ≠ M.actual c.1 i
      then other (M.actual c.1 y)
    else M.actual c.1 y

/-- The values that the switches force on old variables. A broken switch forces a nonactual
value, if there is one, on every old variable. The switch for `y` and a group `C` in `𝒜 u y`
does this to the members of `C` if it is on. -/
noncomputable def forced (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) (u : U)
    (p : Panel ι) (i : ι) : Option (V i) :=
  if (∃ C y, p C y = .broken) ∨ ∃ C y, 𝒜 u y C ∧ p C y = .on ∧ C i
  then some (other (M.actual u i)) else none

/-- The variables before `y` that are not to be blamed for `y` on their own. -/
def spared (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) (c : U × Panel ι) (y i : ι) :
    Prop :=
  M.rank i < M.rank y ∧ ¬ 𝒜 c.1 y (fun k => k = i)

/-- The construction of `OneRange.lean`, with the settings of the switches as a second part of
the context. -/
noncomputable abbrev noted (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) :
    Model (U × Panel ι) (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)) :=
  ranged (alarmed M 𝒜) (spared M 𝒜)

/-- The new model, with notes and switches. -/
noncomputable def grouped (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) :
    Model U (ι ⊕ Added ι) (Sum.elim V (AddedVal V)) :=
  wired (noted M 𝒜) (forced M 𝒜)

section

variable (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) (u : U)

/-- The settings of the switches do not change the actual values. -/
theorem alarmed_actual (p : Panel ι) : (alarmed M 𝒜).actual (u, p) = M.actual u := by
  symm
  apply Model.solve_unique
  intro i
  show M.actual u i = (alarmed M 𝒜).eqn (u, p) i (fun j _ => M.actual u j)
  by_cases h : ∀ C z, p C z = .off
  · exact (actual_eqn M u i).trans (ite_eq_left h).symm
  · refine ((ite_eq_right h).trans (ite_eq_right ?_)).symm
    rintro ⟨_, _, _, _, _, _, ne⟩
    exact ne rfl

/-- If all switches are off, the model is the old one. -/
theorem alarmed_off {p : Panel ι} (h : ∀ C z, p C z = .off) (d : Act V) :
    (alarmed M 𝒜).solve (u, p) d = M.solve u d := by
  apply M.solve_unique
  intro i
  rw [Model.solve]
  exact congrArg (Option.getD _) (ite_eq_left h)

variable {M 𝒜 u}

/-- If the switch for `y` and a group `C` in `𝒜 u y` is on, and a member of `C` does not have
its actual value, then the equation of `y` gives a nonactual value, if there is one. -/
theorem alarmed_on {p : Panel ι} {y : ι} {C : ι → Prop} (h : 𝒜 u y C) (on : p C y = .on)
    {i : ι} (hi : C i) (l : M.rank i < M.rank y)
    {x : (j : ι) → M.rank j < M.rank y → V j} (ne : x i l ≠ M.actual u i) :
    (alarmed M 𝒜).eqn (u, p) y x = other (M.actual u y) :=
  (ite_eq_right (fun q => SwitchSetting.noConfusion (on.symm.trans (q C y)))).trans
    (ite_eq_left ⟨C, h, on, i, l, hi, ne⟩)

/-- If some switch is not off, but none for `y` and a group in `𝒜 u y` is on, then the
equation of `y` gives the actual value. -/
theorem alarmed_calm {p : Panel ι} {y : ι} (h : ¬ ∀ C z, p C z = .off)
    (calm : ∀ C, 𝒜 u y C → p C y ≠ .on) (x : (j : ι) → M.rank j < M.rank y → V j) :
    (alarmed M 𝒜).eqn (u, p) y x = M.actual u y :=
  (ite_eq_right h).trans (ite_eq_right fun ⟨C, hC, on, _⟩ => calm C hC on)

variable (M 𝒜 u)

/-- Nothing is forced if all switches are off. -/
theorem forced_off {p : Panel ι} (h : ∀ C z, p C z = .off) (i : ι) :
    forced M 𝒜 u p i = none := by
  refine ite_eq_right ?_
  rintro (⟨C, y, q⟩ | ⟨C, y, _, q, _⟩) <;> exact SwitchSetting.noConfusion ((h C y).symm.trans q)

/-- **The new model is a refinement** of the original one. -/
theorem grouped_refines : Refines (Sum.inl (α := ι)) (grouped M 𝒜) M := by
  intro u d D hD i
  have new : ∀ a, D (.inr a) = none := fun a => hD.2 _ (fun _ q => by cases q)
  have off : ∀ C z, panel D C z = .off := fun C z => by
    show (D _).getD _ = _
    rw [new]; rfl
  refine ((wired_solve (noted M 𝒜) (forced M 𝒜) u D).1 i).trans ?_
  have lift : Lifts (W := Sum.elim V (ExtraVal V)) (Sum.inl (α := ι)) d
      (unwired (forced M 𝒜 u (panel D)) D) := by
    refine ⟨fun j => ?_, fun k hk => ?_⟩
    · show (D (.inl j)).or _ = d j
      rw [forced_off M 𝒜 u off, hD.1 j]
      cases d j <;> rfl
    · cases k with
      | inl j => exact absurd rfl (hk j)
      | inr n => exact new _
  exact (ranged_refines _ _ _ d _ lift i).trans (congrFun (alarmed_off M 𝒜 u off d) i)

/-- The actual values of the old variables. -/
theorem grouped_old (i : ι) : (grouped M 𝒜).actual u (.inl i) = M.actual u i :=
  (grouped_refines M 𝒜).actual u i

/-- The switches are actually off. -/
theorem grouped_switch (C : ι → Prop) (z : ι) :
    (grouped M 𝒜).actual u (.inr (.switch C z)) = .off :=
  Model.solve_free _ rfl

/-- The actual values of the old variables in the model with notes do not depend on the
switches. -/
theorem noted_old (p : Panel ι) (i : ι) : (noted M 𝒜).actual (u, p) (.inl i) = M.actual u i :=
  (ranged_actual _ _ _ i).trans (congrFun (alarmed_actual M 𝒜 u p) i)

/-- The actual values of the notes do not depend on the switches. -/
theorem noted_note (p : Panel ι) (n : Extra ι) :
    (noted M 𝒜).actual (u, p) (.inr n) = (grouped M 𝒜).actual u (.inr (.note n)) := by
  have none_ : unwired (forced M 𝒜 u (panel (V := V) fun _ => none)) (fun _ => none) =
      fun _ => none := by
    funext k
    cases k with
    | inl i => exact forced_off M 𝒜 u (fun _ _ => rfl) i
    | inr n => rfl
  have e := (wired_solve (noted M 𝒜) (forced M 𝒜) u (fun _ => none)).2 n
  rw [none_] at e
  refine Eq.trans ?_ e.symm
  cases n with
  | proposal j =>
    refine (note_actual _ _ _ j).1.trans (Eq.trans ?_ (note_actual _ _ _ j).1.symm)
    rw [alarmed_actual, alarmed_actual]
  | record j =>
    refine (note_actual _ _ _ j).2.trans (Eq.trans ?_ (note_actual _ _ _ j).2.symm)
    rw [alarmed_actual, alarmed_actual]

end

/-! ## Every chosen group passes -/

/-- A variable that the contingency does not set is left alone or has its actual value. -/
theorem reset_none {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {C : κ → Prop}
    {w : Act W} {P Z : κ → Prop} {k : κ} (hw : w k = none) :
    reset N u C w P Z k = none ∨ reset N u C w P Z k = some (N.actual u k) := by
  by_cases c : C k
  · exact .inr (reset_group c)
  · by_cases z : Z k
    · exact .inr (reset_back c hw z)
    · exact .inl (reset_free c hw z)

section

variable {M : Model U ι V} {𝒜 : U → ι → (ι → Prop) → Prop} {u : U}

/-- If no switch is broken, and only switches for the group `C` are on, then nothing outside
`C` is forced. -/
theorem forced_outside {p : Panel ι} {C : ι → Prop}
    (on : ∀ C' z, p C' z = .off ∨ p C' z = .on ∧ C' = C) {i : ι} (hi : ¬ C i) :
    forced M 𝒜 u p i = none := by
  refine ite_eq_right ?_
  rintro (⟨C', z, q⟩ | ⟨C', z, _, q, c⟩)
  · rcases on C' z with e | e
    · cases e.symm.trans q
    · cases e.1.symm.trans q
  · rcases on C' z with e | e
    · cases e.symm.trans q
    · exact hi (e.2 ▸ c)

/-- **Every group in `𝒜 u y` passes** for `y` in the updated version, if there is a nonactual
value for each of its members and for `y`. The contingency turns on the switch for this group
and `y`. -/
theorem group_passes (ch : CauseChoice M 𝒜) {y : ι} {C : ι → Prop} (h : 𝒜 u y C)
    (tC : ∀ i, C i → ∃ a, a ≠ M.actual u i) (ty : ∃ b, b ≠ M.actual u y) :
    Version.updated.Passes (grouped M 𝒜) u (old C) (.inl y) := by
  let N := grouped M 𝒜
  have hy : ¬ C y := fun c => Nat.lt_irrefl _ (ch.before u y C h y c)
  have new : ∀ a, ¬ old C (.inr a : ι ⊕ Added ι) := fun a ⟨_, _, q⟩ => by cases q
  have mem : ∀ i, old C (.inl i : ι ⊕ Added ι) → C i := fun i ⟨_, c, q⟩ => Sum.inl.inj q ▸ c
  let w : Act (Sum.elim V (AddedVal V)) := fun k => match k with
    | .inr (.switch C' z) => if C' = C ∧ z = y then some .on else none
    | _ => none
  have safe : ∀ P Z : ι ⊕ Added ι → Prop,
      N.solve u (reset N u (old C) w P Z) (.inl y) = N.actual u (.inl y) := by
    intro P Z
    let D := reset N u (old C) w P Z
    have rest : ∀ k, w k = none → D k = none ∨ D k = some (N.actual u k) :=
      fun k hw => reset_none hw
    have on : ∀ C' z, panel D C' z = .off ∨ panel D C' z = .on ∧ C' = C := by
      intro C' z
      by_cases q : C' = C ∧ z = y
      · have hw : w (.inr (.switch C' z)) = some .on := ite_eq_left q
        by_cases hP : P (.inr (.switch C' z))
        · exact .inr ⟨panel_some (reset_set (new _) hw hP), q.1⟩
        · exact .inl (panel_none (reset_unset (new _) hw hP))
      · left
        rcases rest (.inr (.switch C' z)) (ite_eq_right q) with e | e
        · exact panel_none e
        · exact (panel_some e).trans (grouped_switch M 𝒜 u C' z)
    -- everything that is set has its actual value, and nothing is forced
    have b : Budget (noted M 𝒜) (u, panel D) (fun _ => False)
        (unwired (forced M 𝒜 u (panel D)) D) := by
      rintro (i | n)
      · right
        rcases rest (.inl i) rfl with e | e
        · left
          have hi : ¬ C i := fun c => by
            rw [show D (.inl i) = _ from reset_group ⟨i, c, rfl⟩] at e; cases e
          show (D (.inl i)).or _ = none
          rw [e, forced_outside on hi]; rfl
        · right
          show (D (.inl i)).or _ = _
          rw [e, noted_old]
          exact congrArg some (grouped_old M 𝒜 u i)
      · right
        rcases rest (.inr (.note n)) rfl with e | e
        · exact .inl e
        · exact .inr (e.trans (congrArg some (noted_note M 𝒜 u _ n).symm))
    refine ((wired_solve _ _ u D).1 y).trans
      ((congrFun (budget_empty _ _ b) (.inl y)).trans ?_)
    exact (noted_old M 𝒜 u _ y).trans (grouped_old M 𝒜 u y).symm
  refine ⟨w, ⟨?_, ?_, safe _⟩, safe⟩
  · rintro k (⟨i, _, rfl⟩ | rfl) <;> rfl
  · -- change all members of the group
    let D := setGroup (old C) (fun k => match k with
      | .inl i => other (M.actual u i)
      | .inr a => N.actual u (.inr a)) w
    refine ⟨_, show N.solve u D (.inl y) ≠ N.actual u (.inl y) from ?_⟩
    have on : ∀ C' z, C' = C ∧ z = y → panel D C' z = .on := fun C' z q =>
      panel_some ((ite_eq_right (new _)).trans (ite_eq_left q))
    have off : ∀ C' z, ¬ (C' = C ∧ z = y) → panel D C' z = .off := fun C' z q =>
      panel_none ((ite_eq_right (new _)).trans (ite_eq_right q))
    let d : Act V := fun i => if C i then some (other (M.actual u i)) else none
    have lift : Lifts (W := Sum.elim V (ExtraVal V)) (Sum.inl (α := ι)) d
        (unwired (forced M 𝒜 u (panel D)) D) := by
      refine ⟨fun i => ?_, fun k hk => ?_⟩
      · show (D (.inl i)).or _ = d i
        by_cases hi : C i
        · rw [show D (.inl i) = some (other (M.actual u i)) from ite_eq_left ⟨i, hi, rfl⟩]
          exact (ite_eq_left hi).symm
        · rw [show D (.inl i) = none from ite_eq_right (fun t => hi (mem i t)),
            forced_outside (fun C' z => ?_) hi]
          · exact (ite_eq_right hi).symm
          · by_cases q : C' = C ∧ z = y
            · exact .inr ⟨on C' z q, q.1⟩
            · exact .inl (off C' z q)
      · cases k with
        | inl i => exact absurd rfl (hk i)
        | inr n => exact ite_eq_right (new _)
    obtain ⟨i, hi⟩ := ch.nonempty u y C h
    have val : N.solve u D (.inl y) = other (M.actual u y) := by
      refine ((wired_solve _ _ u D).1 y).trans ((ranged_refines _ _ _ d _ lift y).trans ?_)
      refine (Model.solve_free _ (ite_eq_right hy)).trans
        (alarmed_on h (on C y ⟨rfl, rfl⟩) hi (ch.before u y C h i hi) fun q => ?_)
      exact other_ne (tC i hi) ((Model.solve_set _ (ite_eq_left hi)).symm.trans q)
    rw [val, grouped_old]
    exact other_ne ty

end

/-! ## No other group passes -/

/-- All switches are off, except that the one for `C` and `z` has the setting `s`. -/
noncomputable def oneSwitch (C : ι → Prop) (z : ι) (s : SwitchSetting) : Panel ι :=
  fun C' z' => if C' = C ∧ z' = z then s else .off

/-- The situation that this section excludes. The group `G` contains neither `y` nor a switch
nor a note that matters to `y`, and it contains no group in `𝒜 u y`. It has the contingency
`w` in the updated version. -/
structure Stray (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) (u : U) (y : ι)
    (G : ι ⊕ Added ι → Prop) (w : Act (Sum.elim V (AddedVal V))) : Prop where
  /-- The outcome is not in the group. -/
  outcome : ¬ G (.inl y)
  /-- No note that matters to `y` is in the group. -/
  note : ∀ n, Near M y (.inr n) → ¬ G (.inr (.note n))
  /-- No switch is in the group. -/
  switch : ∀ C z, ¬ G (.inr (.switch C z))
  /-- Each group in `𝒜 u y` has a member outside `G`. -/
  missing : ∀ C, 𝒜 u y C → ∃ i, C i ∧ ¬ G (.inl i)
  /-- Conditions (i) and (ii) hold. -/
  contingency : Contingency (grouped M 𝒜) u G (.inl y) w
  /-- Condition (ii) also holds for all parts of the contingency. -/
  parts : ∀ P Z, (grouped M 𝒜).solve u (reset (grouped M 𝒜) u G w P Z) (.inl y) =
    (grouped M 𝒜).actual u (.inl y)

section

variable {M : Model U ι V} {𝒜 : U → ι → (ι → Prop) → Prop} {u : U} {y : ι}
  {G : ι ⊕ Added ι → Prop} {w : Act (Sum.elim V (AddedVal V))}

/-- There is a nonactual value for the outcome. -/
theorem Stray.two (h : Stray M 𝒜 u y G w) : ∃ b, b ≠ M.actual u y := by
  obtain ⟨c, hc⟩ := h.contingency.changes
  exact ⟨_, fun q => hc (q.trans (grouped_old M 𝒜 u y).symm)⟩

/-- **One switch alone.** Suppose that the contingency gives the switch for `C` and `z` the
setting `s`. Set this switch, set the members of `G` to their actual values, and leave all
other variables alone. Then `y` has its actual value. In the model with notes, the state is
that of an intervention `D` which leaves the notes that matter to `y` alone, and which sets
an old variable outside `G` only if the switch forces it. -/
theorem Stray.alone (h : Stray M 𝒜 u y G w) {C : ι → Prop} {z : ι} {s : SwitchSetting}
    (hw : w (.inr (.switch C z)) = some s) :
    ∃ D : Act (Sum.elim V (ExtraVal V)),
      (∀ i, ¬ G (.inl i) → D (.inl i) = forced M 𝒜 u (oneSwitch C z s) i) ∧
      (∀ n, Near M y (.inr n) → D (.inr n) = none) ∧
      olds (noted M 𝒜) (u, oneSwitch C z s) D y = M.actual u y := by
  let P : ι ⊕ Added ι → Prop := fun k => k = .inr (.switch C z)
  let D := reset (grouped M 𝒜) u G w P (fun _ => False)
  have rest : ∀ k, ¬ G k → ¬ P k → D k = none := by
    intro k g p
    cases hk : w k with
    | none => exact reset_free g hk id
    | some v => exact reset_unset g hk p
  have hp : panel D = oneSwitch C z s := by
    funext C' z'
    by_cases q : C' = C ∧ z' = z
    · refine Eq.trans ?_ (ite_eq_left q).symm
      obtain ⟨rfl, rfl⟩ := q
      exact panel_some (reset_set (h.switch _ _) hw rfl)
    · refine Eq.trans ?_ (ite_eq_right q).symm
      exact panel_none (rest _ (h.switch _ _) (fun t => q (by cases t; exact ⟨rfl, rfl⟩)))
  refine ⟨unwired (forced M 𝒜 u (oneSwitch C z s)) D, fun i g => ?_, fun n near => ?_, ?_⟩
  · show (D (.inl i)).or _ = _
    rw [rest _ g (fun t => by cases t)]; rfl
  · exact rest (.inr (.note n)) (h.note n near) (fun t => by cases t)
  · have e := (wired_solve (noted M 𝒜) (forced M 𝒜) u D).1 y
    rw [hp] at e
    exact e.symm.trans ((h.parts P _).trans (grouped_old M 𝒜 u y))

/-- The contingency does not force `y`. -/
theorem Stray.unforced (h : Stray M 𝒜 u y G w) : forced M 𝒜 u (panel w) y = none := by
  have key : ∀ C z s, w (.inr (.switch C z)) = some s →
      ¬ ((∃ C' z', oneSwitch C z s C' z' = .broken) ∨
        ∃ C' z', 𝒜 u z' C' ∧ oneSwitch C z s C' z' = .on ∧ C' y) := by
    intro C z s hw t
    obtain ⟨D, old_, _, val⟩ := h.alone hw
    have e := (old_ y h.outcome).trans (ite_eq_left t)
    exact other_ne h.two ((Model.solve_set _ e).symm.trans val)
  refine ite_eq_right ?_
  rintro (⟨C, z, q⟩ | ⟨C, z, hC, q, c⟩)
  · exact key C z _ (set_of_panel q (by simp)) (.inl ⟨C, z, ite_eq_left ⟨rfl, rfl⟩⟩)
  · exact key C z _ (set_of_panel q (by simp)) (.inr ⟨C, z, hC, ite_eq_left ⟨rfl, rfl⟩, c⟩)

/-- The contingency turns on no switch for `y` and a group in `𝒜 u y`, if there is a nonactual
value for each member of these groups. Some member `i` of the group is not in `G`. If only
this switch is on, it forces `i` to a nonactual value, and then the equation of `y` gives a
nonactual value. -/
theorem Stray.silent (h : Stray M 𝒜 u y G w) (ch : CauseChoice M 𝒜)
    (tC : ∀ C, 𝒜 u y C → ∀ i, C i → ∃ a, a ≠ M.actual u i) {C : ι → Prop} (hC : 𝒜 u y C) :
    panel w C y ≠ .on := by
  intro q
  obtain ⟨i, hi, gi⟩ := h.missing C hC
  have li := ch.before u y C hC i hi
  obtain ⟨D, old_, note_, val⟩ := h.alone (set_of_panel q (by simp))
  let p : Panel ι := oneSwitch C y .on
  have on : p C y = .on := ite_eq_left ⟨rfl, rfl⟩
  have only : ∀ C' z, p C' z = .on → C' = C ∧ z = y := fun C' z t =>
    Classical.byContradiction fun n => SwitchSetting.noConfusion ((ite_eq_right n).symm.trans t)
  have act : ∀ j, (alarmed M 𝒜).actual (u, p) j = M.actual u j :=
    congrFun (alarmed_actual M 𝒜 u p)
  -- `y` copies its record, and the record repeats the proposal
  have free : D (.inl y) = none := by
    refine (old_ y h.outcome).trans (forced_outside (C := C) (fun C' z => ?_) ?_)
    · by_cases t : C' = C ∧ z = y
      · exact .inr ⟨ite_eq_left t, t.1⟩
      · exact .inl (ite_eq_right t)
    · exact fun c => Nat.lt_irrefl _ (ch.before u y C hC y c)
  rw [olds_free _ _ _ free, recs_free _ _ _ (note_ (.record y) (.inr rfl)), ← act] at val
  obtain ⟨calm, val, _⟩ := verdict_actual (by rw [act]; exact h.two) val
  rw [props_free _ _ _ (note_ (.proposal y) (.inr rfl)), act] at val
  -- every record before `y` has the actual value, as the equations say
  have current : Current (alarmed M 𝒜) (u, p) y (olds (noted M 𝒜) (u, p) D)
      (recs (alarmed M 𝒜) (spared M 𝒜) (u, p) D) := by
    intro j lj
    have eqn := alarmed_calm (M := M) (𝒜 := 𝒜) (u := u) (p := p) (y := j)
      (fun t => SwitchSetting.noConfusion (on.symm.trans (t C y)))
      (fun C' _ t => Nat.lt_irrefl _ ((only C' j t).2 ▸ lj))
    rw [recs_free _ _ _ (note_ (.record j) (.inl lj))]
    refine (verdict_proposed (fun m => calm ?_) ?_).trans (Eq.trans ?_ (eqn _).symm)
    · exact m.elim (fun m => .inr ⟨j, lj, .inr m⟩)
        (fun ⟨k, lk, m⟩ => .inr ⟨k, Nat.lt_trans lk lj, m⟩)
    · rw [props_free _ _ _ (note_ (.proposal j) (.inl lj))]
      exact plausible_current (fun k lk => ite_eq_left lk)
    · rw [props_free _ _ _ (note_ (.proposal j) (.inl lj))]
      show proposed _ _ _ _ _ = _
      unfold proposed
      split
      · exact eqn _
      · exact act j
  refine other_ne h.two (Eq.trans ?_ val)
  refine ((ite_eq_left current).trans (alarmed_on hC on hi li ?_)).symm
  have e := (old_ i gi).trans (ite_eq_left (.inr ⟨C, y, hC, on, hi⟩))
  rw [show olds (noted M 𝒜) (u, p) D i = _ from Model.solve_set _ e]
  exact other_ne (tC C hC i hi)

/-- The old variables and the notes in a group. -/
def bare (G : ι ⊕ Added ι → Prop) : ι ⊕ Extra ι → Prop
  | .inl i => G (.inl i)
  | .inr n => G (.inr (.note n))

/-- **Back to the model without switches.** Let the contingency choose the second part of the
context. Then the rest of the contingency, together with the values that the switches force, is
a contingency for `G` in the model with notes. -/
theorem Stray.rest (h : Stray M 𝒜 u y G w) :
    Version.original.Passes (noted M 𝒜) (u, panel w) (bare G) (.inl y) := by
  let K := noted M 𝒜
  let p := panel w
  let w₀ : Act (Sum.elim V (ExtraVal V)) := fun k => match k with
    | .inl i => if G (.inl i) then none else (w (.inl i)).or (forced M 𝒜 u p i)
    | .inr n => w (.inr (.note n))
  have old_ : ∀ i, (grouped M 𝒜).actual u (.inl i) = K.actual (u, p) (.inl i) :=
    fun i => (grouped_old M 𝒜 u i).trans (noted_old M 𝒜 u p i).symm
  refine ⟨w₀, ?_, ?_, fun Z₀ => ?_⟩
  · rintro (i | n) t
    · rcases t with g | q
      · exact ite_eq_left g
      · cases q
        refine (ite_eq_right h.outcome).trans ?_
        rw [h.contingency.others _ (.inr rfl), h.unforced]; rfl
    · exact h.contingency.others _ (.inl (t.resolve_right (fun q => by cases q)))
  · -- condition (i)
    obtain ⟨c, hc⟩ := h.contingency.changes
    let c₀ : (k : ι ⊕ Extra ι) → Sum.elim V (ExtraVal V) k := fun k => match k with
      | .inl i => c (.inl i)
      | .inr n => c (.inr (.note n))
    refine ⟨c₀, ?_⟩
    have hp : panel (setGroup G c w) = p := funext fun C => funext fun z =>
      congrArg (fun o : Option SwitchSetting => o.getD .off) (ite_eq_right (h.switch C z))
    have e : unwired (forced M 𝒜 u p) (setGroup G c w) = setGroup (bare G) c₀ w₀ := by
      funext k
      cases k with
      | inl i =>
        show (setGroup G c w (.inl i)).or _ = setGroup (bare G) c₀ w₀ (.inl i)
        by_cases g : G (.inl i)
        · rw [show setGroup G c w (.inl i) = some (c (.inl i)) from ite_eq_left g]
          exact (ite_eq_left (show bare G (.inl i) from g)).symm
        · rw [show setGroup G c w (.inl i) = w (.inl i) from ite_eq_right g]
          exact ((ite_eq_right (show ¬ bare G (.inl i) from g)).trans (ite_eq_right g)).symm
      | inr n => rfl
    have t := (wired_solve K (forced M 𝒜) u (setGroup G c w)).1 y
    rw [hp, e] at t
    exact fun q => hc (t.trans (q.trans (old_ y).symm))
  · -- condition (ii)
    let Z : ι ⊕ Added ι → Prop := fun k => match k with
      | .inl i => Z₀ (.inl i) ∧ forced M 𝒜 u p i = none
      | .inr (.note n) => Z₀ (.inr n)
      | .inr (.switch _ _) => False
    let D := reset (grouped M 𝒜) u G w (fun _ => True) Z
    have hp : panel D = p := by
      funext C z
      cases hw : w (.inr (.switch C z)) with
      | some s =>
        exact (panel_some (reset_set (h.switch C z) hw trivial)).trans (panel_some hw).symm
      | none => exact (panel_none (reset_free (h.switch C z) hw id)).trans (panel_none hw).symm
    have e : unwired (forced M 𝒜 u p) D = reset K (u, p) (bare G) w₀ (fun _ => True) Z₀ := by
      funext k
      cases k with
      | inl i =>
        show (D (.inl i)).or (forced M 𝒜 u p i) = _
        by_cases g : G (.inl i)
        · rw [show D (.inl i) = some _ from reset_group g, old_]
          exact (reset_group (C := bare G) (k := .inl i) g).symm
        have hw₀ : w₀ (.inl i) = (w (.inl i)).or (forced M 𝒜 u p i) := ite_eq_right g
        cases hw : w (.inl i) with
        | some v =>
          rw [show D (.inl i) = some v from reset_set g hw trivial]
          exact (reset_set (C := bare G) (k := .inl i) g (hw₀.trans (by rw [hw]; rfl)) trivial).symm
        | none =>
          rw [hw] at hw₀
          cases hf : forced M 𝒜 u p i with
          | some v =>
            rw [show D (.inl i) = none from
              reset_free g hw (fun t => by cases hf.symm.trans t.2)]
            exact (reset_set (C := bare G) (k := .inl i) g (hw₀.trans hf) trivial).symm
          | none =>
            by_cases z : Z₀ (.inl i)
            · rw [show D (.inl i) = some _ from reset_back g hw ⟨z, hf⟩, old_]
              exact (reset_back (C := bare G) (k := .inl i) g (hw₀.trans hf) z).symm
            · rw [show D (.inl i) = none from reset_free g hw (fun t => z t.1)]
              exact (reset_free (C := bare G) (k := .inl i) g (hw₀.trans hf) z).symm
      | inr n =>
        show D (.inr (.note n)) = _
        unfold reset
        rw [noted_note M 𝒜 u p n]
        rfl
    have t := (wired_solve K (forced M 𝒜) u D).1 y
    rw [hp, e] at t
    exact t.symm.trans ((h.contingency.safe Z).trans (old_ y))

/-- **No other group passes.** Suppose that there is a nonactual value for each member of the
groups in `𝒜 u y`. Suppose also that the variables before `y` which are not in `𝒜 u y` as
groups with one member do not pass together for `y` in the original model in the modified
version. Let `G` be a group that contains neither `y` nor a switch nor a note that matters to
`y`, and no group in `𝒜 u y`. Then `G` does not pass for `y` in the updated version. -/
theorem group_fails (ch : CauseChoice M 𝒜)
    (tC : ∀ C, 𝒜 u y C → ∀ i, C i → ∃ a, a ≠ M.actual u i)
    (no : ¬ Passes M u (Keeps M u y) (fun i => M.rank i < M.rank y ∧ ¬ 𝒜 u y (fun k => k = i)))
    (outcome : ¬ G (.inl y)) (note : ∀ n, Near M y (.inr n) → ¬ G (.inr (.note n)))
    (switch : ∀ C z, ¬ G (.inr (.switch C z)))
    (missing : ∀ C, 𝒜 u y C → ∃ i, C i ∧ ¬ G (.inl i)) :
    ¬ Version.updated.Passes (grouped M 𝒜) u G (.inl y) := by
  rintro ⟨w, h, parts⟩
  have h : Stray M 𝒜 u y G w := ⟨outcome, note, switch, missing, h, parts⟩
  refine none_inside (alarmed M 𝒜) (spared M 𝒜) (u, panel w) ?_ (G := bare G) outcome ?_ h.rest
  · -- the spared variables do not pass together, whatever the settings are
    rintro ⟨d, b, hd⟩
    have act := alarmed_actual M 𝒜 u (panel w)
    have hd : (alarmed M 𝒜).solve (u, panel w) d y ≠ M.actual u y :=
      fun q => hd (q.trans (congrFun act y).symm)
    by_cases off : ∀ C z, panel w C z = .off
    · refine no ⟨d, fun i => ?_, fun q => hd ?_⟩
      · rw [← act]; exact b i
      · rw [alarmed_off M 𝒜 u off]; exact q
    · have dy : d y = none := by
        rcases b y with c | c | c
        · exact absurd c.1 (Nat.lt_irrefl _)
        · exact c
        · exact absurd ((Model.solve_set _ c).trans (congrFun act y)) hd
      exact hd ((Model.solve_free _ dy).trans
        (alarmed_calm off (fun C hC => h.silent ch tC hC) _))
  · rintro (i | n) g near
    · refine ⟨i, rfl, near, fun a => ?_⟩
      obtain ⟨j, hj, gj⟩ := missing _ a
      exact gj (hj ▸ g)
    · exact absurd g (note n near)

/-! ## Every new variable that matters passes alone -/

/-- A group that passes in the model with notes while all switches are off passes in the new
model. -/
theorem grouped_passes {G₀ : ι ⊕ Extra ι → Prop}
    (h : Passes (noted M 𝒜) (u, fun _ _ => .off)
      (Keeps (noted M 𝒜) (u, fun _ _ => .off) (.inl y)) G₀) :
    Passes (grouped M 𝒜) u (Keeps (grouped M 𝒜) u (.inl y)) (fun k => match k with
      | .inl i => G₀ (.inl i)
      | .inr (.note n) => G₀ (.inr n)
      | .inr (.switch _ _) => False) := by
  obtain ⟨d, b, hd⟩ := h
  have old_ : ∀ i, (noted M 𝒜).actual (u, fun _ _ => .off) (.inl i) =
      (grouped M 𝒜).actual u (.inl i) :=
    fun i => (noted_old M 𝒜 u _ i).trans (grouped_old M 𝒜 u i).symm
  let D : Act (Sum.elim V (AddedVal V)) := fun k => match k with
    | .inl i => d (.inl i)
    | .inr (.note n) => d (.inr n)
    | .inr (.switch _ _) => none
  refine ⟨D, ?_, fun q => hd ?_⟩
  · rintro (i | n | _)
    · exact (b (.inl i)).imp id
        (fun t => t.imp id (fun t => t.trans (congrArg some (old_ i))))
    · exact (b (.inr n)).imp id
        (fun t => t.imp id (fun t => t.trans (congrArg some (noted_note M 𝒜 u _ n))))
    · exact .inr (.inl rfl)
  · have e : unwired (forced M 𝒜 u (panel D)) D = d := by
      funext k
      cases k with
      | inl i =>
        show (d (.inl i)).or (forced M 𝒜 u _ i) = _
        rw [show forced M 𝒜 u (panel D) i = none from forced_off M 𝒜 u (fun _ _ => rfl) i]
        cases d (.inl i) <;> rfl
      | inr n => rfl
    have t := (wired_solve (noted M 𝒜) (forced M 𝒜) u D).1 y
    rw [e] at t
    exact t.symm.trans (q.trans (old_ y).symm)

/-- Every switch, and every note that matters to `y`, passes for `y` on its own, if there is a
nonactual value for `y`. -/
theorem new_alone {a : Added ι} (near : ∀ n, a = .note n → Near M y (.inr n))
    (ty : ∃ b, b ≠ M.actual u y) :
    Passes (grouped M 𝒜) u (Keeps (grouped M 𝒜) u (.inl y)) (fun k => k = .inr a) := by
  cases a with
  | note n =>
    refine passes_mono _ u _ ?_ (grouped_passes (note_alone (alarmed M 𝒜) (spared M 𝒜) _
      (near n rfl) (by rw [alarmed_actual]; exact ty)))
    rintro (i | m | _) t
    · cases t
    · cases t; rfl
    · exact t.elim
  | switch C z =>
    let D : Act (Sum.elim V (AddedVal V)) := fun k => match k with
      | .inr (.switch C' z') => if C' = C ∧ z' = z then some .broken else none
      | _ => none
    refine ⟨D, ?_, fun q => ?_⟩
    · rintro (i | n | ⟨C', z'⟩)
      · exact .inr (.inl rfl)
      · exact .inr (.inl rfl)
      · by_cases t : C' = C ∧ z' = z
        · exact .inl (by rw [t.1, t.2])
        · exact .inr (.inl (ite_eq_right t))
    · have e : unwired (forced M 𝒜 u (panel D)) D (.inl y) = some (other (M.actual u y)) :=
        ite_eq_left (.inl ⟨C, z, panel_some (ite_eq_left ⟨rfl, rfl⟩)⟩)
      have t := ((wired_solve (noted M 𝒜) (forced M 𝒜) u D).1 y).trans (Model.solve_set _ e)
      exact other_ne ty (t.symm.trans (q.trans (grouped_old M 𝒜 u y)))

end

end

/-! ## The range of the updated version -/

section

variable {U ι : Type} {V : ι → Type}

/-- An old variable is the only member of `C`, seen inside a refinement, if and only if it is
the only member of `C`. -/
theorem old_single {ν : Type} {C : ι → Prop} {i : ι} :
    old C = (fun k : ι ⊕ ν => k = .inl i) ↔ C = fun k => k = i := by
  constructor
  · intro e
    funext k
    have t := iff_of_eq (congrFun e (.inl k))
    refine propext ⟨fun hk => Sum.inl.inj (t.mp ⟨k, hk, rfl⟩), fun hk => ?_⟩
    obtain ⟨j, hj, q⟩ := t.mpr (congrArg Sum.inl hk)
    exact Sum.inl.inj q ▸ hj
  · rintro rfl
    exact image_single _ i

/-- **The condition is sufficient.** For every context `u` and every variable `y`, let
`𝒜 u y` be a family of nonempty groups of variables before `y`, none inside another. Suppose
that every group of variables before `y` that passes for `y` in the original model in the
modified version has a member `i` such that the group with the only member `i` is in `𝒜 u y`.
Then one refinement has the following property in every context `u` and for every old
variable `y`: the causes of `y` in the updated version that contain an old variable are
exactly the groups in `𝒜 u y`.

There must be a nonactual value for each member of a group in `𝒜 u y`, and for `y` if
`𝒜 u y` is not empty. -/
theorem updated_range (M : Model U ι V) (𝒜 : U → ι → (ι → Prop) → Prop) (ch : CauseChoice M 𝒜)
    (two : ∀ u y C, 𝒜 u y C → (∀ i, C i → ∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    (meets : ∀ u y (C : ι → Prop), (∀ i, C i → M.rank i < M.rank y) →
      Passes M u (Keeps M u y) C → ∃ i, C i ∧ 𝒜 u y (fun k => k = i)) :
    ∃ N : Model U (ι ⊕ Added ι) (Sum.elim V (AddedVal V)),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y (G : ι ⊕ Added ι → Prop), (∃ i, G (.inl i)) →
          (Version.updated.Cause N u G (.inl y) ↔ ∃ C, 𝒜 u y C ∧ G = old C) := by
  refine ⟨grouped M 𝒜, grouped_refines M 𝒜, fun u y G hG => ?_⟩
  have pass : ∀ C, 𝒜 u y C → Version.updated.Passes (grouped M 𝒜) u (old C) (.inl y) :=
    fun C h => group_passes ch h (two u y C h).1 (two u y C h).2
  -- a passing group contains a group in the family, unless it contains a new variable
  have inside : ∀ G : ι ⊕ Added ι → Prop, ¬ G (.inl y) →
      (∀ a, (∀ n, a = .note n → Near M y (.inr n)) → ¬ G (.inr a)) →
      Version.updated.Passes (grouped M 𝒜) u G (.inl y) →
      ∃ C, 𝒜 u y C ∧ ∀ i, C i → G (.inl i) := by
    intro G hy new p
    refine Classical.byContradiction fun none_ => ?_
    refine group_fails ch (fun C h => (two u y C h).1) (fun p => ?_) hy
      (fun n near => new (.note n) (fun m q => by cases q; exact near))
      (fun C z => new (.switch C z) (fun _ q => by cases q)) (fun C hC => ?_) p
    · obtain ⟨i, a, hi⟩ := meets u y _ (fun _ a => a.1) p
      exact a.2 hi
    · exact Classical.byContradiction fun t => none_ ⟨C, hC, fun i hi =>
        Classical.byContradiction fun g => t ⟨i, hi, g⟩⟩
  constructor
  · intro h
    obtain ⟨_, _, _, _, ty⟩ := Version.member h.2.1 h.1
    rw [grouped_old] at ty
    obtain ⟨C, hC, sub⟩ := inside G h.1 (fun a near g => by
      -- a new variable that passes alone would be the only member
      obtain ⟨i, hi⟩ := hG
      have e := h.alone g (updated_of_modified (new_alone near ty))
      cases (iff_of_eq (congrFun e (.inl i))).mp hi) h.2.1
    have sub' : ∀ k, old C k → G k := fun k ⟨i, hi, q⟩ => q ▸ sub i hi
    exact ⟨C, hC, funext fun k => propext ⟨h.2.2 _ sub' (pass C hC) k, sub' k⟩⟩
  · rintro ⟨C, hC, rfl⟩
    have mem : ∀ i, old C (.inl i : ι ⊕ Added ι) → C i :=
      fun i ⟨_, c, q⟩ => Sum.inl.inj q ▸ c
    have hy : ¬ old C (.inl y : ι ⊕ Added ι) :=
      fun t => Nat.lt_irrefl _ (ch.before u y C hC y (mem y t))
    refine ⟨hy, pass C hC, fun D sub p => ?_⟩
    obtain ⟨C', hC', sub'⟩ := inside D (fun t => hy (sub _ t))
      (fun a _ g => by obtain ⟨_, _, q⟩ := sub _ g; cases q) p
    rintro k ⟨i, hi, rfl⟩
    exact sub' i (ch.apart u y C' C hC' hC (fun j hj => mem j (sub _ (sub' j hj))) i hi)

/-- **The exact range of the updated version, with groups.** Take a model with distinct ranks
whose variables have at least two values. For every context `u` and every variable `y`, let
`𝒜 u y` be a family of nonempty groups of variables before `y`, none inside another. Some
refinement has, for all `u` and `y` at once, exactly the groups in `𝒜 u y` as those causes of
`y` in the updated version that contain an old variable, if and only if every group of
variables before `y` that passes for `y` in the original model in the modified version has a
member `i` such that the group with the only member `i` is in `𝒜 u y`. -/
theorem updated_range_iff (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    (two : ∀ i (a : V i), ∃ b, b ≠ a) (𝒜 : U → ι → (ι → Prop) → Prop) (ch : CauseChoice M 𝒜) :
    (∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y (G : ι ⊕ ν → Prop), (∃ i, G (.inl i)) →
          (Version.updated.Cause N u G (.inl y) ↔ ∃ C, 𝒜 u y C ∧ G = old C)) ↔
      ∀ u y (C : ι → Prop), (∀ i, C i → M.rank i < M.rank y) →
        Passes M u (Keeps M u y) C → ∃ i, C i ∧ 𝒜 u y (fun k => k = i) := by
  constructor
  · rintro ⟨ν, V', N, ref, h⟩ u y C before p
    obtain ⟨i, hi, c⟩ := updated_single_blamed (W := Sum.elim V V') (e := Sum.inl (α := ι))
      inl_inj N M ref total u (fun c => Nat.lt_irrefl _ (before y c)) p
    obtain ⟨C', hC', e⟩ := (h u y (fun k => k = .inl i) ⟨i, rfl⟩).mp c
    exact ⟨i, hi, old_single.mp e.symm ▸ hC'⟩
  · intro meets
    obtain ⟨N, ref, h⟩ := updated_range M 𝒜 ch (fun u y _ _ => ⟨fun i _ => two i _, two y _⟩)
      meets
    exact ⟨_, _, N, ref, h⟩

/-- **Which larger groups can be causes in the updated version.** Take a model with distinct
ranks whose variables have at least two values. Let `C` be a group of at least two variables
before `y`. In some refinement, `C` is a cause of `y` in the updated version in exactly those
contexts in which `C` does not pass for `y` in the original model in the modified version. In
the other contexts `C` is not a cause of `y` in any refinement, by
`updated_cause_of_passing`. -/
theorem updated_group (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    (two : ∀ i (a : V i), ∃ b, b ≠ a) {y : ι} {C : ι → Prop}
    (before : ∀ i, C i → M.rank i < M.rank y) (several : ∃ i j, C i ∧ C j ∧ i ≠ j) :
    ∃ N : Model U (ι ⊕ Added ι) (Sum.elim V (AddedVal V)),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u, Version.updated.Cause N u (old C) (.inl y) ↔ ¬ Passes M u (Keeps M u y) C := by
  obtain ⟨i₁, i₂, h₁, h₂, ne⟩ := several
  -- where `C` does not pass, choose `C` and every single variable outside `C`
  let here : U → ι → Prop := fun u z => z = y ∧ ¬ Passes M u (Keeps M u y) C
  let 𝒜 : U → ι → (ι → Prop) → Prop := fun u z D => (here u z ∧ D = C) ∨
    ∃ i, M.rank i < M.rank z ∧ (here u z → ¬ C i) ∧ D = fun k => k = i
  have ch : CauseChoice M 𝒜 := by
    refine ⟨?_, ?_, ?_⟩
    · rintro u z D (⟨⟨rfl, _⟩, rfl⟩ | ⟨i, l, _, rfl⟩) j hj
      · exact before j hj
      · exact hj ▸ l
    · rintro u z D (⟨_, rfl⟩ | ⟨i, _, _, rfl⟩)
      · exact ⟨i₁, h₁⟩
      · exact ⟨i, rfl⟩
    · rintro u z D D' (⟨t, rfl⟩ | ⟨i, _, c, rfl⟩) (⟨t', rfl⟩ | ⟨i', _, c', rfl⟩) sub j hj
      · exact hj
      · exact absurd ((sub _ h₁).trans (sub _ h₂).symm) ne
      · exact absurd (sub i rfl) (c t')
      · exact hj.trans (sub i rfl).symm
  obtain ⟨N, ref, range⟩ := updated_range M 𝒜 ch
    (fun u z _ _ => ⟨fun i _ => two i _, two z _⟩) (fun u z D hD p => by
      by_cases t : here u z
      · obtain ⟨rfl, no⟩ := t
        refine Classical.byContradiction fun none_ => no (passes_mono M u _ (fun i hi => ?_) p)
        exact Classical.byContradiction fun c =>
          none_ ⟨i, hi, .inr ⟨i, hD i hi, fun _ => c, rfl⟩⟩
      · obtain ⟨i, hi, _⟩ := Version.member (v := .modified) p
          (fun g => Nat.lt_irrefl _ (hD z g))
        exact ⟨i, hi, .inr ⟨i, hD i hi, fun q => absurd q t, rfl⟩⟩)
  refine ⟨N, ref, fun u => ⟨fun h p => ?_, fun no => ?_⟩⟩
  · obtain ⟨i, e⟩ := updated_cause_of_passing (W := Sum.elim V (AddedVal V))
      (e := Sum.inl (α := ι)) inl_inj N M ref total u p h
    exact ne (((iff_of_eq (congrFun e i₁)).mp h₁).trans
      ((iff_of_eq (congrFun e i₂)).mp h₂).symm)
  · exact (range u y _ ⟨i₁, i₁, h₁, rfl⟩).mpr ⟨C, .inl ⟨⟨rfl, no⟩, rfl⟩, rfl⟩

end

end WhichStep.Structural
