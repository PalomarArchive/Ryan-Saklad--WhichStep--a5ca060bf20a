module

public import WhichStep.Structural.Networks

/-! # The two older versions of the Halpern-Pearl definition

The original version (2001) and the updated version (2005) allow a contingency: other
variables may be set to values they do not have. In exchange, the outcome must keep its
actual value under this contingency as long as the group keeps its actual values. This
file states both versions and compares them with the modified version (2015).

* A group that passes in the modified version passes in the updated version, and a group
  that passes in the updated version passes in the original version
  (`updated_of_modified`, `original_of_updated`).
* One added variable can make any variable before `y` a cause of `y`, in all three versions
  (`one_variable_blames`).
* One added variable can clear `x` in all three versions, unless `x` passes alone in the
  modified version (`one_variable_clears`). If it does, then `x` is a cause of `y` in every
  refinement (`passing_variable_persists`).
* A stable rule that blames only what one of the versions blames is no better than the
  but-for test (`stable_below`). A stable rule that blames every variable that is a cause
  on its own in one of the versions blames everything before the outcome (`stable_above`).
* The causes that every refinement keeps are the single variables that are causes in the
  modified version (`what_survives`).

Nothing here needs finitely many variables or distinct ranks.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## The definitions -/

section

variable {U κ : Type} {W : κ → Type}

/-- Set the members of `C` to the values `c`, and treat all other variables as `w` does. -/
noncomputable def setGroup (C : κ → Prop) (c : (k : κ) → W k) (w : Act W) : Act W :=
  fun k => if C k then some (c k) else w k

/-- The interventions that condition (ii) below looks at. Members of `C` are set to
their actual values. The variables that `w` sets get the values of `w` if they are in
`P`, and are left alone if not. All further variables are set to their actual values
if they are in `Z`, and are left alone if not. -/
noncomputable def reset (N : Model U κ W) (u : U) (C : κ → Prop) (w : Act W)
    (P Z : κ → Prop) : Act W :=
  fun k => if C k then some (N.actual u k)
    else if w k = none then (if Z k then some (N.actual u k) else none)
    else (if P k then w k else none)

/-- A **contingency** for a group `C` and an outcome `y` is a set of other variables
without `y`, together with a value for each of them. Here the set consists of the
variables that `w` sets. -/
structure Contingency (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) (w : Act W) :
    Prop where
  /-- The contingency sets no member of `C`, and it does not set `y`. -/
  others : ∀ k, C k ∨ k = y → w k = none
  /-- Condition (i). Under the contingency, suitable values for the members of `C`
  give `y` a value different from its actual one. -/
  changes : ∃ c : (k : κ) → W k, N.solve u (setGroup C c w) y ≠ N.actual u y
  /-- Condition (ii). Under the contingency, `y` has its actual value when the members
  of `C` and any further variables are set to their actual values. -/
  safe : ∀ Z : κ → Prop, N.solve u (reset N u C w (fun _ => True) Z) y = N.actual u y

/-- The three versions of the definition. -/
inductive Version
  /-- Halpern and Pearl 2001. -/
  | original
  /-- Halpern and Pearl 2005. -/
  | updated
  /-- Halpern 2015. -/
  | modified

/-- When the group `C` **passes** for `y`. In the original version it needs a contingency.
In the updated version it needs one for which condition (ii) also holds when only a part
`P` of the contingency is set and the rest of it is left alone. In the modified version,
changing members of `C` can change `y` while other variables are held at their actual
values. -/
def Version.Passes (v : Version) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  match v with
  | .original => ∃ w, Contingency N u C y w
  | .updated => ∃ w, Contingency N u C y w ∧
      ∀ P Z : κ → Prop, N.solve u (reset N u C w P Z) y = N.actual u y
  | .modified => Structural.Passes N u (Keeps N u y) C

/-- A **cause** of `y` is a passing group without `y` none of whose proper subgroups
passes. -/
def Version.Cause (v : Version) (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) : Prop :=
  ¬ C y ∧ v.Passes N u C y ∧
    ∀ D : κ → Prop, (∀ k, D k → C k) → v.Passes N u D y → ∀ k, C k → D k

/-- The variable `x` belongs to a cause of `y`. -/
def Version.Blames (v : Version) (N : Model U κ W) (u : U) (x y : κ) : Prop :=
  ∃ C, v.Cause N u C y ∧ C x

/-- In the modified version, the causes are the groups without `y` that satisfy `HPCause`
for the event that `y` keeps its actual value. -/
theorem modified_cause_iff (N : Model U κ W) (u : U) (C : κ → Prop) (y : κ) :
    Version.modified.Cause N u C y ↔ ¬ C y ∧ HPCause N u (Keeps N u y) C := by
  have h := fun D => ac2_iff_passes N u (Keeps N u y) D
  constructor
  · rintro ⟨hy, p, least⟩
    exact ⟨hy, rfl, (h C).mpr p, fun D sub q => least D sub ((h D).mp q)⟩
  · rintro ⟨hy, _, p, least⟩
    exact ⟨hy, (h C).mp p, fun D sub q => least D sub ((h D).mpr q)⟩

/-! ## What the two kinds of interventions do to one variable -/

variable {N : Model U κ W} {u : U} {C : κ → Prop} {y : κ} {w : Act W} {P Z : κ → Prop} {k : κ}

/-- A member of the group is set to its actual value. -/
theorem reset_group (h : C k) : reset N u C w P Z k = some (N.actual u k) :=
  ite_eq_left h

/-- A variable in `P` that `w` sets has this value. -/
theorem reset_set (h : ¬ C k) {v : W k} (hw : w k = some v) (hP : P k) :
    reset N u C w P Z k = some v := by
  have hw' : w k ≠ none := fun q => by rw [hw] at q; cases q
  unfold reset
  rw [ite_eq_right h, ite_eq_right hw', ite_eq_left hP, hw]

/-- A variable outside `P` that `w` sets is left alone. -/
theorem reset_unset (h : ¬ C k) {v : W k} (hw : w k = some v) (hP : ¬ P k) :
    reset N u C w P Z k = none := by
  have hw' : w k ≠ none := fun q => by rw [hw] at q; cases q
  unfold reset
  rw [ite_eq_right h, ite_eq_right hw', ite_eq_right hP]

/-- A further variable in `Z` is set to its actual value. -/
theorem reset_back (h : ¬ C k) (hw : w k = none) (hZ : Z k) :
    reset N u C w P Z k = some (N.actual u k) := by
  unfold reset
  rw [ite_eq_right h, ite_eq_left hw, ite_eq_left hZ]

/-- A further variable outside `Z` is left alone. -/
theorem reset_free (h : ¬ C k) (hw : w k = none) (hZ : ¬ Z k) :
    reset N u C w P Z k = none := by
  unfold reset
  rw [ite_eq_right h, ite_eq_left hw, ite_eq_right hZ]

/-- The values of the variables of rank less than `n` depend only on which variables of
rank less than `n` are set back to their actual values. -/
theorem reset_local {Z' : κ → Prop} {n : Nat} (same : ∀ k, N.rank k < n → (Z k ↔ Z' k)) :
    ∀ k, N.rank k < n → N.solve u (reset N u C w P Z) k = N.solve u (reset N u C w P Z') k := by
  apply N.hold u _ _ (fun k => N.rank k < n) (fun _ _ a b => Nat.lt_trans b a)
  intro k l
  left
  unfold reset
  rw [show Z k = Z' k from propext (same k l)]

/-- A variable that the contingency sets has this value both in condition (i) and in
condition (ii). -/
theorem Contingency.kept (h : Contingency N u C y w) {v : W k} (hk : w k = some v)
    (c : (k : κ) → W k) : N.solve u (setGroup C c w) k = v ∧
      ∀ Z, N.solve u (reset N u C w (fun _ => True) Z) k = v := by
  have out : ¬ C k := fun q => by rw [h.others k (.inl q)] at hk; cases hk
  exact ⟨N.solve_set ((ite_eq_right out).trans hk),
    fun _ => N.solve_set (reset_set out hk trivial)⟩

/-! ## Comparing the versions -/

/-- **From the modified to the updated version.** Hold the same variables at their
actual values. Then condition (ii) only speaks about the actual state. -/
theorem updated_of_modified (p : Version.modified.Passes N u C y) :
    Version.updated.Passes N u C y := by
  obtain ⟨d, b, h⟩ := p
  have h : N.solve u d y ≠ N.actual u y := h
  let w : Act W := fun k => if C k ∨ k = y then none else d k
  have held : ∀ k v, w k = some v → v = N.actual u k := by
    intro k v hk
    by_cases c : C k ∨ k = y
    · rw [show w k = none from ite_eq_left c] at hk
      cases hk
    · rw [show w k = d k from ite_eq_right c] at hk
      rcases (b k).resolve_left (fun t => c (.inl t)) with e | e
      · rw [e] at hk; cases hk
      · rw [e] at hk; exact (Option.some.inj hk).symm
  have safe : ∀ P Z : κ → Prop, N.solve u (reset N u C w P Z) y = N.actual u y := by
    intro P Z
    refine congrFun (budget_empty N u ?_) y
    intro k
    right
    by_cases c : C k
    · exact .inr (reset_group c)
    · cases hw : w k with
      | some v =>
        by_cases hP : P k
        · exact .inr ((reset_set c hw hP).trans (congrArg some (held k v hw)))
        · exact .inl (reset_unset c hw hP)
      | none =>
        by_cases hZ : Z k
        · exact .inr (reset_back c hw hZ)
        · exact .inl (reset_free c hw hZ)
  have same : N.solve u (setGroup C (N.solve u d) w) y = N.solve u d y := by
    apply N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ y trivial
    intro k _
    by_cases c : C k
    · exact .inr (ite_eq_left c)
    · left
      refine (show setGroup C (N.solve u d) w k = w k from ite_eq_right c).trans ?_
      by_cases q : k = y
      · refine (show w k = none from ite_eq_left (.inr q)).trans ?_
        rcases (b k).resolve_left c with e | e
        · exact e.symm
        · subst q; exact absurd (N.solve_set e) h
      · exact ite_eq_right (fun t => t.elim c q)
  exact ⟨w, ⟨fun k c => ite_eq_left c, ⟨N.solve u d, by rw [same]; exact h⟩, safe _⟩, safe⟩

/-- **From the updated to the original version.** The original version asks for less. -/
theorem original_of_updated (p : Version.updated.Passes N u C y) :
    Version.original.Passes N u C y := by
  obtain ⟨w, h, _⟩ := p
  exact ⟨w, h⟩

/-- A group that passes in the modified version passes in every version. -/
theorem Version.of_modified (v : Version) (p : Version.modified.Passes N u C y) :
    v.Passes N u C y := by
  cases v with
  | original => exact original_of_updated (updated_of_modified p)
  | updated => exact updated_of_modified p
  | modified => exact p

/-- A group that passes in some version passes in the original version. -/
theorem Version.to_original {v : Version} (p : v.Passes N u C y) :
    Version.original.Passes N u C y := by
  cases v with
  | original => exact p
  | updated => exact original_of_updated p
  | modified => exact original_of_updated (updated_of_modified p)

/-- A passing group without `y` has a member before `y`, so it is not empty. This member
and `y` can both take a value that is not their actual one. -/
theorem Version.member {v : Version} (p : v.Passes N u C y) (hy : ¬ C y) :
    ∃ k, C k ∧ N.rank k < N.rank y ∧ (∃ a : W k, a ≠ N.actual u k) ∧
      ∃ b : W y, b ≠ N.actual u y := by
  obtain ⟨w, h⟩ := Version.to_original p
  obtain ⟨c, hc⟩ := h.changes
  refine Classical.byContradiction fun none_ => hc ?_
  rw [← h.safe (fun _ => False)]
  apply N.hold u _ _ (fun k => k = y ∨ N.rank k < N.rank y)
  · rintro i j (rfl | l) r
    · exact .inr r
    · exact .inr (Nat.lt_trans r l)
  · intro k hk
    left
    by_cases ck : C k
    · have l : N.rank k < N.rank y := hk.resolve_left (fun q => hy (q ▸ ck))
      have e : c k = N.actual u k :=
        Classical.byContradiction fun n => none_ ⟨k, ck, l, ⟨_, n⟩, ⟨_, hc⟩⟩
      refine Eq.trans ?_ (reset_group ck).symm
      exact (ite_eq_left ck).trans (congrArg some e)
    · refine (show setGroup C c w k = w k from ite_eq_right ck).trans ?_
      cases hw : w k with
      | some v => exact (reset_set ck hw trivial).symm
      | none => exact (reset_free ck hw id).symm
  · exact .inl rfl

/-- A single variable other than `y` is a cause of `y` exactly when it passes. -/
theorem Version.single {v : Version} {x : κ} (ne : x ≠ y) :
    v.Cause N u (fun k => k = x) y ↔ v.Passes N u (fun k => k = x) y := by
  refine ⟨fun h => h.2.1, fun p => ⟨fun q => ne q.symm, p, fun D sub q k hk => ?_⟩⟩
  obtain ⟨j, hj, _⟩ := Version.member q (fun t => ne (sub y t).symm)
  rw [hk, ← sub j hj]; exact hj

/-- A cause that contains a variable which passes alone has no other member. -/
theorem Version.Cause.alone {v : Version} {x : κ} (h : v.Cause N u C y) (hx : C x)
    (p : v.Passes N u (fun k => k = x) y) : C = fun k => k = x := by
  funext k
  exact propext ⟨fun hk => h.2.2 _ (fun j hj => by rw [hj]; exact hx) p k hk,
    fun hk => by rw [hk]; exact hx⟩

end

/-! ## Adding one variable -/

/-- A value other than `a`, if there is one, and `a` itself if not. -/
noncomputable def other {α : Type} (a : α) : α := if h : ∃ b, b ≠ a then h.choose else a

/-- If there is a value other than `a`, then `other a` is one. -/
theorem other_ne {α : Type} {a : α} (h : ∃ b, b ≠ a) : other a ≠ a := by
  unfold other
  rw [dite_eq_left h]
  exact h.choose_spec

section

variable {U ι : Type} {V : ι → Type}

/-- The values of the old variables under the intervention `D`. -/
def olds {ν : Type} {V' : ν → Type} (N : Model U (ι ⊕ ν) (Sum.elim V V')) (u : U)
    (D : Act (Sum.elim V V')) : (i : ι) → V i := fun i => N.solve u D (.inl i)

/-- The values of the added variables under the intervention `D`. -/
def news {ν : Type} {V' : ν → Type} (N : Model U (ι ⊕ ν) (Sum.elim V V')) (u : U)
    (D : Act (Sum.elim V V')) : (n : ν) → V' n := fun n => N.solve u D (.inr n)

/-- Add one variable just before `y`. Its equation is `g`. The new equation of `y` is
`f`, which also reads the added variable. Both see the variables before `y`, and actual
values in place of all others. The other equations stay as they are. -/
noncomputable def addOne (M : Model U ι V) (y : ι) {T : Type}
    (g : U → ((i : ι) → V i) → T) (f : U → ((i : ι) → V i) → T → V y) :
    Model U (ι ⊕ Unit) (Sum.elim V (fun _ => T)) where
  rank | .inl i => 2 * M.rank i + 1 | .inr _ => 2 * M.rank y
  eqn u k p := match k, p with
    | .inl i, p =>
      if q : i = y then
        q ▸ f u (fun j => if l : 2 * M.rank j + 1 < 2 * M.rank i + 1 then p (.inl j) l
            else M.actual u j)
          (p (.inr ()) (by show 2 * M.rank y < 2 * M.rank i + 1; rw [q]; omega))
      else M.eqn u i (fun j l => p (.inl j)
        (by show 2 * M.rank j + 1 < 2 * M.rank i + 1; omega))
    | .inr _, p => g u (fun j => if l : 2 * M.rank j + 1 < 2 * M.rank y then p (.inl j) l
        else M.actual u j)

section

variable (M : Model U ι V) (y : ι) {T : Type}
  (g : U → ((i : ι) → V i) → T) (f : U → ((i : ι) → V i) → T → V y) (u : U)
  {D : Act (Sum.elim V (fun _ : Unit => T))}

/-- The equation of the added variable, if it is not set. -/
theorem addOne_new (h : D (.inr ()) = none) :
    news (addOne M y g f) u D () = g u (trunc M u (olds (addOne M y g f) u D) (M.rank y)) := by
  refine (Model.solve_free _ h).trans ?_
  show g u _ = g u _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank y by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 2 * M.rank i + 1 < 2 * M.rank y by omega)).trans
      (ite_eq_right l).symm

/-- The new equation of `y`, if `y` is not set. -/
theorem addOne_outcome (h : D (.inl y) = none) :
    olds (addOne M y g f) u D y =
      f u (trunc M u (olds (addOne M y g f) u D) (M.rank y)) (news (addOne M y g f) u D ()) := by
  refine (Model.solve_free _ h).trans (Eq.trans (dite_eq_left (show y = y from rfl)) ?_)
  show f u _ _ = f u _ _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank y + 1 by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 2 * M.rank i + 1 < 2 * M.rank y + 1 by omega)).trans
      (ite_eq_right l).symm

/-- The other old variables follow their old equations, if they are not set. -/
theorem addOne_other {i : ι} (ne : i ≠ y) (h : D (.inl i) = none) :
    olds (addOne M y g f) u D i = M.eqn u i (fun j _ => olds (addOne M y g f) u D j) :=
  (Model.solve_free _ h).trans (dite_eq_right ne)

/-- The new model is a refinement if the new equations of the added variable and of `y`
together give `y` its old value. -/
theorem addOne_refines (same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j)) :
    Refines (Sum.inl (α := ι)) (addOne M y g f) M := by
  intro u d D hD i
  have new : D (.inr ()) = none := hD.2 _ (fun _ q => by cases q)
  have : olds (addOne M y g f) u D = M.solve u d := by
    apply Model.solve_unique
    intro j
    cases hd : d j with
    | some v => exact Model.solve_set _ ((hD.1 j).trans hd)
    | none =>
      have free : D (.inl j) = none := (hD.1 j).trans hd
      show olds (addOne M y g f) u D j = M.eqn u j _
      by_cases q : j = y
      · subst q
        rw [addOne_outcome M j g f u free, addOne_new M j g f u new, same]
        congr 1
        funext k l
        exact ite_eq_left l
      · exact addOne_other M y g f u q free
  exact congrFun this i

/-- The actual value of the added variable. -/
theorem addOne_actual (same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j)) :
    news (addOne M y g f) u (fun _ => none) () = g u (M.actual u) := by
  rw [addOne_new M y g f u rfl]
  congr 1
  funext i
  unfold trunc
  by_cases l : M.rank i < M.rank y
  · rw [ite_eq_left l]; exact (addOne_refines M y g f same).actual u i
  · exact ite_eq_right l

end

/-! ## One added variable makes `x` a cause -/

/-- **One added variable can make `x` a cause.** Let `x` be before `y`, and let both have
at least two values. One added variable, with two values, makes `x` on its own a cause of
`y`, in all contexts at once and in all three versions. -/
theorem one_variable_blames (M : Model U ι V) {x y : ι} (before : M.rank x < M.rank y)
    (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∀ a : V y, ∃ b, b ≠ a) :
    ∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => Bool)),
      Refines (Sum.inl (α := ι)) N M ∧
      ∀ (v : Version) (u : U), v.Cause N u (fun k => k = .inl x) (.inl y) := by
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ before)
  -- the added variable notices a change of `x`, and `y` reacts if it does not
  let g : U → ((i : ι) → V i) → Bool := fun u s => decide (s x ≠ M.actual u x)
  let f : U → ((i : ι) → V i) → Bool → V y := fun u s h =>
    if s x ≠ M.actual u x ∧ h = false then other (M.actual u y)
    else M.eqn u y (fun j _ => s j)
  have same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j) := by
    intro u s
    refine ite_eq_right ?_
    rintro ⟨n, q⟩
    have t : decide (s x ≠ M.actual u x) = true := decide_eq_true n
    exact Bool.noConfusion (t.symm.trans q)
  have ref := addOne_refines M y g f same
  let N := addOne M y g f
  refine ⟨N, ref, fun v u =>
    (Version.single (fun q => xy (Sum.inl.inj q))).mpr (v.of_modified ?_)⟩
  let D : Act (Sum.elim V (fun _ : Unit => Bool)) := fun k => match k with
    | .inl i => if i = x then some (other (M.actual u i)) else none
    | .inr _ => some false
  have Dx : D (.inl x) = some (other (M.actual u x)) := ite_eq_left rfl
  have Dy : D (.inl y) = none := ite_eq_right (Ne.symm xy)
  have sx : olds N u D x = other (M.actual u x) := N.solve_set Dx
  have sh : news N u D () = false := N.solve_set (show D (.inr ()) = some false from rfl)
  refine ⟨D, ?_, ?_⟩
  · intro k
    cases k with
    | inl i =>
      by_cases q : i = x
      · exact .inl (congrArg Sum.inl q)
      · exact .inr (.inl (ite_eq_right q))
    | inr t =>
      right; right
      refine congrArg some (Eq.trans ?_ (addOne_actual M y g f u same).symm)
      exact (decide_eq_false (fun n => n rfl)).symm
  · intro q
    have q : olds N u D y = M.actual u y := q.trans (ref.actual u y)
    rw [addOne_outcome M y g f u Dy, sh] at q
    have hit : trunc M u (olds N u D) (M.rank y) x ≠ M.actual u x := by
      rw [show trunc M u (olds N u D) (M.rank y) x = olds N u D x from ite_eq_left before, sx]
      exact other_ne (hx _)
    exact other_ne (hy _) ((show f u _ false = _ from ite_eq_left ⟨hit, rfl⟩).symm.trans q)

/-! ## One added variable clears `x`, unless `x` passes alone in the modified version -/

/-- In the state `s`, every variable before `y` outside `C` has its actual value or the
value its equation gives. -/
def Lawful (M : Model U ι V) (u : U) (C : ι → Prop) (y : ι) (s : (i : ι) → V i) : Prop :=
  ∀ j, M.rank j < M.rank y → ¬ C j →
    s j = M.actual u j ∨ s j = M.eqn u j (fun k _ => s k)

/-- Whether a state is lawful depends only on the variables before `y`. -/
theorem Lawful.congr {M : Model U ι V} {u : U} {C : ι → Prop} {y : ι}
    {s s' : (i : ι) → V i} (h : Lawful M u C y s)
    (same : ∀ i, M.rank i < M.rank y → s' i = s i) : Lawful M u C y s' := by
  intro j l hj
  have e : M.eqn u j (fun k _ => s' k) = M.eqn u j (fun k _ => s k) := by
    congr 1; funext k lk; exact same k (Nat.lt_trans lk l)
  rw [same j l, e]
  exact h j l hj

/-- The original model reaches every lawful state by changing members of `C` and holding
other variables at their actual values. So if `C` does not pass for `y`, the equation of
`y` gives the actual value in every lawful state. -/
theorem lawful_keeps (M : Model U ι V) (u : U) {C : ι → Prop} {y : ι}
    (no : ¬ Passes M u (Keeps M u y) C) {s : (i : ι) → V i} (h : Lawful M u C y s) :
    M.eqn u y (fun k _ => s k) = M.actual u y := by
  let d : Act V := fun j =>
    if M.rank j < M.rank y ∧ (C j ∨ s j = M.actual u j) then some (s j) else none
  have sol : ∀ r j, M.rank j = r → M.rank j < M.rank y → M.solve u d j = s j := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro j hr l
      by_cases c : C j ∨ s j = M.actual u j
      · exact M.solve_set (ite_eq_left ⟨l, c⟩)
      · have free : d j = none := ite_eq_right (fun t => c t.2)
        rw [M.solve_free free]
        refine Eq.trans ?_ ((h j l (fun t => c (.inl t))).resolve_left
          (fun t => c (.inr t))).symm
        congr 1
        funext k lk
        exact ih _ (hr ▸ lk) k rfl (Nat.lt_trans lk l)
  refine Classical.byContradiction fun ne => no ⟨d, ?_, ?_⟩
  · intro j
    by_cases c : M.rank j < M.rank y ∧ (C j ∨ s j = M.actual u j)
    · have e : d j = some (s j) := ite_eq_left c
      exact c.2.imp id (fun a => .inr (by rw [e, a]))
    · exact .inr (.inl (ite_eq_right c))
  · show ¬ (M.solve u d y = M.actual u y)
    have free : d y = none := ite_eq_right (fun t => Nat.lt_irrefl _ t.1)
    have : M.eqn u y (fun k _ => M.solve u d k) = M.eqn u y (fun k _ => s k) := by
      congr 1; funext k lk; exact sol _ k rfl lk
    rw [M.solve_free free, this]
    exact ne

/-- **One added variable can clear `x`.** One added variable, with the values of `y`,
clears `x` in every context where `x` alone does not pass for `y` in the modified version.
In the new model, and in all three versions, `x` on its own is a cause of `y` in exactly
those contexts where `x` alone passes in the original model in the modified version. -/
theorem one_variable_clears (M : Model U ι V) {x y : ι} (xy : x ≠ y) :
    ∃ N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => V y)),
      Refines (Sum.inl (α := ι)) N M ∧
      ∀ (v : Version) (u : U), v.Cause N u (fun k => k = .inl x) (.inl y) ↔
        Passes M u (Keeps M u y) (fun k => k = x) := by
  let X : ι → Prop := fun k => k = x
  -- in a lawful state `y` is actual, and in any other state it copies the added variable
  let g : U → ((i : ι) → V i) → V y := fun u s =>
    if Lawful M u X y s then other (M.actual u y) else M.eqn u y (fun j _ => s j)
  let f : U → ((i : ι) → V i) → V y → V y := fun u s h =>
    if Passes M u (Keeps M u y) X then M.eqn u y (fun j _ => s j)
    else if Lawful M u X y s then M.actual u y else h
  have same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j) := by
    intro u s
    by_cases p : Passes M u (Keeps M u y) X
    · exact ite_eq_left p
    · refine (ite_eq_right p).trans ?_
      by_cases l : Lawful M u X y s
      · exact (ite_eq_left l).trans (lawful_keeps M u p l).symm
      · exact (ite_eq_right l).trans (ite_eq_right l)
  have ref := addOne_refines M y g f same
  have ne : (Sum.inl x : ι ⊕ Unit) ≠ .inl y := fun q => xy (Sum.inl.inj q)
  let N := addOne M y g f
  refine ⟨N, ref, fun v u => ?_⟩
  rw [Version.single ne]
  constructor
  · intro p
    refine Classical.byContradiction fun no => ?_
    obtain ⟨w, h⟩ := Version.to_original p
    obtain ⟨c, hc⟩ := h.changes
    let X' : ι ⊕ Unit → Prop := fun k => k = .inl x
    -- the state in (i), and the state in (ii) where all further variables but `y` are actual
    let d₁ : Act (Sum.elim V (fun _ : Unit => V y)) := setGroup X' c w
    let d₂ : Act (Sum.elim V (fun _ : Unit => V y)) :=
      reset N u X' w (fun _ => True) (fun k => k ≠ .inl y)
    have wy : w (.inl y) = none := h.others _ (.inr rfl)
    have wx : ∀ k v, w k = some v → ¬ X' k := by
      intro k v hk q
      rw [h.others k (.inl q)] at hk
      cases hk
    have free₁ : d₁ (.inl y) = none := (ite_eq_right (Ne.symm ne)).trans wy
    have free₂ : d₂ (.inl y) = none := reset_free (Ne.symm ne) wy (fun t => t rfl)
    have y₁ : olds N u d₁ y ≠ M.actual u y := fun q => hc (q.trans (ref.actual u y).symm)
    have y₂ : olds N u d₂ y = M.actual u y := (h.safe _).trans (ref.actual u y)
    have both : ∀ k v, w k = some v → N.solve u d₁ k = N.solve u d₂ k := fun k v hk =>
      (N.solve_set ((ite_eq_right (wx k v hk)).trans hk)).trans
        (N.solve_set (reset_set (wx k v hk) hk trivial)).symm
    -- the equation of `y` at such a state
    have law : ∀ d, d (.inl y) = none → Lawful M u X y (olds N u d) →
        olds N u d y = M.actual u y := by
      intro d hd l
      refine (addOne_outcome M y g f u hd).trans ((ite_eq_right no).trans (ite_eq_left ?_))
      exact l.congr (fun i hi => ite_eq_left hi)
    have copy : ∀ d, d (.inl y) = none → ¬ Lawful M u X y (olds N u d) →
        olds N u d y = news N u d () := by
      intro d hd l
      refine (addOne_outcome M y g f u hd).trans ((ite_eq_right no).trans (ite_eq_right ?_))
      exact fun t => l (t.congr (fun i hi => (ite_eq_left hi).symm))
    by_cases l₂ : Lawful M u X y (olds N u d₂)
    · -- a lawful state in (ii) is the actual one, so `w` holds old variables at actual values
      have act : ∀ r j, M.rank j = r → M.rank j < M.rank y → olds N u d₂ j = M.actual u j := by
        intro r
        induction r using Nat.strongRecOn with
        | ind r ih =>
          intro j hr l
          by_cases q : j = x
          · exact (N.solve_set (reset_group (C := X') (congrArg Sum.inl q))).trans
              (ref.actual u j)
          · rcases l₂ j l q with e | e
            · exact e
            · refine e.trans (Eq.trans ?_ (actual_eqn M u j).symm)
              congr 1
              funext k lk
              exact ih _ (hr ▸ lk) k rfl (Nat.lt_trans lk l)
      refine y₁ (law d₁ free₁ ?_)
      intro j l q
      cases hw : w (.inl j) with
      | some v => exact .inl ((both _ v hw).trans (act _ j rfl l))
      | none =>
        have jy : j ≠ y := fun t => Nat.lt_irrefl _ (t ▸ l)
        exact .inr (addOne_other M y g f u jy
          ((ite_eq_right (fun t => q (Sum.inl.inj t))).trans hw))
    · -- otherwise the added variable has the actual value of `y`, and `w` sets it
      have z : news N u d₂ () = M.actual u y := (copy d₂ free₂ l₂).symm.trans y₂
      cases hw : w (.inr ()) with
      | none =>
        have hx : ¬ X' (.inr ()) := fun q => by cases q
        have hy : (.inr () : ι ⊕ Unit) ≠ .inl y := fun q => by cases q
        have t : news N u d₂ () = news N u (fun _ => none) () :=
          N.solve_set (reset_back hx hw hy)
        have e : news N u (fun _ => none) () = other (M.actual u y) :=
          (addOne_actual M y g f u same).trans (ite_eq_left (fun _ _ _ => .inl rfl))
        exact other_ne ⟨_, y₁⟩ (e.symm.trans (t.symm.trans z))
      | some v =>
        by_cases l₁ : Lawful M u X y (olds N u d₁)
        · exact y₁ (law d₁ free₁ l₁)
        · exact y₁ ((copy d₁ free₁ l₁).trans ((both _ v hw).trans z))
  · intro p
    refine v.of_modified (passes_mono _ u _ ?_
      (passes_persists (W := Sum.elim V (fun _ : Unit => V y)) (e := Sum.inl (α := ι)) inl_inj
        N M ref u y X p))
    rintro k ⟨i, hi, q⟩
    rw [← q, show i = x from hi]

end

/-- The image of a group with one member has one member. -/
theorem image_single {ι κ : Type} (e : ι → κ) (x : ι) :
    (fun k => ∃ i, i = x ∧ e i = k) = fun k => k = e x := by
  funext k
  exact propext ⟨fun ⟨i, h, q⟩ => by rw [← q, h], fun h => ⟨x, rfl, h.symm⟩⟩

/-- **A variable that passes alone stays a cause.** If `x` alone passes for `y` in the
modified version, then `x` on its own is a cause of `y` in every refinement, in all three
versions. -/
theorem passing_variable_persists {U ι κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) (u : U) {x y : ι} (xy : x ≠ y)
    (p : Passes M u (Keeps M u y) (fun k => k = x)) (v : Version) :
    v.Cause N u (fun k => k = e x) (e y) := by
  have q := passes_persists inj N M ref u y _ p
  rw [image_single] at q
  exact (Version.single (fun q => xy (inj _ _ q))).mpr (v.of_modified q)

/-! ## Nothing stable nearby -/

section

variable {U : Type}

/-- All three versions spare bystanders: a bystander belongs to no cause. -/
theorem Version.spares {κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ}
    {v : Version} (idle : Bystander N u x y) : ¬ v.Blames N u x y := by
  rintro ⟨C, ⟨_, p, least⟩, hx⟩
  let C' : κ → Prop := fun k => C k ∧ k ≠ x
  have same : ∀ k, k ≠ x → C' k = C k := fun k hk =>
    propext ⟨fun h => h.1, fun h => ⟨h, hk⟩⟩
  have group : ∀ c w, N.solve u (setGroup C' c w) y = N.solve u (setGroup C c w) y := by
    intro c w
    apply idle
    intro k hk
    unfold setGroup
    rw [same k hk]
  have back : ∀ w P Z,
      N.solve u (reset N u C' w P Z) y = N.solve u (reset N u C w P Z) y := by
    intro w P Z
    apply idle
    intro k hk
    unfold reset
    rw [same k hk]
  have move : ∀ w, Contingency N u C y w → Contingency N u C' y w := by
    intro w h
    obtain ⟨c, hc⟩ := h.changes
    exact ⟨fun k t => h.others k (t.imp (fun a => a.1) id), ⟨c, by rw [group]; exact hc⟩,
      fun Z => (back w _ Z).trans (h.safe Z)⟩
  have p' : v.Passes N u C' y := by
    cases v with
    | original =>
      obtain ⟨w, h⟩ := p
      exact ⟨w, move w h⟩
    | updated =>
      obtain ⟨w, h, part⟩ := p
      exact ⟨w, move w h, fun P Z => (back w P Z).trans (part P Z)⟩
    | modified =>
      obtain ⟨d, b, h⟩ := p
      let d' : Act W := fun k => if k = x then none else d k
      refine ⟨d', ?_, ?_⟩
      · intro k
        by_cases q : k = x
        · exact .inr (.inl (ite_eq_left q))
        · rw [show d' k = d k from ite_eq_right q]
          exact (b k).imp (fun c => ⟨c, q⟩) id
      · show ¬ (N.solve u d' y = N.actual u y)
        rw [idle d' d (fun k q => ite_eq_right q)]
        exact h
  exact (least C' (fun _ h => h.1) p' x hx).2 rfl

/-- **Nothing stable nearby, part (a).** Take one of the three versions and a stable
rule, and look at verdicts on single variables before the outcome. If the rule blames a
variable only when the variable belongs to a cause in this version, then it blames a
variable only when the but-for test does. -/
theorem stable_below (v : Version) (Δ : Rule U Prop) (st : Stable Δ)
    (only : ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (x y : κ),
      N.rank x < N.rank y → Δ κ W N u (fun k => k = x) y → v.Blames N u x y)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ}
    (before : N.rank x < N.rank y) (h : Δ κ W N u (fun k => k = x) y) :
    CanChange N u (fun k => k = x) y := by
  refine Classical.byContradiction fun cannot => ?_
  have ne : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ before)
  have one := st _ κ W Subtype.val (fun _ _ => Subtype.ext) N _ (pair_refines N x y) u
    (fun k => k = ⟨x, .inl rfl⟩) ⟨y, .inr rfl⟩
  rw [image_single] at one
  exact Version.spares (pair_bystander N u ne cannot)
    (only _ _ (pairModel N x y) u _ _ before ((iff_of_eq one).mp h))

/-- **Nothing stable nearby, part (b).** Take one of the three versions and a stable
rule, and look at verdicts on single variables before the outcome. If the rule blames
every variable that is a cause on its own in this version, then it blames every variable
before the outcome. Both variables need at least two values. -/
theorem stable_above (v : Version) (Δ : Rule U Prop) (st : Stable Δ)
    (all : ∀ (κ : Type) (W : κ → Type) (N : Model U κ W) (u : U) (x y : κ),
      N.rank x < N.rank y → v.Cause N u (fun k => k = x) y → Δ κ W N u (fun k => k = x) y)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) {x y : κ}
    (before : N.rank x < N.rank y)
    (hx : ∀ a : W x, ∃ b, b ≠ a) (hy : ∀ a : W y, ∃ b, b ≠ a) :
    Δ κ W N u (fun k => k = x) y := by
  obtain ⟨N', ref, h⟩ := one_variable_blames N before hx hy
  have c := h v u
  obtain ⟨k, hk, l, _⟩ := Version.member c.2.1 c.1
  have one := st κ _ (Sum.elim W (fun _ : Unit => Bool)) Sum.inl inl_inj N' N ref u
    (fun k => k = x) y
  rw [image_single] at one
  exact (iff_of_eq one).mp (all _ _ N' u _ _ (hk ▸ l) c)

end

/-! ## What survives -/

section

variable {U ι : Type} {V : ι → Type}

/-- If a type has two different elements, then every element differs from another one. -/
theorem two_of_ne {α : Type} {a b : α} (h : a ≠ b) (c : α) : ∃ d, d ≠ c := by
  by_cases q : a = c
  · exact ⟨b, fun r => h (q.trans r.symm)⟩
  · exact ⟨a, q⟩

/-- A group that is a cause of `y` in every refinement by one variable, in one of the
three versions, consists of one variable, and this variable is a cause of `y` in `M` in
the modified version. -/
theorem survives_one (v : Version) (M : Model U ι V) (u : U) (C : ι → Prop) (y : ι)
    (h : ∀ (T : Type) (N : Model U (ι ⊕ Unit) (Sum.elim V (fun _ => T))),
      Refines (Sum.inl (α := ι)) N M → v.Cause N u (old C) (.inl y)) :
    ∃ x, C = (fun k => k = x) ∧ Version.modified.Cause M u C y := by
  -- some member of `C` is before `y`
  have c₀ := h Unit _ (addOne_refines M y (fun _ _ => ()) (fun u s _ => M.eqn u y (fun j _ => s j))
    (fun _ _ => rfl))
  obtain ⟨_, ⟨x, hx, rfl⟩, l, ⟨a, ha⟩, ⟨b, hb⟩⟩ := Version.member c₀.2.1 c₀.1
  have l : 2 * M.rank x + 1 < 2 * M.rank y + 1 := l
  have xy : x ≠ y := fun q => by rw [q] at l; exact Nat.lt_irrefl _ l
  -- where it is a cause on its own, `C` has no other member
  obtain ⟨N₁, ref₁, h₁⟩ := one_variable_blames M (show M.rank x < M.rank y by omega)
    (two_of_ne ha) (two_of_ne hb)
  have only := (h _ N₁ ref₁).alone ⟨x, hx, rfl⟩ (h₁ v u).2.1
  have eq : C = fun k => k = x := by
    funext k
    refine propext ⟨fun hk => ?_, fun hk => by rw [hk]; exact hx⟩
    exact Sum.inl.inj ((iff_of_eq (congrFun only (.inl k))).mp ⟨k, hk, rfl⟩)
  -- and it is not a cause everywhere unless it passes in `M`
  obtain ⟨N₂, ref₂, h₂⟩ := one_variable_clears M xy
  have c₂ := h _ N₂ ref₂
  rw [eq, show old (fun k => k = x) = _ from image_single Sum.inl x] at c₂
  refine ⟨x, eq, ?_⟩
  rw [eq]
  exact (Version.single xy).mpr ((h₂ v u).mp c₂)

/-- **What survives.** In each of the three versions, a group is a cause of `y` in every
refinement of `M` if and only if it consists of one variable, and this variable is a
cause of `y` in `M` in the modified version. -/
theorem what_survives (v : Version) (M : Model U ι V) (u : U) (C : ι → Prop) (y : ι) :
    (∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M → v.Cause N u (old C) (.inl y)) ↔
      ∃ x, C = (fun k => k = x) ∧ Version.modified.Cause M u C y := by
  constructor
  · exact fun h => survives_one v M u C y (fun _ N ref => h Unit _ N ref)
  · rintro ⟨x, rfl, hy, p, _⟩ ν V' N ref
    rw [show old (ν := ν) (fun k => k = x) = _ from image_single Sum.inl x]
    exact passing_variable_persists (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj N M
      ref u (fun q => hy q.symm) p v

end

/-! ## Examples -/

section

variable {U : Type}

/-- All three versions blame Suzy's throw. -/
theorem suzy_is_cause_in_all (v : Version) (u : U) :
    v.Cause (rock (U := U)) u (fun k => k = .suzy) .shatters :=
  (Version.single (by decide)).mpr
    (v.of_modified ((ac2_iff_passes _ u _ _).mp (suzy_is_cause u).2.1))

/-- The variables of the loader story. -/
inductive Loader | a | b | c | d
  deriving DecidableEq

/-- The loader story of Hopkins and Pearl. A prisoner dies if one soldier loads a gun
(`a`) and another one shoots it (`b`), or if a third soldier shoots (`c`). The gun is
loaded but not used, and the third soldier shoots. -/
def loader : Model U Loader (fun _ => Bool) where
  rank | .a => 0 | .b => 1 | .c => 2 | .d => 3
  eqn _ i x := match i with
    | .a => true
    | .b => false
    | .c => true
    | .d => (x .a (by decide) && x .b (by decide)) || x .c (by decide)

/-- The equation for the death, if it is not set. -/
theorem loader_death (u : U) {d : Act (fun _ : Loader => Bool)} (h : d .d = none) :
    (loader (U := U)).solve u d .d = (((loader (U := U)).solve u d .a &&
      (loader (U := U)).solve u d .b) || (loader (U := U)).solve u d .c) := by
  rw [Model.solve_free _ h]; rfl

/-- The actual values. Only the second soldier does not act. -/
theorem loader_actual (u : U) :
    (loader (U := U)).actual u .a = true ∧ (loader (U := U)).actual u .b = false ∧
    (loader (U := U)).actual u .c = true ∧ (loader (U := U)).actual u .d = true := by
  have a : (loader (U := U)).actual u .a = true := Model.solve_free _ rfl
  have b : (loader (U := U)).actual u .b = false := Model.solve_free _ rfl
  have c : (loader (U := U)).actual u .c = true := Model.solve_free _ rfl
  refine ⟨a, b, c, (loader_death u rfl).trans ?_⟩
  show (((loader (U := U)).actual u .a && (loader (U := U)).actual u .b) ||
    (loader (U := U)).actual u .c) = true
  rw [a, b, c]; rfl

/-- The original version blames the soldier who loaded the gun. In the contingency, the
second soldier shoots and the third one does not. -/
theorem loader_original (u : U) :
    Version.original.Cause (loader (U := U)) u (fun k => k = .a) .d := by
  obtain ⟨a, _, _, dead⟩ := loader_actual u
  let w : Act (fun _ : Loader => Bool) := fun k => match k with
    | .b => some true | .c => some false | _ => none
  refine (Version.single (by decide)).mpr ⟨w, ?_, ⟨fun _ => false, ?_⟩, ?_⟩
  · rintro k (rfl | rfl) <;> rfl
  · let D := setGroup (fun k => k = Loader.a) (fun _ => false) w
    have va : (loader (U := U)).solve u D .a = false := Model.solve_set _ (ite_eq_left rfl)
    have vc : (loader (U := U)).solve u D .c = false :=
      Model.solve_set _ (ite_eq_right (by decide))
    show (loader (U := U)).solve u D .d ≠ _
    rw [dead, loader_death u (show D .d = none from ite_eq_right (by decide)), va, vc,
      Bool.false_and]
    decide
  · intro Z
    let D := reset (loader (U := U)) u (fun k => k = .a) w (fun _ => True) Z
    show (loader (U := U)).solve u D .d = _
    by_cases hZ : Z .d
    · exact Model.solve_set _ (show D .d = _ from reset_back (by decide) rfl hZ)
    · have va : (loader (U := U)).solve u D .a = true :=
        (Model.solve_set _ (show D .a = _ from reset_group rfl)).trans a
      have vb : (loader (U := U)).solve u D .b = true :=
        Model.solve_set _ (show D .b = _ from reset_set (by decide) rfl trivial)
      rw [dead, loader_death u (show D .d = none from reset_free (by decide) rfl hZ), va, vb]
      rfl

/-- In the updated version, no group without the third soldier passes. -/
theorem loader_needs_c (u : U) {G : Loader → Prop} (hc : ¬ G .c) (hd : ¬ G .d) :
    ¬ Version.updated.Passes (loader (U := U)) u G .d := by
  rintro ⟨w, h, part⟩
  obtain ⟨_, b, _, dead⟩ := loader_actual u
  obtain ⟨x, hx⟩ := h.changes
  have wd : w .d = none := h.others _ (.inr rfl)
  -- the third soldier is kept from shooting
  let D₁ := setGroup G x w
  have off : (loader (U := U)).solve u D₁ .c = false := by
    cases t : (loader (U := U)).solve u D₁ .c with
    | false => rfl
    | true =>
      refine absurd ?_ hx
      show (loader (U := U)).solve u D₁ .d = _
      rw [dead, loader_death u (show D₁ .d = none from (ite_eq_right hd).trans wd), t]
      exact Bool.or_true _
  have wc : w .c = some false := by
    have e : D₁ .c = w .c := ite_eq_right hc
    cases hw : w .c with
    | none =>
      rw [Model.solve_free _ (e.trans hw)] at off
      exact Bool.noConfusion off
    | some t =>
      rw [Model.solve_set _ (e.trans hw)] at off
      rw [off]
  -- keep only this part of the contingency, so that the second soldier does not shoot
  let D₂ := reset (loader (U := U)) u G w (fun k => k = .c) (fun k => k = .b)
  have vb : (loader (U := U)).solve u D₂ .b = false := by
    by_cases g : G .b
    · exact (Model.solve_set _ (show D₂ .b = _ from reset_group g)).trans b
    · cases hw : w .b with
      | none => exact (Model.solve_set _ (show D₂ .b = _ from reset_back g hw rfl)).trans b
      | some _ =>
        exact Model.solve_free _ (show D₂ .b = none from reset_unset g hw (by decide))
  have vc : (loader (U := U)).solve u D₂ .c = false :=
    Model.solve_set _ (show D₂ .c = _ from reset_set hc wc rfl)
  have test : (loader (U := U)).solve u D₂ .d = _ := part _ _
  rw [dead, loader_death u (show D₂ .d = none from reset_free hd wd (by decide)), vb, vc,
    Bool.and_false] at test
  exact Bool.noConfusion test

/-- The third soldier passes alone in every version. -/
theorem loader_c (v : Version) (u : U) :
    v.Passes (loader (U := U)) u (fun k => k = .c) .d := by
  obtain ⟨_, _, _, dead⟩ := loader_actual u
  let D : Act (fun _ : Loader => Bool) := fun k => if k = .c then some false else none
  refine v.of_modified ⟨D, fun k => ?_, ?_⟩
  · by_cases q : k = .c
    · exact .inl q
    · exact .inr (.inl (ite_eq_right q))
  · show ¬ ((loader (U := U)).solve u D .d = _)
    have vb : (loader (U := U)).solve u D .b = false :=
      Model.solve_free _ (show D .b = none from ite_eq_right (by decide))
    have vc : (loader (U := U)).solve u D .c = false :=
      Model.solve_set _ (show D .c = _ from ite_eq_left rfl)
    rw [dead, loader_death u (show D .d = none from ite_eq_right (by decide)), vb, vc,
      Bool.and_false]
    decide

/-- **The versions differ.** In the loader story, the original version blames `a`. In the
updated and in the modified version, `a` belongs to no cause. -/
theorem loader_verdicts (u : U) :
    Version.original.Cause (loader (U := U)) u (fun k => k = .a) .d ∧
    ¬ Version.updated.Blames (loader (U := U)) u .a .d ∧
    ¬ Version.modified.Blames (loader (U := U)) u .a .d := by
  have key : ∀ (v : Version) (G : Loader → Prop), v.Cause (loader (U := U)) u G .d → G .a →
      ¬ G .c := by
    intro v G h ha hc
    have := (iff_of_eq (congrFun (h.alone hc (loader_c v u)) .a)).mp ha
    exact absurd this (by decide)
  refine ⟨loader_original u, ?_, ?_⟩
  · rintro ⟨G, h, ha⟩
    exact loader_needs_c u (key _ G h ha) h.1 h.2.1
  · rintro ⟨G, h, ha⟩
    exact loader_needs_c u (key _ G h ha) h.1 (updated_of_modified h.2.1)

/-- For the lamp with two switches, the updated version blames one switch on its own, and
the modified version does not. -/
theorem lamp_verdicts (u : U) :
    Version.updated.Cause (lamp (U := U)) u (fun k => k = .a) .lit ∧
    ¬ Version.modified.Cause (lamp (U := U)) u (fun k => k = .a) .lit := by
  have on := lamp_actual u
  constructor
  · let w : Act (fun _ : Lamp => Bool) := fun k => match k with | .b => some false | _ => none
    have safe : ∀ P Z : Lamp → Prop, (lamp (U := U)).solve u
        (reset lamp u (fun k => k = .a) w P Z) .lit = (lamp (U := U)).actual u .lit := by
      intro P Z
      let D := reset (lamp (U := U)) u (fun k => k = .a) w P Z
      show (lamp (U := U)).solve u D .lit = _
      by_cases hZ : Z .lit
      · exact Model.solve_set _ (show D .lit = _ from reset_back (by decide) rfl hZ)
      · have va : (lamp (U := U)).solve u D .a = true :=
          (Model.solve_set _ (show D .a = _ from reset_group rfl)).trans (on _)
        rw [lamp_lit u (show D .lit = none from reset_free (by decide) rfl hZ), va, on]
        rfl
    refine (Version.single (by decide)).mpr ⟨w, ⟨?_, ⟨fun _ => false, ?_⟩, safe _⟩, safe⟩
    · rintro k (rfl | rfl) <;> rfl
    · let D := setGroup (fun k => k = Lamp.a) (fun _ => false) w
      have va : (lamp (U := U)).solve u D .a = false := Model.solve_set _ (ite_eq_left rfl)
      have vb : (lamp (U := U)).solve u D .b = false :=
        Model.solve_set _ (ite_eq_right (by decide))
      show (lamp (U := U)).solve u D .lit ≠ _
      rw [on, lamp_lit u (show D .lit = none from ite_eq_right (by decide)), va, vb]
      decide
  · rintro ⟨_, ⟨d, b, h⟩, _⟩
    apply h
    show (lamp (U := U)).solve u d .lit = (lamp (U := U)).actual u .lit
    rw [on]
    have hold : ∀ k, k ≠ Lamp.a → d k = none ∨ (lamp (U := U)).solve u d k = true := fun k hk =>
      ((b k).resolve_left hk).imp id (fun q => (Model.solve_set _ q).trans (on k))
    rcases hold .lit (by decide) with q | q
    · have vb : (lamp (U := U)).solve u d .b = true := by
        rcases hold .b (by decide) with r | r
        · rw [Model.solve_free _ r]; rfl
        · exact r
      rw [lamp_lit u q, vb]
      exact Bool.or_true _
    · exact q

end

end WhichStep.Structural
