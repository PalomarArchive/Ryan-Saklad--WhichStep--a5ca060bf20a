module

public import WhichStep.Structural.Older

/-! # Adding several variables just before one variable

`addOne` in `Older.lean` adds one variable just before `y`. This file has two versions with
more variables.

* `addLayer` adds any number of variables. Each of them reads old variables before `y`.
* `addTwo` adds two variables. The second one also reads the first one.

In both versions `y` gets a new equation, which also reads the added variables. All other
equations stay as they are, and the old variables keep their order. The new model is a refinement if
the new equations together give `y` its old value (`addLayer_refines`, `addTwo_refines`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι ν : Type} {V : ι → Type} {V' : ν → Type}

/-- An old variable is no added variable. -/
theorem inl_ne_inr {i : ι} {a : ν} : (Sum.inl i : ι ⊕ ν) ≠ .inr a := nofun

/-- An added variable is no old variable. -/
theorem inr_ne_inl {i : ι} {a : ν} : (Sum.inr a : ι ⊕ ν) ≠ .inl i := nofun

/-- Different old variables stay different. -/
theorem inl_ne_inl {i j : ι} (h : i ≠ j) : (Sum.inl i : ι ⊕ ν) ≠ .inl j :=
  fun q => h (inl_inj _ _ q)

/-- Suppose that every old variable of rank less than `n` follows its old equation, as long as
it is not set. Then these variables have the values that the old model gives them. -/
theorem olds_early {N : Model U (ι ⊕ ν) (Sum.elim V V')} {M : Model U ι V} {u : U}
    {D : Act (Sum.elim V V')} {n : Nat}
    (follows : ∀ i, M.rank i < n → D (.inl i) = none →
      olds N u D i = M.eqn u i (fun j _ => olds N u D j)) :
    ∀ i, M.rank i < n → olds N u D i = M.solve u (fun j => D (.inl j)) i := by
  have key : ∀ r i, M.rank i = r → M.rank i < n →
      olds N u D i = M.solve u (fun j => D (.inl j)) i := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr l
      cases h : D (.inl i) with
      | some v => exact (N.solve_set h).trans (M.solve_set h).symm
      | none =>
        rw [follows i l h, M.solve_free (d := fun j => D (.inl j)) h]
        congr 1
        funext j lj
        exact ih _ (hr ▸ lj) j rfl (Nat.lt_trans lj l)
  exact fun i l => key _ i rfl l

/-- If all old variables follow their old equations, as long as they are not set, then the
model is a refinement. It is enough to look at interventions that set no added variable. -/
theorem refines_of_olds {N : Model U (ι ⊕ ν) (Sum.elim V V')} {M : Model U ι V}
    (follows : ∀ u (D : Act (Sum.elim V V')), (∀ a, D (.inr a) = none) → ∀ i,
      D (.inl i) = none → olds N u D i = M.eqn u i (fun j _ => olds N u D j)) :
    Refines (Sum.inl (α := ι)) N M := by
  intro u d D hD i
  have new : ∀ a, D (.inr a) = none := fun a => hD.2 _ (fun _ q => by cases q)
  have h := olds_early (n := M.rank i + 1) (fun j _ => follows u D new j) i (Nat.lt_succ_self _)
  exact h.trans (congrFun (congrArg (M.solve u) (funext hD.1)) i)

/-- The equation of `y` reads only variables before `y`, so it does not matter what stands in
place of the others. -/
theorem eqn_trunc (M : Model U ι V) (u : U) (y : ι) (s : (i : ι) → V i) :
    M.eqn u y (fun j _ => trunc M u s (M.rank y) j) = M.eqn u y (fun j _ => s j) := by
  congr 1
  funext j l
  exact ite_eq_left l

/-! ## A layer of variables -/

/-- Add the variables `ν` just before `y`. The equation of the added variable `a` is `g · · a`.
The new equation of `y` is `f`, which also reads the added variables. All of them see the old
variables before `y`, and actual values in place of the other old variables. The other
equations stay as they are. -/
noncomputable def addLayer (M : Model U ι V) (y : ι) (g : U → ((i : ι) → V i) → (a : ν) → V' a)
    (f : U → ((i : ι) → V i) → ((a : ν) → V' a) → V y) :
    Model U (ι ⊕ ν) (Sum.elim V V') where
  rank | .inl i => 2 * M.rank i + 1 | .inr _ => 2 * M.rank y
  eqn u k p := match k, p with
    | .inl i, p =>
      if q : i = y then
        q ▸ f u (fun j => if l : 2 * M.rank j + 1 < 2 * M.rank i + 1 then p (.inl j) l
            else M.actual u j)
          (fun a => p (.inr a) (by show 2 * M.rank y < 2 * M.rank i + 1; rw [q]; omega))
      else M.eqn u i (fun j l => p (.inl j)
        (by show 2 * M.rank j + 1 < 2 * M.rank i + 1; omega))
    | .inr a, p => g u (fun j => if l : 2 * M.rank j + 1 < 2 * M.rank y then p (.inl j) l
        else M.actual u j) a

section

variable (M : Model U ι V) (y : ι) (g : U → ((i : ι) → V i) → (a : ν) → V' a)
  (f : U → ((i : ι) → V i) → ((a : ν) → V' a) → V y) (u : U) {D : Act (Sum.elim V V')}

/-- The old variables keep their order. -/
theorem addLayer_order {i j : ι} :
    (addLayer M y g f).rank (.inl i) < (addLayer M y g f).rank (.inl j) ↔
      M.rank i < M.rank j := by
  show 2 * M.rank i + 1 < 2 * M.rank j + 1 ↔ _
  omega

/-- The equation of an added variable in a given state. -/
theorem addLayer_eqn_new (S : (k : ι ⊕ ν) → Sum.elim V V' k) (a : ν) :
    (addLayer M y g f).eqn u (.inr a) (fun k _ => S k) =
      g u (trunc M u (fun i => S (.inl i)) (M.rank y)) a := by
  show g u _ a = g u _ a
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank y by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 2 * M.rank i + 1 < 2 * M.rank y by omega)).trans
      (ite_eq_right l).symm

/-- The new equation of `y` in a given state. -/
theorem addLayer_eqn_outcome (S : (k : ι ⊕ ν) → Sum.elim V V' k) :
    (addLayer M y g f).eqn u (.inl y) (fun k _ => S k) =
      f u (trunc M u (fun i => S (.inl i)) (M.rank y)) (fun a => S (.inr a)) := by
  refine Eq.trans (dite_eq_left (show y = y from rfl)) ?_
  show f u _ _ = f u _ _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank y + 1 by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 2 * M.rank i + 1 < 2 * M.rank y + 1 by omega)).trans
      (ite_eq_right l).symm

/-- An added variable follows `g`, if it is not set. -/
theorem addLayer_new {a : ν} (h : D (.inr a) = none) :
    news (addLayer M y g f) u D a =
      g u (trunc M u (olds (addLayer M y g f) u D) (M.rank y)) a :=
  (Model.solve_free _ h).trans (addLayer_eqn_new M y g f u _ a)

/-- The outcome follows `f`, if it is not set. -/
theorem addLayer_outcome (h : D (.inl y) = none) :
    olds (addLayer M y g f) u D y =
      f u (trunc M u (olds (addLayer M y g f) u D) (M.rank y)) (news (addLayer M y g f) u D) :=
  (Model.solve_free _ h).trans (addLayer_eqn_outcome M y g f u _)

/-- The other old variables follow their old equations, if they are not set. -/
theorem addLayer_other {i : ι} (ne : i ≠ y) (h : D (.inl i) = none) :
    olds (addLayer M y g f) u D i = M.eqn u i (fun j _ => olds (addLayer M y g f) u D j) :=
  (Model.solve_free _ h).trans (dite_eq_right ne)

/-- The new model is a refinement if the new equations of the added variables and of `y`
together give `y` its old value. -/
theorem addLayer_refines (same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j)) :
    Refines (Sum.inl (α := ι)) (addLayer M y g f) M := by
  refine refines_of_olds (fun u D new j free => ?_)
  by_cases q : j = y
  · subst q
    rw [addLayer_outcome M j g f u free,
      show news (addLayer M j g f) u D = g u _ from funext fun a =>
        addLayer_new M j g f u (new a), same]
    congr 1
    funext k l
    exact ite_eq_left l
  · exact addLayer_other M y g f u q free

/-- The actual values of the added variables. -/
theorem addLayer_actual (same : ∀ u s, f u s (g u s) = M.eqn u y (fun j _ => s j)) (a : ν) :
    (addLayer M y g f).actual u (.inr a) = g u (M.actual u) a := by
  refine (addLayer_new M y g f u rfl).trans ?_
  congr 1
  funext i
  unfold trunc
  by_cases l : M.rank i < M.rank y
  · rw [ite_eq_left l]; exact (addLayer_refines M y g f same).actual u i
  · exact ite_eq_right l

end

/-! ## Two variables, one after the other -/

/-- The two added variables of `addTwo`. -/
inductive Two
  | first
  | second
  deriving DecidableEq

/-- The first added variable is not the second one. -/
theorem first_ne_second : (Sum.inr .first : ι ⊕ Two) ≠ .inr .second := nofun

/-- The second added variable is not the first one. -/
theorem second_ne_first : (Sum.inr .second : ι ⊕ Two) ≠ .inr .first := nofun

/-- The values of the two added variables. -/
abbrev TwoVal (T S : Type) : Two → Type
  | .first => T
  | .second => S

/-- Add two variables just before `y`. The equation of the first one is `g₁`. The equation of
the second one is `g₂`, which also reads the first one. The new equation of `y` is `f`, which
also reads both. All of them see the old variables before `y`, and actual values in place of
the other old variables. The other equations stay as they are. -/
noncomputable def addTwo (M : Model U ι V) (y : ι) {T S : Type}
    (g₁ : U → ((i : ι) → V i) → T) (g₂ : U → ((i : ι) → V i) → T → S)
    (f : U → ((i : ι) → V i) → T → S → V y) :
    Model U (ι ⊕ Two) (Sum.elim V (TwoVal T S)) where
  rank
    | .inl i => 3 * M.rank i + 2
    | .inr .first => 3 * M.rank y
    | .inr .second => 3 * M.rank y + 1
  eqn u k p := match k, p with
    | .inl i, p =>
      if q : i = y then
        q ▸ f u (fun j => if l : 3 * M.rank j + 2 < 3 * M.rank i + 2 then p (.inl j) l
            else M.actual u j)
          (p (.inr .first) (by show 3 * M.rank y < 3 * M.rank i + 2; rw [q]; omega))
          (p (.inr .second) (by show 3 * M.rank y + 1 < 3 * M.rank i + 2; rw [q]; omega))
      else M.eqn u i (fun j l => p (.inl j)
        (by show 3 * M.rank j + 2 < 3 * M.rank i + 2; omega))
    | .inr .first, p => g₁ u (fun j => if l : 3 * M.rank j + 2 < 3 * M.rank y then p (.inl j) l
        else M.actual u j)
    | .inr .second, p =>
      g₂ u (fun j => if l : 3 * M.rank j + 2 < 3 * M.rank y + 1 then p (.inl j) l
        else M.actual u j)
        (p (.inr .first) (by show 3 * M.rank y < 3 * M.rank y + 1; omega))

section

variable (M : Model U ι V) (y : ι) {T S : Type} (g₁ : U → ((i : ι) → V i) → T)
  (g₂ : U → ((i : ι) → V i) → T → S) (f : U → ((i : ι) → V i) → T → S → V y) (u : U)
  {D : Act (Sum.elim V (TwoVal T S))}

/-- The old variables keep their order. -/
theorem addTwo_order {i j : ι} :
    (addTwo M y g₁ g₂ f).rank (.inl i) < (addTwo M y g₁ g₂ f).rank (.inl j) ↔
      M.rank i < M.rank j := by
  show 3 * M.rank i + 2 < 3 * M.rank j + 2 ↔ _
  omega

/-- The equation of the first added variable in a given state. -/
theorem addTwo_eqn_first (Z : (k : ι ⊕ Two) → Sum.elim V (TwoVal T S) k) :
    (addTwo M y g₁ g₂ f).eqn u (.inr .first) (fun k _ => Z k) =
      g₁ u (trunc M u (fun i => Z (.inl i)) (M.rank y)) := by
  show g₁ u _ = g₁ u _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank y by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 3 * M.rank i + 2 < 3 * M.rank y by omega)).trans
      (ite_eq_right l).symm

/-- The equation of the second added variable in a given state. -/
theorem addTwo_eqn_second (Z : (k : ι ⊕ Two) → Sum.elim V (TwoVal T S) k) :
    (addTwo M y g₁ g₂ f).eqn u (.inr .second) (fun k _ => Z k) =
      g₂ u (trunc M u (fun i => Z (.inl i)) (M.rank y)) (Z (.inr .first)) := by
  show g₂ u _ _ = g₂ u _ _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank y + 1 by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 3 * M.rank i + 2 < 3 * M.rank y + 1 by omega)).trans
      (ite_eq_right l).symm

/-- The new equation of `y` in a given state. -/
theorem addTwo_eqn_outcome (Z : (k : ι ⊕ Two) → Sum.elim V (TwoVal T S) k) :
    (addTwo M y g₁ g₂ f).eqn u (.inl y) (fun k _ => Z k) =
      f u (trunc M u (fun i => Z (.inl i)) (M.rank y)) (Z (.inr .first)) (Z (.inr .second)) := by
  refine Eq.trans (dite_eq_left (show y = y from rfl)) ?_
  show f u _ _ _ = f u _ _ _
  congr 1
  funext i
  by_cases l : M.rank i < M.rank y
  · exact (dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank y + 2 by omega)).trans
      (ite_eq_left l).symm
  · exact (dite_eq_right (show ¬ 3 * M.rank i + 2 < 3 * M.rank y + 2 by omega)).trans
      (ite_eq_right l).symm

/-- The first added variable follows `g₁`, if it is not set. -/
theorem addTwo_first (h : D (.inr .first) = none) :
    news (addTwo M y g₁ g₂ f) u D .first =
      g₁ u (trunc M u (olds (addTwo M y g₁ g₂ f) u D) (M.rank y)) :=
  (Model.solve_free _ h).trans (addTwo_eqn_first M y g₁ g₂ f u _)

/-- The second added variable follows `g₂`, if it is not set. -/
theorem addTwo_second (h : D (.inr .second) = none) :
    news (addTwo M y g₁ g₂ f) u D .second =
      g₂ u (trunc M u (olds (addTwo M y g₁ g₂ f) u D) (M.rank y))
        (news (addTwo M y g₁ g₂ f) u D .first) :=
  (Model.solve_free _ h).trans (addTwo_eqn_second M y g₁ g₂ f u _)

/-- The outcome follows `f`, if it is not set. -/
theorem addTwo_outcome (h : D (.inl y) = none) :
    olds (addTwo M y g₁ g₂ f) u D y =
      f u (trunc M u (olds (addTwo M y g₁ g₂ f) u D) (M.rank y))
        (news (addTwo M y g₁ g₂ f) u D .first) (news (addTwo M y g₁ g₂ f) u D .second) :=
  (Model.solve_free _ h).trans (addTwo_eqn_outcome M y g₁ g₂ f u _)

/-- The other old variables follow their old equations, if they are not set. -/
theorem addTwo_other {i : ι} (ne : i ≠ y) (h : D (.inl i) = none) :
    olds (addTwo M y g₁ g₂ f) u D i =
      M.eqn u i (fun j _ => olds (addTwo M y g₁ g₂ f) u D j) :=
  (Model.solve_free _ h).trans (dite_eq_right ne)

/-- **Old variables before `y` do not notice the added variables.** They have the values that
the old model gives them, also if added variables are set. -/
theorem addTwo_early {i : ι} (l : M.rank i < M.rank y) :
    olds (addTwo M y g₁ g₂ f) u D i = M.solve u (fun j => D (.inl j)) i :=
  olds_early (n := M.rank y) (fun _ lj h =>
    addTwo_other M y g₁ g₂ f u (fun q => Nat.lt_irrefl _ (q ▸ lj)) h) i l

/-- What the added variables and `y` see of the old variables. -/
theorem addTwo_trunc : trunc M u (olds (addTwo M y g₁ g₂ f) u D) (M.rank y) =
    trunc M u (M.solve u (fun j => D (.inl j))) (M.rank y) := by
  funext i
  unfold trunc
  by_cases l : M.rank i < M.rank y
  · rw [ite_eq_left l, ite_eq_left l]
    exact addTwo_early M y g₁ g₂ f u l
  · rw [ite_eq_right l, ite_eq_right l]

/-- The new model is a refinement if the three new equations together give `y` its old
value. -/
theorem addTwo_refines
    (same : ∀ u s, f u s (g₁ u s) (g₂ u s (g₁ u s)) = M.eqn u y (fun j _ => s j)) :
    Refines (Sum.inl (α := ι)) (addTwo M y g₁ g₂ f) M := by
  refine refines_of_olds (fun u D new j free => ?_)
  by_cases q : j = y
  · subst q
    rw [addTwo_outcome M j g₁ g₂ f u free, addTwo_second M j g₁ g₂ f u (new _),
      addTwo_first M j g₁ g₂ f u (new _), same]
    congr 1
    funext k l
    exact ite_eq_left l
  · exact addTwo_other M y g₁ g₂ f u q free

end

end

end WhichStep.Structural
