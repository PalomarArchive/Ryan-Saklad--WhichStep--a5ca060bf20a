module

public import WhichStep.Structural.Older
public import WhichStep.Structural.Quantify

/-! # One range for all three versions

For every context `u` and every outcome `y`, choose a set of variables before `y` that are
to be blamed for `y`. Suppose that this set contains a member of every group of variables
before `y` that passes for `y` in the original model in the modified version. Then one
refinement blames exactly the chosen variables, in all contexts, for all outcomes and in
all three versions (`one_range`). This needs no finiteness. If ranks are distinct, the
condition is necessary for each of the versions (`someone_blamed`). Then the three versions
have the same range (`range_iff_all`), and the model has a refinement in which they agree
(`versions_agree`).

## The construction in words

Let `A u y` be the set of variables before `y` that are not to be blamed for `y`. Directly
before every variable `j`, add two *notes*, first the proposal for `j` and then the record
for `j`. A note has a list of values for the variables before `j`, a value for `j`, and
possibly a mark. No equation puts a mark on a note, and both notes list the current values.

* The variable `j` copies the value in its record.
* The value in the proposal is what the old equation of `j` gives, if every record before
  `j` has the value that the old equation gives for the current values. Otherwise it is the
  actual value of `j`.
* The value in the record is the value in the proposal, with two exceptions. In both of them
  it is a fixed nonactual value. The first one is that the proposal for `j` or a note for a
  variable before `j` has a mark. The second one is that the proposal has the actual value
  of `j`, but its list is not *plausible*: the current values before `j` cannot be explained
  by changes of members of `A u j`.

If only old variables are set, every record has the value that the old equation gives. So
the new model is a refinement.

Every variable before `y` outside `A u y` passes for `y` on its own. If it changes and the
other variables keep their actual values, then the list of actual values is not plausible.

No group inside `A u y` has a contingency. By condition (ii), the list in the proposal for
`y` is plausible whichever further variables are set back to their actual values. By
induction on the rank, it is then plausible in condition (i) too. Since `A u y` does not
pass in the original model, `y` has its actual value there, and condition (i) fails.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-! ## The construction -/

/-- A **note** for `j`. Only the values that it lists for variables before `j` matter. -/
structure Note (V : ι → Type) (j : ι) where
  /-- Whether the note has a mark. No equation puts one there. -/
  marked : Bool
  /-- A list of values for the old variables. -/
  list : (i : ι) → V i
  /-- A value for `j`. -/
  value : V j

/-- The added variables. Directly before `j` there are the proposal for `j` and then the
record for `j`. -/
inductive Extra (ι : Type)
  | proposal (j : ι)
  | record (j : ι)

/-- The values of the added variables. -/
abbrev ExtraVal (V : ι → Type) : Extra ι → Type
  | .proposal j => Note V j
  | .record j => Note V j

/-- When the list `q` is **plausible** at `i`, for current values `s`, records `K` and a
set `A` of variables that may have been changed. Let `j` be a variable before `i`. If `j`
is in `A`, then `q` lists the actual or the current value of `j`. If `j` is not in `A`,
then the current value of `j` is the one in `q`, or the actual one, or the one in the
record for `j`, and in the last case the list in this record is plausible at `j`. -/
def Plausible (M : Model U ι V) (u : U) (A : ι → Prop) (s : (i : ι) → V i)
    (K : (j : ι) → Note V j) (q : (i : ι) → V i) (i : ι) : Prop :=
  ∀ j, M.rank j < M.rank i →
    (A j → q j = M.actual u j ∨ q j = s j) ∧
    (¬ A j → s j = q j ∨ s j = M.actual u j ∨
      s j = (K j).value ∧ Plausible M u A s K (K j).list j)
termination_by M.rank i

/-- Every record before `y` has the value that the old equation gives for the current
values `s`. -/
def Current (M : Model U ι V) (u : U) (y : ι) (s : (i : ι) → V i)
    (K : (j : ι) → Note V j) : Prop :=
  ∀ j, M.rank j < M.rank y → (K j).value = M.eqn u j (fun i _ => s i)

/-- The proposal for `y` has a mark, or a note for a variable before `y` has one. Here `K`
are the records and `L` are the proposals. -/
def Marked (M : Model U ι V) (y : ι) (K L : (j : ι) → Note V j) : Prop :=
  (L y).marked = true ∨
    ∃ j, M.rank j < M.rank y ∧ ((K j).marked = true ∨ (L j).marked = true)

/-- The value in the proposal for `y`. It is what the old equation gives if every record
before `y` has the value that the old equation gives, and the actual value of `y` if not. -/
noncomputable def proposed (M : Model U ι V) (u : U) (y : ι) (s : (i : ι) → V i)
    (K : (j : ι) → Note V j) : V y :=
  if Current M u y s K then M.eqn u y (fun j _ => s j) else M.actual u y

/-- The value in the record for `y`. It is the value in the proposal, unless there is a
mark, or the value in the proposal is the actual one and the list in the proposal is not
plausible. In these two cases it is a nonactual value. -/
noncomputable def verdict (M : Model U ι V) (u : U) (A : ι → Prop) (y : ι)
    (s : (i : ι) → V i) (K L : (j : ι) → Note V j) : V y :=
  if Marked M y K L then other (M.actual u y)
  else if (L y).value ≠ M.actual u y then (L y).value
  else if Plausible M u A s K (L y).list y then M.actual u y
  else other (M.actual u y)

/-- The new model. The members of `A u y` are not to be blamed for `y`. Every old variable
copies the value in its record. -/
noncomputable def ranged (M : Model U ι V) (A : U → ι → ι → Prop) :
    Model U (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)) where
  rank
    | .inr (.proposal j) => 3 * M.rank j
    | .inr (.record j) => 3 * M.rank j + 1
    | .inl j => 3 * M.rank j + 2
  eqn u k p := match k, p with
    | .inr (.proposal j), p =>
      ⟨false,
        fun i => if l : 3 * M.rank i + 2 < 3 * M.rank j then p (.inl i) l else M.actual u i,
        proposed M u j
          (fun i => if l : 3 * M.rank i + 2 < 3 * M.rank j then p (.inl i) l
            else M.actual u i)
          (fun i => if l : 3 * M.rank i + 1 < 3 * M.rank j then p (.inr (.record i)) l
            else ⟨false, M.actual u, M.actual u i⟩)⟩
    | .inr (.record j), p =>
      ⟨false,
        fun i => if l : 3 * M.rank i + 2 < 3 * M.rank j + 1 then p (.inl i) l
          else M.actual u i,
        verdict M u (A u j) j
          (fun i => if l : 3 * M.rank i + 2 < 3 * M.rank j + 1 then p (.inl i) l
            else M.actual u i)
          (fun i => if l : 3 * M.rank i + 1 < 3 * M.rank j + 1 then p (.inr (.record i)) l
            else ⟨false, M.actual u, M.actual u i⟩)
          (fun i => if l : 3 * M.rank i < 3 * M.rank j + 1 then p (.inr (.proposal i)) l
            else ⟨false, M.actual u, M.actual u i⟩)⟩
    | .inl j, p =>
      (p (.inr (.record j)) (by show 3 * M.rank j + 1 < 3 * M.rank j + 2; omega)).value

/-! ## Plausible lists -/

section

variable {M : Model U ι V} {u : U} {A : ι → Prop} {y : ι}
  {s s' : (i : ι) → V i} {K K' L L' : (j : ι) → Note V j} {q : (i : ι) → V i} {i : ι}

/-- The recursive definition as an equivalence. -/
theorem plausible_iff : Plausible M u A s K q i ↔ ∀ j, M.rank j < M.rank i →
    (A j → q j = M.actual u j ∨ q j = s j) ∧
    (¬ A j → s j = q j ∨ s j = M.actual u j ∨
      s j = (K j).value ∧ Plausible M u A s K (K j).list j) := by
  rw [Plausible]

/-- The list of current values is plausible. -/
theorem plausible_current (h : ∀ j, M.rank j < M.rank i → q j = s j) :
    Plausible M u A s K q i :=
  plausible_iff.mpr fun j l => ⟨fun _ => .inr (h j l), fun _ => .inl (h j l).symm⟩

/-- Whether a list is plausible at `i` depends only on what comes before `i`. -/
theorem plausible_congr (hs : ∀ j, M.rank j < M.rank i → s' j = s j)
    (hK : ∀ j, M.rank j < M.rank i → K' j = K j) (h : Plausible M u A s K q i) :
    Plausible M u A s' K' q i := by
  have key : ∀ n i, M.rank i = n → ∀ q, (∀ j, M.rank j < M.rank i → s' j = s j) →
      (∀ j, M.rank j < M.rank i → K' j = K j) → Plausible M u A s K q i →
      Plausible M u A s' K' q i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi q hs hK h
      rw [plausible_iff] at h ⊢
      intro j l
      rw [hs j l, hK j l]
      refine ⟨(h j l).1, fun c => ((h j l).2 c).imp id (fun t => t.imp id (fun t => ⟨t.1, ?_⟩))⟩
      exact ih _ (hi ▸ l) j rfl _ (fun k lk => hs k (Nat.lt_trans lk l))
        (fun k lk => hK k (Nat.lt_trans lk l)) t.2
  exact key _ i rfl q hs hK h

/-- The proposed value depends only on what comes before `y`. -/
theorem proposed_congr (hs : ∀ j, M.rank j < M.rank y → s' j = s j)
    (hK : ∀ j, M.rank j < M.rank y → K' j = K j) :
    proposed M u y s' K' = proposed M u y s K := by
  have eqn : ∀ j, M.rank j ≤ M.rank y →
      M.eqn u j (fun i _ => s' i) = M.eqn u j (fun i _ => s i) := by
    intro j l
    congr 1; funext i li; exact hs i (Nat.lt_of_lt_of_le li l)
  have e : Current M u y s' K' = Current M u y s K := by
    refine propext ⟨fun h j l => ?_, fun h j l => ?_⟩
    · rw [← hK j l, ← eqn j (Nat.le_of_lt l)]; exact h j l
    · rw [hK j l, eqn j (Nat.le_of_lt l)]; exact h j l
  unfold proposed
  rw [e, eqn y (Nat.le_refl _)]

/-- The value in the record depends only on what comes before `y`. -/
theorem verdict_congr (hs : ∀ j, M.rank j < M.rank y → s' j = s j)
    (hK : ∀ j, M.rank j < M.rank y → K' j = K j)
    (hL : ∀ j, M.rank j ≤ M.rank y → L' j = L j) :
    verdict M u A y s' K' L' = verdict M u A y s K L := by
  have e₁ : Marked M y K' L' = Marked M y K L := by
    unfold Marked
    rw [hL y (Nat.le_refl _)]
    refine propext (or_congr Iff.rfl ⟨?_, ?_⟩)
    · rintro ⟨j, l, h⟩
      rw [hK j l, hL j (Nat.le_of_lt l)] at h; exact ⟨j, l, h⟩
    · rintro ⟨j, l, h⟩
      refine ⟨j, l, ?_⟩
      rw [hK j l, hL j (Nat.le_of_lt l)]; exact h
  have e₂ : Plausible M u A s' K' (L y).list y = Plausible M u A s K (L y).list y :=
    propext ⟨plausible_congr (fun j l => (hs j l).symm) (fun j l => (hK j l).symm),
      plausible_congr hs hK⟩
  unfold verdict
  rw [e₁, hL y (Nat.le_refl _), e₂]

/-- Without marks and with a plausible list, the record has the proposed value. -/
theorem verdict_proposed (calm : ¬ Marked M y K L)
    (p : Plausible M u A s K (L y).list y) : verdict M u A y s K L = (L y).value := by
  unfold verdict
  rw [ite_eq_right calm]
  by_cases h : (L y).value = M.actual u y
  · rw [ite_eq_right (fun n => n h), ite_eq_left p, h]
  · rw [ite_eq_left h]

/-- If the record has the actual value of `y`, then there is no mark, the proposed value is
the actual one, and the list in the proposal is plausible. -/
theorem verdict_actual (b : ∃ b, b ≠ M.actual u y)
    (h : verdict M u A y s K L = M.actual u y) :
    ¬ Marked M y K L ∧ (L y).value = M.actual u y ∧
      Plausible M u A s K (L y).list y := by
  unfold verdict at h
  by_cases c : Marked M y K L
  · rw [ite_eq_left c] at h; exact absurd h (other_ne b)
  · rw [ite_eq_right c] at h
    by_cases n : (L y).value = M.actual u y
    · rw [ite_eq_right (fun t => t n)] at h
      by_cases p : Plausible M u A s K (L y).list y
      · exact ⟨c, n, p⟩
      · rw [ite_eq_right p] at h; exact absurd h (other_ne b)
    · rw [ite_eq_left n] at h; exact absurd h n

end

/-! ## The equations of the new model -/

section

variable (M : Model U ι V) (A : U → ι → ι → Prop) (u : U)

/-- The proposals in the state that `D` produces. -/
noncomputable def props (D : Act (Sum.elim V (ExtraVal V))) : (j : ι) → Note V j :=
  fun j => news (ranged M A) u D (.proposal j)

/-- The records in the state that `D` produces. -/
noncomputable def recs (D : Act (Sum.elim V (ExtraVal V))) : (j : ι) → Note V j :=
  fun j => news (ranged M A) u D (.record j)

variable {D : Act (Sum.elim V (ExtraVal V))} {j : ι}

/-- The proposal for `j`, if it is not set. -/
theorem props_free (h : D (.inr (.proposal j)) = none) :
    props M A u D j = ⟨false, trunc M u (olds (ranged M A) u D) (M.rank j),
      proposed M u j (olds (ranged M A) u D) (recs M A u D)⟩ := by
  refine (Model.solve_free _ h).trans (congr (congrArg (Note.mk false) (funext fun i => ?_))
    (proposed_congr (fun i l => ?_) (fun i l => ?_)))
  · by_cases l : M.rank i < M.rank j
    · exact (dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank j by omega)).trans
        (ite_eq_left l).symm
    · exact (dite_eq_right (show ¬ 3 * M.rank i + 2 < 3 * M.rank j by omega)).trans
        (ite_eq_right l).symm
  · exact dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank j by omega)
  · exact dite_eq_left (show 3 * M.rank i + 1 < 3 * M.rank j by omega)

/-- The record for `j`, if it is not set. -/
theorem recs_free (h : D (.inr (.record j)) = none) :
    recs M A u D j = ⟨false, trunc M u (olds (ranged M A) u D) (M.rank j),
      verdict M u (A u j) j (olds (ranged M A) u D) (recs M A u D) (props M A u D)⟩ := by
  refine (Model.solve_free _ h).trans (congr (congrArg (Note.mk false) (funext fun i => ?_))
    (verdict_congr (fun i l => ?_) (fun i l => ?_) (fun i l => ?_)))
  · by_cases l : M.rank i < M.rank j
    · exact (dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank j + 1 by omega)).trans
        (ite_eq_left l).symm
    · exact (dite_eq_right (show ¬ 3 * M.rank i + 2 < 3 * M.rank j + 1 by omega)).trans
        (ite_eq_right l).symm
  · exact dite_eq_left (show 3 * M.rank i + 2 < 3 * M.rank j + 1 by omega)
  · exact dite_eq_left (show 3 * M.rank i + 1 < 3 * M.rank j + 1 by omega)
  · exact dite_eq_left (show 3 * M.rank i < 3 * M.rank j + 1 by omega)

/-- The variable `j` copies the value in its record, if it is not set. -/
theorem olds_free (h : D (.inl j) = none) :
    olds (ranged M A) u D j = (recs M A u D j).value :=
  Model.solve_free _ h

/-! ## The new model is a refinement -/

/-- If no added variable is set, every record has the value that the old equation gives
for the current values. -/
theorem recs_value (new : ∀ n, D (.inr n) = none) (j : ι) :
    (recs M A u D j).value = M.eqn u j (fun i _ => olds (ranged M A) u D i) := by
  have key : ∀ n j, M.rank j = n →
      (recs M A u D j).value = M.eqn u j (fun i _ => olds (ranged M A) u D i) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro j hj
      have current : Current M u j (olds (ranged M A) u D) (recs M A u D) :=
        fun i l => ih _ (hj ▸ l) i rfl
      have calm : ¬ Marked M j (recs M A u D) (props M A u D) := by
        rintro (m | ⟨i, _, m | m⟩)
        · rw [props_free M A u (new _)] at m; cases m
        · rw [recs_free M A u (new _)] at m; cases m
        · rw [props_free M A u (new _)] at m; cases m
      rw [recs_free M A u (new _)]
      refine (verdict_proposed calm ?_).trans ?_
      · rw [props_free M A u (new _)]
        exact plausible_current (fun i l => ite_eq_left l)
      · rw [props_free M A u (new _)]
        exact ite_eq_left current
  exact key _ j rfl

/-- **The new model is a refinement** of the original one. -/
theorem ranged_refines : Refines (Sum.inl (α := ι)) (ranged M A) M := by
  intro u d D hD i
  have new : ∀ n, D (.inr n) = none := fun n => hD.2 _ (fun _ q => by cases q)
  have : olds (ranged M A) u D = M.solve u d := by
    apply Model.solve_unique
    intro j
    cases hd : d j with
    | some v => exact Model.solve_set _ ((hD.1 j).trans hd)
    | none => exact (olds_free M A u ((hD.1 j).trans hd)).trans (recs_value M A u new j)
  exact congrFun this i

/-- The old variables have their old actual values. -/
theorem ranged_actual (i : ι) : (ranged M A).actual u (.inl i) = M.actual u i :=
  (ranged_refines M A).actual u i

/-- The actual value of a note for `j`: the list of actual values, the actual value of `j`,
and no mark. -/
theorem note_actual (j : ι) :
    (ranged M A).actual u (.inr (.proposal j)) = ⟨false, M.actual u, M.actual u j⟩ ∧
    (ranged M A).actual u (.inr (.record j)) = ⟨false, M.actual u, M.actual u j⟩ := by
  have old_ : olds (ranged M A) u (fun _ => none) = M.actual u :=
    funext (ranged_actual M A u)
  have list : trunc M u (olds (ranged M A) u (fun _ => none)) (M.rank j) = M.actual u := by
    rw [old_]
    funext i
    unfold trunc
    by_cases l : M.rank i < M.rank j
    · exact ite_eq_left l
    · exact ite_eq_right l
  have value : ∀ i, (recs M A u (fun _ => none) i).value = M.eqn u i (fun k _ => M.actual u k) :=
    fun i => by rw [recs_value M A u (fun _ => rfl), old_]
  have own := (value j).trans (actual_eqn M u j).symm
  constructor
  · refine (props_free M A u (D := fun _ => none) rfl).trans ?_
    rw [list, old_]
    exact congrArg (Note.mk false _)
      ((ite_eq_left fun i _ => value i).trans (actual_eqn M u j).symm)
  · have e := recs_free M A u (D := fun _ => none) (j := j) rfl
    refine e.trans ?_
    rw [e] at own
    rw [list]
    exact congrArg (Note.mk false _) own

/-! ## Every other variable passes on its own -/

/-- The variables that matter to `y`: the old variables before `y`, their notes, and the
notes for `y`. -/
def Near (M : Model U ι V) (y : ι) : ι ⊕ Extra ι → Prop
  | .inl j => M.rank j < M.rank y
  | .inr (.proposal j) => M.rank j < M.rank y ∨ j = y
  | .inr (.record j) => M.rank j < M.rank y ∨ j = y

/-- An old variable `x` before `y` outside `A u y` passes for `y` on its own. Change it and
hold all other variables, except `y` and its record, at their actual values. The list of
actual values is then not plausible. -/
theorem old_alone {x y : ι} (l : M.rank x < M.rank y) (hx : ¬ A u y x)
    (tx : ∃ a, a ≠ M.actual u x) (ty : ∃ b, b ≠ M.actual u y) :
    Passes (ranged M A) u (Keeps (ranged M A) u (.inl y)) (fun k => k = .inl x) := by
  have xy : x ≠ y := fun q => Nat.lt_irrefl _ (q ▸ l)
  let D : Act (Sum.elim V (ExtraVal V)) := fun k => match k with
    | .inl i => if i = x then some (other (M.actual u i)) else if i = y then none
        else some (M.actual u i)
    | .inr (.proposal i) => some ⟨false, M.actual u, M.actual u i⟩
    | .inr (.record i) => if i = y then none else some ⟨false, M.actual u, M.actual u i⟩
  have Dy : D (.inl y) = none := (ite_eq_right (Ne.symm xy)).trans (ite_eq_left rfl)
  refine ⟨D, ?_, fun q => ?_⟩
  · rintro (i | i | i)
    · by_cases ix : i = x
      · exact .inl (congrArg Sum.inl ix)
      · by_cases iy : i = y
        · exact .inr (.inl ((ite_eq_right ix).trans (ite_eq_left iy)))
        · exact .inr (.inr ((ite_eq_right ix).trans ((ite_eq_right iy).trans
            (congrArg some (ranged_actual M A u i).symm))))
    · exact .inr (.inr (congrArg some (note_actual M A u i).1.symm))
    · by_cases iy : i = y
      · exact .inr (.inl (ite_eq_left iy))
      · exact .inr (.inr ((ite_eq_right iy).trans
          (congrArg some (note_actual M A u i).2.symm)))
  · have q : olds (ranged M A) u D y = M.actual u y := q.trans (ranged_actual M A u y)
    rw [olds_free M A u Dy,
      recs_free M A u (show D (.inr (.record y)) = none from ite_eq_left rfl)] at q
    have p := (verdict_actual ty q).2.2
    have py : props M A u D y = ⟨false, M.actual u, M.actual u y⟩ := Model.solve_set _ rfl
    have rx : recs M A u D x = ⟨false, M.actual u, M.actual u x⟩ :=
      Model.solve_set _ (ite_eq_right xy)
    have sx : olds (ranged M A) u D x = other (M.actual u x) :=
      Model.solve_set _ (show D (.inl x) = _ from ite_eq_left rfl)
    rw [py] at p
    have t := (plausible_iff.mp p x l).2 hx
    rw [sx, rx] at t
    exact other_ne tx (t.elim id (fun t => t.elim id And.left))

/-- Every note that matters to `y` passes for `y` on its own. Put a mark on it, or let the
record for `y` have another value. -/
theorem note_alone {y : ι} {n : Extra ι} (near : Near M y (.inr n))
    (ty : ∃ b, b ≠ M.actual u y) :
    Passes (ranged M A) u (Keeps (ranged M A) u (.inl y)) (fun k => k = .inr n) := by
  let D : Act (Sum.elim V (ExtraVal V)) := fun k => match k with
    | .inl _ => none
    | .inr (.proposal i) => if .proposal i = n then some ⟨true, M.actual u, M.actual u i⟩
        else none
    | .inr (.record i) => if .record i = n then some ⟨true, M.actual u, other (M.actual u i)⟩
        else none
  refine ⟨D, ?_, fun q => ?_⟩
  · rintro (i | i | i)
    · exact .inr (.inl rfl)
    · by_cases t : .proposal i = n
      · exact .inl (congrArg Sum.inr t)
      · exact .inr (.inl (ite_eq_right t))
    · by_cases t : .record i = n
      · exact .inl (congrArg Sum.inr t)
      · exact .inr (.inl (ite_eq_right t))
  · have q : olds (ranged M A) u D y = M.actual u y := q.trans (ranged_actual M A u y)
    rw [olds_free M A u rfl] at q
    by_cases t : .record y = n
    · have e : recs M A u D y = ⟨true, M.actual u, other (M.actual u y)⟩ :=
        Model.solve_set _ (ite_eq_left t)
      rw [e] at q
      exact other_ne ty q
    · rw [recs_free M A u (show D (.inr (.record y)) = none from ite_eq_right t)] at q
      apply (verdict_actual ty q).1
      cases n with
      | proposal j =>
        have e : (props M A u D j).marked = true := congrArg Note.marked
          (show props M A u D j = _ from Model.solve_set _ (ite_eq_left rfl))
        rcases near with l | rfl
        · exact .inr ⟨j, l, .inr e⟩
        · exact .inl e
      | record j =>
        have e : (recs M A u D j).marked = true := congrArg Note.marked
          (show recs M A u D j = _ from Model.solve_set _ (ite_eq_left rfl))
        exact .inr ⟨j, near.resolve_right (fun q => t (by rw [q])), .inl e⟩

/-! ## No group inside `A u y` has a contingency -/

/-- The situation that this section excludes. The group `G` does not contain `y`, and all
its members that matter to `y` are old variables in `A u y`. It has the contingency `w`,
and with the values `c` it changes `y` in condition (i). -/
structure Escape (y : ι) (G : ι ⊕ Extra ι → Prop)
    (c : (k : ι ⊕ Extra ι) → Sum.elim V (ExtraVal V) k)
    (w : Act (Sum.elim V (ExtraVal V))) : Prop where
  outcome : ¬ G (.inl y)
  inside : ∀ k, G k → Near M y k → ∃ i, k = .inl i ∧ A u y i
  contingency : Contingency (ranged M A) u G (.inl y) w
  changes : olds (ranged M A) u (setGroup G c w) y ≠ M.actual u y

section

variable {M A u} {y : ι} {G : ι ⊕ Extra ι → Prop}
  {c : (k : ι ⊕ Extra ι) → Sum.elim V (ExtraVal V) k} {w : Act (Sum.elim V (ExtraVal V))}
  {Z : ι ⊕ Extra ι → Prop}

/-- The intervention in condition (ii) that sets the group and the further variables in `Z`
back to their actual values. -/
noncomputable abbrev back (M : Model U ι V) (A : U → ι → ι → Prop) (u : U)
    (G : ι ⊕ Extra ι → Prop) (w : Act (Sum.elim V (ExtraVal V))) (Z : ι ⊕ Extra ι → Prop) :
    Act (Sum.elim V (ExtraVal V)) :=
  reset (ranged M A) u G w (fun _ => True) Z

/-- The group contains no note that matters to `y`. -/
theorem Escape.note (h : Escape M A u y G c w) {n : Extra ι} (near : Near M y (.inr n)) :
    ¬ G (.inr n) := by
  intro g
  obtain ⟨_, q, _⟩ := h.inside _ g near
  cases q

/-- The group contains no variable before `y` outside `A u y`. -/
theorem Escape.old (h : Escape M A u y G c w) {j : ι} (l : M.rank j < M.rank y)
    (a : ¬ A u y j) : ¬ G (.inl j) := by
  intro g
  obtain ⟨i, q, hi⟩ := h.inside (.inl j) g l
  cases q; exact a hi

/-- By condition (ii), the record for `y` has the actual value of `y`, if `Z` does not
contain `y`. -/
theorem Escape.keeps (h : Escape M A u y G c w) (hy : ¬ Z (.inl y)) :
    (recs M A u (back M A u G w Z) y).value = M.actual u y :=
  (olds_free M A u (reset_free h.outcome (h.contingency.others _ (.inr rfl)) hy)).symm.trans
    ((h.contingency.safe Z).trans (ranged_actual M A u y))

/-- In condition (i), `y` copies the value in its record. -/
theorem Escape.copies (h : Escape M A u y G c w) :
    olds (ranged M A) u (setGroup G c w) y = (recs M A u (setGroup G c w) y).value :=
  olds_free M A u ((ite_eq_right h.outcome).trans (h.contingency.others _ (.inr rfl)))

/-- The contingency does not set the record for `y`. Otherwise `y` would have the same value
in condition (i) and in condition (ii). -/
theorem Escape.record (h : Escape M A u y G c w) : w (.inr (.record y)) = none := by
  cases hr : w (.inr (.record y)) with
  | none => rfl
  | some r =>
    have e := h.contingency.kept hr c
    have e₁ : recs M A u (setGroup G c w) y = r := e.1
    have e₂ : recs M A u (back M A u G w (fun _ => False)) y = r := e.2 _
    refine absurd (h.copies.trans ?_) h.changes
    rw [e₁, ← e₂]
    exact h.keeps id

/-- **What condition (ii) says.** Let `Z` contain neither `y` nor its record. Then there is
no mark, the proposal for `y` has the actual value of `y`, and its list is plausible. -/
theorem Escape.test (h : Escape M A u y G c w) (hy : ¬ Z (.inl y))
    (hr : ¬ Z (.inr (.record y))) :
    ¬ Marked M y (recs M A u (back M A u G w Z)) (props M A u (back M A u G w Z)) ∧
      (props M A u (back M A u G w Z) y).value = M.actual u y ∧
      Plausible M u (A u y) (olds (ranged M A) u (back M A u G w Z))
        (recs M A u (back M A u G w Z)) (props M A u (back M A u G w Z) y).list y := by
  have t := h.keeps hy
  rw [recs_free M A u (reset_free (h.note (.inr rfl)) h.record hr)] at t
  exact verdict_actual ⟨_, h.changes⟩ t

/-- There is no mark in condition (i) either. -/
theorem Escape.calm (h : Escape M A u y G c w) :
    ¬ Marked M y (recs M A u (setGroup G c w)) (props M A u (setGroup G c w)) := by
  have markRec : ∀ j, M.rank j < M.rank y → (recs M A u (setGroup G c w) j).marked = true →
      (recs M A u (back M A u G w (fun _ => False)) j).marked = true := by
    intro j l m
    cases hr : w (.inr (.record j)) with
    | none =>
      rw [recs_free M A u ((ite_eq_right (h.note (n := .record j) (.inl l))).trans hr)] at m
      cases m
    | some r =>
      have e := h.contingency.kept hr c
      rw [show recs M A u (setGroup G c w) j = r from e.1] at m
      rw [show recs M A u (back M A u G w (fun _ => False)) j = r from e.2 _]
      exact m
  have markProp : ∀ j, M.rank j < M.rank y ∨ j = y →
      (props M A u (setGroup G c w) j).marked = true →
      (props M A u (back M A u G w (fun _ => False)) j).marked = true := by
    intro j l m
    cases hr : w (.inr (.proposal j)) with
    | none =>
      rw [props_free M A u ((ite_eq_right (h.note (n := .proposal j) l)).trans hr)] at m
      cases m
    | some r =>
      have e := h.contingency.kept hr c
      rw [show props M A u (setGroup G c w) j = r from e.1] at m
      rw [show props M A u (back M A u G w (fun _ => False)) j = r from e.2 _]
      exact m
  refine fun m => (h.test (Z := fun _ => False) id id).1 ?_
  exact m.imp (markProp y (.inr rfl)) (fun ⟨j, l, m⟩ =>
    ⟨j, l, m.imp (markRec j l) (markProp j (.inl l))⟩)

/-- Whether a list is plausible at `i` in condition (ii) depends only on which variables
before the notes for `i` are set back to their actual values. -/
theorem plausible_back {B : ι → Prop} {Z' : ι ⊕ Extra ι → Prop} {i : ι} {q : (i : ι) → V i}
    (same : ∀ k, (ranged M A).rank k < 3 * M.rank i → (Z k ↔ Z' k))
    (p : Plausible M u B (olds (ranged M A) u (back M A u G w Z'))
      (recs M A u (back M A u G w Z')) q i) :
    Plausible M u B (olds (ranged M A) u (back M A u G w Z))
      (recs M A u (back M A u G w Z)) q i :=
  plausible_congr
    (fun k l => reset_local same (.inl k) (show 3 * M.rank k + 2 < 3 * M.rank i by omega))
    (fun k l => reset_local same (.inr (.record k))
      (show 3 * M.rank k + 1 < 3 * M.rank i by omega)) p

/-- **From condition (ii) to condition (i).** Let `i` be `y` or a variable before `y`. If a
list is plausible at `i` in condition (ii), whichever further variables are set back to
their actual values, then it is plausible at `i` in condition (i). -/
theorem Escape.transfer (h : Escape M A u y G c w) {i : ι} (l : M.rank i ≤ M.rank y)
    {q : (i : ι) → V i}
    (all : ∀ Z, ¬ Z (.inl y) → ¬ Z (.inr (.record y)) →
      Plausible M u (A u y) (olds (ranged M A) u (back M A u G w Z))
        (recs M A u (back M A u G w Z)) q i) :
    Plausible M u (A u y) (olds (ranged M A) u (setGroup G c w))
      (recs M A u (setGroup G c w)) q i := by
  have key : ∀ n i, M.rank i = n → M.rank i ≤ M.rank y → ∀ q : (i : ι) → V i,
      (∀ Z, ¬ Z (.inl y) → ¬ Z (.inr (.record y)) →
        Plausible M u (A u y) (olds (ranged M A) u (back M A u G w Z))
          (recs M A u (back M A u G w Z)) q i) →
      Plausible M u (A u y) (olds (ranged M A) u (setGroup G c w))
        (recs M A u (setGroup G c w)) q i := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i hi hiy q all
      rw [plausible_iff]
      intro j lj
      have ly : M.rank j < M.rank y := Nat.lt_of_lt_of_le lj hiy
      have jy : j ≠ y := fun t => Nat.lt_irrefl _ (t ▸ ly)
      have here := fun Z hy hr => plausible_iff.mp (all Z hy hr) j lj
      constructor
      · intro a
        cases hw : w (.inl j) with
        | some v =>
          -- the contingency sets `j`
          have e := h.contingency.kept hw c
          have e : olds (ranged M A) u (setGroup G c w) j =
              olds (ranged M A) u (back M A u G w (fun _ => False)) j := e.1.trans (e.2 _).symm
          rw [e]
          exact (here _ id id).1 a
        | none =>
          -- give `j` its actual value
          left
          have e : olds (ranged M A) u (back M A u G w (fun k => k = .inl j)) j =
              M.actual u j := by
            refine Eq.trans ?_ (ranged_actual M A u j)
            by_cases g : G (.inl j)
            · exact Model.solve_set _ (reset_group g)
            · exact Model.solve_set _ (reset_back g hw rfl)
          exact ((here (fun k => k = .inl j) (fun t => jy (Sum.inl.inj t).symm)
            (fun t => by cases t)).1 a).elim id (fun t => t.trans e)
      · intro a
        have g := h.old ly a
        have gr : ¬ G (.inr (.record j)) := h.note (.inl ly)
        cases hw : w (.inl j) with
        | some v =>
          -- the contingency sets `j` to `v`
          have e := h.contingency.kept hw c
          have e₁ : olds (ranged M A) u (setGroup G c w) j = v := e.1
          have e₂ : ∀ Z, olds (ranged M A) u (back M A u G w Z) j = v := e.2
          rw [e₁]
          by_cases vq : v = q j
          · exact .inl vq
          by_cases va : v = M.actual u j
          · exact .inr (.inl va)
          have rest := fun Z hy hr => (((here Z hy hr).2 a).resolve_left
            (fun t => vq ((e₂ Z).symm.trans t))).resolve_left
            (fun t => va ((e₂ Z).symm.trans t))
          cases hr : w (.inr (.record j)) with
          | none =>
            -- give the record its actual value
            refine absurd ?_ va
            have e : recs M A u (back M A u G w (fun k => k = .inr (.record j))) j =
                ⟨false, M.actual u, M.actual u j⟩ :=
              (Model.solve_set _ (show back M A u G w (fun k => k = .inr (.record j))
                (.inr (.record j)) = _ from reset_back gr hr rfl)).trans (note_actual M A u j).2
            have t := (rest (fun k => k = .inr (.record j)) (fun t => by cases t)
              (fun t => by cases t; exact jy rfl)).1
            rw [e₂, e] at t
            exact t
          | some r =>
            -- the contingency sets the record as well
            have e := h.contingency.kept hr c
            have r₁ : recs M A u (setGroup G c w) j = r := e.1
            have r₂ : ∀ Z, recs M A u (back M A u G w Z) j = r := e.2
            right; right
            rw [r₁]
            refine ⟨?_, ih _ (hi ▸ lj) j rfl (Nat.le_of_lt ly) _ (fun Z hy hr => ?_)⟩
            · have t := (rest (fun _ => False) id id).1
              rw [e₂, r₂] at t
              exact t
            · have t := (rest Z hy hr).2
              rw [r₂] at t
              exact t
        | none =>
          -- `j` copies its record
          have e₁ : olds (ranged M A) u (setGroup G c w) j =
              (recs M A u (setGroup G c w) j).value :=
            olds_free M A u ((ite_eq_right g).trans hw)
          cases hr : w (.inr (.record j)) with
          | none =>
            -- the record lists the current values
            right; right
            refine ⟨e₁, ?_⟩
            rw [recs_free M A u ((ite_eq_right gr).trans hr)]
            exact plausible_current (fun k lk => ite_eq_left lk)
          | some r =>
            have e := h.contingency.kept hr c
            have r₁ : recs M A u (setGroup G c w) j = r := e.1
            have r₂ : ∀ Z, recs M A u (back M A u G w Z) j = r := e.2
            by_cases vq : olds (ranged M A) u (setGroup G c w) j = q j
            · exact .inl vq
            by_cases va : olds (ranged M A) u (setGroup G c w) j = M.actual u j
            · exact .inr (.inl va)
            right; right
            refine ⟨e₁, ?_⟩
            rw [r₁]
            refine ih _ (hi ▸ lj) j rfl (Nat.le_of_lt ly) _ (fun Z hy hr => ?_)
            -- it does not matter at `j` whether `j` itself gets its actual value
            let Z' : ι ⊕ Extra ι → Prop := fun k => Z k ∧ k ≠ .inl j
            have e₂ : olds (ranged M A) u (back M A u G w Z') j =
                olds (ranged M A) u (setGroup G c w) j := by
              rw [e₁, r₁, ← r₂ Z']
              exact olds_free M A u (show back M A u G w Z' (.inl j) = none
                from reset_free g hw (fun t => t.2 rfl))
            have t := (((here Z' (fun t => hy t.1) (fun t => hr t.1)).2 a).resolve_left
              (fun t => vq (e₂.symm.trans t))).resolve_left (fun t => va (e₂.symm.trans t))
            have p := t.2
            rw [r₂] at p
            refine plausible_back (fun k lk => ⟨fun t => ⟨t, fun e => ?_⟩, fun t => t.1⟩) p
            rw [e] at lk
            have lk : 3 * M.rank j + 2 < 3 * M.rank j := lk
            omega
  exact key _ i rfl l q all

end

/-- **No group inside `A u y` has a contingency.** Suppose that `A u y` does not pass for
`y` in the original model in the modified version. Let `G` be a group without `y`, and
let all its members that matter to `y` be old variables in `A u y`. Then `G` does not pass
for `y` in the new model, not even in the original version. -/
theorem none_inside {y : ι} (no : ¬ Passes M u (Keeps M u y) (A u y))
    {G : ι ⊕ Extra ι → Prop} (hy : ¬ G (.inl y))
    (sub : ∀ k, G k → Near M y k → ∃ i, k = .inl i ∧ A u y i) :
    ¬ Version.original.Passes (ranged M A) u G (.inl y) := by
  rintro ⟨w, h⟩
  obtain ⟨c, hc⟩ := h.changes
  have h : Escape M A u y G c w :=
    ⟨hy, sub, h, fun q => hc (q.trans (ranged_actual M A u y).symm)⟩
  apply h.changes
  rw [h.copies, recs_free M A u
    ((ite_eq_right (h.note (n := .record y) (.inr rfl))).trans h.record)]
  show verdict M u (A u y) y _ _ _ = _
  cases hw : w (.inr (.proposal y)) with
  | some v =>
    -- the contingency sets the proposal for `y`
    have e := h.contingency.kept hw c
    have e₁ : props M A u (setGroup G c w) y = v := e.1
    have e₂ : ∀ Z, props M A u (back M A u G w Z) y = v := e.2
    have p := h.transfer (Nat.le_refl _) (q := v.list) (fun Z hy hr => by
      have t := (h.test hy hr).2.2
      rw [e₂] at t; exact t)
    have a := (h.test (Z := fun _ => False) id id).2.1
    rw [e₂] at a
    rw [verdict_proposed h.calm (by rw [e₁]; exact p), e₁]
    exact a
  | none =>
    -- the proposal for `y` lists the current values, and the actual list is plausible
    have p := h.transfer (Nat.le_refl _) (q := M.actual u) (fun Z hy hr => by
      let Z' : ι ⊕ Extra ι → Prop := fun k => Z k ∨ k = .inr (.proposal y)
      have e : props M A u (back M A u G w Z') y = ⟨false, M.actual u, M.actual u y⟩ :=
        (Model.solve_set _ (show back M A u G w Z' (.inr (.proposal y)) = _
          from reset_back (h.note (.inr rfl)) hw (.inr rfl))).trans (note_actual M A u y).1
      have t := (h.test (Z := Z') (fun t => t.elim hy (fun t => by cases t))
        (fun t => t.elim hr (fun t => by cases t))).2.2
      rw [e] at t
      refine plausible_back (fun k lk => ⟨.inl, fun t => t.resolve_right fun e => ?_⟩) t
      rw [e] at lk
      exact Nat.lt_irrefl (3 * M.rank y) lk)
    have e := props_free M A u (show setGroup G c w (.inr (.proposal y)) = none
      from (ite_eq_right (h.note (n := .proposal y) (.inr rfl))).trans hw)
    rw [verdict_proposed h.calm
      (by rw [e]; exact plausible_current (fun k lk => ite_eq_left lk)), e]
    by_cases current : Current M u y (olds (ranged M A) u (setGroup G c w))
        (recs M A u (setGroup G c w))
    · refine (ite_eq_left current).trans (lawful_keeps M u no fun j l a => ?_)
      rcases (plausible_iff.mp p j l).2 a with t | t | t
      · exact .inl t
      · exact .inl t
      · exact .inr (t.1.trans (current j l))
    · exact ite_eq_right current

/-- In the new model, and in each of the three versions, a cause of `y` consists of one
variable that passes for `y` on its own in the modified version. If this is an old
variable, it is before `y` and outside `A u y`. -/
theorem cause_single {v : Version} {y : ι} {G : ι ⊕ Extra ι → Prop}
    (no : ¬ Passes M u (Keeps M u y) (A u y))
    (two : ∀ i, M.rank i < M.rank y → ¬ A u y i → ∃ a, a ≠ M.actual u i)
    (h : v.Cause (ranged M A) u G (.inl y)) :
    ∃ k, (G = fun j => j = k) ∧ Version.modified.Passes (ranged M A) u (fun j => j = k) (.inl y) ∧
      ∀ i, k = .inl i → M.rank i < M.rank y ∧ ¬ A u y i := by
  have ex : ∃ k, G k ∧ Near M y k ∧ ¬ ∃ i, k = .inl i ∧ A u y i :=
    Classical.byContradiction fun n => none_inside M A u no h.1
      (fun k g l => Classical.byContradiction fun t => n ⟨k, g, l, t⟩) (Version.to_original h.2.1)
  obtain ⟨k, g, near, hk⟩ := ex
  obtain ⟨_, _, _, _, ty⟩ := Version.member h.2.1 h.1
  rw [ranged_actual] at ty
  have p : Version.modified.Passes (ranged M A) u (fun j => j = k) (.inl y) := by
    cases k with
    | inl i =>
      have hi : ¬ A u y i := fun a => hk ⟨i, rfl, a⟩
      exact old_alone M A u near hi (two i near hi) ty
    | inr n => exact note_alone M A u near ty
  refine ⟨k, h.alone g (v.of_modified p), p, ?_⟩
  rintro i rfl
  exact ⟨near, fun a => hk ⟨i, rfl, a⟩⟩

end

/-! ## One range for all three versions -/

/-- **One range for all three versions, for all outcomes at once.** For every context `u`
and every variable `y`, let `S u y` be a set of variables before `y`. Suppose that `S u y`
contains a member of every group of variables before `y` that passes for `y` in the
original model in the modified version. Then one refinement, with two added variables for
each old one, has the following properties in every context `u`, for every old variable
`y` and in all three versions. The old variables that belong to a cause of `y` are exactly
the members of `S u y`, and each of them is a cause on its own. Moreover the three
versions have the same causes of `y`.

A member of `S u y` and `y` itself must each have a value that is not their actual one. -/
theorem one_range (M : Model U ι V) (S : U → ι → ι → Prop)
    (before : ∀ u y i, S u y i → M.rank i < M.rank y)
    (two : ∀ u y i, S u y i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    (meets : ∀ u y (G : ι → Prop), (∀ i, G i → M.rank i < M.rank y) →
      Passes M u (Keeps M u y) G → ∃ i, G i ∧ S u y i) :
    ∃ N : Model U (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (v : Version) (u : U) (y : ι),
        (∀ i, v.Blames N u (.inl i) (.inl y) ↔ S u y i) ∧
        (∀ i, S u y i → v.Cause N u (fun k => k = .inl i) (.inl y)) ∧
        ∀ G, v.Cause N u G (.inl y) ↔ Version.modified.Cause N u G (.inl y) := by
  let A : U → ι → ι → Prop := fun u y i => M.rank i < M.rank y ∧ ¬ S u y i
  have mem : ∀ {u y i}, M.rank i < M.rank y → ¬ A u y i → S u y i :=
    fun l a => Classical.byContradiction fun n => a ⟨l, n⟩
  refine ⟨ranged M A, ranged_refines M A, fun v u y => ?_⟩
  have single := fun (v : Version) (G : ι ⊕ Extra ι → Prop) =>
    cause_single M A u (v := v) (y := y) (G := G)
      (fun p => by
        obtain ⟨i, a, hi⟩ := meets u y _ (fun _ a => a.1) p
        exact a.2 hi)
      (fun i l a => (two u y i (mem l a)).1)
  have cause : ∀ i, S u y i → v.Cause (ranged M A) u (fun k => k = .inl i) (.inl y) :=
    fun i hi => (Version.single
      (fun q => Nat.lt_irrefl _ (Sum.inl.inj q ▸ before u y i hi))).mpr
      (v.of_modified (old_alone M A u (before u y i hi) (fun a => a.2 hi)
        (two u y i hi).1 (two u y i hi).2))
  have same : ∀ (v v' : Version) G, v.Cause (ranged M A) u G (.inl y) →
      v'.Cause (ranged M A) u G (.inl y) := by
    intro v v' G h
    obtain ⟨k, rfl, p, _⟩ := single v G h
    exact (Version.single (fun q => h.1 q.symm)).mpr (v'.of_modified p)
  refine ⟨fun i => ⟨?_, fun hi => ⟨_, cause i hi, rfl⟩⟩, cause,
    fun G => ⟨same v .modified G, same .modified v G⟩⟩
  rintro ⟨G, h, hi⟩
  obtain ⟨k, rfl, _, old_⟩ := single v G h
  exact mem (old_ i hi.symm).1 (old_ i hi.symm).2

/-- **One range for all three versions, for one outcome.** Fix an outcome `y`. For every
context `u`, let `S u` be a set of variables before `y` that contains a member of every
group of variables before `y` that passes for `y` in the original model in the modified
version. Then one refinement has the following property in every context `u` and in all
three versions: the old variables that belong to a cause of `y` are exactly the members of
`S u`, and each of them is a cause on its own. -/
theorem one_range_for (M : Model U ι V) (y : ι) (S : U → ι → Prop)
    (before : ∀ u i, S u i → M.rank i < M.rank y)
    (two : ∀ u i, S u i → (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y)
    (meets : ∀ u (G : ι → Prop), (∀ i, G i → M.rank i < M.rank y) →
      Passes M u (Keeps M u y) G → ∃ i, G i ∧ S u i) :
    ∃ N : Model U (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (v : Version) (u : U),
        (∀ i, v.Blames N u (.inl i) (.inl y) ↔ S u i) ∧
        ∀ i, S u i → v.Cause N u (fun k => k = .inl i) (.inl y) := by
  -- for the other outcomes, blame whatever can be blamed
  let S' : U → ι → ι → Prop := fun u z i => (z = y → S u i) ∧ M.rank i < M.rank z ∧
    (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u z
  have eq : ∀ u i, S' u y i ↔ S u i := fun u i =>
    ⟨fun h => h.1 rfl, fun h => ⟨fun _ => h, before u i h, two u i h⟩⟩
  obtain ⟨N, ref, h⟩ := one_range M S' (fun _ _ _ h => h.2.1) (fun _ _ _ h => h.2.2)
    (fun u z G hG p => by
      by_cases q : z = y
      · subst q
        obtain ⟨i, hi, s⟩ := meets u G hG p
        exact ⟨i, hi, (eq u i).mpr s⟩
      · obtain ⟨i, hi, t⟩ := Version.member (v := .modified) p
          (fun g => Nat.lt_irrefl _ (hG z g))
        exact ⟨i, hi, fun r => absurd r q, t⟩)
  exact ⟨N, ref, fun v u => ⟨fun i => ((h v u y).1 i).trans (eq u i),
    fun i s => (h v u y).2.1 i ((eq u i).mpr s)⟩⟩

/-- A group with a given property contains a group that is minimal with this property,
if the members have distinct ranks below some bound. The property need not pass to
larger groups. -/
theorem minimal_group {ι : Type} (rank : ι → Nat) (total : ∀ i j, rank i = rank j → i = j)
    (n : Nat) : ∀ (P : (ι → Prop) → Prop) (G : ι → Prop), (∀ i, G i → rank i < n) → P G →
      ∃ D : ι → Prop, (∀ i, D i → G i) ∧ P D ∧
        ∀ D' : ι → Prop, (∀ i, D' i → D i) → P D' → ∀ i, D i → D' i := by
  induction n with
  | zero =>
    exact fun P G small p => ⟨G, fun _ h => h, p,
      fun _ _ _ i h => absurd (small i h) (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro P G small p
    by_cases t : ∃ D : ι → Prop, (∀ i, D i → G i ∧ rank i < n) ∧ P D
    · obtain ⟨D, sub, q⟩ := t
      obtain ⟨D₀, sub₀, q₀, least⟩ := ih P D (fun i h => (sub i h).2) q
      exact ⟨D₀, fun i h => (sub i (sub₀ i h)).1, q₀, least⟩
    · -- every suitable subgroup of `G` contains the member of rank `n`
      have top : ∀ D : ι → Prop, (∀ i, D i → G i) → P D → ∀ i, G i → rank i = n → D i := by
        intro D sub q i gi ri
        refine Classical.byContradiction fun ni => t ⟨D, fun j hj => ⟨sub j hj, ?_⟩, q⟩
        refine Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (small j (sub j hj))) fun rj => ni ?_
        rw [total i j (ri.trans rj.symm)]; exact hj
      have split : ∀ D : ι → Prop, (∀ i, D i → G i) → P D →
          (fun i => (D i ∧ rank i < n) ∨ (G i ∧ rank i = n)) = D := by
        intro D sub q
        funext i
        refine propext ⟨fun h => h.elim And.left (fun h => top D sub q i h.1 h.2), fun h => ?_⟩
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (small i (sub i h))) with l | l
        · exact .inl ⟨h, l⟩
        · exact .inr ⟨sub i h, l⟩
      obtain ⟨D₀, sub₀, q₀, least⟩ :=
        ih (fun D => P (fun i => D i ∨ (G i ∧ rank i = n))) (fun i => G i ∧ rank i < n)
          (fun _ h => h.2) (by rw [split G (fun _ h => h) p]; exact p)
      have sub₁ : ∀ i, D₀ i ∨ (G i ∧ rank i = n) → G i :=
        fun i h => h.elim (fun h => (sub₀ i h).1) And.left
      refine ⟨_, sub₁, q₀, fun D' sub' q' i hi => ?_⟩
      have sub'' : ∀ i, D' i → G i := fun i h => sub₁ i (sub' i h)
      rcases hi with h | h
      · refine (least (fun i => D' i ∧ rank i < n) (fun i h => ?_) ?_ i h).1
        · exact (sub' i h.1).resolve_right fun t => Nat.lt_irrefl _ (t.2 ▸ h.2)
        · rw [split D' sub'' q']; exact q'
      · exact top D' sub'' q' i h.1 h.2

/-- **The condition is necessary.** Let `G` be a group without `y` that passes for `y` in
the original model in the modified version. Then in every refinement, and in each of the
three versions, some member of `G` belongs to a cause of `y`. -/
theorem someone_blamed {κ : Type} {W : κ → Type} {e : ι → κ}
    (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W) (M : Model U ι (fun i => W (e i)))
    (ref : Refines e N M) (total : ∀ i j, M.rank i = M.rank j → i = j)
    (v : Version) (u : U) {y : ι} {G : ι → Prop} (hy : ¬ G y)
    (p : Passes M u (Keeps M u y) G) : ∃ i, G i ∧ v.Blames N u (e i) (e y) := by
  obtain ⟨d, b, h⟩ := p
  -- only finitely many members matter
  have q := passes_persists inj N M ref u y _ (passes_before M u y hy b h)
  obtain ⟨D, sub, q, least⟩ := minimal_group M.rank total (M.rank y)
    (fun D => v.Passes N u (fun k => ∃ i, D i ∧ e i = k) (e y)) _
    (fun _ h => h.2.2) (v.of_modified q)
  have hD : ¬ ∃ i, D i ∧ e i = e y := fun ⟨i, hi, t⟩ => hy (inj _ _ t ▸ (sub i hi).1)
  have cause : v.Cause N u (fun k => ∃ i, D i ∧ e i = k) (e y) := by
    refine ⟨hD, q, fun D' sub' q' k hk => ?_⟩
    have eq : (fun k => ∃ i, D' (e i) ∧ e i = k) = D' := by
      funext k
      refine propext ⟨fun ⟨i, hi, t⟩ => t ▸ hi, fun hk => ?_⟩
      obtain ⟨i, _, t⟩ := sub' k hk
      exact ⟨i, by rw [t]; exact hk, t⟩
    obtain ⟨i, hi, t⟩ := hk
    rw [← t]
    refine least (fun i => D' (e i)) (fun i hi => ?_) (by rw [eq]; exact q') i hi
    obtain ⟨j, hj, t⟩ := sub' _ hi
    rw [← inj _ _ t]; exact hj
  obtain ⟨_, ⟨i, hi, _⟩, _⟩ := Version.member q hD
  exact ⟨i, (sub i hi).1, _, cause, i, hi, rfl⟩

/-- **What one version can say about all outcomes.** Suppose that ranks are distinct and that every
variable has at least two values. For every context `u` and every outcome `y`, let `S u y` be a set
of variables. Take any of the three versions. Some refinement blames, in all contexts and for all
outcomes at once, exactly the members of `S u y` among the variables before `y`, if and only if
every group of variables before `y` that passes for `y` in the original model has a member in
`S u y`. -/
theorem range_iff_all (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j)
    (two : ∀ i (a : V i), ∃ b, b ≠ a) (v : Version) (S : U → ι → ι → Prop) :
    (∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M ∧
        ∀ u y i, M.rank i < M.rank y → (v.Blames N u (.inl i) (.inl y) ↔ S u y i)) ↔
      ∀ u y (G : ι → Prop), (∀ i, G i → M.rank i < M.rank y) →
        Passes M u (Keeps M u y) G → ∃ i, G i ∧ S u y i := by
  constructor
  · rintro ⟨ν, V', N, ref, h⟩ u y G before p
    obtain ⟨i, hi, t⟩ := someone_blamed (W := Sum.elim V V') (e := Sum.inl (α := ι)) inl_inj
      N M ref total v u (fun g => Nat.lt_irrefl _ (before y g)) p
    exact ⟨i, hi, (h u y i (before i hi)).mp t⟩
  · intro meets
    obtain ⟨N, ref, h⟩ := one_range M (fun u y i => S u y i ∧ M.rank i < M.rank y)
      (fun _ _ _ h => h.2) (fun u y i _ => ⟨two i _, two y _⟩) (fun u y G before p => by
        obtain ⟨i, hi, s⟩ := meets u y G before p
        exact ⟨i, hi, s, before i hi⟩)
    exact ⟨_, _, N, ref, fun u y i l => ((h v u y).1 i).trans ⟨And.left, fun s => ⟨s, l⟩⟩⟩

/-- In the modified version, a member of a cause of `y` is before `y`. This member and `y`
can both take a value that is not their actual one. -/
theorem modified_member (M : Model U ι V) (u : U) {i y : ι}
    (h : Version.modified.Blames M u i y) :
    M.rank i < M.rank y ∧ (∃ a, a ≠ M.actual u i) ∧ ∃ b, b ≠ M.actual u y := by
  obtain ⟨C, ⟨hy, ⟨d, b, h⟩, least⟩, hi⟩ := h
  have t := least _ (fun _ h => h.1) (passes_before M u y hy b h) i hi
  exact ⟨t.2.2, ⟨_, t.2.1⟩, ⟨_, h⟩⟩

/-- **The three versions can agree.** Every model with distinct ranks has a refinement with
the following properties in every context, for every old variable `y` and in all three
versions. The old variables that belong to a cause of `y` are exactly those that belong to
a cause of `y` in the original model in the modified version, and each of them is a cause
on its own. Moreover the three versions have the same causes of `y`. -/
theorem versions_agree (M : Model U ι V) (total : ∀ i j, M.rank i = M.rank j → i = j) :
    ∃ N : Model U (ι ⊕ Extra ι) (Sum.elim V (ExtraVal V)),
      Refines (Sum.inl (α := ι)) N M ∧ ∀ (v : Version) (u : U) (y : ι),
        (∀ i, v.Blames N u (.inl i) (.inl y) ↔ Version.modified.Blames M u i y) ∧
        (∀ i, Version.modified.Blames M u i y →
          v.Cause N u (fun k => k = .inl i) (.inl y)) ∧
        ∀ G, v.Cause N u G (.inl y) ↔ Version.modified.Cause N u G (.inl y) :=
  one_range M (fun u y i => Version.modified.Blames M u i y)
    (fun u _ _ h => (modified_member M u h).1) (fun u _ _ h => (modified_member M u h).2)
    (fun u y _ before p => someone_blamed (e := id) (fun _ _ h => h) M M (refines_self M) total
      .modified u (fun g => Nat.lt_irrefl _ (before y g)) p)

end

/-- **Example.** Some refinement of the loader story blames only the third soldier for the
death, in all three versions. In the loader story itself, the original version blames the
soldier who loaded the gun, by `loader_original`. -/
theorem loader_cleared {U : Type} :
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (Loader ⊕ ν) (Sum.elim (fun _ => Bool) V')),
      Refines (Sum.inl (α := Loader)) N loader ∧
        ∀ (v : Version) (u : U) (i : Loader), v.Blames N u (.inl i) (.inl .d) ↔ i = .c := by
  obtain ⟨N, ref, h⟩ := versions_agree (loader (U := U)) (by
    intro i j h
    cases i <;> cases j <;> first | rfl | exact absurd h (by simp [loader]))
  refine ⟨_, _, N, ref, fun v u i => ((h v u .d).1 i).trans ⟨?_, ?_⟩⟩
  · rintro ⟨G, g, hi⟩
    have hc : G .c := Classical.byContradiction fun hc =>
      loader_needs_c u hc g.1 (updated_of_modified g.2.1)
    rw [g.alone hc (loader_c .modified u)] at hi
    exact hi
  · rintro rfl
    exact ⟨_, (Version.single (by decide)).mpr (loader_c .modified u), rfl⟩

end WhichStep.Structural
