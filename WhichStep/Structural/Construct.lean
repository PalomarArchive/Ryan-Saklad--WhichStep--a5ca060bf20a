module

public import WhichStep.Structural.HP

/-! # Every legal table is realized by one refinement

Before each old variable `j`, add one bit for every value `z` of `j`. Each bit
is off in the actual state and turns on as soon as some earlier old variable
differs from its actual value. Holding exactly one of the bits of `j` off then
selects a value for `j`. The new equation for `j` obeys the selection when the
table permits it.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type}

/-- Some old variable before `j` differs from its actual value. -/
def changed (M : Model U ι V) (u : U) (x : (i : ι) → V i) (j : ι) : Prop :=
  ∃ i, M.rank i < M.rank j ∧ x i ≠ M.actual u i

/-- The value selected for `j`, if any. -/
noncomputable def sel (M : Model U ι V) (u : U) (x : (i : ι) → V i)
    (h : (j : ι) → V j → Bool) (j : ι) : Option (V j) :=
  if c : changed M u x j ∧ ∃ z, h j z = false ∧ ∀ z', h j z' = false → z' = z
  then some c.2.choose else none

/-- The value the new equation gives `j`. The set of paid changes consists of the
earlier variables that differ both from their actual value and from the value
their own equation gives. -/
noncomputable def pres (M : Model U ι V) (R : U → ((i : ι) → V i) → (ι → Prop) → Prop)
    (u : U) (x : (i : ι) → V i) (h : (j : ι) → V j → Bool) (j : ι) : V j :=
  match sel M u x h j with
  | some z =>
      if ∃ y : (i : ι) → V i, (∀ i, M.rank i < M.rank j → y i = x i) ∧ y j = z ∧
          (∀ i, M.rank j < M.rank i → y i = M.actual u i) ∧
          R u y (fun i => ∃ _ : M.rank i < M.rank j,
            x i ≠ M.actual u i ∧ x i ≠ pres M R u x h i)
      then z else M.actual u j
  | none =>
      if ∃ i, M.rank i < M.rank j ∧ sel M u x h i ≠ none then M.actual u j
      else M.eqn u j (fun i _ => x i)
termination_by M.rank j

variable (M : Model U ι V) (R : U → ((i : ι) → V i) → (ι → Prop) → Prop) (u : U)

theorem changed_local {x x' : (i : ι) → V i} {j : ι}
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i) : changed M u x j ↔ changed M u x' j :=
  ⟨fun ⟨i, l, n⟩ => ⟨i, l, hx i l ▸ n⟩, fun ⟨i, l, n⟩ => ⟨i, l, (hx i l).symm ▸ n⟩⟩

theorem sel_local {x x' : (i : ι) → V i} {h h' : (j : ι) → V j → Bool} {j : ι}
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i) (hh : ∀ z, h j z = h' j z) :
    sel M u x h j = sel M u x' h' j := by
  have c := changed_local M u hx
  have e : h j = h' j := funext hh
  unfold sel
  simp only [c, e]

theorem pres_congr {x x' : (i : ι) → V i} {h h' : (j : ι) → V j → Bool} (j : ι)
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i)
    (hs : ∀ i, M.rank i ≤ M.rank j → sel M u x h i = sel M u x' h' i) :
    pres M R u x h j = pres M R u x' h' j := by
  have key : ∀ r j, M.rank j = r → (∀ i, M.rank i < M.rank j → x i = x' i) →
      (∀ i, M.rank i ≤ M.rank j → sel M u x h i = sel M u x' h' i) →
      pres M R u x h j = pres M R u x' h' j := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro j hr hx s
      have p : ∀ i, M.rank i < M.rank j → pres M R u x h i = pres M R u x' h' i := fun i l =>
        ih _ (hr ▸ l) i rfl (fun k lk => hx k (Nat.lt_trans lk l))
          (fun k lk => s k (Nat.le_trans lk (Nat.le_of_lt l)))
      have set : (fun i => ∃ _ : M.rank i < M.rank j,
            x i ≠ M.actual u i ∧ x i ≠ pres M R u x h i) =
          (fun i => ∃ _ : M.rank i < M.rank j,
            x' i ≠ M.actual u i ∧ x' i ≠ pres M R u x' h' i) := by
        funext i
        apply propext
        constructor
        · rintro ⟨l, a, b⟩; exact ⟨l, hx i l ▸ a, by rw [← hx i l, ← p i l]; exact b⟩
        · rintro ⟨l, a, b⟩; exact ⟨l, (hx i l).symm ▸ a, by rw [hx i l, p i l]; exact b⟩
      have agree : ∀ y : (i : ι) → V i, (∀ i, M.rank i < M.rank j → y i = x i) ↔
          (∀ i, M.rank i < M.rank j → y i = x' i) := fun y =>
        ⟨fun q i l => (q i l).trans (hx i l), fun q i l => (q i l).trans (hx i l).symm⟩
      have used : (∃ i, M.rank i < M.rank j ∧ sel M u x h i ≠ none) ↔
          (∃ i, M.rank i < M.rank j ∧ sel M u x' h' i ≠ none) :=
        ⟨fun ⟨i, l, n⟩ => ⟨i, l, s i (Nat.le_of_lt l) ▸ n⟩,
         fun ⟨i, l, n⟩ => ⟨i, l, (s i (Nat.le_of_lt l)).symm ▸ n⟩⟩
      have eqn : M.eqn u j (fun i _ => x i) = M.eqn u j (fun i _ => x' i) := by
        congr 1; funext i l; exact hx i l
      rw [pres, pres, s j (Nat.le_refl _), set, eqn]
      simp only [agree, used]
  exact key _ j rfl hx hs

theorem pres_local {x x' : (i : ι) → V i} {h h' : (j : ι) → V j → Bool} (j : ι)
    (hx : ∀ i, M.rank i < M.rank j → x i = x' i)
    (hh : ∀ i z, M.rank i ≤ M.rank j → h i z = h' i z) :
    pres M R u x h j = pres M R u x' h' j :=
  pres_congr M R u j hx fun i l =>
    sel_local M u (fun k lk => hx k (Nat.lt_of_lt_of_le lk l)) (fun z => hh i z l)

/-- The new variables: one bit for each value of each old variable. -/
abbrev Bits (V : ι → Type) := (j : ι) × V j

/-- Values of the refined model. -/
abbrev RV (V : ι → Type) : ι ⊕ Bits V → Type := Sum.elim V (fun _ => Bool)

/-- The refined model. -/
noncomputable def refined : Model U (ι ⊕ Bits V) (RV V) where
  rank | .inl i => 2 * M.rank i + 1 | .inr b => 2 * M.rank b.1
  eqn u k p := match k, p with
    | .inl j, p => pres M R u
        (fun i => if l : 2 * M.rank i + 1 < 2 * M.rank j + 1 then p (.inl i) l else M.actual u i)
        (fun i z => if l : 2 * M.rank i < 2 * M.rank j + 1 then p (.inr ⟨i, z⟩) l else true) j
    | .inr b, p => decide (changed M u
        (fun i => if l : 2 * M.rank i + 1 < 2 * M.rank b.1 then p (.inl i) l else M.actual u i) b.1)

/-- Old and new parts of a solution. -/
noncomputable def oldPart (D : Act (RV V)) : (i : ι) → V i :=
  fun i => (refined M R).solve u D (.inl i)
noncomputable def newPart (D : Act (RV V)) : (j : ι) → V j → Bool :=
  fun j z => (refined M R).solve u D (.inr ⟨j, z⟩)

theorem old_free {D : Act (RV V)} {j : ι} (h : D (.inl j) = none) :
    oldPart M R u D j = pres M R u (oldPart M R u D) (newPart M R u D) j := by
  unfold oldPart
  rw [Model.solve_free _ h]
  apply pres_local M R u j
  · intro i l
    exact dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank j + 1 by omega)
  · intro i z l
    exact dite_eq_left (show 2 * M.rank i < 2 * M.rank j + 1 by omega)

theorem new_free {D : Act (RV V)} {j : ι} {z : V j} (h : D (.inr ⟨j, z⟩) = none) :
    newPart M R u D j z = decide (changed M u (oldPart M R u D) j) := by
  unfold newPart
  rw [Model.solve_free _ h]
  apply decide_eq_decide.mpr
  apply changed_local M u
  intro i l
  have l' : M.rank i < M.rank j := l
  exact dite_eq_left (show 2 * M.rank i + 1 < 2 * M.rank j by omega)

theorem sel_none_of_natural {x : (i : ι) → V i} {h : (j : ι) → V j → Bool} {j : ι}
    (hh : ∀ z, h j z = decide (changed M u x j)) : sel M u x h j = none := by
  unfold sel
  refine dite_eq_right ?_
  rintro ⟨c, z, hz, _⟩
  rw [hh z, decide_eq_true c] at hz
  exact Bool.noConfusion hz

theorem pres_plain {x : (i : ι) → V i} {h : (j : ι) → V j → Bool} {j : ι}
    (hs : ∀ i, M.rank i ≤ M.rank j → sel M u x h i = none) :
    pres M R u x h j = M.eqn u j (fun i _ => x i) := by
  rw [pres, hs j (Nat.le_refl _)]
  refine ite_eq_right ?_
  rintro ⟨i, l, n⟩
  exact n (hs i (Nat.le_of_lt l))

/-- Interventions on old variables have their old effects. -/
theorem refined_refines : Refines (Sum.inl (α := ι) (β := Bits V)) (refined M R) M := by
  intro u d D hD i
  have natural : ∀ j z, newPart M R u D j z = decide (changed M u (oldPart M R u D) j) :=
    fun j z => new_free M R u (hD.2 _ (fun _ q => by cases q))
  have quiet : ∀ j, sel M u (oldPart M R u D) (newPart M R u D) j = none :=
    fun j => sel_none_of_natural M u (natural j)
  have : oldPart M R u D = M.solve u d := by
    apply Model.solve_unique
    intro j
    cases hd : d j with
    | some v => exact Model.solve_set _ ((hD.1 j).trans hd)
    | none =>
      rw [old_free M R u ((hD.1 j).trans hd)]
      exact pres_plain M R u (fun k _ => quiet k)
  exact congrFun this i

theorem actual_old (i : ι) : (refined M R).actual u (.inl i) = M.actual u i :=
  (refined_refines M R).actual u i

theorem actual_new (b : Bits V) : (refined M R).actual u (.inr b) = false := by
  have h := new_free M R u (D := fun _ => none) (j := b.1) (z := b.2) rfl
  refine Eq.trans h (decide_eq_false ?_)
  rintro ⟨i, _, n⟩
  exact n (actual_old M R u i)

/-- **The new variables are never worth changing.** Any budget that includes new
variables can be traded for one that does not, with the same old state. -/
theorem new_idle (C : ι ⊕ Bits V → Prop) (D : Act (RV V)) (b : Budget (refined M R) u C D) :
    ∃ D', Budget (refined M R) u (fun k => ∃ i, C (.inl i) ∧ Sum.inl i = k) D' ∧
      ∀ i, (refined M R).solve u D' (.inl i) = (refined M R).solve u D (.inl i) := by
  let D' : Act (RV V) := fun k => match k with
    | .inl j => D (.inl j)
    | .inr c => if D (.inr c) = some true then none else D (.inr c)
  have key : ∀ r j, M.rank j = r → oldPart M R u D' j = oldPart M R u D j := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro j hr
      have below : ∀ i, M.rank i < M.rank j → oldPart M R u D' i = oldPart M R u D i :=
        fun i l => ih _ (hr ▸ l) i rfl
      cases hd : D (.inl j) with
      | some v =>
        exact (Model.solve_set _ (show D' (.inl j) = some v from hd)).trans
          (Model.solve_set _ hd).symm
      | none =>
        rw [old_free M R u (show D' (.inl j) = none from hd), old_free M R u hd]
        apply pres_congr M R u j below
        intro i li
        have bi : ∀ k, M.rank k < M.rank i → oldPart M R u D' k = oldPart M R u D k :=
          fun k lk => below k (Nat.lt_of_lt_of_le lk li)
        by_cases ch : changed M u (oldPart M R u D) i
        · apply sel_local M u bi
          intro z
          by_cases t : D (.inr ⟨i, z⟩) = some true
          · have free : D' (.inr ⟨i, z⟩) = none := ite_eq_left t
            rw [new_free M R u free, decide_eq_true ((changed_local M u bi).mpr ch)]
            exact (Model.solve_set _ t).symm
          · have eq : D' (.inr ⟨i, z⟩) = D (.inr ⟨i, z⟩) := ite_eq_right t
            cases hz : D (.inr ⟨i, z⟩) with
            | some v => exact (Model.solve_set _ (eq.trans hz)).trans (Model.solve_set _ hz).symm
            | none =>
              rw [new_free M R u (eq.trans hz), new_free M R u hz]
              exact decide_eq_decide.mpr (changed_local M u bi)
        · have ch' : ¬ changed M u (oldPart M R u D') i :=
            fun h => ch ((changed_local M u bi).mp h)
          unfold sel
          rw [dite_eq_right (fun h => ch' h.1), dite_eq_right (fun h => ch h.1)]
  refine ⟨D', ?_, fun i => key _ i rfl⟩
  intro k
  cases k with
  | inl j => exact (b (.inl j)).imp (fun c => ⟨j, c, rfl⟩) id
  | inr c =>
    right
    by_cases t : D (.inr c) = some true
    · exact .inl (ite_eq_left t)
    · have e : D' (.inr c) = D (.inr c) := ite_eq_right t
      rw [e, actual_new M R u c]
      cases hz : D (.inr c) with
      | none => exact .inl rfl
      | some v =>
        cases v with
        | true => exact absurd hz t
        | false => exact .inr rfl

variable {M R}

/-- Keep `x` before position `n` and actual values from `n` on. -/
def trunc (M : Model U ι V) (u : U) (x : (i : ι) → V i) (n : Nat) : (i : ι) → V i :=
  fun i => if M.rank i < n then x i else M.actual u i

/-- **No unwanted states.** -/
theorem reach_sound (legal : Legal M R) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m) {x : (i : ι) → V i} {C : ι → Prop}
    (h : Reach (refined M R) (Sum.inl (α := ι)) u x C) : R u x C := by
  obtain ⟨D, b, q⟩ := h
  have hx : oldPart M R u D = x := funext q
  let p : (i : ι) → V i := fun i => pres M R u x (newPart M R u D) i
  let B : Nat → ι → Prop := fun n i => M.rank i < n ∧ x i ≠ M.actual u i ∧ x i ≠ p i
  have step : ∀ n, R u (trunc M u x n) (B n) := by
    intro n
    induction n with
    | zero =>
      have t : trunc M u x 0 = M.actual u := funext fun i => ite_eq_right (Nat.not_lt_zero _)
      rw [t]
      exact legal.base u _ _ ⟨fun _ => none, fun _ => .inr (.inl rfl), fun _ => rfl⟩
    | succ n ih =>
      by_cases ex : ∃ j, M.rank j = n
      · obtain ⟨j, rfl⟩ := ex
        have only : ∀ i, M.rank i < M.rank j + 1 → M.rank i < M.rank j ∨ i = j := by
          intro i l
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
          · exact .inl l
          · exact .inr (total _ _ l)
        by_cases c : x j = M.actual u j
        · have t : trunc M u x (M.rank j + 1) = trunc M u x (M.rank j) := by
            funext i
            unfold trunc
            by_cases l : M.rank i < M.rank j
            · rw [ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l)]
            · rw [ite_eq_right l]
              split
              · next l' => rw [(only i l').resolve_left l, c]
              · rfl
          rw [t]
          exact legal.up u _ _ _ (fun i hi => ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩) ih
        · by_cases e : x j = p j
          · -- the equation itself produced a nonactual value
            have e' := e
            change x j = pres M R u x (newPart M R u D) j at e'
            rw [pres] at e'
            cases hs : sel M u x (newPart M R u D) j with
            | some z =>
              rw [hs] at e'
              simp only at e'
              split at e'
              · next w =>
                obtain ⟨y, y1, y2, y3, y4⟩ := w
                have t : trunc M u x (M.rank j + 1) = y := by
                  funext i
                  unfold trunc
                  rcases Nat.lt_trichotomy (M.rank i) (M.rank j) with l | l | l
                  · rw [ite_eq_left (Nat.lt_succ_of_lt l), y1 i l]
                  · obtain rfl := total _ _ l
                    rw [ite_eq_left (Nat.lt_succ_self _), e', y2]
                  · rw [ite_eq_right (by omega), y3 i l]
                rw [t]
                exact legal.up u _ _ _
                  (fun i ⟨l, a, b⟩ => ⟨Nat.lt_succ_of_lt l, a, b⟩) y4
              · exact absurd e' c
            | none =>
              rw [hs] at e'
              simp only at e'
              split at e'
              · exact absurd e' c
              · next none_before =>
                have quiet : ∀ i, M.rank i ≤ M.rank j →
                    sel M u x (newPart M R u D) i = none := by
                  intro i l
                  rcases Nat.lt_or_eq_of_le l with l | l
                  · exact Classical.byContradiction fun n => none_before ⟨i, l, n⟩
                  · rw [total _ _ l]; exact hs
                have plain : ∀ i, M.rank i ≤ M.rank j → p i = M.eqn u i (fun k _ => x k) :=
                  fun i l => pres_plain M R u (fun k lk => quiet k (Nat.le_trans lk l))
                apply legal.base
                let d : Act V := fun i =>
                  if M.rank i < M.rank j + 1 ∧ x i ≠ M.actual u i ∧ x i = p i then none
                  else some (trunc M u x (M.rank j + 1) i)
                refine ⟨d, ?_, ?_⟩
                · intro i
                  by_cases l : M.rank i < M.rank j + 1
                  · by_cases a : x i = M.actual u i
                    · right; right
                      simp [d, a, trunc, l]
                    · by_cases e2 : x i = p i
                      · right; left; simp only [d]; rw [ite_eq_left ⟨l, a, e2⟩]
                      · exact .inl ⟨i, ⟨l, a, e2⟩, rfl⟩
                  · right; right; simp [d, l, trunc]
                · have sol : trunc M u x (M.rank j + 1) = M.solve u d := by
                    apply Model.solve_unique
                    intro i
                    by_cases w : M.rank i < M.rank j + 1 ∧ x i ≠ M.actual u i ∧ x i = p i
                    · have : d i = none := ite_eq_left w
                      rw [this]
                      show trunc M u x _ i = M.eqn u i _
                      have ti : trunc M u x (M.rank j + 1) i = x i := ite_eq_left w.1
                      rw [ti, w.2.2, plain i (Nat.le_of_lt_succ w.1)]
                      congr 1
                      funext k lk
                      exact (ite_eq_left (Nat.lt_trans lk w.1)).symm
                    · have : d i = some (trunc M u x (M.rank j + 1) i) := ite_eq_right w
                      rw [this]; rfl
                  intro i; exact (congrFun sol i).symm
          · -- the change at `j` was paid for
            have := legal.cut u _ (trunc M u x (M.rank j + 1)) _ (M.rank j) ih (by
              intro i l
              unfold trunc
              rw [ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l)])
            refine legal.up u _ _ _ ?_ this
            rintro i (⟨l, hi, _⟩ | ⟨l, n⟩)
            · exact ⟨Nat.lt_succ_of_lt l, hi.2⟩
            · have l' : M.rank i < M.rank j + 1 := by
                refine Classical.byContradiction fun g => n (ite_eq_right g)
              obtain rfl := (only i l').resolve_left (Nat.not_lt.mpr l)
              exact ⟨Nat.lt_succ_self _, c, e⟩
      · have t : trunc M u x (n + 1) = trunc M u x n := by
          funext i
          unfold trunc
          have : M.rank i ≠ n := fun q => ex ⟨i, q⟩
          by_cases l : M.rank i < n
          · rw [ite_eq_left l, ite_eq_left (Nat.lt_succ_of_lt l)]
          · rw [ite_eq_right l, ite_eq_right (by omega)]
        rw [t]
        exact legal.up u _ _ _ (fun i hi => ⟨Nat.lt_succ_of_lt hi.1, hi.2⟩) ih
  have fin : trunc M u x m = x := funext fun i => ite_eq_left (bound i)
  have last := step m
  rw [fin] at last
  refine legal.up u _ _ _ ?_ last
  rintro i ⟨_, a, n⟩
  rcases b (.inl i) with ⟨j, hj, r⟩ | r | r
  · exact Sum.inl.inj r ▸ hj
  · have := old_free M R u r
    rw [hx] at this
    exact absurd this n
  · have := Model.solve_set (refined M R) (u := u) r
    exact absurd ((q i).symm.trans (this.trans (actual_old M R u i))) a

/-- **Every permitted state.** -/
theorem reach_complete (legal : Legal M R) (total : ∀ i j, M.rank i = M.rank j → i = j)
    {m : Nat} (bound : ∀ i, M.rank i < m) {x : (i : ι) → V i} {C : ι → Prop}
    (h : R u x C) : Reach (refined M R) (Sum.inl (α := ι)) u x C := by
  let C' : ι → Prop := fun i => C i ∧ x i ≠ M.actual u i
  have hC' : R u x C' := by
    refine legal.up u _ _ _ ?_ (legal.cut u x x C m h (fun _ _ => rfl))
    rintro i (⟨_, a⟩ | ⟨l, _⟩)
    · exact a
    · exact absurd (bound i) (Nat.not_lt.mpr l)
  -- the value to select for `j`
  let want : (j : ι) → V j → Prop := fun j z =>
    (C' j ∧ z = M.actual u j) ∨ (¬ C' j ∧ x j ≠ M.actual u j ∧ z = x j)
  let D : Act (RV V) := fun k => match k with
    | .inl j => if C' j then some (x j) else if x j = M.actual u j then some (x j) else none
    | .inr ⟨j, z⟩ => if want j z then some false else none
  have bits : ∀ j z, newPart M R u D j z =
      if want j z then false else decide (changed M u (oldPart M R u D) j) := by
    intro j z
    by_cases w : want j z
    · rw [ite_eq_left w]
      exact Model.solve_set _ (show D (.inr ⟨j, z⟩) = some false from ite_eq_left w)
    · rw [ite_eq_right w]
      exact new_free M R u (show D (.inr ⟨j, z⟩) = none from ite_eq_right w)
  have key : ∀ r j, M.rank j = r → oldPart M R u D j = x j := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro j hr
      have below : ∀ i, M.rank i < M.rank j → oldPart M R u D i = x i :=
        fun i l => ih _ (hr ▸ l) i rfl
      by_cases c : C' j
      · exact Model.solve_set _ (show D (.inl j) = some (x j) from ite_eq_left c)
      by_cases a : x j = M.actual u j
      · exact Model.solve_set _ (show D (.inl j) = some (x j) from (ite_eq_right c).trans (ite_eq_left a))
      have free : D (.inl j) = none := (ite_eq_right c).trans (ite_eq_right a)
      rw [old_free M R u free]
      -- something before `j` has changed
      have chx : changed M u x j := by
        refine Classical.byContradiction fun n => c (legal.first u x C' j hC' a ?_)
        intro i l
        exact Classical.byContradiction fun ne => n ⟨i, l, ne⟩
      have ch : changed M u (oldPart M R u D) j := (changed_local M u below).mpr chx
      have chosen : ∀ i, M.rank i ≤ M.rank j → changed M u (oldPart M R u D) i →
          ∀ v, (∀ z, want i z ↔ z = v) →
          sel M u (oldPart M R u D) (newPart M R u D) i = some v := by
        intro i _ chi v hv
        have off : ∀ z, newPart M R u D i z = false ↔ z = v := by
          intro z
          rw [bits i z]
          by_cases w : want i z
          · rw [ite_eq_left w]; exact ⟨fun _ => (hv z).mp w, fun _ => rfl⟩
          · rw [ite_eq_right w, decide_eq_true chi]
            exact ⟨fun q => Bool.noConfusion q, fun q => absurd ((hv z).mpr q) w⟩
        have cond : changed M u (oldPart M R u D) i ∧
            ∃ z, newPart M R u D i z = false ∧ ∀ z', newPart M R u D i z' = false → z' = z :=
          ⟨chi, v, (off v).mpr rfl, fun z' hz' => (off z').mp hz'⟩
        unfold sel
        rw [dite_eq_left cond]
        exact congrArg some ((off _).mp cond.2.choose_spec.1)
      have sj := chosen j (Nat.le_refl _) ch (x j) (fun z => by
        constructor
        · rintro (⟨h, _⟩ | ⟨_, _, h⟩)
          · exact absurd h c
          · exact h
        · intro h; exact .inr ⟨c, a, h⟩)
      -- variables in the budget disagree with their equations
      have paid : ∀ i, M.rank i < M.rank j → C' i →
          oldPart M R u D i ≠ pres M R u (oldPart M R u D) (newPart M R u D) i := by
        intro i l hi
        have val : pres M R u (oldPart M R u D) (newPart M R u D) i = M.actual u i := by
          by_cases chi : changed M u (oldPart M R u D) i
          · have si := chosen i (Nat.le_of_lt l) chi (M.actual u i) (fun z => by
              constructor
              · rintro (⟨_, h⟩ | ⟨h, _⟩)
                · exact h
                · exact absurd hi h
              · intro h; exact .inl ⟨hi, h⟩)
            rw [pres, si]
            simp only
            split <;> rfl
          · have calm : ∀ k, M.rank k < M.rank i → oldPart M R u D k = M.actual u k :=
              fun k lk => Classical.byContradiction fun ne => chi ⟨k, lk, ne⟩
            rw [pres_plain M R u (fun k lk => by
              unfold sel
              refine dite_eq_right ?_
              rintro ⟨⟨t, lt, ne⟩, _⟩
              exact ne (calm t (Nat.lt_of_lt_of_le lt lk)))]
            unfold Model.actual
            rw [Model.solve_free M rfl]
            congr 1
            funext k lk
            exact calm k lk
        rw [val, below i l]
        exact hi.2
      rw [pres, sj]
      simp only
      refine ite_eq_left ⟨trunc M u x (M.rank j + 1), ?_, ?_, ?_, ?_⟩
      · intro i l
        rw [below i l]
        exact ite_eq_left (Nat.lt_succ_of_lt l)
      · exact ite_eq_left (Nat.lt_succ_self _)
      · intro i l
        exact ite_eq_right (by omega)
      · refine legal.up u _ _ _ ?_ (legal.cut u x (trunc M u x (M.rank j + 1)) C'
          (M.rank j + 1) hC' (fun i l => ite_eq_left l))
        rintro i (⟨l, hi, ne⟩ | ⟨l, ne⟩)
        · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l | l
          · refine ⟨l, ?_, paid i l hi⟩
            rw [below i l]; exact ne
          · exact absurd (total _ _ l ▸ hi) c
        · exact absurd (ite_eq_right (Nat.not_lt.mpr l)) ne
  refine ⟨D, ?_, fun i => key _ i rfl⟩
  intro k
  cases k with
  | inl j =>
    by_cases c : C' j
    · exact .inl ⟨j, c.1, rfl⟩
    · by_cases a : x j = M.actual u j
      · right; right
        rw [actual_old M R u j, ← a]
        exact (ite_eq_right c).trans (ite_eq_left a)
      · exact .inr (.inl ((ite_eq_right c).trans (ite_eq_right a)))
  | inr b =>
    obtain ⟨j, z⟩ := b
    by_cases w : want j z
    · right; right
      rw [actual_new M R u ⟨j, z⟩]
      exact ite_eq_left w
    · exact .inr (.inl (ite_eq_right w))

end

end WhichStep.Structural
