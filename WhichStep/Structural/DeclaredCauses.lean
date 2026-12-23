module

public import WhichStep.Structural.Detours

/-! # If the candidates are declared first, a no can be final

Fix a set of declared variables that contains the outcome. The declared variables
other than the outcome are the candidates. This file defines when a candidate is a
declared cause and shows how the verdict depends on undeclared variables. Adding one
can turn a yes into a no, but never a no into a yes, and it changes nothing unless it
is a detour. There is an exact test for the yes verdicts that are final.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-- The intervention `s`, with `x` set to `v` as well. -/
noncomputable def also (s : Act W) (x : κ) (v : W x) : Act W :=
  fun k => if h : k = x then some (h ▸ v) else s k

theorem also_same (s : Act W) (x : κ) (v : W x) : also s x v x = some v :=
  dite_eq_left rfl

theorem also_other (s : Act W) {x k : κ} (v : W x) (h : k ≠ x) : also s x v k = s k :=
  dite_eq_right h

/-- The **open** values, while `x` acts as it did and the members of a group may or
may not act as `s` says. The intervention `s` names the group and its values. Open
are the actual value of `x`, the values in `s`, and every value that the equation
of a variable other than `x` gives when its inputs take open values, chosen
separately for each reader. -/
def OpenValue (N : Model U κ W) (u : U) (x : κ) (s : Act W) : (k : κ) → W k → Prop :=
  Spread N u (fun k v => (k = x ∧ v = N.actual u k) ∨ s k = some v) (fun k => k = x)

/-- An open value is the actual value of `x`, a value in `s`, or a value that the equation
of a variable other than `x` gives for open values of the inputs. -/
theorem openValue_iff (N : Model U κ W) (u : U) (x : κ) (s : Act W) (k : κ) (w : W k) :
    OpenValue N u x s k w ↔ (k = x ∧ w = N.actual u k) ∨ s k = some w ∨
      (k ≠ x ∧ ∃ a : (j : κ) → N.rank j < N.rank k → W j,
        (∀ j hj, OpenValue N u x s j (a j hj)) ∧ w = N.eqn u k a) := by
  constructor
  · intro h
    rcases h.inv with (h | h) | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  · rintro (h | h | ⟨ne, a, h, rfl⟩)
    · exact .given _ _ (.inl h)
    · exact .given _ _ (.inr h)
    · exact Spread.step (X := fun k => k = x) k ne a h

/-- Actual values are open. -/
theorem open_actual (N : Model U κ W) (u : U) (x : κ) (s : Act W) (k : κ) :
    OpenValue N u x s k (N.actual u k) :=
  spread_actual (fun _ h => .inl ⟨h, rfl⟩) k

/-- `x` is a **declared cause** of `y`, where `P` is the set of declared variables.
Some intervention `s` on declared variables other than `x` and `y` has two
properties. The outcome changes when `s` is carried out and `x` takes a suitable
value. But the actual value of `y` is its only open value: as long as `x` acts as
it did, `y` stays as it is, whether or not the others act as `s` says and whichever
parts of the mechanism notice. -/
def DeclaredCause (N : Model U κ W) (u : U) (P : κ → Prop) (x y : κ) : Prop :=
  ∃ s : Act W, (∀ k, s k ≠ none → P k ∧ k ≠ x ∧ k ≠ y) ∧
    (∃ v, N.solve u (also s x v) y ≠ N.actual u y) ∧
    ∀ w, OpenValue N u x s y w → w = N.actual u y

/-- `y` changes when `x` is changed while some other declared variables are held at
their actual values. -/
def ChangesHeld (N : Model U κ W) (u : U) (P : κ → Prop) (x y : κ) : Prop :=
  ∃ s : Act W,
    (∀ k, s k = none ∨ (P k ∧ k ≠ x ∧ k ≠ y ∧ s k = some (N.actual u k))) ∧
    ∃ v, N.solve u (also s x v) y ≠ N.actual u y

/-- If only actual values are held, only actual values are open. -/
theorem ChangesHeld.declared {N : Model U κ W} {u : U} {P : κ → Prop} {x y : κ}
    (h : ChangesHeld N u P x y) : DeclaredCause N u P x y := by
  obtain ⟨s, held, change⟩ := h
  refine ⟨s, fun k hk => ?_, change, fun w hw => hw.only_actual ?_⟩
  · obtain ⟨p, kx, ky, _⟩ := (held k).resolve_left hk
    exact ⟨p, kx, ky⟩
  · rintro k v (⟨_, h⟩ | h)
    · exact h
    · rcases held k with q | ⟨_, _, _, q⟩
      · exact absurd (h.symm.trans q) nofun
      · exact Option.some.inj (h.symm.trans q)

/-- If all variables are declared, this says that `x` alone is a modified Halpern–Pearl
cause of the actual value of `y`. -/
theorem changesHeld_iff_cause (N : Model U κ W) (u : U) (x y : κ) :
    ChangesHeld N u (fun _ => True) x y ↔ HPCause N u (Keeps N u y) (fun k => k = x) := by
  rw [single_cause_iff]
  constructor
  · rintro ⟨s, held, v, hv⟩
    refine ⟨also s x v, fun k => ?_, hv⟩
    by_cases q : k = x
    · exact .inl q
    · rw [also_other _ _ q]
      exact .inr ((held k).imp id (fun h => h.2.2.2))
  · rintro ⟨d, b, hv⟩
    have hv : N.solve u d y ≠ N.actual u y := hv
    refine ⟨fun k => if k = x ∨ k = y then none else d k, fun k => ?_, N.solve u d x, ?_⟩
    · by_cases q : k = x ∨ k = y
      · exact .inl (ite_eq_left q)
      · rcases (b k).resolve_left (fun c => q (.inl c)) with h | h
        · exact .inl ((ite_eq_right q).trans h)
        · exact .inr ⟨trivial, fun c => q (.inl c), fun c => q (.inr c),
            (ite_eq_right q).trans h⟩
    · rw [N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) (fun k _ => ?_) y trivial]
      · exact hv
      by_cases q : k = x
      · subst q
        exact .inr (also_same _ _ _)
      · rw [also_other _ _ q]
        by_cases r : k = y
        · subst r
          rcases (b k).resolve_left q with h | h
          · exact .inl ((ite_eq_left (.inr rfl)).trans h.symm)
          · exact absurd (N.solve_set h) hv
        · exact .inl (ite_eq_right (fun c => c.elim q r))

/-! ## (a) But-for causes and bystanders -/

/-- **A but-for cause is a declared cause.** Every candidate that could have changed
the outcome alone is a declared cause of it. -/
theorem butFor_declared (N : Model U κ W) (u : U) (P : κ → Prop) (x y : κ)
    (h : CanChange N u (fun k => k = x) y) : DeclaredCause N u P x y := by
  obtain ⟨d, off, ne⟩ := h
  refine ChangesHeld.declared ⟨fun _ => none, fun _ => .inl rfl, N.solve u d x, ?_⟩
  have : N.solve u (also (fun _ => none) x (N.solve u d x)) y = N.solve u d y := by
    apply N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ y trivial
    intro k _
    by_cases q : k = x
    · subst q
      exact .inr (also_same _ _ _)
    · exact .inl ((also_other _ _ q).trans (off k q).symm)
  rw [this]
  exact ne

/-- If `x` keeps its actual value while the group acts as `s` says, all resulting
values are open. -/
theorem open_solve (N : Model U κ W) (u : U) (x : κ) (s : Act W) (k : κ) :
    OpenValue N u x s k (N.solve u (also s x (N.actual u x)) k) := by
  refine spread_solve _ (fun _ => True) (fun _ _ _ _ => trivial) (fun k _ => ?_) k trivial
  by_cases q : k = x
  · subst q
    rw [N.solve_set (also_same _ _ _)]
    exact .inr (open_actual N u _ s _)
  · cases hs : s k with
    | none => exact .inl ⟨(also_other _ _ q).trans hs, q⟩
    | some v =>
      rw [N.solve_set ((also_other _ _ q).trans hs)]
      exact .inr (.given _ _ (.inr hs))

/-- **No bystander is a declared cause.** -/
theorem bystander_not_declared (N : Model U κ W) (u : U) (P : κ → Prop) (x y : κ)
    (hb : Bystander N u x y) : ¬ DeclaredCause N u P x y := by
  rintro ⟨s, _, ⟨v, hv⟩, only⟩
  refine hv ((hb _ _ (fun k q => ?_)).trans (only _ (open_solve N u x s y)))
  rw [also_other _ _ q, also_other _ _ q]

end

/-! ## (b) and (c) Adding undeclared variables -/

section

variable {U ι κ : Type} {W : κ → Type} {e : ι → κ}

/-- Setting one more old variable to the same value keeps two interventions matched. -/
theorem Lifts.also (inj : ∀ i j, e i = e j → i = j) {s₀ : Act (fun i => W (e i))}
    {s : Act W} (h : Lifts e s₀ s) (x : ι) (v : W (e x)) :
    Lifts e (Structural.also s₀ x v) (Structural.also s (e x) v) := by
  constructor
  · intro i
    by_cases q : i = x
    · subst q
      rw [also_same, also_same]
    · rw [also_other _ _ q, also_other _ _ (fun r => q (inj _ _ r))]
      exact h.1 i
  · intro k hk
    rw [also_other _ _ (fun r => hk x r.symm)]
    exact h.2 k hk

/-- An intervention that sets only old variables matches its part on them. -/
theorem lifts_of_support {s : Act W} {P : ι → Prop}
    (h : ∀ k, s k ≠ none → ∃ i, P i ∧ e i = k) : Lifts e (fun i => s (e i)) s := by
  refine ⟨fun _ => rfl, fun k hk => Classical.byContradiction fun n => ?_⟩
  obtain ⟨i, _, q⟩ := h k n
  exact hk i q

/-- **A no is final.** If `N` refines `M`, every declared cause in `N` is one in `M`.
So no undeclared detail can turn a no into a yes. -/
theorem declared_of_refinement (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M) (u : U) (P : ι → Prop)
    (x y : ι) (h : DeclaredCause N u (fun k => ∃ i, P i ∧ e i = k) (e x) (e y)) :
    DeclaredCause M u P x y := by
  obtain ⟨s, sup, ⟨v, hv⟩, only⟩ := h
  have lift := lifts_of_support (fun k hk => (sup k hk).1)
  refine ⟨fun i => s (e i), fun i hi => ?_, ⟨v, ?_⟩, fun w hw => ?_⟩
  · obtain ⟨⟨j, hj, q⟩, kx, ky⟩ := sup (e i) hi
    exact ⟨inj _ _ q ▸ hj, fun q => kx (congrArg e q), fun q => ky (congrArg e q)⟩
  · rw [← ref u _ _ (lift.also inj x v) y, ← ref.actual]
    exact hv
  · rw [← ref.actual]
    refine only w (Spread.persists inj ref ?_ ?_ ?_ y w hw)
    · rintro i v (⟨rfl, h⟩ | h)
      · exact .inl ⟨rfl, h.trans (ref.actual u i).symm⟩
      · exact .inr h
    · exact fun k h => .inl ⟨h, rfl⟩
    · exact fun k h => ⟨x, rfl, h.symm⟩

/-- **Only detours can remove a declared cause.** Let `N` refine `M` by one
undeclared variable `h` that is not a detour in the context `u`, and let finitely many
variables come before each variable of `N`. Then `N` and `M` have the same declared
causes. -/
theorem declared_iff_of_not_detour (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M) (fin : FiniteBefore N) (u : U)
    (h : κ) (only : ∀ k, (∃ i, e i = k) ↔ k ≠ h) (nd : ¬ Detour N u h) (P : ι → Prop)
    (x y : ι) :
    DeclaredCause N u (fun k => ∃ i, P i ∧ e i = k) (e x) (e y) ↔ DeclaredCause M u P x y := by
  refine ⟨declared_of_refinement inj N M ref u P x y, ?_⟩
  rintro ⟨s, sup, ⟨v, hv⟩, one⟩
  have lift := push_lifts inj s
  have fresh : ∀ i, e i ≠ h := fun i q => (only h).mp ⟨i, q⟩ rfl
  refine ⟨push e s, fun k hk => ?_, ⟨v, ?_⟩, fun w hw => ?_⟩
  · by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj] at hk
      obtain ⟨p, ix, iy⟩ := sup i hk
      exact ⟨⟨i, p, rfl⟩, fun q => ix (inj _ _ q), fun q => iy (inj _ _ q)⟩
    · exact absurd (push_new s (fun i q => t ⟨i, q⟩)) hk
  · rw [ref u _ _ (lift.also inj x v) y, ref.actual]
    exact hv
  · rw [ref.actual]
    refine one w (Spread.descends inj ref fin only nd ?_ ?_ ?_ ?_ y w hw)
    · rintro i v (⟨q, h⟩ | h)
      · exact .inl ⟨inj _ _ q, h.trans (ref.actual u i)⟩
      · exact .inr ((push_old inj s i).symm.trans h)
    · rintro v (⟨q, _⟩ | q)
      · exact fresh x q.symm
      · exact absurd ((push_new s fresh).symm.trans q) nofun
    · exact fun i q => .inl ⟨q, rfl⟩
    · exact fun i q => congrArg e q

/-- A change that shows while other declared variables are held at their actual
values shows in every refinement. -/
theorem ChangesHeld.persists (inj : ∀ i j, e i = e j → i = j) (N : Model U κ W)
    (M : Model U ι (fun i => W (e i))) (ref : Refines e N M) {u : U} {P : ι → Prop} {x y : ι}
    (h : ChangesHeld M u P x y) :
    ChangesHeld N u (fun k => ∃ i, P i ∧ e i = k) (e x) (e y) := by
  obtain ⟨s, held, v, hv⟩ := h
  refine ⟨push e s, fun k => ?_, v, ?_⟩
  · by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj, ref.actual]
      exact (held i).imp id fun ⟨p, ix, iy, h⟩ =>
        ⟨⟨i, p, rfl⟩, fun q => ix (inj _ _ q), fun q => iy (inj _ _ q), h⟩
    · exact .inl (push_new s (fun i q => t ⟨i, q⟩))
  · rw [ref u _ _ ((push_lifts inj s).also inj x v) y, ref.actual]
    exact hv

end

/-! ## (d) When a yes is final -/

section

variable {U ι : Type} {V : ι → Type}

/-- A value of `i` other than its actual one, if `i` has one. -/
noncomputable def another (M : Model U ι V) (u : U) (i : ι) : V i :=
  if h : ∃ w, w ≠ M.actual u i then h.choose else M.actual u i

/-- If `i` has a value that is not its actual one, `another` is such a value. -/
theorem another_ne {M : Model U ι V} {u : U} {i : ι} {w : V i} (h : w ≠ M.actual u i) :
    another M u i ≠ M.actual u i := by
  have ex : ∃ w, w ≠ M.actual u i := ⟨w, h⟩
  have : another M u i = ex.choose := dite_eq_left ex
  rw [this]
  exact ex.choose_spec

/-- The model with one relay for every variable, a new variable that copies it. An
old variable follows its old equation as long as each relay of an earlier variable
agrees with that variable. Otherwise it takes a value that is not its actual one, if
it has such a value. -/
noncomputable def relayed (M : Model U ι V) : Model U (ι ⊕ ι) (Sum.elim V V) where
  rank | .inl i => 2 * M.rank i | .inr i => 2 * M.rank i + 1
  eqn u k a := match k, a with
    | .inr i, a => a (.inl i) (Nat.lt_succ_self _)
    | .inl i, a =>
      if ∃ (j : ι) (h : M.rank j < M.rank i),
          (a (.inr j) (show 2 * M.rank j + 1 < 2 * M.rank i by omega) : V j) ≠
            a (.inl j) (show 2 * M.rank j < 2 * M.rank i by omega)
      then another M u i
      else M.eqn u i (fun j h => a (.inl j) (show 2 * M.rank j < 2 * M.rank i by omega))

/-- The model with relays refines the original model, because every relay agrees with its
variable unless the relay itself is set. -/
theorem relayed_refines (M : Model U ι V) :
    Refines (W := Sum.elim V V) (Sum.inl (α := ι)) (relayed M) M := by
  intro u d D ⟨old_, new⟩ i
  have copy : ∀ j, (relayed M).solve u D (.inr j) = (relayed M).solve u D (.inl j) := by
    intro j
    rw [Model.solve_free _ (new (.inr j) (by intro i; exact nofun))]
    rfl
  have : (fun i => (relayed M).solve u D (.inl i)) = M.solve u d := by
    apply M.solve_unique
    intro i
    show (relayed M).solve u D (.inl i) = _
    rw [Model.solve, old_ i]
    congr 1
    refine ite_eq_right ?_
    rintro ⟨j, _, ne⟩
    exact ne (copy j)
  exact congrFun this i

/-- **One refinement keeps exactly the final verdicts.** In the model with relays, `x`
is a declared cause of `y` exactly when, in the original model, `y` changes when `x` is
changed while some other declared variables are held at their actual values. The same
refinement serves all contexts, all sets of declared variables, all candidates and all
outcomes. -/
theorem relayed_declared (M : Model U ι V) (u : U) (P : ι → Prop) (x y : ι) :
    DeclaredCause (relayed M) u (old P) (.inl x) (.inl y) ↔ ChangesHeld M u P x y := by
  have ref := relayed_refines M
  have act : ∀ i, (relayed M).actual u (.inl i) = M.actual u i := ref.actual u
  refine ⟨?_, fun h => (h.persists (W := Sum.elim V V) inl_inj (relayed M) M ref).declared⟩
  rintro ⟨s, sup, change, only⟩
  let s₀ : Act V := fun i => s (.inl i)
  have lift := lifts_of_support (W := Sum.elim V V) (e := Sum.inl (α := ι)) (P := P)
    (fun k hk => (sup k hk).1)
  obtain ⟨v, hv⟩ : ∃ v : V x, M.solve u (also s₀ x v) y ≠ M.actual u y := by
    obtain ⟨v, hv⟩ := change
    exact ⟨v, fun q => hv ((ref u _ _ (lift.also inl_inj x v) y).trans (q.trans (act y).symm))⟩
  by_cases xy : x = y
  · subst xy
    refine ⟨fun _ => none, fun _ => .inl rfl, v, ?_⟩
    rw [M.solve_set (also_same _ _ _)] at hv ⊢
    exact hv
  -- a relay is open at the actual value of its source
  have relay : ∀ i, OpenValue (relayed M) u (.inl x) s (.inr i) (M.actual u i) := by
    intro i
    rw [← act i]
    exact .step (N := relayed M) (.inr i) nofun (fun k _ => (relayed M).actual u k)
      (fun k _ => open_actual _ u _ s k)
  -- the members of the group that come before `y` keep their actual values
  have held : ∀ j w, M.rank j < M.rank y → s₀ j = some w → w = M.actual u j := by
    intro j w l hs
    refine Classical.byContradiction fun ne => ?_
    let a : (k : ι ⊕ ι) → (relayed M).rank k < (relayed M).rank (.inl y) → Sum.elim V V k :=
      fun k _ => match k with
        | .inl i => if q : i = j then (q ▸ w : V i) else M.actual u i
        | .inr i => M.actual u i
    have ha : ∀ k h, OpenValue (relayed M) u (.inl x) s k (a k h) := by
      intro k h
      cases k with
      | inr i => exact relay i
      | inl i =>
        by_cases q : i = j
        · subst q
          have : a (.inl i) h = w := dite_eq_left rfl
          rw [this]
          exact .given _ _ (.inr hs)
        · have : a (.inl i) h = M.actual u i := dite_eq_right q
          rw [this, ← act i]
          exact open_actual _ u _ s _
    have value : (relayed M).eqn u (.inl y) a = another M u y := by
      refine ite_eq_left ⟨j, l, fun q => ne ?_⟩
      have : a (.inl j) (show 2 * M.rank j < 2 * M.rank y by omega) = w := dite_eq_left rfl
      exact (q.trans this).symm
    have := only _ (Spread.step (N := relayed M) (X := fun k => k = .inl x) (.inl y)
      (fun q => xy (Sum.inl.inj q).symm) a ha)
    exact another_ne hv (value.symm.trans (this.trans (act y)))
  have free : s₀ y = none := Classical.byContradiction fun n => (sup _ n).2.2 rfl
  refine ⟨fun k => if M.rank k < M.rank y then s₀ k else none, fun k => ?_, v, ?_⟩
  · by_cases l : M.rank k < M.rank y
    · cases hs : s₀ k with
      | none => exact .inl ((ite_eq_left l).trans hs)
      | some w =>
        obtain ⟨⟨i, hi, q⟩, kx, ky⟩ := sup (.inl k) (fun n => nomatch hs.symm.trans n)
        cases Sum.inl.inj q
        exact .inr ⟨hi, fun q => kx (congrArg _ q), fun q => ky (congrArg _ q),
          (ite_eq_left l).trans (hs.trans (congrArg some (held _ w l hs)))⟩
    · exact .inl (ite_eq_right l)
  · have one : M.solve u (also (fun k => if M.rank k < M.rank y then s₀ k else none) x v) y =
        M.solve u (also s₀ x v) y := by
      apply M.hold u _ _ (fun k => k = y ∨ M.rank k < M.rank y)
      · rintro i j (rfl | h) l
        · exact .inr l
        · exact .inr (Nat.lt_trans l h)
      · intro k hk
        left
        by_cases q : k = x
        · subst q
          rw [also_same, also_same]
        · rw [also_other _ _ q, also_other _ _ q]
          rcases hk with rfl | l
          · exact (ite_eq_right (Nat.lt_irrefl _)).trans free.symm
          · exact ite_eq_left l
      · exact .inl rfl
    rw [one]
    exact hv

/-- **When a yes is final.** `x` is a declared cause of `y` in every refinement of `M`
exactly when, in `M`, `y` changes when `x` is changed while some other declared variables
are held at their actual values. Every other declared cause is lost in some refinement. -/
theorem declared_in_every_refinement (M : Model U ι V) (u : U) (P : ι → Prop) (x y : ι) :
    (∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M → DeclaredCause N u (old P) (.inl x) (.inl y)) ↔
      ChangesHeld M u P x y :=
  ⟨fun h => (relayed_declared M u P x y).mp (h ι V (relayed M) (relayed_refines M)),
    fun h _ V' N ref => (h.persists (W := Sum.elim V V') inl_inj N M ref).declared⟩

/-- Nothing changes in this test when all undeclared variables are substituted out. -/
theorem changesHeld_iff_projection (M : Model U ι V) (u : U) (P : ι → Prop) (x y : {i // P i}) :
    ChangesHeld M u P x.val y.val ↔
      ChangesHeld (M.project (Subtype.val : {i // P i} → ι)) u (fun _ => True) x y := by
  have inj : ∀ i j : {i // P i}, i.val = j.val → i = j := fun _ _ => Subtype.ext
  have ref := M.refines_project inj
  constructor
  · rintro ⟨s, held, v, hv⟩
    have lift : Lifts Subtype.val (fun i : {i // P i} => s i.val) s :=
      lifts_of_support (P := fun _ => True) (fun k hk =>
        ⟨⟨k, ((held k).resolve_left hk).1⟩, trivial, rfl⟩)
    refine ⟨fun i => s i.val, fun i => ?_, v, ?_⟩
    · rw [← ref.actual u i]
      exact (held i.val).imp id fun ⟨_, ix, iy, h⟩ =>
        ⟨trivial, fun q => ix (congrArg _ q), fun q => iy (congrArg _ q), h⟩
    · rw [← ref u _ _ (lift.also inj x v) y, ← ref.actual u y]
      exact hv
  · intro h
    have all : (fun k => ∃ i : {i // P i}, True ∧ i.val = k) = P := by
      funext k; apply propext
      exact ⟨fun ⟨i, _, q⟩ => q ▸ i.property, fun h => ⟨⟨k, h⟩, trivial, rfl⟩⟩
    have := h.persists inj M _ ref
    rwa [all] at this

/-- **The final yes verdicts are those of the projected definition.** A declared variable
`x` is a declared cause of `y` in every refinement of `M` exactly when `x` alone is a
modified Halpern–Pearl cause of the actual value of `y` after all undeclared variables
of `M` are substituted out. -/
theorem final_iff_projected_cause (M : Model U ι V) (u : U) (P : ι → Prop) (x y : {i // P i}) :
    (∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      Refines (Sum.inl (α := ι)) N M → DeclaredCause N u (old P) (.inl x.val) (.inl y.val)) ↔
      HPCause (M.project (Subtype.val : {i // P i} → ι)) u
        (Keeps (M.project (Subtype.val : {i // P i} → ι)) u y) (fun k => k = x) := by
  rw [declared_in_every_refinement, changesHeld_iff_projection, changesHeld_iff_cause]

end

/-! ## Examples -/

section

variable {U : Type}

/-- **Each switch is a declared cause of the light** if the two switches and the lamp
are declared. -/
theorem switch_declared (u : U) (k : Lamp) (hk : k ≠ .lit) :
    DeclaredCause (lamp (U := U)) u (fun _ => True) k .lit := by
  let s : Act (fun _ : Lamp => Bool) := fun j => if j = k ∨ j = .lit then none else some false
  have off : ∀ j, j ≠ k → j ≠ .lit → s j = some false := fun j h₁ h₂ =>
    ite_eq_right (fun h => h.elim h₁ h₂)
  have free : s .lit = none := ite_eq_left (.inr rfl)
  refine ⟨s, fun j hj => ⟨trivial, fun q => hj (ite_eq_left (.inl q)),
    fun q => hj (ite_eq_left (.inr q))⟩, ⟨false, ?_⟩, ?_⟩
  · have dark : ∀ j, j ≠ .lit → (lamp (U := U)).solve u (also s k false) j = false := by
      intro j h
      by_cases q : j = k
      · subst q
        exact (lamp (U := U)).solve_set (also_same _ _ _)
      · exact (lamp (U := U)).solve_set ((also_other _ _ q).trans (off j q h))
    rw [lamp_actual, lamp_lit u ((also_other _ _ (Ne.symm hk)).trans free),
      dark _ (by decide), dark _ (by decide)]
    decide
  · have on : ∀ w, OpenValue (lamp (U := U)) u k s k w → w = true := by
      intro w h
      rcases (openValue_iff (lamp (U := U)) u _ _ _ w).mp h with ⟨_, h⟩ | h | ⟨h, _⟩
      · exact h.trans (lamp_actual u _)
      · exact absurd ((show s k = none from ite_eq_left (.inl rfl)).symm.trans h) nofun
      · exact absurd rfl h
    intro w h
    rw [lamp_actual]
    rcases (openValue_iff (lamp (U := U)) u _ _ _ w).mp h with ⟨h, _⟩ | h | ⟨_, a, ha, q⟩
    · exact absurd h.symm hk
    · exact absurd (free.symm.trans h) nofun
    · refine q.trans ?_
      show (a .a _ || a .b _) = true
      cases k with
      | a => rw [on _ (ha .a (by show 0 < 2; decide))]; rfl
      | b => rw [on _ (ha .b (by show 1 < 2; decide)), Bool.or_true]
      | lit => exact absurd rfl hk

/-- The lamp with a direct switch, a backup switch, and a new variable between the backup
switch and the light. -/
inductive Via | direct | backup | via | lit
  deriving DecidableEq

/-- Both switches are on. The new variable `via` is on if the backup switch is on and the
direct switch is off. The lamp is lit if the direct switch or `via` is on. -/
def lampVia : Model U Via (fun _ => Bool) where
  rank | .direct => 0 | .backup => 1 | .via => 2 | .lit => 3
  eqn _ i x := match i with
    | .direct => true
    | .backup => true
    | .via => x .backup (by decide) && !x .direct (by decide)
    | .lit => x .direct (by decide) || x .via (by decide)

section

variable (u : U) (d : Act (fun _ : Via => Bool))

theorem lampVia_direct (h : d .direct = none) : (lampVia (U := U)).solve u d .direct = true := by
  rw [Model.solve_free _ h]; rfl
theorem lampVia_backup (h : d .backup = none) : (lampVia (U := U)).solve u d .backup = true := by
  rw [Model.solve_free _ h]; rfl
theorem lampVia_via (h : d .via = none) : (lampVia (U := U)).solve u d .via =
    ((lampVia (U := U)).solve u d .backup && !(lampVia (U := U)).solve u d .direct) := by
  rw [Model.solve_free _ h]; rfl
theorem lampVia_lit (h : d .lit = none) : (lampVia (U := U)).solve u d .lit =
    ((lampVia (U := U)).solve u d .direct || (lampVia (U := U)).solve u d .via) := by
  rw [Model.solve_free _ h]; rfl

end

/-- Everything is on except `via`. -/
theorem lampVia_actual (u : U) (k : Via) :
    (lampVia (U := U)).actual u k = decide (k ≠ .via) := by
  have f : (lampVia (U := U)).solve u (fun _ => none) .direct = true := lampVia_direct u _ rfl
  cases k with
  | direct => exact f
  | backup => exact lampVia_backup u _ rfl
  | via =>
    show (lampVia (U := U)).solve u (fun _ => none) .via = false
    rw [lampVia_via u _ rfl, f, Bool.not_true, Bool.and_false]
  | lit =>
    show (lampVia (U := U)).solve u (fun _ => none) .lit = true
    rw [lampVia_lit u _ rfl, f, Bool.true_or]

/-- The first description in the introduction, `H = B ∧ ¬A` and `Y = A ∨ H`, where `H` is
`via`. The switch `A` is direct and `B` is the backup. -/
def Lamp.inFirst : Lamp → Via
  | .a => .direct | .b => .backup | .lit => .lit

/-- The second description in the introduction, `H = A ∧ ¬B` and `Y = B ∨ H`. The switch
`B` is direct and `A` is the backup. -/
def Lamp.inSecond : Lamp → Via
  | .a => .backup | .b => .direct | .lit => .lit

/-- Both descriptions refine the lamp with two switches. -/
theorem lampVia_refines {e : Lamp → Via} (he : e = Lamp.inFirst ∨ e = Lamp.inSecond) :
    Refines e (lampVia (U := U)) lamp := by
  intro u d D ⟨old, new⟩
  have hv : D .via = none :=
    new .via (by rcases he with rfl | rfl <;> intro i <;> cases i <;> exact nofun)
  have sw : ∀ i, i ≠ .lit →
      (lampVia (U := U)).solve u D (e i) = (lamp (U := U)).solve u d i := by
    intro i hi
    rw [Model.solve, Model.solve, old i]
    rcases he with rfl | rfl <;> cases i <;> first | rfl | exact absurd rfl hi
  have light : ((lampVia (U := U)).solve u D .direct || (lampVia (U := U)).solve u D .via) =
      ((lamp (U := U)).solve u d .a || (lamp (U := U)).solve u d .b) := by
    have table : ∀ p q : Bool, (p || (q && !p)) = (p || q) ∧ (p || (q && !p)) = (q || p) := by
      decide
    rw [lampVia_via u D hv, ← sw .a (by decide), ← sw .b (by decide)]
    rcases he with rfl | rfl
    · exact (table _ _).1
    · exact (table _ _).2
  intro i
  by_cases hi : i = .lit
  · subst hi
    have q : D .lit = d .lit := by rcases he with rfl | rfl <;> exact old .lit
    have r : e .lit = .lit := by rcases he with rfl | rfl <;> rfl
    rw [r, Model.solve, Model.solve, q]
    exact congrArg (d .lit).getD light
  · exact sw i hi

/-- The direct switch is a declared cause of the light. If the backup switch is off, the
light depends on the direct one. As long as the direct switch is on, `via` stays off and
the lamp stays lit. -/
theorem direct_declared (u : U) :
    DeclaredCause (lampVia (U := U)) u (fun k => k ≠ .via) .direct .lit := by
  let s : Act (fun _ : Via => Bool) := fun k => match k with | .backup => some false | _ => none
  refine ⟨s, ?_, ⟨false, ?_⟩, ?_⟩
  · intro k hk
    cases k with
    | backup => exact ⟨by decide, by decide, by decide⟩
    | _ => exact absurd rfl hk
  · have free : ∀ k, k ≠ .direct → also s .direct false k = s k := fun k h => also_other _ _ h
    rw [lampVia_actual, lampVia_lit u _ (free _ (by decide)), lampVia_via u _ (free _ (by decide)),
      (lampVia (U := U)).solve_set (also_same s .direct false),
      (lampVia (U := U)).solve_set (i := .backup) (v := false) (free _ (by decide))]
    decide
  · intro w h
    rw [lampVia_actual]
    rcases (openValue_iff (lampVia (U := U)) u _ _ _ w).mp h with ⟨h, _⟩ | h | ⟨_, a, ha, q⟩
    · exact absurd h (by decide)
    · exact absurd h nofun
    · have on : a .direct (by show 0 < 3; decide) = true := by
        rcases (openValue_iff (lampVia (U := U)) u _ _ _ _).mp (ha .direct _) with
          ⟨_, h⟩ | h | ⟨h, _⟩
        · exact h.trans (lampVia_actual u _)
        · exact absurd h nofun
        · exact absurd rfl h
      refine q.trans ?_
      show (a .direct _ || a .via _) = true
      rw [on]
      rfl

/-- **The backup switch is not a declared cause of the light.** The light depends on it
only if the direct switch is off. Then the lamp can be dark although the backup switch is
on: the lamp may read that the direct switch is off while `via` still reads that it is on.
So the first description clears `B`, and the second clears `A`. -/
theorem backup_not_declared (u : U) :
    ¬ DeclaredCause (lampVia (U := U)) u (fun k => k ≠ .via) .backup .lit := by
  rintro ⟨s, sup, ⟨v, hv⟩, only⟩
  have free : ∀ k, k ≠ .direct → s k = none := fun k hk => Classical.byContradiction fun n => by
    obtain ⟨h₁, h₂, h₃⟩ := sup k n
    cases k with
    | direct => exact hk rfl
    | backup => exact h₂ rfl
    | via => exact h₁ rfl
    | lit => exact h₃ rfl
  by_cases h : s .direct = some false
  · have dark : OpenValue (lampVia (U := U)) u .backup s .lit
        (false || (lampVia (U := U)).actual u .via) := by
      refine Spread.step (N := lampVia (U := U)) (X := fun k => k = .backup) .lit (by decide)
        (fun k _ => match k with | .direct => false | k => (lampVia (U := U)).actual u k) ?_
      intro k _
      cases k with
      | direct => exact .given _ _ (.inr h)
      | _ => exact open_actual _ u _ s _
    have := only _ dark
    rw [lampVia_actual, lampVia_actual] at this
    exact absurd this (by decide)
  · apply hv
    have on : (lampVia (U := U)).solve u (also s .backup v) .direct = true := by
      have q : also s .backup v .direct = s .direct := also_other _ _ (by decide)
      cases hs : s .direct with
      | none => exact lampVia_direct u _ (q.trans hs)
      | some b =>
        rw [(lampVia (U := U)).solve_set (q.trans hs)]
        cases b with
        | true => rfl
        | false => exact absurd hs h
    rw [lampVia_actual, lampVia_lit u _ ((also_other _ _ (by decide)).trans (free _ (by decide))),
      on]
    rfl

/-- **No further detail can bring the backup switch back.** It is not a declared cause of
the light in any refinement. -/
theorem backup_never_declared {ν : Type} {V' : ν → Type}
    (N : Model U (Via ⊕ ν) (Sum.elim (fun _ => Bool) V')) (ref : Refines Sum.inl N lampVia)
    (u : U) : ¬ DeclaredCause N u (old (fun k => k ≠ .via)) (.inl .backup) (.inl .lit) :=
  fun h => backup_not_declared u
    (declared_of_refinement (W := Sum.elim (fun _ => Bool) V') inl_inj N _ ref u _ _ _ h)

/-- The story of Suzy and Billy contains the lamp: Suzy's throw is the direct switch,
Billy's throw is the backup, and Billy's hit is `via`. -/
def Via.inRock : Via → Rock
  | .direct => .suzy | .backup => .billy | .via => .billyHits | .lit => .shatters

/-- The story of Suzy and Billy refines the lamp with `via`. -/
theorem rock_refines_via : Refines Via.inRock (rock (U := U)) lampVia := by
  intro u d D ⟨old, new⟩
  have s : (rock (U := U)).solve u D .suzy = (lampVia (U := U)).solve u d .direct := by
    rw [Model.solve, Model.solve, show D .suzy = d .direct from old .direct]; rfl
  have b : (rock (U := U)).solve u D .billy = (lampVia (U := U)).solve u d .backup := by
    rw [Model.solve, Model.solve, show D .billy = d .backup from old .backup]; rfl
  have sh : (rock (U := U)).solve u D .suzyHits = (lampVia (U := U)).solve u d .direct :=
    (rock_suzyHits u D (new .suzyHits (by intro i; cases i <;> exact nofun))).trans s
  have bh : (rock (U := U)).solve u D .billyHits = (lampVia (U := U)).solve u d .via := by
    rw [Model.solve, Model.solve, show D .billyHits = d .via from old .via]
    show (d .via).getD
        ((rock (U := U)).solve u D .billy && !(rock (U := U)).solve u D .suzyHits) =
      (d .via).getD ((lampVia (U := U)).solve u d .backup && !(lampVia (U := U)).solve u d .direct)
    rw [b, sh]
  intro i
  cases i with
  | direct => exact s
  | backup => exact b
  | via => exact bh
  | lit =>
    show (rock (U := U)).solve u D .shatters = (lampVia (U := U)).solve u d .lit
    rw [Model.solve, Model.solve, show D .shatters = d .lit from old .lit]
    show (d .lit).getD
        ((rock (U := U)).solve u D .suzyHits || (rock (U := U)).solve u D .billyHits) =
      (d .lit).getD ((lampVia (U := U)).solve u d .direct || (lampVia (U := U)).solve u d .via)
    rw [sh, bh]

/-- The two throws and the bottle are declared. The two hits are not. -/
def Rock.declared : Rock → Prop := fun k => k = .suzy ∨ k = .billy ∨ k = .shatters

/-- With the throws and the bottle declared, the story of Suzy and Billy has the same
declared causes as the lamp with `via`. It adds only Suzy's hit, which is not a detour. -/
theorem rock_declared_iff (u : U) (x y : Via) :
    DeclaredCause (rock (U := U)) u Rock.declared x.inRock y.inRock ↔
      DeclaredCause (lampVia (U := U)) u (fun k => k ≠ .via) x y := by
  have throws : (fun k => ∃ i : Via, i ≠ .via ∧ i.inRock = k) = Rock.declared := by
    funext k; apply propext
    constructor
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | direct => exact .inl rfl
      | backup => exact .inr (.inl rfl)
      | via => exact absurd rfl hi
      | lit => exact .inr (.inr rfl)
    · rintro (rfl | rfl | rfl)
      · exact ⟨.direct, by decide, rfl⟩
      · exact ⟨.backup, by decide, rfl⟩
      · exact ⟨.lit, by decide, rfl⟩
  rw [← throws]
  exact declared_iff_of_not_detour (e := Via.inRock)
    (by intro i j; cases i <;> cases j <;> decide) rock lampVia rock_refines_via
    (finiteBefore_of_list _ [.suzy, .billy, .suzyHits, .billyHits, .shatters]
      (by intro k; cases k <;> decide)) u .suzyHits
    (by
      intro k
      constructor
      · rintro ⟨i, rfl⟩; cases i <;> decide
      · intro q
        cases k with
        | suzy => exact ⟨.direct, rfl⟩
        | billy => exact ⟨.backup, rfl⟩
        | suzyHits => exact absurd rfl q
        | billyHits => exact ⟨.via, rfl⟩
        | shatters => exact ⟨.lit, rfl⟩)
    (suzyHits_not_detour u) _ x y

/-- **Suzy is a declared cause and Billy is not.** -/
theorem suzy_not_billy_declared (u : U) :
    DeclaredCause (rock (U := U)) u Rock.declared .suzy .shatters ∧
      ¬ DeclaredCause (rock (U := U)) u Rock.declared .billy .shatters :=
  ⟨(rock_declared_iff u .direct .lit).mpr (direct_declared u),
    fun h => backup_not_declared u ((rock_declared_iff u .backup .lit).mp h)⟩

end

end WhichStep.Structural
