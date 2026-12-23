module

public import WhichStep.Structural.ProductivePaths

/-! # At most two added variables make a variable a productive actual cause

Let `x` be before `y`, with the actual values `c` and `d`. There are two cases.

If some value `x'` of `x` alone changes `y`, then a direct arrow is all that is missing. One
added root, which is off, creates it (`direct_blames`).

Otherwise two variables are added. The first one, `T`, has the pair of the old value of `y` and
the value of `x`. The second one, `U`, compares the first part of `T` with the old value of `y`.
It has the value `*` if they agree, and the old value of `y` if not. It can also be set to `+`.
The new equation of `y` returns the first part of `T` if `U` is `*`. Otherwise it returns `d` if
the second part of `T` is `c`. If neither holds, then it returns another value `b` when `U` is
`+`, and the value of `U` when it is not (`blaming`).

Set `x` to another value, and hold nothing but `U = +`. Then `y` changes to `b`. It does not
change if one of the two is left out. The path from `x` to `y` leads through `T`, and the same
witness works for `T`. Once `x` or `T` is fixed at its new value, `U = +` alone changes `y`. So
`U` cannot be held any more, and without `U` nothing can be done with `T` (`blaming_blames`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type} {x y : ι}

/-! ## If some value of `x` alone changes `y` -/

/-- One added root is off. If it is on and `x` has the value `x'`, then `y` has the value `d`.
Otherwise `y` follows its old equation. -/
noncomputable def withRoot (M : Model U ι V) (x' : V x) (d : V y) :
    Model U (ι ⊕ Unit) (Sum.elim V (fun _ => Bool)) :=
  addLayer M y (fun _ _ _ => false)
    (fun u s n => if n () = true ∧ s x = x' then d else M.eqn u y (fun j _ => s j))

/-- It is a refinement. -/
theorem withRoot_refines (M : Model U ι V) (x' : V x) (d : V y) :
    Refines (Sum.inl (α := ι)) (withRoot M x' d) M :=
  addLayer_refines M y _ _ (fun _ _ => ite_eq_right (fun h => nomatch h.1))

/-- **The added root creates a direct arrow.** -/
theorem withRoot_reads {M : Model U ι V} {u : U} (before : M.rank x < M.rank y) {x' : V x}
    (h : M.solve u (setOne x x') y ≠ M.actual u y) :
    Reads (withRoot M x' (M.actual u y)) u (.inl y) (.inl x) := by
  have yx : y ≠ x := fun q => by subst q; exact Nat.lt_irrefl _ before
  have other : x' ≠ M.actual u x := fun q => h (by rw [q, solve_own])
  -- the inputs of `y` when only `x` is set, and the same with `x` put back
  let s : (j : ι) → V j := M.solve u (setOne x x')
  let t : (j : ι) → V j := fun j => if j = x then M.actual u j else s j
  have sx : s x = x' := M.solve_set (also_same _ _ _)
  have tx : t x = M.actual u x := ite_eq_left rfl
  have hs : M.eqn u y (fun j _ => s j) ≠ M.actual u y := by
    rw [← M.solve_free (also_other _ _ yx)]
    exact h
  let state : ((j : ι) → V j) → Bool → (k : ι ⊕ Unit) → Sum.elim V (fun _ => Bool) k :=
    fun s b => fun | .inl j => s j | .inr _ => b
  have eqn : ∀ (s : (j : ι) → V j) (b : Bool),
      (withRoot M x' (M.actual u y)).eqn u (.inl y) (fun k _ => state s b k) =
        if b = true ∧ s x = x' then M.actual u y else M.eqn u y (fun j _ => s j) := by
    intro s b
    refine (addLayer_eqn_outcome M y _ _ u (state s b)).trans ?_
    show (if b = true ∧ trunc M u s (M.rank y) x = x' then M.actual u y
      else M.eqn u y (fun j _ => trunc M u s (M.rank y) j)) = _
    rw [eqn_trunc, show trunc M u s (M.rank y) x = s x from ite_eq_left before]
  have same : ∀ b k, k ≠ .inl x → state s b k = state t b k := by
    rintro b (j | n) h
    · exact (ite_eq_right (fun q => h (congrArg _ q))).symm
    · rfl
  by_cases ht : M.eqn u y (fun j _ => t j) = M.actual u y
  · refine Reads.of_states (same false) ?_
    rw [eqn, eqn, ite_eq_right (fun h => nomatch h.1), ite_eq_right (fun h => nomatch h.1), ht]
    exact hs
  · refine Reads.of_states (same true) ?_
    rw [eqn, eqn, ite_eq_left ⟨rfl, sx⟩,
      ite_eq_right (fun h => other (h.2.symm.trans tx))]
    exact Ne.symm ht

/-- **One added variable, if `x` alone can change `y`.** Then `x` becomes a productive actual
cause of `y`. -/
theorem direct_blames {M : Model U ι V} {u : U} (before : M.rank x < M.rank y) {x' : V x}
    (h : M.solve u (setOne x x') y ≠ M.actual u y) (r : Reading) :
    Productive r (withRoot M x' (M.actual u y)) u (.inl x) (.inl y) := by
  have ref := withRoot_refines M x' (M.actual u y)
  exact productive_of_alone (x' := x')
    (fun q => h ((ref.setOne inl_inj u x x' y).symm.trans (q.trans (ref.actual u y))))
    (.direct (withRoot_reads before h))

/-! ## If no value of `x` alone changes `y` -/

/-- The values of the two added variables. The first one has a pair. The second one has the
value `*` (`none`), the value `+` (`some none`) or a value of `y`. -/
abbrev PairVal (X Y : Type) : Two → Type := TwoVal (Y × X) (Option (Option Y))

/-- The new equation of `y`. It reads the pair `t` and the value `o` of the second added
variable. -/
noncomputable def fromPair {X Y : Type} (c : X) (b d : Y) (t : Y × X) : Option (Option Y) → Y
  | none => t.1
  | some o => if t.2 = c then d else o.getD b

/-- The model with the two added variables. -/
noncomputable def blaming (M : Model U ι V) (c : V x) (b d : V y) :
    Model U (ι ⊕ Two) (Sum.elim V (PairVal (V x) (V y))) :=
  addTwo M y (fun u s => (M.eqn u y (fun j _ => s j), s x))
    (fun u s t => if t.1 = M.eqn u y (fun j _ => s j) then none
      else some (some (M.eqn u y (fun j _ => s j))))
    (fun _ _ t o => fromPair c b d t o)

variable (M : Model U ι V) (c : V x) (b d : V y)

/-- It is a refinement. -/
theorem blaming_refines : Refines (Sum.inl (α := ι)) (blaming M c b d) M :=
  addTwo_refines M y _ _ _ (fun u s => by rw [ite_eq_left rfl]; rfl)

variable {M c b d} {u : U} {D D' : Act (Sum.elim V (PairVal (V x) (V y)))}

/-- The first added variable has the old value of `y` and the value of `x`, if it is not set. -/
theorem blaming_first (before : M.rank x < M.rank y) (hy : D (.inl y) = none)
    (h : D (.inr .first) = none) :
    (blaming M c b d).solve u D (.inr .first) =
      (M.solve u (fun j => D (.inl j)) y, M.solve u (fun j => D (.inl j)) x) := by
  refine (addTwo_first M y _ _ _ u h).trans ?_
  rw [addTwo_trunc, eqn_trunc, M.solve_free (d := fun j => D (.inl j)) hy]
  exact congrArg _ (ite_eq_left before)

/-- The second added variable compares the first part of the first one with the old value of
`y`, if it is not set. -/
theorem blaming_second (hy : D (.inl y) = none) (h : D (.inr .second) = none) :
    (blaming M c b d).solve u D (.inr .second) =
      if ((blaming M c b d).solve u D (.inr .first)).1 = M.solve u (fun j => D (.inl j)) y
        then none else some (some (M.solve u (fun j => D (.inl j)) y)) := by
  refine (addTwo_second M y _ _ _ u h).trans ?_
  rw [addTwo_trunc, eqn_trunc, M.solve_free (d := fun j => D (.inl j)) hy]
  rfl

/-- The outcome, if it is not set. -/
theorem blaming_outcome (hy : D (.inl y) = none) :
    (blaming M c b d).solve u D (.inl y) =
      fromPair c b d ((blaming M c b d).solve u D (.inr .first))
        ((blaming M c b d).solve u D (.inr .second)) :=
  addTwo_outcome M y _ _ _ u hy

/-- If neither added variable is set, then the second one has the value `*`. -/
theorem blaming_rest (before : M.rank x < M.rank y) (hy : D (.inl y) = none)
    (h : D (.inr .first) = none) (h' : D (.inr .second) = none) :
    (blaming M c b d).solve u D (.inr .second) = (none : Option (Option (V y))) := by
  refine (blaming_second hy h').trans (ite_eq_left ?_)
  exact congrArg Prod.fst (blaming_first before hy h)

/-- If the second added variable is not set, then `y` has its old value or the value `d`. It has
its old value if the first part of the first added variable is this value, or if the second part
is not `c`. -/
theorem blaming_free (hy : D (.inl y) = none) (h : D (.inr .second) = none) :
    (blaming M c b d).solve u D (.inl y) =
      if ((blaming M c b d).solve u D (.inr .first)).1 = M.solve u (fun j => D (.inl j)) y ∨
          ((blaming M c b d).solve u D (.inr .first)).2 ≠ c
        then M.solve u (fun j => D (.inl j)) y else d := by
  refine (blaming_outcome hy).trans
    ((congrArg (fromPair c b d _) (blaming_second hy h)).trans ?_)
  by_cases q : ((blaming M c b d).solve u D (.inr .first)).1 = M.solve u (fun j => D (.inl j)) y
  · rw [ite_eq_left q, ite_eq_left (.inl q)]
    exact q
  · rw [ite_eq_right q]
    by_cases p : ((blaming M c b d).solve u D (.inr .first)).2 = c
    · rw [ite_eq_right (fun h => h.elim q (fun n => n p))]
      exact ite_eq_left p
    · rw [ite_eq_left (.inr p)]
      exact ite_eq_right p

/-- The intervention makes sure that the second part of the first added variable is not `c`. -/
def Away (M : Model U ι V) (y : ι) (c : V x) (u : U)
    (D : Act (Sum.elim V (PairVal (V x) (V y)))) : Prop :=
  (D (.inr .first) = none ∧ M.solve u (fun j => D (.inl j)) x ≠ c) ∨
    ∃ t : V y × V x, D (.inr .first) = some t ∧ t.2 ≠ c

/-- If the second added variable is set to `+`, and the second part of the first one is not `c`,
then `y` has the value `b`. -/
theorem blaming_plus (before : M.rank x < M.rank y) (hy : D (.inl y) = none)
    (h : D (.inr .second) = some (some none : Option (Option (V y)))) (away : Away M y c u D) :
    (blaming M c b d).solve u D (.inl y) = b := by
  refine (blaming_outcome hy).trans
    ((congrArg (fromPair c b d _) (Model.solve_set _ h)).trans (ite_eq_right ?_))
  rcases away with ⟨h, n⟩ | ⟨t, h, n⟩
  · exact fun q => n ((congrArg Prod.snd (blaming_first before hy h)).symm.trans q)
  · exact fun q => n ((congrArg Prod.snd (Model.solve_set (blaming M c b d) h)).symm.trans q)

/-- If the first added variable has the value `(d, c)`, then `y` has the value `d`. -/
theorem blaming_actual (hy : D (.inl y) = none)
    (t : (blaming M c b d).solve u D (.inr .first) = (d, c)) :
    (blaming M c b d).solve u D (.inl y) = d := by
  refine (blaming_outcome hy).trans ((congrArg (fun t => fromPair c b d t _) t).trans ?_)
  cases (blaming M c b d).solve u D (.inr .second) with
  | none => rfl
  | some o => exact ite_eq_left rfl

/-- Suppose that `y` differs from `d`, although the second added variable is left alone. Then `y`
still differs from `d` if the first one is left alone too, or is set to a pair whose second part
is not `c`. -/
theorem blaming_drop (before : M.rank x < M.rank y) (hy : D (.inl y) = none)
    (h : D (.inr .second) = none) (h' : D' (.inr .second) = none)
    (old : ∀ j, D' (.inl j) = D (.inl j))
    (t : D' (.inr .first) = none ∨ ∃ t : V y × V x, D' (.inr .first) = some t ∧ t.2 ≠ c)
    (ne : (blaming M c b d).solve u D (.inl y) ≠ d) :
    (blaming M c b d).solve u D' (.inl y) ≠ d := by
  have ne : M.solve u (fun j => D (.inl j)) y ≠ d := by
    have e := blaming_free (M := M) (c := c) (b := b) (d := d) (u := u) hy h
    split at e
    · exact fun q => ne (e.trans q)
    · exact absurd e ne
  have hy' := (old y).trans hy
  have e := (blaming_free (M := M) (c := c) (b := b) (d := d) (u := u) hy' h').trans
    (ite_eq_left (by
      rcases t with t | ⟨v, t, n⟩
      · exact .inl (congrArg Prod.fst (blaming_first before hy' t))
      · exact .inr (fun q => n
          ((congrArg Prod.snd (Model.solve_set (blaming M c b d) t)).symm.trans q))))
  exact fun q => ne ((congrArg (fun d => M.solve u d y) (funext old)).symm.trans (e.symm.trans q))

/-- The outcome reads only the two added variables. -/
theorem blaming_reads {k : ι ⊕ Two} (h : Reads (blaming M c b d) u (.inl y) k) :
    k = .inr .first ∨ k = .inr .second := by
  obtain ⟨s, t, same, ne⟩ := reads_iff.mp h
  refine Classical.byContradiction fun n => ne ?_
  rw [not_or] at n
  refine (addTwo_eqn_outcome M y _ _ _ u s).trans
    (Eq.trans ?_ (addTwo_eqn_outcome M y _ _ _ u t).symm)
  show fromPair c b d (s (.inr .first)) (s (.inr .second)) =
    fromPair c b d (t (.inr .first)) (t (.inr .second))
  rw [same _ (Ne.symm n.1), same _ (Ne.symm n.2)]

/-- The outcome reads the first added variable, if `y` has two values. -/
theorem blaming_reads_first (ne : b ≠ d) :
    Reads (blaming M c b d) u (.inl y) (.inr .first) := by
  let s : V y → (k : ι ⊕ Two) → Sum.elim V (PairVal (V x) (V y)) k := fun v => fun
    | .inl j => M.actual u j
    | .inr .first => (v, c)
    | .inr .second => (none : Option (Option (V y)))
  have eqn : ∀ v, (blaming M c b d).eqn u (.inl y) (fun k _ => s v k) = v :=
    fun v => addTwo_eqn_outcome M y _ _ _ u (s v)
  refine Reads.of_states (s := s b) (s' := s d) ?_ ?_
  · rintro (j | _ | _) h
    · rfl
    · exact absurd rfl h
    · rfl
  · rw [eqn, eqn]
    exact ne

/-- The first added variable reads `x`, if `x` has two values. -/
theorem blaming_first_reads (before : M.rank x < M.rank y) {a a' : V x} (ne : a ≠ a') :
    Reads (blaming M c b d) u (.inr .first) (.inl x) := by
  let s : V x → (k : ι ⊕ Two) → Sum.elim V (PairVal (V x) (V y)) k := fun v => fun
    | .inl j => if h : j = x then h ▸ v else M.actual u j
    | .inr .first => (d, c)
    | .inr .second => (none : Option (Option (V y)))
  have eqn : ∀ v, ((blaming M c b d).eqn u (.inr .first) (fun k _ => s v k) : V y × V x).2 = v := by
    intro v
    refine (congrArg (fun t : V y × V x => t.2) (addTwo_eqn_first M y _ _ _ u (s v))).trans ?_
    exact (ite_eq_left before).trans (dite_eq_left rfl)
  have old : ∀ v j, j ≠ x → s v (.inl j) = M.actual u j := fun v j n => dite_eq_right n
  refine Reads.of_states (s := s a) (s' := s a') ?_ (fun q => ne ?_)
  · rintro (j | _ | _) h
    · have n : j ≠ x := fun q => h (congrArg _ q)
      exact (old a j n).trans (old a' j n).symm
    · rfl
    · rfl
  · exact (eqn a).symm.trans ((congrArg (fun t : V y × V x => t.2) q).trans (eqn a'))

/-! ### Clause C3 -/

/-- The witness: the second added variable is set to `+`. -/
noncomputable abbrev plus (X Y : Type) {ι : Type} {V : ι → Type} :
    Act (Sum.elim V (PairVal X Y)) :=
  setOne (.inr .second) (some none : Option (Option Y))

/-- The witness sets nothing but the second added variable. -/
theorem plus_only {k : ι ⊕ Two} (h : plus (V x) (V y) (V := V) k ≠ none) : k = .inr .second :=
  Classical.byContradiction fun n => h (also_other _ _ n)

section

variable {z : ι ⊕ Two} {v : Sum.elim V (PairVal (V x) (V y)) z}

/-- What clause C3 needs to know about the variable `z` that is fixed at `v`. It is `x` or the
first added variable, and the second part of the first added variable is then not `c`. -/
structure FixedAway (M : Model U ι V) (c : V x) (u : U) (z : ι ⊕ Two)
    (v : Sum.elim V (PairVal (V x) (V y)) z) : Prop where
  outcome : (.inl y : ι ⊕ Two) ≠ z
  second : (.inr .second : ι ⊕ Two) ≠ z
  away : Away M y c u (orElse (plus (V x) (V y)) z v)
  first : ∀ w : Act (Sum.elim V (PairVal (V x) (V y))), w (.inr .first) = none →
    orElse w z v (.inr .first) = none ∨
      ∃ t : V y × V x, orElse w z v (.inr .first) = some t ∧ t.2 ≠ c

/-- **After `z` is fixed, the second added variable cannot be held.** On its own it changes
`y`. -/
theorem FixedAway.no_second (h : FixedAway M c u z v) (before : M.rank x < M.rank y)
    (ne : b ≠ d) {k : ι ⊕ Two} {k' : Sum.elim V (PairVal (V x) (V y)) k}
    {w : Act (Sum.elim V (PairVal (V x) (V y)))}
    (dep : Depends ((blaming M c b d).fix z v) u (.inl y) d k k' w) (hk : k ≠ .inr .second) :
    w (.inr .second) = none := by
  refine Classical.byContradiction fun n => ne ?_
  have e := dep.least (plus (V x) (V y)) (fun j hj => .inr (plus_only hj ▸ n))
    (.inl (also_other _ _ hk)) ⟨k, .inl rfl, also_other _ _ hk⟩
  refine Eq.trans (Eq.symm ?_) ((congrFun (fix_solve_orElse _ u z v _) _).symm.trans e)
  exact blaming_plus before ((orElse_other h.outcome).trans (also_other _ _ inl_ne_inr))
    ((orElse_other h.second).trans (also_same _ _ _)) h.away

/-- **After `z` is fixed, the first added variable fails C1.** -/
theorem FixedAway.no_first (h : FixedAway M c u z v) (before : M.rank x < M.rank y)
    (ne : b ≠ d) {p' : Sum.elim V (PairVal (V x) (V y)) (.inr .first)}
    {w : Act (Sum.elim V (PairVal (V x) (V y)))} :
    ¬ Depends ((blaming M c b d).fix z v) u (.inl y) d (.inr .first) p' w := by
  intro dep
  have free := h.no_second before ne dep first_ne_second
  have e := dep.least w (fun k h => .inr h) (.inl dep.outside.1) ⟨_, .inl rfl, dep.outside.1⟩
  refine blaming_drop before (D := orElse (also w (.inr .first) p') z v) (D' := orElse w z v)
    ((orElse_other h.outcome).trans ((also_other _ _ inl_ne_inr).trans dep.outside.2))
    ((orElse_other h.second).trans ((also_other _ _ second_ne_first).trans free))
    ((orElse_other h.second).trans free) (fun j => ?_) (h.first w dep.outside.1)
    (fun q => dep.changes ((congrFun (fix_solve_orElse _ u z v _) _).trans q))
    ((congrFun (fix_solve_orElse _ u z v _) _).symm.trans e)
  by_cases q : (.inl j : ι ⊕ Two) = z
  · subst q
    unfold orElse
    rw [also_same, also_same, also_other w p' inl_ne_inr]
  · rw [orElse_other q, orElse_other q, also_other w p' inl_ne_inr]

end

/-- Fixing `x` away from `c`. -/
theorem fixedAway_old (before : M.rank x < M.rank y)
    {a : Sum.elim V (PairVal (V x) (V y)) (.inl x)} (ha : a ≠ c) :
    FixedAway (y := y) M c u (.inl x) a where
  outcome := inl_ne_inl (fun q => by subst q; exact Nat.lt_irrefl _ before)
  second := inr_ne_inl
  away := by
    refine .inl ⟨(orElse_other inr_ne_inl).trans (also_other _ _ first_ne_second), fun q => ha ?_⟩
    refine Eq.trans (Eq.symm (M.solve_set (v := a) ?_)) q
    exact orElse_free (also_other _ _ inl_ne_inr)
  first := fun w h => .inl ((orElse_other inr_ne_inl).trans h)

/-- Fixing the first added variable, with a second part other than `c`. -/
theorem fixedAway_first {t : V y × V x} (ha : t.2 ≠ c) :
    FixedAway M c u (.inr .first) t where
  outcome := inl_ne_inr
  second := second_ne_first
  away := .inr ⟨t, orElse_free (also_other _ _ first_ne_second), ha⟩
  first := fun _ h => .inr ⟨t, orElse_free h, ha⟩

/-- **After `x` is fixed, it fails C1 or C2.** -/
theorem no_way_back (before : M.rank x < M.rank y) (ne : b ≠ d)
    {a : Sum.elim V (PairVal (V x) (V y)) (.inl x)} (ha : a ≠ c) {r : Reading}
    {x'' : Sum.elim V (PairVal (V x) (V y)) (.inl x)}
    {w : Act (Sum.elim V (PairVal (V x) (V y)))} :
    ¬ Works r u (.inl y) d ((blaming M c b d).fix (.inl x) a) (.inl x) x'' w := by
  intro works
  have fixed := fixedAway_old (u := u) before ha
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain ⟨p, reads, hp⟩ := path.last
  have hp : OnPath r ((blaming M c b d).fix (.inl x) a) u (.inl y) d (.inl x) x'' w p := by
    refine (hp.resolve_left (fun q => ?_)).2
    subst q
    exact (blaming_reads (reads_fix.mp reads).2).elim nofun nofun
  obtain ⟨free, moves, p', w', -, inner, -⟩ := hp
  rcases blaming_reads (reads_fix.mp reads).2 with rfl | rfl
  · exact fixed.no_first before ne (works_iff.mp inner).1
  · -- the second added variable moves only if the first one is held, which can be dropped
    have y1 : also w (.inl x) x'' (.inl y) = none :=
      (also_other _ _ fixed.outcome).trans dep.outside.2
    have y2 : also w (.inl x) x'' (.inr .second) = none :=
      (also_other _ _ inr_ne_inl).trans free
    have same : ((blaming M c b d).fix (.inl x) a).solve u (also w (.inl x) x'') =
        (blaming M c b d).solve u (also w (.inl x) x'') := fix_solve_set _ (also_same _ _ _)
    have held : w (.inr .first) ≠ none := by
      refine fun h => moves ((congrFun same _).trans ?_)
      refine (blaming_rest before y1 ((also_other _ _ inr_ne_inl).trans h) y2).trans ?_
      refine Eq.symm ((congrFun (fix_actual _) _).trans ?_)
      exact blaming_rest before (also_other _ _ fixed.outcome) (also_other _ _ inr_ne_inl)
        (also_other _ _ inr_ne_inl)
    let e : Act (Sum.elim V (PairVal (V x) (V y))) :=
      fun k => if k = .inr .first then none else also w (.inl x) x'' k
    have other : ∀ k, k ≠ .inr .first → e k = also w (.inl x) x'' k := fun k h => ite_eq_right h
    have ex : e (.inl x) = some x'' := (other _ inl_ne_inr).trans (also_same _ _ _)
    have least := dep.least e (fun k h => by
      by_cases q : k = .inl x
      · exact .inl q
      · refine .inr (fun n => h ?_)
        by_cases f : k = .inr .first
        · exact ite_eq_left f
        · exact (other k f).trans ((also_other _ _ q).trans n))
      (.inr ex) ⟨.inr .first, .inr held, ite_eq_left rfl⟩
    exact blaming_drop before y1 y2 ((other _ second_ne_first).trans y2)
      (fun j => other _ inl_ne_inr) (.inl (ite_eq_left rfl))
      (fun q => dep.changes ((congrFun same _).trans q))
      ((congrFun (fix_solve_set _ ex) _).symm.trans least)

/-! ### Clauses C1 and C2 -/

/-- What `y` and `x` do when only `x` and the second added variable are set. -/
theorem old_part (a : V x) :
    (fun j => also (plus (V x) (V y)) (.inl x) a (.inl j)) = setOne x a := by
  funext j
  by_cases q : j = x
  · subst q
    exact (also_same _ _ _).trans (also_same _ _ _).symm
  · exact ((also_other _ _ (inl_ne_inl q)).trans (also_other _ _ inl_ne_inr)).trans
      (also_other (fun _ => none) a q).symm

/-- The actual value of the first added variable. -/
theorem blaming_start (before : M.rank x < M.rank y) :
    (blaming M c b d).actual u (.inr .first) = (M.actual u y, M.actual u x) :=
  blaming_first before (D := fun _ => none) rfl rfl

/-- **C1 for `x`.** -/
theorem depends_old (before : M.rank x < M.rank y) {a : V x} (ha : a ≠ M.actual u x)
    (hb : b ≠ M.actual u y) (keeps : ∀ v, M.solve u (setOne x v) y = M.actual u y) :
    Depends (blaming M (M.actual u x) b (M.actual u y)) u (.inl y) (M.actual u y) (.inl x) a
      (plus (V x) (V y)) := by
  have yx : (.inl y : ι ⊕ Two) ≠ .inl x :=
    inl_ne_inl (fun q => by subst q; exact Nat.lt_irrefl _ before)
  have ref := blaming_refines M (M.actual u x) b (M.actual u y)
  constructor
  · exact fun q => ha (q.trans (ref.actual u x))
  · exact ⟨also_other _ _ inl_ne_inr, also_other _ _ inl_ne_inr⟩
  · intro k hk
    obtain rfl := plus_only hk
    exact (blaming_rest before (also_other _ _ yx) (also_other _ _ inr_ne_inl)
      (also_other _ _ inr_ne_inl)).trans (blaming_rest before (D := fun _ => none) rfl rfl rfl).symm
  · refine fun q => hb (Eq.trans (Eq.symm ?_) q)
    refine blaming_plus before ((also_other _ _ yx).trans (also_other _ _ inl_ne_inr))
      ((also_other _ _ inr_ne_inl).trans (also_same _ _ _))
      (.inl ⟨(also_other _ _ inr_ne_inl).trans (also_other _ _ first_ne_second), ?_⟩)
    rw [old_part, M.solve_set (also_same _ _ _)]
    exact ha
  · intro e sup hx ⟨k, hk, free⟩
    have only : ∀ k, k ≠ .inl x → k ≠ .inr .second → e k = none := fun k n n' =>
      Classical.byContradiction fun h => (sup k h).elim n (fun h => n' (plus_only h))
    have hy : e (.inl y) = none := only _ yx inl_ne_inr
    have hf : e (.inr .first) = none := only _ inr_ne_inl first_ne_second
    -- the old variables are treated as if at most `x` was set
    have rest : e (.inl x) = none → (fun j => e (.inl j)) = fun _ => none := fun h =>
      funext fun j => by
        by_cases q : j = x
        · exact q ▸ h
        · exact only _ (inl_ne_inl q) inl_ne_inr
    by_cases h : e (.inr .second) = none
    · refine (blaming_free hy h).trans ((ite_eq_left
        (.inl (congrArg Prod.fst (blaming_first before hy hf)))).trans ?_)
      rcases hx with hx | hx
      · rw [rest hx]
        rfl
      · have : (fun j => e (.inl j)) = setOne x a := funext fun j => by
          by_cases q : j = x
          · subst q
            exact hx.trans (also_same _ _ _).symm
          · exact (only _ (inl_ne_inl q) inl_ne_inr).trans (also_other (fun _ => none) a q).symm
        rw [this]
        exact keeps a
    · have hx : e (.inl x) = none := by
        rcases hk with rfl | hk
        · exact free
        · exact absurd (plus_only hk ▸ free) h
      refine blaming_actual hy ((blaming_first before hy hf).trans ?_)
      rw [rest hx]
      rfl

/-- **C1 for the first added variable**, with the same witness. -/
theorem depends_first (before : M.rank x < M.rank y) {a : V x} (ha : a ≠ M.actual u x)
    (hb : b ≠ M.actual u y) :
    Depends (blaming M (M.actual u x) b (M.actual u y)) u (.inl y) (M.actual u y) (.inr .first)
      ((M.actual u y, a) : V y × V x) (plus (V x) (V y)) := by
  constructor
  · exact fun q => ha (congrArg Prod.snd (q.trans (blaming_start before)))
  · exact ⟨also_other _ _ first_ne_second, also_other _ _ inl_ne_inr⟩
  · intro k hk
    obtain rfl := plus_only hk
    refine (blaming_second (also_other _ _ inl_ne_inr) (also_other _ _ second_ne_first)).trans
      (Eq.trans (ite_eq_left ?_) (blaming_rest before (D := fun _ => none) rfl rfl rfl).symm)
    refine (congrArg Prod.fst (Model.solve_set _ (also_same _ _ _))).trans ?_
    have old : (fun j => (setOne (W := Sum.elim V (PairVal (V x) (V y))) (.inr .first)
        ((M.actual u y, a) : V y × V x) (.inl j) : Option (V j))) = fun _ => none :=
      funext fun j => also_other _ _ inl_ne_inr
    exact (congrArg (fun e => M.solve u e y) old).symm
  · refine fun q => hb (Eq.trans (Eq.symm ?_) q)
    exact blaming_plus before ((also_other _ _ inl_ne_inr).trans (also_other _ _ inl_ne_inr))
      ((also_other _ _ second_ne_first).trans (also_same _ _ _))
      (.inr ⟨(M.actual u y, a), also_same _ _ _, ha⟩)
  · intro e sup hx ⟨k, hk, free⟩
    have only : ∀ j, e (.inl j) = none := fun j => Classical.byContradiction fun h =>
      (sup _ h).elim inl_ne_inr (fun h => inl_ne_inr (plus_only h))
    have rest : (fun j => e (.inl j)) = fun _ => none := funext only
    rcases hx with hx | hx
    · refine blaming_actual (only y) ((blaming_first before (only y) hx).trans ?_)
      rw [rest]
      rfl
    · have h : e (.inr .second) = none := by
        rcases hk with rfl | hk
        · exact absurd (hx.symm.trans free) nofun
        · exact plus_only hk ▸ free
      have old : M.solve u (fun j => e (.inl j)) y = M.actual u y := by
        rw [rest]
        rfl
      exact (blaming_free (only y) h).trans ((ite_eq_left (.inl
        ((congrArg Prod.fst (Model.solve_set _ hx)).trans old.symm))).trans old)

/-- **Two added variables, if `x` alone cannot change `y`.** Then `x` becomes a productive actual
cause of `y`, in both readings. -/
theorem blaming_blames (before : M.rank x < M.rank y) {a : V x} (ha : a ≠ M.actual u x)
    (hb : b ≠ M.actual u y) (keeps : ∀ v, M.solve u (setOne x v) y = M.actual u y)
    (r : Reading) :
    Productive r (blaming M (M.actual u x) b (M.actual u y)) u (.inl x) (.inl y) := by
  have yx : (.inl y : ι ⊕ Two) ≠ .inl x :=
    inl_ne_inl (fun q => by subst q; exact Nat.lt_irrefl _ before)
  have e : (blaming M (M.actual u x) b (M.actual u y)).actual u (.inl y) = M.actual u y :=
    (blaming_refines M _ _ _).actual u y
  unfold Productive
  rw [e]
  refine ⟨a, plus (V x) (V y), works_iff.mpr ⟨depends_old before ha hb keeps, ?_⟩,
    fun ⟨_, _, _, works⟩ => no_way_back before hb ha works⟩
  -- the path leads through the first added variable
  have value : (blaming M (M.actual u x) b (M.actual u y)).solve u
      (also (plus (V x) (V y)) (.inl x) a) (.inr .first) = (M.actual u y, a) := by
    refine (blaming_first before ((also_other _ _ yx).trans (also_other _ _ inl_ne_inr))
      ((also_other _ _ inr_ne_inl).trans (also_other _ _ first_ne_second))).trans ?_
    rw [old_part, keeps, M.solve_set (also_same _ _ _)]
  refine .step (blaming_first_reads before ha) ⟨also_other _ _ first_ne_second, ?_,
    ((M.actual u y, a) : V y × V x), _, fun _ => ⟨value.symm, rfl⟩,
    works_iff.mpr ⟨depends_first before ha hb, .direct (blaming_reads_first hb)⟩,
    fun ⟨_, _, _, works⟩ => (fixedAway_first ha).no_first before hb (works_iff.mp works).1⟩
    (.direct (blaming_reads_first hb))
  exact fun q => ha (congrArg Prod.snd (value.symm.trans (q.trans (blaming_start before))))

end

/-- **At most two added variables make a variable before the outcome a productive actual
cause.** The old variables keep their order. -/
theorem blames_in_order {U ι : Type} {V : ι → Type} (M : Model U ι V) (u : U) {x y : ι}
    (before : M.rank x < M.rank y) (hx : ∃ a, a ≠ M.actual u x) (hy : ∃ b, b ≠ M.actual u y) :
    ∃ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
      ((ν = Unit ∨ ν = Two) ∧ N.rank (.inl x) < N.rank (.inl y)) ∧
        Refines (Sum.inl (α := ι)) N M ∧ ∀ r : Reading, Productive r N u (.inl x) (.inl y) := by
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := hy
  by_cases h : ∃ v, M.solve u (setOne x v) y ≠ M.actual u y
  · obtain ⟨x', h⟩ := h
    exact ⟨Unit, _, withRoot M x' (M.actual u y), ⟨.inl rfl, (addLayer_order M y _ _).mpr before⟩,
      withRoot_refines M _ _, direct_blames before h⟩
  · exact ⟨Two, _, blaming M (M.actual u x) b (M.actual u y),
      ⟨.inr rfl, (addTwo_order M y _ _ _).mpr before⟩, blaming_refines M _ _ _,
      blaming_blames before ha hb (fun v => Classical.byContradiction fun n => h ⟨v, n⟩)⟩

/-- Two sets of new variables have at most two elements. -/
theorem at_most_two {ν : Type} (h : ν = Unit ∨ ν = Two) : ∃ a b : ν, ∀ k, k = a ∨ k = b := by
  rcases h with rfl | rfl
  · exact ⟨(), (), fun _ => .inl rfl⟩
  · exact ⟨.first, .second, fun | .first => .inl rfl | .second => .inr rfl⟩

/-- **At most two added variables blame.** -/
theorem two_variables_blame : TwoVariablesBlame := by
  intro U ι V M u x y before hx hy
  obtain ⟨ν, V', N, ⟨few, _⟩, ref, yes⟩ := blames_in_order M u before hx hy
  exact ⟨ν, V', N, at_most_two few, ref, yes⟩

end WhichStep.Structural
