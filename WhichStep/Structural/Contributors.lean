module

public import WhichStep.Structural.Fix
public import WhichStep.Structural.Ness

/-! # Contributors, and the degree of responsibility

This file states two definitions from the literature for structural models.

* Beckers and Vennekens (2017) call `x` a cause of `y` if `x` is a NESS cause of `y`, and for
  some other value of `x` this would not be so (`BVCause`).
* The degree of responsibility of `x` is `1/k`, where `k` is the least number of variables
  changed or held when a cause containing `x` shows its effect under the modified version.
  If no finite number suffices, the degree is zero (`degree`).

The model with copies settles both (`settled_verdicts`). Let `x` precede `y` and let each have at
least two values. In every refinement of the model with copies in which each variable has finitely
many predecessors, `x` is a cause of `y` in the sense of Beckers and Vennekens if and only if
`x` alone could have changed `y` in the original model. The degree of responsibility is `1` in
this case and `1/2` otherwise.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Changing one variable -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y h : κ}

/-- `x` alone could have changed `y` if and only if `y` differs from its actual value when `x`
is set to some other value and nothing else is set. -/
theorem canChange_iff : CanChange N u (fun k => k = x) y ↔
    ∃ v, v ≠ N.actual u x ∧ N.solve u (also (fun _ => none) x v) y ≠ N.actual u y := by
  constructor
  · rintro ⟨d, off, ne⟩
    have same : N.solve u (also (fun _ => none) x (N.solve u d x)) = N.solve u d := by
      funext k
      apply N.hold u d _ (fun _ => True) (fun _ _ _ _ => trivial) _ k trivial
      intro i _
      by_cases q : i = x
      · subst q
        exact .inr (also_same _ _ _)
      · exact .inl ((also_other _ _ q).trans (off i q).symm)
    refine ⟨N.solve u d x, fun q => ne ?_, by rw [same]; exact ne⟩
    rw [← same, q, solve_own]
  · rintro ⟨v, _, ne⟩
    exact ⟨_, fun k q => also_other _ _ q, ne⟩

/-- A group that could have changed `y` alone passes for `y` in the modified version. -/
theorem CanChange.passes {C : κ → Prop} (c : CanChange N u C y) :
    Passes N u (Keeps N u y) C := by
  obtain ⟨d, off, ne⟩ := c
  exact ⟨d, fun k => (Classical.em (C k)).imp id (fun n => .inl (off k n)), ne⟩

/-! ## The definition of Beckers and Vennekens -/

/-- `x` is a cause of `y` in the sense of **Beckers and Vennekens** (2017) if two things hold.
First, `x` is a NESS cause of `y`. Second, `x` has some other value `v` for which this would
not be so: if `x` has the value `v` instead, then `y` has another value or `x` is no NESS cause
of `y`. -/
def BVCause (M : Model U κ W) (u : U) (x y : κ) : Prop :=
  Ness M u x y ∧ ∃ v, v ≠ M.actual u x ∧
    ((M.fix x v).actual u y ≠ M.actual u y ∨ ¬ Ness (M.fix x v) u x y)

/-- **A but-for cause is a cause in this sense**, if every variable has a finite set that
suffices for it. -/
theorem butFor_bv (fin : FiniteReasons N u) (xy : x ≠ y)
    (c : CanChange N u (fun k => k = x) y) : BVCause N u x y := by
  obtain ⟨v, hv, ne⟩ := canChange_iff.mp c
  exact ⟨ness_of_passes_alone fin xy c.passes, v, hv, .inl (by rw [fix_actual]; exact ne)⟩

/-- `x` is no cause of `y` in this sense if, for every other value of `x`, `y` still has its
actual value and `x` is still a NESS cause of `y`. -/
theorem not_bv (all : ∀ v, v ≠ N.actual u x →
    (N.fix x v).actual u y = N.actual u y ∧ Ness (N.fix x v) u x y) : ¬ BVCause N u x y := by
  rintro ⟨_, v, hv, ne | no⟩
  · exact ne (all v hv).1
  · exact no (all v hv).2

/-! ## Guards -/

/-- The variable `h` **guards** `x` for `y`. This means the following. Give `x` any value, and
then hold `h` at the value that it has now. Then some value of `x` makes `y` differ from its
actual value. -/
def Guards (N : Model U κ W) (u : U) (h x y : κ) : Prop :=
  ∀ v : W x, ∃ w : W x, N.solve u
    (also (also (fun _ => none) h (N.solve u (also (fun _ => none) x v) h)) x w) y ≠
      N.actual u y

/-- What a guard does if `x` first keeps its actual value. -/
theorem Guards.now (g : Guards N u h x y) :
    ∃ w, N.solve u (also (also (fun _ => none) h (N.actual u h)) x w) y ≠ N.actual u y := by
  obtain ⟨w, ne⟩ := g (N.actual u x)
  rw [solve_own] at ne
  exact ⟨w, ne⟩

/-- A guarded variable passes alone. -/
theorem Guards.passes (g : Guards N u h x y) :
    Passes N u (Keeps N u y) (fun k => k = x) := by
  obtain ⟨w, ne⟩ := g.now
  refine ⟨_, fun k => ?_, ne⟩
  by_cases q : k = x
  · exact .inl q
  · right
    rw [also_other _ _ q]
    by_cases r : k = h
    · subst r
      exact .inr (also_same _ _ _)
    · exact .inl (also_other _ _ r)

/-- **The verdict on a guarded variable.** Suppose that some variable guards `x` for `y`, and
that every variable has finitely many variables before it. Then `x` is a cause of `y` in the
sense of Beckers and Vennekens if and only if `x` alone could have changed `y`. -/
theorem Guards.bv_iff (g : Guards N u h x y) (fin : FiniteBefore N) (xy : x ≠ y) :
    BVCause N u x y ↔ CanChange N u (fun k => k = x) y := by
  refine ⟨fun c => Classical.byContradiction fun no => not_bv (fun v hv => ?_) c,
    butFor_bv (finiteReasons_of_before fin u) xy⟩
  have same : (N.fix x v).actual u y = N.actual u y := by
    rw [fix_actual]
    exact Classical.byContradiction fun ne => no (canChange_iff.mpr ⟨v, hv, ne⟩)
  refine ⟨same, ness_of_passes_alone (finiteReasons_of_before (N := N.fix x v) fin u) xy ?_⟩
  -- in the model with the new value of `x`, hold the guard and change `x` once more
  obtain ⟨w, ne⟩ := g v
  refine ⟨also (also (fun _ => none) h (N.solve u (also (fun _ => none) x v) h)) x w,
    fun k => ?_, fun q => ne (Eq.trans ?_ (Eq.trans q same))⟩
  · by_cases q : k = x
    · exact .inl q
    · right
      rw [also_other _ _ q, fix_actual]
      by_cases r : k = h
      · subst r
        exact .inr (also_same _ _ _)
      · exact .inl (also_other _ _ r)
  · rw [fix_solve_set v (also_same _ _ _)]

/-- **Guards persist** in every refinement. -/
theorem Guards.persists {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) {h x y : ι}
    (g : Guards M u h x y) : Guards N u (e h) (e x) (e y) := by
  intro v
  obtain ⟨w, ne⟩ := g v
  have start : Lifts (W := W) e (fun _ => none) (fun _ => none) :=
    ⟨fun _ => rfl, fun _ _ => rfl⟩
  refine ⟨w, ?_⟩
  rw [ref u _ _ (start.also inj x v) h, ref u _ _ ((start.also inj h _).also inj x w) y,
    ref.actual]
  exact ne

/-- **In the model with copies, every variable is guarded by its copy.** The outcome is any
later variable. Both variables have at least two values. -/
theorem relayed_guards {ι : Type} {V : ι → Type} (M : Model U ι V) (u : U) {x y : ι}
    (l : M.rank x < M.rank y) (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∃ b, b ≠ M.actual u y) :
    Guards (relayed M) u (.inr x) (.inl x) (.inl y) := by
  intro v
  obtain ⟨w, hw⟩ := hx v
  refine ⟨w, ?_⟩
  have xy : (Sum.inl y : ι ⊕ ι) ≠ .inl x := fun q => Nat.lt_irrefl _ (Sum.inl.inj q ▸ l)
  have hx' : (Sum.inr x : ι ⊕ ι) ≠ .inl x := nofun
  have hy' : (Sum.inl y : ι ⊕ ι) ≠ .inr x := nofun
  -- the copy has the first value of `x`, and `x` has the second one
  have copy : (relayed M).solve u (also (fun _ => none) (.inl x) v) (.inr x) = v :=
    (Model.solve_free _ (also_other _ _ hx')).trans (Model.solve_set _ (also_same _ _ _))
  rw [copy]
  let d : Act (Sum.elim V V) := also (also (fun _ => none) (.inr x) v) (.inl x) w
  have at_x : (relayed M).solve u d (.inl x) = w := Model.solve_set _ (also_same _ _ _)
  have at_h : (relayed M).solve u d (.inr x) = v :=
    Model.solve_set _ ((also_other _ _ hx').trans (also_same _ _ _))
  have free : d (.inl y) = none := (also_other _ _ xy).trans (also_other _ _ hy')
  obtain ⟨b, hb⟩ := hy
  show (relayed M).solve u d (.inl y) ≠ _
  rw [Model.solve_free _ free, (relayed_refines M).actual]
  intro q
  refine another_ne hb (Eq.trans (ite_eq_left ?_).symm q)
  exact ⟨x, l, fun q => hw (at_x.symm.trans (q.symm.trans at_h))⟩

end

/-! ## The degree of responsibility -/

/-- The least number with the property `p`. It is `0` if no number has this property. -/
noncomputable def leastNumber (p : Nat → Prop) : Nat :=
  if h : ∃ n, p n ∧ ∀ m, m < n → ¬ p m then h.choose else 0

/-- If some number has the property `p`, then there is a least one. -/
theorem exists_least {p : Nat → Prop} (h : ∃ n, p n) : ∃ n, p n ∧ ∀ m, m < n → ¬ p m := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases q : ∃ m, m < n ∧ p m
    · obtain ⟨m, l, hm⟩ := q
      exact ih m l hm
    · exact ⟨n, hn, fun m l hm => q ⟨m, l, hm⟩⟩

/-- A number with the property `p` is the least one if no smaller number has it. -/
theorem leastNumber_eq {p : Nat → Prop} {n : Nat} (hn : p n) (below : ∀ m, m < n → ¬ p m) :
    leastNumber p = n := by
  have ex : ∃ n, p n ∧ ∀ m, m < n → ¬ p m := ⟨n, hn, below⟩
  have e : leastNumber p = ex.choose := dite_eq_left ex
  obtain ⟨a, b⟩ := ex.choose_spec
  rw [e]
  rcases Nat.lt_trichotomy ex.choose n with l | l | l
  · exact absurd a (below _ l)
  · exact l
  · exact absurd hn (b _ l)

section

variable {U κ : Type} {W : κ → Type}

/-- A cause that contains `x` **shows its effect** on `y` with at most `n` variables. The cause
`C` is one in the modified version. The intervention `d` sets all members of `C`, holds some
other variables at their actual values, and gives `y` a value that is not its actual one. The
list `l` has at most `n` entries and contains all variables that are set. -/
def ShowsWith (N : Model U κ W) (u : U) (x y : κ) (n : Nat) : Prop :=
  ∃ C, Version.modified.Cause N u C y ∧ C x ∧ ∃ (d : Act W) (l : List κ), l.length ≤ n ∧
    (∀ k, d k ≠ none → k ∈ l) ∧ (∀ k, C k → d k ≠ none) ∧ Budget N u C d ∧
    N.solve u d y ≠ N.actual u y

/-- The **degree of responsibility** of `x` for `y` under the modified version. It is `1/k`,
where `k` is the least number of variables that are changed or held when a cause that contains
`x` shows its effect. It is `0` if `x` belongs to no cause. -/
noncomputable def degree (N : Model U κ W) (u : U) (x y : κ) : Rat :=
  if ∃ n, ShowsWith N u x y n then 1 / (leastNumber (ShowsWith N u x y) : Rat) else 0

variable {N : Model U κ W} {u : U} {x y h : κ} {n : Nat}

/-- At least one variable is needed, because `x` itself has to be set. -/
theorem ShowsWith.pos (s : ShowsWith N u x y n) : 0 < n := by
  obtain ⟨C, _, hx, d, l, len, all, set, _⟩ := s
  exact Nat.lt_of_lt_of_le (List.length_pos_of_mem (all x (set x hx))) len

/-- A variable that belongs to no cause has the degree `0`. -/
theorem degree_eq_zero (no : ¬ Version.modified.Blames N u x y) : degree N u x y = 0 :=
  ite_eq_right fun ⟨_, C, c, hx, _⟩ => no ⟨C, c, hx⟩

/-- `x` shows its effect on `y` **alone**, with at most `n` variables: only `x` is changed, and
all other variables that are set are held at their actual values. -/
def AloneWith (N : Model U κ W) (u : U) (x y : κ) (n : Nat) : Prop :=
  ∃ (d : Act W) (l : List κ), l.length ≤ n ∧ (∀ k, d k ≠ none → k ∈ l) ∧
    Budget N u (fun k => k = x) d ∧ N.solve u d y ≠ N.actual u y

/-- In this situation `x` is set. -/
theorem set_of_changes {d : Act W} (b : Budget N u (fun k => k = x) d)
    (ne : N.solve u d y ≠ N.actual u y) : d x ≠ none := by
  intro q
  refine ne (congrFun (budget_empty N u fun k => .inr ?_) y)
  exact (b k).elim (fun r => .inl (by rw [r]; exact q)) id

/-- If `x` passes alone, then only the group with the single member `x` counts. -/
theorem showsWith_iff (xy : x ≠ y) (p : Passes N u (Keeps N u y) (fun k => k = x)) :
    ShowsWith N u x y n ↔ AloneWith N u x y n := by
  constructor
  · rintro ⟨C, c, hx, d, l, len, all, _, b, ne⟩
    obtain rfl := c.alone hx p
    exact ⟨d, l, len, all, b, ne⟩
  · rintro ⟨d, l, len, all, b, ne⟩
    exact ⟨_, (Version.single xy).mpr p, rfl, d, l, len, all,
      fun k hk => by rw [hk]; exact set_of_changes b ne, b, ne⟩

/-- One variable is enough if and only if `x` alone could have changed `y`. -/
theorem aloneWith_one : AloneWith N u x y 1 ↔ CanChange N u (fun k => k = x) y := by
  constructor
  · rintro ⟨d, l, len, all, b, ne⟩
    refine ⟨d, fun k hk => Classical.byContradiction fun q => hk ?_, ne⟩
    have hx := all x (set_of_changes b ne)
    have hk := all k q
    match l, len with
    | [_], _ => exact (List.mem_singleton.mp hk).trans (List.mem_singleton.mp hx).symm
  · rintro ⟨d, off, ne⟩
    exact ⟨d, [x], Nat.le_refl 1, fun k hk => List.mem_singleton.mpr
      (Classical.byContradiction fun q => hk (off k q)),
      fun k => (Classical.em (k = x)).imp id (fun q => .inl (off k q)), ne⟩

/-- **The degree of a variable that shows its effect alone, with two variables.** It is `1` if
`x` alone could have changed `y`, and `1/2` otherwise. -/
theorem AloneWith.degree (xy : x ≠ y) (a : AloneWith N u x y 2) :
    Structural.degree N u x y = if CanChange N u (fun k => k = x) y then 1 else 1 / 2 := by
  have p : Passes N u (Keeps N u y) (fun k => k = x) := by
    obtain ⟨d, _, _, _, b, ne⟩ := a
    exact ⟨d, b, ne⟩
  have least : ∀ n, ShowsWith N u x y n → (∀ m, m < n → ¬ ShowsWith N u x y m) →
      Structural.degree N u x y = 1 / (n : Rat) := fun n hn below => by
    rw [← leastNumber_eq hn below]
    exact ite_eq_left ⟨n, hn⟩
  by_cases c : CanChange N u (fun k => k = x) y
  · rw [ite_eq_left c, least 1 ((showsWith_iff xy p).mpr (aloneWith_one.mpr c))
      (fun m hm s => Nat.lt_irrefl _ (Nat.lt_of_lt_of_le s.pos (Nat.le_of_lt_succ hm)))]
    grind
  · rw [ite_eq_right c, least 2 ((showsWith_iff xy p).mpr a) (fun m hm s => ?_)]
    · rfl
    · have : m = 1 := by have := s.pos; omega
      subst this
      exact c (aloneWith_one.mp ((showsWith_iff xy p).mp s))

/-- A guarded variable shows its effect with two variables: hold the guard and change `x`. -/
theorem Guards.aloneWith (g : Guards N u h x y) : AloneWith N u x y 2 := by
  obtain ⟨w, ne⟩ := g.now
  refine ⟨_, [x, h], Nat.le_refl 2, fun k hk => ?_, fun k => ?_, ne⟩
  · refine Classical.byContradiction fun n => hk ?_
    have nx : k ≠ x := fun q => n (by rw [q]; exact List.mem_cons_self)
    have nh : k ≠ h := fun q => n (by rw [q]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    rw [also_other _ _ nx, also_other _ _ nh]
  · by_cases q : k = x
    · exact .inl q
    · right
      rw [also_other _ _ q]
      by_cases r : k = h
      · subst r
        exact .inr (also_same _ _ _)
      · exact .inl (also_other _ _ r)

end

/-! ## The model with copies settles both -/

section

variable {U ι : Type} {V : ι → Type}

/-- **Settled verdicts.** Let `x` be before `y` in `M`, and let both have at least two values.
Let `N` be the model with copies or a refinement of it, and let finitely many variables come
before each variable of `N`. This holds if `N` has finitely many variables. The map `e` places
the variables of the model with copies among those of `N`.
* `x` is a cause of `y` on its own in all three Halpern-Pearl versions, and a NESS cause.
* `x` is a cause of `y` in the sense of Beckers and Vennekens if and only if `x` alone could
  have changed `y`.
* The degree of responsibility of `x` for `y` is `1` if `x` alone could have changed `y`, and
  `1/2` otherwise. -/
theorem settled_verdicts (M : Model U ι V) (u : U) {x y : ι} (before : M.rank x < M.rank y)
    (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∀ a : V y, ∃ b, b ≠ a) {κ : Type} {W : κ → Type}
    {e : ι ⊕ ι → κ} (inj : ∀ i j, e i = e j → i = j)
    (hV : (fun k => W (e k)) = Sum.elim V V) (N : Model U κ W)
    (ref : Refines e N (hV ▸ relayed M)) (fin : FiniteBefore N) :
    ((∀ v : Version, v.Cause N u (fun k => k = e (.inl x)) (e (.inl y))) ∧
      Ness N u (e (.inl x)) (e (.inl y))) ∧
    (BVCause N u (e (.inl x)) (e (.inl y)) ↔ CanChange M u (fun k => k = x) y) ∧
    degree N u (e (.inl x)) (e (.inl y)) =
      if CanChange M u (fun k => k = x) y then 1 else 1 / 2 := by
  have guard := relayed_guards M u before hx (hy _)
  have can : CanChange (relayed M) u (fun k => k = .inl x) (.inl y) ↔
      CanChange M u (fun k => k = x) y := by
    have := canChange_stable _ _ (Sum.elim V V) Sum.inl inl_inj (relayed M) M
      (relayed_refines M) u (fun k => k = x) y
    rw [image_single] at this
    exact iff_of_eq this
  rw [← can]
  -- from here on, only the guard matters
  have general : ∀ {V₁ : ι ⊕ ι → Type} (hV : (fun k => W (e k)) = V₁) (R : Model U (ι ⊕ ι) V₁)
      {h x y : ι ⊕ ι}, Refines e N (hV ▸ R) → Guards R u h x y → x ≠ y →
      ((∀ v : Version, v.Cause N u (fun k => k = e x) (e y)) ∧ Ness N u (e x) (e y)) ∧
      (BVCause N u (e x) (e y) ↔ CanChange R u (fun k => k = x) y) ∧
      degree N u (e x) (e y) = if CanChange R u (fun k => k = x) y then 1 else 1 / 2 := by
    intro V₁ hV R h x y ref g xy
    subst hV
    have g := g.persists inj ref
    have xy : e x ≠ e y := fun q => xy (inj _ _ q)
    have can : CanChange N u (fun k => k = e x) (e y) ↔ CanChange R u (fun k => k = x) y := by
      have := canChange_stable _ _ W e inj N R ref u (fun k => k = x) y
      rw [image_single] at this
      exact iff_of_eq this
    rw [← can]
    exact ⟨⟨fun v => (Version.single xy).mpr (v.of_modified g.passes),
      ness_of_passes_alone (finiteReasons_of_before fin u) xy g.passes⟩,
      g.bv_iff fin xy, g.aloneWith.degree xy⟩
  exact general hV (relayed M) ref guard
    (fun q => Nat.lt_irrefl _ (Sum.inl.inj q ▸ before))

/-- **Settled verdicts in the model with copies itself.** Here `M` has finitely many variables.
The list `l` contains them. -/
theorem settled_in_copies (M : Model U ι V) (l : List ι) (all : ∀ i, i ∈ l) (u : U) {x y : ι}
    (before : M.rank x < M.rank y) (hx : ∀ a : V x, ∃ b, b ≠ a) (hy : ∀ a : V y, ∃ b, b ≠ a) :
    ((∀ v : Version, v.Cause (relayed M) u (fun k => k = .inl x) (.inl y)) ∧
      Ness (relayed M) u (.inl x) (.inl y)) ∧
    (BVCause (relayed M) u (.inl x) (.inl y) ↔ CanChange M u (fun k => k = x) y) ∧
    degree (relayed M) u (.inl x) (.inl y) =
      if CanChange M u (fun k => k = x) y then 1 else 1 / 2 := by
  refine settled_verdicts M u before hx hy (W := Sum.elim V V) (e := id) (fun _ _ q => q) rfl
    (relayed M) (refines_self _) (finiteBefore_of_list _ (l.map .inl ++ l.map .inr) ?_)
  rintro (i | i)
  · exact List.mem_append_left _ (List.mem_map_of_mem (all i))
  · exact List.mem_append_right _ (List.mem_map_of_mem (all i))

end

/-! ## The verdicts on Suzy and on the lamp -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U}

/-- How to find the actual state of the model with a fixed `x`. In the state `t`, `x` has the
given value and all other variables satisfy their equations. -/
theorem fix_state {x : κ} (t : (i : κ) → W i)
    (rest : ∀ i, i ≠ x → t i = N.eqn u i (fun j _ => t j)) :
    (N.fix x (t x)).actual u = t := by
  refine (Model.solve_unique _ _ _ _ fun i => ?_).symm
  show t i = (N.fix x (t x)).eqn u i (fun j _ => t j)
  by_cases q : i = x
  · subst q
    exact (fix_eqn_self _ _).symm
  · exact (rest i q).trans (fix_eqn_other _ q _).symm

/-- A way to show that `j` passes alone for `k` in the model with a fixed `x`. The state `t` is
the actual state of this model. The state `s` results from the intervention `d`. It sets `x`,
changes only `j`, and holds other variables at their values in `t`. -/
theorem fix_passes {x j k : κ} (d : Act W) (s t : (i : κ) → W i)
    (rest : ∀ i, i ≠ x → t i = N.eqn u i (fun j _ => t j)) (set : d x ≠ none)
    (changed : ∀ i, s i = (d i).getD (N.eqn u i (fun j _ => s j)))
    (held : ∀ i, i = j ∨ d i = none ∨ d i = some (t i)) (differ : s k ≠ t k) :
    Passes (N.fix x (t x)) u (Keeps (N.fix x (t x)) u k) (fun i => i = j) := by
  have ht := fix_state (N := N) (u := u) t rest
  have hs : (N.fix x (t x)).solve u d = s := by
    cases hd : d x with
    | none => exact absurd hd set
    | some w => rw [fix_solve_set _ hd]; exact (N.solve_unique u d s changed).symm
  refine ⟨d, fun i => ?_, ?_⟩
  · rw [ht]
    exact held i
  · show ¬ ((N.fix x (t x)).solve u d k = (N.fix x (t x)).actual u k)
    rw [hs, ht]
    exact differ

/-- **A chain clears for good.** Suppose that the following holds in `M` for every other value
of `x`. If `x` has this value, then `y` keeps its actual value, `x` passes alone for `m`, and
`m` passes alone for `y`. Then `x` is no cause of `y` in the sense of Beckers and Vennekens, in
`M` and in every refinement in which finitely many variables come before each variable. -/
theorem chain_clears {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) (fin : FiniteBefore N)
    {x m y : ι} (xm : x ≠ m) (my : m ≠ y)
    (chain : ∀ v, v ≠ M.actual u x → (M.fix x v).actual u y = M.actual u y ∧
      Passes (M.fix x v) u (Keeps (M.fix x v) u m) (fun k => k = x) ∧
      Passes (M.fix x v) u (Keeps (M.fix x v) u y) (fun k => k = m)) :
    ¬ BVCause N u (e x) (e y) := by
  refine not_bv fun v hv => ?_
  rw [ref.actual] at hv
  obtain ⟨same, one, two⟩ := chain v hv
  have ref' := ref.fix inj x v
  have fin' : FiniteReasons (N.fix (e x) v) u :=
    finiteReasons_of_before (N := N.fix (e x) v) fin u
  refine ⟨?_, (passing_variable_stays_ness inj _ _ ref' fin' xm one).trans
    (passing_variable_stays_ness inj _ _ ref' fin' my two)⟩
  rw [ref'.actual, ref.actual]
  exact same

/-- **The switch that lights the lamp is not blamed.** The lamp has a direct switch and a
backup switch, and `via` says that only the backup switch is on. In this model and in every
refinement in which finitely many variables come before each variable, the direct switch is no
cause of the light in the sense of Beckers and Vennekens. If it were off, then the lamp would
still be lit, and the direct switch would still be a NESS cause of this: it would be the reason
why `via` is on. -/
theorem direct_never_contributes {e : Via → κ} (inj : ∀ i j, e i = e j → i = j)
    {N : Model U κ (fun _ => Bool)} (ref : Refines e N lampVia) (fin : FiniteBefore N)
    (u : U) : ¬ BVCause N u (e .direct) (e .lit) := by
  refine chain_clears (W := fun _ => Bool) (m := .via) inj ref fin (by decide) (by decide)
    fun v hv => ?_
  rw [lampVia_actual] at hv
  -- the state with the direct switch off
  let t : Via → Bool := fun | .direct => false | _ => true
  have rest : ∀ i, i ≠ .direct → t i = (lampVia (U := U)).eqn u i (fun j _ => t j) := by
    intro i hi
    cases i with
    | direct => exact absurd rfl hi
    | _ => rfl
  obtain rfl : v = t .direct := by
    cases v with
    | true => exact absurd rfl hv
    | false => rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [fix_state t rest, lampVia_actual]
    rfl
  · exact fix_passes (fun | .direct => some true | _ => none)
      (fun | .via => false | _ => true) t rest nofun (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide)
  · exact fix_passes (fun | .direct => some false | .via => some false | _ => none)
      (fun | .backup => true | _ => false) t rest nofun (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp [t]) (by decide)

/-- If `z` alone suffices for `v` and belongs to every set that suffices for `v`, then `z` is
the only direct NESS cause of `v`. -/
theorem only_direct {v z x : κ} (suf : Suffices N u (fun k => k = z) v)
    (need : ∀ S, Suffices N u S v → S z) (d : DirectNess N u x v) : x = z := by
  obtain ⟨S, hx, all, less⟩ := d
  refine Classical.byContradiction fun ne => less (suf.mono fun k hk _ => ?_)
  rw [hk]
  exact ⟨need S all, fun q => ne q.symm⟩

end

end WhichStep.Structural
