module

public import WhichStep.Structural.Contributors
public import WhichStep.Structural.FinalVerdicts

/-! # What other definitions say about the lamp

Five definitions of cause are compared on three models of one lamp: the first description, the
second one, and the full log that refines both. Each definition gives a row of a table (`TableRow`),
with one verdict for each switch in each model. The last entry of a row is the final verdict on
a variable `x` that could not have changed `y` alone. All five rows are proved here
(`table_rows`).

| Definition | first `a`, `b` | second `a`, `b` | full log `a`, `b` | final |
|---|---|---|---|---|
| But-for test | no, no | no, no | no, no | no |
| Halpern-Pearl, each version | yes, no | no, yes | yes, yes | yes |
| NESS test | yes, no | no, yes | yes, yes | yes |
| Beckers and Vennekens 2017 | no, no | no, no | no, no | no |
| Degree of responsibility | 1/2, 0 | 0, 1/2 | 1/2, 1/2 | 1/2 |

The final verdicts are about any `x` before `y`, both with at least two values. Models and
refinements have finitely many variables. The final verdict depends only on the question whether
`x` alone could have changed `y` (`definitions_settle`). Every model has a refinement in which it
is reached, and no other verdict can be final (`AllSettle.only`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## New names do not change the NESS test -/

section

variable {U ι κ : Type} {W : κ → Type} {f : ι → κ} {N : Model U κ W}
  {M : Model U ι (fun i => W (f i))}

/-- New names do not change which sets suffice. -/
theorem NewNames.suffices (h : NewNames f N M) (u : U) (S : κ → Prop) (v : ι) :
    Suffices N u S (f v) ↔ Suffices M u (fun i => S (f i)) v := by
  have act := h.refines.actual u
  constructor
  · intro suf s hs
    obtain ⟨s', hs'⟩ := h.values s
    obtain rfl : (fun i => s' (f i)) = s := funext hs'
    rw [h.eqn, ← act]
    refine suf s' fun k hk => ?_
    obtain ⟨i, rfl⟩ := h.onto k
    exact (hs i hk).trans (act i).symm
  · intro suf s hs
    rw [← h.eqn, act]
    exact suf (fun i => s (f i)) fun i hi => (hs _ hi).trans (act i)

/-- New names do not change the direct NESS causes. -/
theorem NewNames.directNess (h : NewNames f N M) (u : U) (x v : ι) :
    DirectNess N u (f x) (f v) ↔ DirectNess M u x v := by
  constructor
  · rintro ⟨S, hx, suf, need⟩
    refine ⟨fun i => S (f i), hx, (h.suffices u S v).mp suf, fun q => need ?_⟩
    exact (h.suffices u _ v).mpr (q.mono fun i hi _ => ⟨hi.1, fun r => hi.2 (h.inj _ _ r)⟩)
  · rintro ⟨S, hx, suf, need⟩
    refine ⟨fun k => ∃ i, S i ∧ f i = k, ⟨x, hx, rfl⟩,
      (h.suffices u _ v).mpr (suf.mono fun i hi _ => ⟨i, hi, rfl⟩), fun q => need ?_⟩
    refine ((h.suffices u _ v).mp q).mono fun i hi _ => ?_
    obtain ⟨⟨j, hj, r⟩, ne⟩ := hi
    exact ⟨h.inj _ _ r ▸ hj, fun q => ne (congrArg f q)⟩

/-- New names do not change the NESS causes. -/
theorem NewNames.ness (h : NewNames f N M) (u : U) (x y : ι) :
    Ness N u (f x) (f y) ↔ Ness M u x y := by
  constructor
  · have key : ∀ k, Relation.TransGen (DirectNess N u) (f x) k →
        ∀ y, f y = k → Ness M u x y := by
      intro k c
      induction c with
      | single d =>
        rintro y rfl
        exact ((h.directNess u x y).mp d).ness
      | @tail z _ _ d ih =>
        rintro y rfl
        obtain ⟨z, rfl⟩ := h.onto z
        exact (ih z rfl).trans ((h.directNess u z y).mp d).ness
    exact fun c => key _ c y rfl
  · intro c
    replace c : Relation.TransGen (DirectNess M u) x y := c
    induction c with
    | single d => exact ((h.directNess u _ _).mpr d).ness
    | tail _ d ih => exact ih.trans ((h.directNess u _ _).mpr d).ness

end

/-! ## A variable that shows its effect alone still does so in every refinement -/

section

variable {U ι κ : Type} {W : κ → Type} {e : ι → κ} {N : Model U κ W}
  {M : Model U ι (fun i => W (e i))} {u : U} {x y : ι} {n : Nat}

/-- If `x` shows its effect on `y` alone, with at most `n` variables, then it does so in every
refinement. The old intervention still works. -/
theorem AloneWith.persists (a : AloneWith M u x y n) (inj : ∀ i j, e i = e j → i = j)
    (ref : Refines e N M) : AloneWith N u (e x) (e y) n := by
  obtain ⟨d, l, len, all, b, ne⟩ := a
  refine ⟨push e d, l.map e, by rw [List.length_map]; exact len, fun k hk => ?_, fun k => ?_, ?_⟩
  · by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj] at hk
      exact List.mem_map_of_mem (all i hk)
    · exact absurd (push_new d fun i q => t ⟨i, q⟩) hk
  · by_cases t : ∃ i, e i = k
    · obtain ⟨i, rfl⟩ := t
      rw [push_old inj, ref.actual]
      exact (b i).imp (congrArg e) id
    · exact .inr (.inl (push_new d fun i q => t ⟨i, q⟩))
  · rw [ref u d _ (push_lifts inj d) y, ref.actual]
    exact ne

/-- The but-for test on a single variable gives the same verdict in every refinement. -/
theorem canChange_single (inj : ∀ i j, e i = e j → i = j) (ref : Refines e N M) :
    CanChange N u (fun k => k = e x) (e y) ↔ CanChange M u (fun k => k = x) y := by
  have := canChange_stable _ _ W e inj N M ref u (fun k => k = x) y
  rw [image_single] at this
  exact iff_of_eq this

end

/-! ## The definitions as rules -/

section

variable {U β : Type}

/-- A definition that speaks about a single variable `x` and an outcome `y` gives a rule. A
group that does not have exactly one member gets the verdict `rest`. -/
noncomputable def onSingles
    (Δ : (κ : Type) → (W : κ → Type) → Model U κ W → U → κ → κ → β) (rest : β) : Rule U β :=
  fun κ W N u C y => if h : ∃ x, C = fun k => k = x then Δ κ W N u h.choose y else rest

/-- On a single variable this rule gives the verdict of the definition. -/
theorem onSingles_eq (Δ : (κ : Type) → (W : κ → Type) → Model U κ W → U → κ → κ → β) (rest : β)
    {κ : Type} {W : κ → Type} (N : Model U κ W) (u : U) (x y : κ) :
    (onSingles Δ rest).verdict N u x y = Δ κ W N u x y := by
  have h : ∃ z, (fun k => k = x) = fun k => k = z := ⟨x, rfl⟩
  have same : h.choose = x := ((iff_of_eq (congrFun h.choose_spec x)).mp rfl).symm
  refine (dite_eq_left h).trans ?_
  rw [same]

/-- The but-for test. -/
def butForRule : Rule U Prop := fun _ _ N u C y => CanChange N u C y

/-- The Halpern-Pearl definition in the version `v`. -/
def versionRule (v : Version) : Rule U Prop := fun _ _ N u C y => v.Cause N u C y

/-- The NESS test. -/
noncomputable def nessRule : Rule U Prop := onSingles (fun _ _ N u x y => Ness N u x y) False

/-- The definition of Beckers and Vennekens (2017). -/
noncomputable def bvRule : Rule U Prop := onSingles (fun _ _ N u x y => BVCause N u x y) False

/-- The degree of responsibility under the modified version. -/
noncomputable def degreeRule : Rule U Rat := onSingles (fun _ _ N u x y => degree N u x y) 0

end

/-! ## Final verdicts -/

section

variable {U β : Type} {V : Pair → Type} {a : U → V .x} {f : U → V .x → V .y} {u : U} {b : β}
  {Δ : Rule U β}

/-- A set of variables is finite if some list contains all of them. -/
abbrev FinitelyMany (κ : Type) : Prop := ∃ l : List κ, ∀ k, k ∈ l

/-- **No other verdict can be final.** Suppose that every model with a given response has a
refinement in which the verdict is finally `b`. Then every final verdict in such a model
is `b`. -/
theorem AllSettle.only {K : Type → Prop} (hK : SizeLimit K) (h : AllSettle K Δ a f u b)
    {A : Declared U Pair V} (size : K (Pair ⊕ A.ν)) (hA : Responds a f A)
    (final : Final K Δ A.model u (fun k => k = .inl .x) (.inl .y)) :
    Δ.verdict A.model u (.inl .x) (.inl .y) = b :=
  (one_fate hK Δ a f u).2 _ _ ((allSettle_iff hK).mpr ⟨A, size, hA, final, rfl⟩) h

/-- In a model with the response `f`, `x` alone could have changed `y` if and only if `f` gives
some other value of `y`. -/
theorem Responds.canChange {A : Declared U Pair V} (h : Responds a f A) :
    CanChange A.model u (fun k => k = .inl .x) (.inl .y) ↔ ∃ v, f u v ≠ f u (a u) := by
  have start : Lifts (W := Sum.elim V A.V') (Sum.inl (α := Pair)) (fun _ => none)
      (fun _ => none) := ⟨fun _ => rfl, fun _ _ => rfl⟩
  have resp : ∀ v : V .x,
      A.model.solve u (also (fun _ => none) (.inl .x) v) (.inl .y) = f u v := by
    intro v
    rw [← h.response u v, lifts_unique (start.also inl_inj Pair.x v)
      (push_lifts (W := Sum.elim V A.V') inl_inj _)]
    rfl
  have act : A.model.actual u (.inl .x) = a u := by
    rw [← h.actual u, Model.actual, lifts_unique start
      (push_lifts (W := Sum.elim V A.V') inl_inj _)]
    rfl
  have out : A.model.actual u (.inl .y) = f u (a u) := by
    rw [← resp (a u), ← act, solve_own]
  rw [canChange_iff, out]
  constructor
  · rintro ⟨v, _, ne⟩
    exact ⟨v, fun q => ne ((resp v).trans q)⟩
  · rintro ⟨v, ne⟩
    refine ⟨v, fun q => ne ?_, fun q => ne ((resp v).symm.trans q)⟩
    rw [q, act]

/-- **Settling by copies.** Suppose that a rule gives the verdict `b` on `x` and `y` in the
model with copies and in all its finite refinements, for every finite model with a given
response. Then every such model has a refinement in which the verdict is finally `b`. -/
theorem settle_by_copies (h : ∀ A : Declared U Pair V, Responds a f A → ∀ (κ : Type)
    (W : κ → Type) (e : (Pair ⊕ A.ν) ⊕ (Pair ⊕ A.ν) → κ) (_ : ∀ i j, e i = e j → i = j)
    (hV : (fun k => W (e k)) = Sum.elim (Sum.elim V A.V') (Sum.elim V A.V')) (N : Model U κ W),
    Refines e N (hV ▸ relayed A.model) → FinitelyMany κ →
    Δ.verdict N u (e (.inl (.inl .x))) (e (.inl (.inl .y))) = b) :
    AllSettle FinitelyMany Δ a f u b := by
  intro A size hA
  have here := h A hA _ (Sum.elim (Sum.elim V A.V') (Sum.elim V A.V')) id (fun _ _ q => q) rfl
    (relayed A.model) (refines_self _) (SizeLimit.finite.sum size size)
  refine ⟨Pair ⊕ A.ν, Sum.elim V A.V', relayed A.model, SizeLimit.finite.sum size size,
    relayed_refines A.model, ?_⟩
  rw [show old (ν := Pair ⊕ A.ν) (fun k : Pair ⊕ A.ν => k = .inl .x) = _ from
    image_single Sum.inl _]
  refine ⟨fun κ size' W e inj hV N ref => ?_, here⟩
  rw [image_single]
  exact (h A hA κ W e inj hV N ref size').trans here.symm

/-- **The final verdict of each definition.** Let `x` and `y` have at least two values each.
Take the models with finitely many variables in which `x` is before `y`, `x` has the actual
value `a u`, and `y` responds to `x` according to `f`. All of them have a refinement with
finitely many variables in which the verdict on `x` and `y` is final.
* For the but-for test and for the definition of Beckers and Vennekens, it is "yes" if `x` alone
  could have changed `y`, and "no" otherwise.
* For the three Halpern-Pearl versions and for the NESS test, it is "yes".
* The degree of responsibility is finally `1` if `x` alone could have changed `y`, and `1/2`
  otherwise. -/
theorem definitions_settle (hx : ∀ c : V .x, ∃ d, d ≠ c) (hy : ∀ c : V .y, ∃ d, d ≠ c)
    (a : U → V .x) (f : U → V .x → V .y) (u : U) :
    AllSettle FinitelyMany butForRule a f u (∃ v, f u v ≠ f u (a u)) ∧
    (∀ v, AllSettle FinitelyMany (versionRule v) a f u True) ∧
    AllSettle FinitelyMany nessRule a f u True ∧
    AllSettle FinitelyMany bvRule a f u (∃ v, f u v ≠ f u (a u)) ∧
    AllSettle FinitelyMany degreeRule a f u (if ∃ v, f u v ≠ f u (a u) then 1 else 1 / 2) := by
  have copies := fun (A : Declared U Pair V) (hA : Responds a f A) (κ : Type) (W : κ → Type)
    (e : (Pair ⊕ A.ν) ⊕ (Pair ⊕ A.ν) → κ) (inj : ∀ i j, e i = e j → i = j)
    (hV : (fun k => W (e k)) = Sum.elim (Sum.elim V A.V') (Sum.elim V A.V')) (N : Model U κ W)
    (ref : Refines e N (hV ▸ relayed A.model)) (size : FinitelyMany κ) =>
    settled_verdicts A.model u hA.before hx hy inj hV N ref
      (size.elim fun l all => finiteBefore_of_list N l all)
  refine ⟨settle_by_copies fun A hA κ W e inj hV N ref _ => ?_, fun v => ?_,
    settle_by_copies fun A hA κ W e inj hV N ref size => ?_,
    settle_by_copies fun A hA κ W e inj hV N ref size => ?_,
    settle_by_copies fun A hA κ W e inj hV N ref size => ?_⟩
  · rw [← hA.canChange]
    have refines : ∀ {V₁ : (Pair ⊕ A.ν) ⊕ (Pair ⊕ A.ν) → Type} (hV : (fun k => W (e k)) = V₁)
        (R : Model U _ V₁) {x y}, Refines e N (hV ▸ R) →
        (CanChange N u (fun k => k = e x) (e y) ↔ CanChange R u (fun k => k = x) y) := by
      intro V₁ hV R x y ref
      subst hV
      exact canChange_single inj ref
    exact propext ((refines hV _ ref).trans
      (canChange_single (W := Sum.elim (Sum.elim V A.V') (Sum.elim V A.V')) inl_inj
        (relayed_refines A.model)))
  · exact versions_settle SizeLimit.finite v hx hy a f u
  · rw [nessRule, onSingles_eq]
    exact eq_true (copies A hA κ W e inj hV N ref size).1.2
  · rw [bvRule, onSingles_eq, ← hA.canChange]
    exact propext (copies A hA κ W e inj hV N ref size).2.1
  · rw [degreeRule, onSingles_eq, ← hA.canChange]
    exact (copies A hA κ W e inj hV N ref size).2.2

end

/-! ## The table -/

section

variable {U β : Type}

/-- A **row of the table**. It lists the verdicts of a rule on the statement "this switch alone
is a cause of the light". There is one for each switch in the first description, in the second
one and in the full log. The entry `last` is about models with finitely many variables in which
`x` is before `y`, both have at least two values, and `x` alone could not have changed `y`. All
of them have a refinement in which the verdict on `x` is finally `last`. -/
structure TableRow (Δ : Rule U β) (a₁ b₁ a₂ b₂ a₃ b₃ last : β) : Prop where
  /-- The verdicts on `a` and `b` in the first description. -/
  first : ∀ u, Δ.verdict lampFirst u .a .lit = a₁ ∧ Δ.verdict lampFirst u .b .lit = b₁
  /-- The verdicts on `a` and `b` in the second description. -/
  second : ∀ u, Δ.verdict lampSecond u .a .lit = a₂ ∧ Δ.verdict lampSecond u .b .lit = b₂
  /-- The verdicts on `a` and `b` in the full log. -/
  full : ∀ u, Δ.verdict lampThree u .a .lit = a₃ ∧ Δ.verdict lampThree u .b .lit = b₃
  /-- The final verdict if `x` alone could not have changed `y`. -/
  final : ∀ {V : Pair → Type}, (∀ c : V .x, ∃ d, d ≠ c) → (∀ c : V .y, ∃ d, d ≠ c) →
    ∀ (a : U → V .x) (f : U → V .x → V .y) (u : U), (∀ v, f u v = f u (a u)) →
      AllSettle FinitelyMany Δ a f u last

/-- The backup switch is no NESS cause of the light. The direct switch alone suffices for the
light, and every set that suffices for it contains the direct switch. -/
theorem backup_not_ness (u : U) : ¬ Ness (lampVia (U := U)) u .backup .lit := by
  have eqn : ∀ r : Via → Bool,
      (lampVia (U := U)).eqn u .lit (fun j _ => r j) = (r .direct || r .via) := fun _ => rfl
  have only : ∀ {x}, DirectNess (lampVia (U := U)) u x .lit → x = .direct := by
    refine only_direct (fun r hr => ?_) (fun S suf => Classical.byContradiction fun n => ?_)
    · rw [eqn, hr _ rfl, lampVia_actual, lampVia_actual]
      rfl
    · have := suf (fun k => if k = .direct then false else (lampVia (U := U)).actual u k)
        (fun k hk => ite_eq_right fun q : k = .direct => n (q ▸ hk))
      rw [eqn, ite_eq_left rfl, ite_eq_right (by decide), lampVia_actual, lampVia_actual] at this
      exact absurd this (by decide)
  intro c
  replace c : Relation.TransGen (DirectNess (lampVia (U := U)) u) .backup .lit := c
  cases c with
  | single d => exact absurd (only d) (by decide)
  | tail c d =>
    obtain rfl := only d
    exact absurd (Ness.before (N := lampVia (U := U)) (u := u) c) (Nat.not_lt_zero 1)

/-- The direct switch shows its effect alone, with two variables: turn it off and hold `via` at
its actual value. -/
theorem direct_aloneWith (u : U) : AloneWith (lampVia (U := U)) u .direct .lit 2 := by
  let d : Act (fun _ : Via => Bool) := fun | .direct => some false | .via => some false | _ => none
  refine ⟨d, [.direct, .via], Nat.le_refl 2, fun k hk => ?_, fun k => ?_, ?_⟩
  · cases k with
    | direct => decide
    | via => decide
    | backup => exact absurd rfl hk
    | lit => exact absurd rfl hk
  · cases k with
    | direct => exact .inl rfl
    | via => exact .inr (.inr (by rw [lampVia_actual]; rfl))
    | backup => exact .inr (.inl rfl)
    | lit => exact .inr (.inl rfl)
  · have off : ∀ k, d k = some false → (lampVia (U := U)).solve u d k = false :=
      fun k h => Model.solve_set _ h
    rw [lampVia_actual, lampVia_lit u d rfl, off .direct rfl, off .via rfl]
    decide

/-- **The table.** The rows are the but-for test, each version of the Halpern-Pearl definition,
the NESS test, the definition of Beckers and Vennekens, and the degree of responsibility. The
columns are `a` and `b` in the first description, in the second one and in the full log, and
the final verdict if `x` alone could not have changed `y`. -/
theorem table_rows :
    TableRow (butForRule (U := U)) False False False False False False False ∧
    (∀ v : Version, TableRow (versionRule (U := U) v) True False False True True True True) ∧
    TableRow (nessRule (U := U)) True False False True True True True ∧
    TableRow (bvRule (U := U)) False False False False False False False ∧
    TableRow (degreeRule (U := U)) (1 / 2) 0 0 (1 / 2) (1 / 2) (1 / 2) (1 / 2) := by
  -- the places of the switches of `lampVia` in the full log
  have three := both_descriptions_right (U := U)
  have inj₁ : ∀ i j : Via, (Via.first i).inThree = (Via.first j).inThree → i = j := by
    intro i j; cases i <;> cases j <;> decide
  have inj₂ : ∀ i j : Via, (Via.second i).inThree = (Via.second j).inThree → i = j := by
    intro i j; cases i <;> cases j <;> decide
  have t₁ : Refines (fun i => (Via.first i).inThree) (lampThree (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.1 first_names.refines
  have t₂ : Refines (fun i => (Via.second i).inThree) (lampThree (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.2 second_names.refines
  have finFirst : FiniteBefore (lampFirst (U := U)) :=
    finiteBefore_of_list _ [.a, .b, .onlyB, .lit] (by intro k; cases k <;> decide)
  have finSecond : FiniteBefore (lampSecond (U := U)) :=
    finiteBefore_of_list _ [.a, .b, .onlyA, .lit] (by intro k; cases k <;> decide)
  have finThree : FiniteBefore (lampThree (U := U)) :=
    finiteBefore_of_list _ [.a, .b, .onlyB, .onlyA, .both, .lit] (by intro k; cases k <;> decide)
  have n₁ := first_names (U := U)
  have n₂ := second_names (U := U)
  -- the but-for test blames neither switch
  have no : ∀ {κ : Type} {N : Model U κ (fun _ => Bool)} {e : Via → κ},
      (∀ i j, e i = e j → i = j) → Refines e N lampVia → ∀ (u : U) (s : Lamp), s ≠ .lit →
      ¬ CanChange N u (fun k => k = e s.inFirst) (e .lit) := by
    intro κ N e inj ref u s hs c
    refine lamp_overdetermined u s hs ((canChange_single (W := fun _ => Bool) ?_
      (lampVia_refines (.inl rfl))).mp ((canChange_single (W := fun _ => Bool) inj ref).mp c))
    intro i j
    cases i <;> cases j <;> decide
  -- the direct switch shows its effect with two variables
  have half : ∀ {κ : Type} {N : Model U κ (fun _ => Bool)} {e : Via → κ},
      (∀ i j, e i = e j → i = j) → Refines e N lampVia → ∀ u : U,
      degree N u (e .direct) (e .lit) = 1 / 2 := by
    intro κ N e inj ref u
    refine (((direct_aloneWith u).persists (W := fun _ => Bool) inj ref).degree
      (fun q => absurd (inj _ _ q) (by decide))).trans (ite_eq_right (no inj ref u .a (by decide)))
  have alone := fun u : U => lamp_textbook .modified u
  have settle := fun {V : Pair → Type} (hx : ∀ c : V .x, ∃ d, d ≠ c)
    (hy : ∀ c : V .y, ∃ d, d ≠ c) (a : U → V .x) (f : U → V .x → V .y) (u : U) =>
    definitions_settle hx hy a f u
  have cannot : ∀ {V : Pair → Type} {a : U → V .x} {f : U → V .x → V .y} {u : U},
      (∀ v, f u v = f u (a u)) → ¬ ∃ v, f u v ≠ f u (a u) := fun h ⟨v, ne⟩ => ne (h v)
  refine ⟨⟨fun u => ?_, fun u => ?_, fun u => ?_, fun hx hy a f u h => ?_⟩,
    fun v => ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun hx hy a f u h => ?_⟩,
    ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun hx hy a f u h => ?_⟩,
    ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun hx hy a f u h => ?_⟩,
    ⟨fun u => ?_, fun u => ?_, fun u => ?_, fun hx hy a f u h => ?_⟩⟩
  -- the but-for test
  · exact ⟨eq_false (no n₁.inj n₁.refines u .a (by decide)),
      eq_false (no n₁.inj n₁.refines u .b (by decide))⟩
  · exact ⟨eq_false (no n₂.inj n₂.refines u .b (by decide)),
      eq_false (no n₂.inj n₂.refines u .a (by decide))⟩
  · exact ⟨eq_false (no inj₁ t₁ u .a (by decide)), eq_false (no inj₁ t₁ u .b (by decide))⟩
  · rw [← eq_false (cannot h)]
    exact (settle hx hy a f u).1
  -- the Halpern-Pearl versions
  · obtain ⟨⟨yes, no⟩, _⟩ := lamp_textbook v u
    exact ⟨eq_true yes, eq_false fun c => no ⟨_, c, rfl⟩⟩
  · obtain ⟨_, ⟨yes, no⟩, _⟩ := lamp_textbook v u
    exact ⟨eq_false fun c => no ⟨_, c, rfl⟩, eq_true yes⟩
  · obtain ⟨_, _, ⟨yes, yes'⟩, _⟩ := lamp_textbook v u
    exact ⟨eq_true yes, eq_true yes'⟩
  · exact (settle hx hy a f u).2.1 v
  -- the NESS test
  · rw [nessRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_true (ness_of_passes_alone (finiteReasons_of_before finFirst u) (by decide)
      (alone u).1.1.2.1), eq_false fun c => backup_not_ness u ((n₁.ness u _ _).mp c)⟩
  · rw [nessRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_false fun c => backup_not_ness u ((n₂.ness u _ _).mp c),
      eq_true (ness_of_passes_alone (finiteReasons_of_before finSecond u) (by decide)
        (alone u).2.1.1.2.1)⟩
  · rw [nessRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_true (ness_of_passes_alone (finiteReasons_of_before finThree u) (by decide)
        (alone u).2.2.1.1.2.1),
      eq_true (ness_of_passes_alone (finiteReasons_of_before finThree u) (by decide)
        (alone u).2.2.1.2.2.1)⟩
  · exact (settle hx hy a f u).2.2.1
  -- the definition of Beckers and Vennekens
  · rw [bvRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_false (direct_never_contributes n₁.inj n₁.refines finFirst u),
      eq_false fun c => backup_not_ness u ((n₁.ness u _ _).mp c.1)⟩
  · rw [bvRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_false fun c => backup_not_ness u ((n₂.ness u _ _).mp c.1),
      eq_false (direct_never_contributes n₂.inj n₂.refines finSecond u)⟩
  · rw [bvRule, onSingles_eq, onSingles_eq]
    exact ⟨eq_false (direct_never_contributes inj₁ t₁ finThree u),
      eq_false (direct_never_contributes inj₂ t₂ finThree u)⟩
  · rw [← eq_false (cannot h)]
    exact (settle hx hy a f u).2.2.2.1
  -- the degree of responsibility
  · rw [degreeRule, onSingles_eq, onSingles_eq]
    exact ⟨half n₁.inj n₁.refines u, degree_eq_zero (alone u).1.2⟩
  · rw [degreeRule, onSingles_eq, onSingles_eq]
    exact ⟨degree_eq_zero (alone u).2.1.2, half n₂.inj n₂.refines u⟩
  · rw [degreeRule, onSingles_eq, onSingles_eq]
    exact ⟨half inj₁ t₁ u, half inj₂ t₂ u⟩
  · have := (settle hx hy a f u).2.2.2.2
    rwa [ite_eq_right (cannot h)] at this

end

end WhichStep.Structural
