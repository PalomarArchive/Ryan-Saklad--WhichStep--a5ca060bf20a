module

public import WhichStep.Structural.DeclaredCauses
public import WhichStep.Structural.Merge
public import WhichStep.Structural.Older

/-! # Two correct descriptions of one lamp

Two switches `a` and `b` are on, and a lamp is lit if at least one of them is on. The first
description adds a variable which says that only `b` is on. Then `a` lights the lamp and
`b` is a backup. The second description adds a variable which says that only `a` is on.
Then `b` lights the lamp and `a` is a backup. Both descriptions are right at the same time:
one model refines both (`both_descriptions_right`), and a single variable more is enough for
such a model (`one_variable_joins`).

So a rule that gives a switch different verdicts in the two descriptions changes its verdict
when one variable is added to one of them (`backup_verdict_changes`). For a rule that ignores
names, it is enough that it tells the switches apart in the first description
(`cause_or_backup_changes`). The three versions of the Halpern-Pearl definition do so
(`lamp_textbook`). If the switches and the light are declared first, then neither switch is a
declared cause in the joint models (`nobody_declared`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Rules that ignore names -/

section

variable {U ι κ β : Type} {W : κ → Type}

/-- The model `M` is the model `N` with **new names**. The map `f` pairs the variables of the
two models one to one. Paired variables have the same values, the same rank and the same
equation. -/
structure NewNames (f : ι → κ) (N : Model U κ W) (M : Model U ι (fun i => W (f i))) :
    Prop where
  inj : ∀ i j, f i = f j → i = j
  onto : ∀ k, ∃ i, f i = k
  rank : ∀ i, M.rank i = N.rank (f i)
  eqn : ∀ u i (s : (k : κ) → W k),
    M.eqn u i (fun j _ => s (f j)) = N.eqn u (f i) (fun k _ => s k)

/-- A rule **ignores names** if its verdict stays the same when all variables get new
names. -/
def IgnoresNames (Δ : Rule U β) : Prop :=
  ∀ (ι κ : Type) (W : κ → Type) (f : ι → κ) (N : Model U κ W)
    (M : Model U ι (fun i => W (f i))), NewNames f N M → ∀ (u : U) (C : ι → Prop) (y : ι),
    Δ κ W N u (fun k => ∃ i, C i ∧ f i = k) (f y) = Δ ι _ M u C y

/-- The verdict of a rule on the single variable `x` and the outcome `y`. -/
abbrev Rule.verdict (Δ : Rule U β) (N : Model U κ W) (u : U) (x y : κ) : β :=
  Δ κ W N u (fun k => k = x) y

/-- If a rule ignores names, then its verdict on a single variable does not change with the
names. -/
theorem IgnoresNames.verdict {Δ : Rule U β} (h : IgnoresNames Δ) {f : ι → κ}
    {N : Model U κ W} {M : Model U ι (fun i => W (f i))} (names : NewNames f N M) (u : U)
    (x y : ι) : Δ.verdict N u (f x) (f y) = Δ.verdict M u x y := by
  have := h ι κ W f N M names u (fun k => k = x) y
  rwa [image_single] at this

section

variable {f : ι → κ} {N : Model U κ W} {M : Model U ι (fun i => W (f i))}

/-- A model refines the same model with new names. -/
theorem NewNames.refines (h : NewNames f N M) : Refines f N M :=
  refines_of_equations (fun u _ _ i free => (N.solve_free free).trans (h.eqn u i _).symm)

/-- New names do not change what an intervention does. -/
theorem NewNames.solve (h : NewNames f N M) (u : U) (D : Act W) (i : ι) :
    N.solve u D (f i) = M.solve u (fun i => D (f i)) i :=
  h.refines u _ D ⟨fun _ => rfl, fun k n => (h.onto k).elim fun i q => absurd q (n i)⟩ i

/-- A group `C` of new names is the group of the old names in its image. -/
theorem NewNames.group (h : NewNames f N M) (C : ι → Prop) :
    (fun i => ∃ j, C j ∧ f j = f i) = C := by
  funext i
  exact propext ⟨fun ⟨j, hj, q⟩ => h.inj _ _ q ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

/-- Values for the new names are values for the old names. -/
theorem NewNames.values (h : NewNames f N M) (c : (i : ι) → W (f i)) :
    ∃ c' : (k : κ) → W k, ∀ i, c' (f i) = c i := by
  have each : ∀ k, ∃ v : W k, ∀ i, f i = k → HEq (c i) v := by
    intro k
    obtain ⟨i, rfl⟩ := h.onto k
    exact ⟨c i, fun j q => by rw [h.inj _ _ q]⟩
  exact ⟨fun k => (each k).choose, fun i => (eq_of_heq ((each (f i)).choose_spec i rfl)).symm⟩

/-- New names do not change what happens when a group is set back to its actual values. -/
theorem NewNames.solve_reset (h : NewNames f N M) (u : U) (C : κ → Prop) (w : Act W)
    (P Z : κ → Prop) (i : ι) :
    N.solve u (reset N u C w P Z) (f i) = M.solve u (reset M u (fun i => C (f i))
      (fun i => w (f i)) (fun i => P (f i)) (fun i => Z (f i))) i := by
  rw [h.solve]
  congr 1
  funext j
  unfold reset
  rw [h.refines.actual]

/-- New names do not change the contingencies. -/
theorem NewNames.contingency (h : NewNames f N M) (u : U) (C : κ → Prop) (y : ι)
    (w : Act W) : Contingency N u C (f y) w ↔
      Contingency M u (fun i => C (f i)) y (fun i => w (f i)) := by
  have act := h.refines.actual u y
  constructor
  · intro c
    refine ⟨fun i hi => c.others _ (hi.imp id (congrArg f)), ?_, fun Z => ?_⟩
    · obtain ⟨v, hv⟩ := c.changes
      rw [h.solve, act] at hv
      exact ⟨fun i => v (f i), hv⟩
    · have s := c.safe (fun k => ∃ i, Z i ∧ f i = k)
      rw [h.solve_reset, act, h.group] at s
      exact s
  · intro c
    refine ⟨fun k hk => ?_, ?_, fun Z => ?_⟩
    · obtain ⟨i, rfl⟩ := h.onto k
      exact c.others i (hk.imp id (h.inj _ _))
    · obtain ⟨v, hv⟩ := c.changes
      obtain ⟨v', hv'⟩ := h.values v
      refine ⟨v', ?_⟩
      rw [h.solve, act]
      rw [← show (fun i => v' (f i)) = v from funext hv'] at hv
      exact hv
    · rw [h.solve_reset, act]
      exact c.safe _

/-- New names do not change which groups pass. -/
theorem NewNames.passes (h : NewNames f N M) (v : Version) (u : U) (C : κ → Prop) (y : ι) :
    v.Passes N u C (f y) ↔ v.Passes M u (fun i => C (f i)) y := by
  have act := h.refines.actual u
  have lift : ∀ w : Act (fun i => W (f i)), (fun i => push f w (f i)) = w := fun w =>
    funext (push_old h.inj w)
  cases v with
  | original =>
    constructor
    · rintro ⟨w, c⟩
      exact ⟨_, (h.contingency u C y w).mp c⟩
    · rintro ⟨w, c⟩
      rw [← lift w] at c
      exact ⟨_, (h.contingency u C y _).mpr c⟩
  | updated =>
    constructor
    · rintro ⟨w, c, part⟩
      refine ⟨_, (h.contingency u C y w).mp c, fun P Z => ?_⟩
      have s := part (fun k => ∃ i, P i ∧ f i = k) (fun k => ∃ i, Z i ∧ f i = k)
      rw [h.solve_reset, act, h.group, h.group] at s
      exact s
    · rintro ⟨w, c, part⟩
      rw [← lift w] at c part
      refine ⟨_, (h.contingency u C y _).mpr c, fun P Z => ?_⟩
      rw [h.solve_reset, act]
      exact part _ _
  | modified =>
    constructor
    · rintro ⟨D, b, ne⟩
      refine ⟨fun i => D (f i), fun i => ?_, fun q => ne ?_⟩
      · rw [← act]
        exact b (f i)
      · exact (h.solve u D y).trans (Eq.trans q (act y).symm)
    · rintro ⟨d, b, ne⟩
      rw [← lift d] at b ne
      refine ⟨push f d, fun k => ?_, fun q => ne ?_⟩
      · obtain ⟨i, rfl⟩ := h.onto k
        rw [act]
        exact b i
      · exact (h.solve u _ y).symm.trans (Eq.trans q (act y))

/-- New names do not change which groups are causes. -/
theorem NewNames.cause (h : NewNames f N M) (v : Version) (u : U) (C : κ → Prop) (y : ι) :
    v.Cause N u C (f y) ↔ v.Cause M u (fun i => C (f i)) y := by
  refine and_congr Iff.rfl (and_congr (h.passes v u C y) ⟨fun least D sub p i hi => ?_,
    fun least D sub p k hk => ?_⟩)
  · have := least (fun k => ∃ i, D i ∧ f i = k) (fun k ⟨i, hi, q⟩ => q ▸ sub i hi)
      ((h.passes v u _ y).mpr (by rw [h.group]; exact p)) (f i) hi
    rwa [show (∃ j, D j ∧ f j = f i) = D i from congrFun (h.group D) i] at this
  · obtain ⟨i, rfl⟩ := h.onto k
    exact least (fun i => D (f i)) (fun i => sub (f i)) ((h.passes v u D y).mp p) i hk

/-- The three versions of the Halpern-Pearl definition ignore names. -/
theorem Version.ignoresNames (v : Version) :
    IgnoresNames (U := U) (fun _ _ N u C y => v.Cause N u C y) := by
  intro ι κ W f N M h u C y
  refine propext ((h.cause v u _ y).trans ?_)
  rw [h.group]

/-- New names do not change which variables belong to a cause. -/
theorem NewNames.blames (h : NewNames f N M) (v : Version) (u : U) (x y : ι) :
    v.Blames N u (f x) (f y) ↔ v.Blames M u x y := by
  constructor
  · rintro ⟨C, c, hx⟩
    exact ⟨_, (h.cause v u C y).mp c, hx⟩
  · rintro ⟨C, c, hx⟩
    exact ⟨fun k => ∃ i, C i ∧ f i = k,
      (h.cause v u _ y).mpr (by rw [h.group]; exact c), x, hx, rfl⟩

end

end

/-! ## The four models -/

section

variable {U : Type}

/-- The variables of the first description. -/
inductive LampFirst | a | b | onlyB | lit
  deriving DecidableEq

/-- The variables of the second description. -/
inductive LampSecond | a | b | onlyA | lit
  deriving DecidableEq

/-- The variables of both descriptions together. -/
inductive LampVote | a | b | onlyB | onlyA | lit
  deriving DecidableEq

/-- The variables of both descriptions together, and one more. -/
inductive LampThree | a | b | onlyB | onlyA | both | lit
  deriving DecidableEq

/-- **The first description.** Both switches are on. The variable `onlyB` says that only `b`
is on. The lamp is lit if `a` or `onlyB` is on. -/
def lampFirst : Model U LampFirst (fun _ => Bool) where
  rank | .a => 0 | .b => 1 | .onlyB => 2 | .lit => 3
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .onlyB => x .b (by decide) && !x .a (by decide)
    | .lit => x .a (by decide) || x .onlyB (by decide)

/-- **The second description.** Both switches are on. The variable `onlyA` says that only `a`
is on. The lamp is lit if `b` or `onlyA` is on. -/
def lampSecond : Model U LampSecond (fun _ => Bool) where
  rank | .b => 0 | .a => 1 | .onlyA => 2 | .lit => 3
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .onlyA => x .a (by decide) && !x .b (by decide)
    | .lit => x .b (by decide) || x .onlyA (by decide)

/-- **A joint description with three added variables.** They say that only `b` is on, that
only `a` is on, and that both are on. The lamp is lit if one of the three is on. -/
def lampThree : Model U LampThree (fun _ => Bool) where
  rank | .a => 0 | .b => 0 | .onlyB => 1 | .onlyA => 1 | .both => 1 | .lit => 2
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .onlyB => x .b (by decide) && !x .a (by decide)
    | .onlyA => x .a (by decide) && !x .b (by decide)
    | .both => x .a (by decide) && x .b (by decide)
    | .lit => x .onlyB (by decide) || x .onlyA (by decide) || x .both (by decide)

/-- At least two of the three values are `true`. -/
def majority (p q r : Bool) : Bool := (p && q) || (p && r) || (q && r)

/-- **A joint description without further variables.** The lamp follows the majority of three
votes. The first two votes are the equations of the lamp in the two descriptions. The third
vote says that both switches are off. -/
def lampVote : Model U LampVote (fun _ => Bool) where
  rank | .a => 0 | .b => 0 | .onlyB => 1 | .onlyA => 1 | .lit => 2
  eqn _ i x := match i with
    | .a => true
    | .b => true
    | .onlyB => x .b (by decide) && !x .a (by decide)
    | .onlyA => x .a (by decide) && !x .b (by decide)
    | .lit => majority (x .a (by decide) || x .onlyB (by decide))
        (x .b (by decide) || x .onlyA (by decide)) (!(x .a (by decide) || x .b (by decide)))

/-! ## The joint models refine both descriptions -/

/-- Every variable of the first description keeps its name. -/
def LampFirst.inThree : LampFirst → LampThree
  | .a => .a | .b => .b | .onlyB => .onlyB | .lit => .lit

/-- Every variable of the second description keeps its name. -/
def LampSecond.inThree : LampSecond → LampThree
  | .a => .a | .b => .b | .onlyA => .onlyA | .lit => .lit

/-- Every variable of the first description keeps its name. -/
def LampFirst.inVote : LampFirst → LampVote
  | .a => .a | .b => .b | .onlyB => .onlyB | .lit => .lit

/-- Every variable of the second description keeps its name. -/
def LampSecond.inVote : LampSecond → LampVote
  | .a => .a | .b => .b | .onlyA => .onlyA | .lit => .lit

/-- **Both descriptions are right.** One model refines both of them. -/
theorem both_descriptions_right :
    Refines LampFirst.inThree (lampThree (U := U)) lampFirst ∧
      Refines LampSecond.inThree (lampThree (U := U)) lampSecond := by
  constructor
  · refine refines_of_equations (fun u D new i free => ?_)
    have h₁ : D .onlyA = none := new _ (by intro i; cases i <;> exact nofun)
    have h₂ : D .both = none := new _ (by intro i; cases i <;> exact nofun)
    cases i with
    | lit =>
      refine (Model.solve_free _ free).trans ?_
      show ((lampThree (U := U)).solve u D .onlyB || (lampThree (U := U)).solve u D .onlyA ||
        (lampThree (U := U)).solve u D .both) =
        ((lampThree (U := U)).solve u D .a || (lampThree (U := U)).solve u D .onlyB)
      rw [Model.solve_free _ h₁, Model.solve_free _ h₂]
      show (_ || ((lampThree (U := U)).solve u D .a && !(lampThree (U := U)).solve u D .b) ||
        ((lampThree (U := U)).solve u D .a && (lampThree (U := U)).solve u D .b)) = _
      generalize (lampThree (U := U)).solve u D .a = a
      generalize (lampThree (U := U)).solve u D .b = b
      generalize (lampThree (U := U)).solve u D .onlyB = c
      revert a b c
      decide
    | _ => exact Model.solve_free _ free
  · refine refines_of_equations (fun u D new i free => ?_)
    have h₁ : D .onlyB = none := new _ (by intro i; cases i <;> exact nofun)
    have h₂ : D .both = none := new _ (by intro i; cases i <;> exact nofun)
    cases i with
    | lit =>
      refine (Model.solve_free _ free).trans ?_
      show ((lampThree (U := U)).solve u D .onlyB || (lampThree (U := U)).solve u D .onlyA ||
        (lampThree (U := U)).solve u D .both) =
        ((lampThree (U := U)).solve u D .b || (lampThree (U := U)).solve u D .onlyA)
      rw [Model.solve_free _ h₁, Model.solve_free _ h₂]
      show (((lampThree (U := U)).solve u D .b && !(lampThree (U := U)).solve u D .a) || _ ||
        ((lampThree (U := U)).solve u D .a && (lampThree (U := U)).solve u D .b)) = _
      generalize (lampThree (U := U)).solve u D .a = a
      generalize (lampThree (U := U)).solve u D .b = b
      generalize (lampThree (U := U)).solve u D .onlyA = c
      revert a b c
      decide
    | _ => exact Model.solve_free _ free

/-- The model `lampVote` refines the first description. -/
theorem vote_refines_first : Refines LampFirst.inVote (lampVote (U := U)) lampFirst := by
  refine refines_of_equations (fun u D new i free => ?_)
  have h : D .onlyA = none := new _ (by intro i; cases i <;> exact nofun)
  cases i with
  | lit =>
    refine (Model.solve_free _ free).trans ?_
    show majority ((lampVote (U := U)).solve u D .a || (lampVote (U := U)).solve u D .onlyB)
      ((lampVote (U := U)).solve u D .b || (lampVote (U := U)).solve u D .onlyA)
      (!((lampVote (U := U)).solve u D .a || (lampVote (U := U)).solve u D .b)) =
      ((lampVote (U := U)).solve u D .a || (lampVote (U := U)).solve u D .onlyB)
    rw [Model.solve_free _ h]
    show majority _ (_ || ((lampVote (U := U)).solve u D .a &&
      !(lampVote (U := U)).solve u D .b)) _ = _
    generalize (lampVote (U := U)).solve u D .a = a
    generalize (lampVote (U := U)).solve u D .b = b
    generalize (lampVote (U := U)).solve u D .onlyB = c
    revert a b c
    decide
  | _ => exact Model.solve_free _ free

/-- The model `lampVote` refines the second description. -/
theorem vote_refines_second : Refines LampSecond.inVote (lampVote (U := U)) lampSecond := by
  refine refines_of_equations (fun u D new i free => ?_)
  have h : D .onlyB = none := new _ (by intro i; cases i <;> exact nofun)
  cases i with
  | lit =>
    refine (Model.solve_free _ free).trans ?_
    show majority ((lampVote (U := U)).solve u D .a || (lampVote (U := U)).solve u D .onlyB)
      ((lampVote (U := U)).solve u D .b || (lampVote (U := U)).solve u D .onlyA)
      (!((lampVote (U := U)).solve u D .a || (lampVote (U := U)).solve u D .b)) =
      ((lampVote (U := U)).solve u D .b || (lampVote (U := U)).solve u D .onlyA)
    rw [Model.solve_free _ h]
    show majority (_ || ((lampVote (U := U)).solve u D .b &&
      !(lampVote (U := U)).solve u D .a)) _ _ = _
    generalize (lampVote (U := U)).solve u D .a = a
    generalize (lampVote (U := U)).solve u D .b = b
    generalize (lampVote (U := U)).solve u D .onlyA = c
    revert a b c
    decide
  | _ => exact Model.solve_free _ free

/-- **One more variable joins the descriptions.** The model `lampVote` refines both. All its
variables but `onlyA` are those of the first description, and all but `onlyB` are those of
the second. -/
theorem one_variable_joins :
    (Refines LampFirst.inVote (lampVote (U := U)) lampFirst ∧
      (∀ i j : LampFirst, i.inVote = j.inVote → i = j) ∧
      ∀ k, (∃ i : LampFirst, i.inVote = k) ↔ k ≠ .onlyA) ∧
    (Refines LampSecond.inVote (lampVote (U := U)) lampSecond ∧
      (∀ i j : LampSecond, i.inVote = j.inVote → i = j) ∧
      ∀ k, (∃ i : LampSecond, i.inVote = k) ↔ k ≠ .onlyB) := by
  refine ⟨⟨vote_refines_first, by intro i j; cases i <;> cases j <;> decide, fun k => ?_⟩,
    ⟨vote_refines_second, by intro i j; cases i <;> cases j <;> decide, fun k => ?_⟩⟩
  · constructor
    · rintro ⟨i, rfl⟩; cases i <;> decide
    · intro h
      cases k with
      | a => exact ⟨.a, rfl⟩
      | b => exact ⟨.b, rfl⟩
      | onlyB => exact ⟨.onlyB, rfl⟩
      | onlyA => exact absurd rfl h
      | lit => exact ⟨.lit, rfl⟩
  · constructor
    · rintro ⟨i, rfl⟩; cases i <;> decide
    · intro h
      cases k with
      | a => exact ⟨.a, rfl⟩
      | b => exact ⟨.b, rfl⟩
      | onlyA => exact ⟨.onlyA, rfl⟩
      | onlyB => exact absurd rfl h
      | lit => exact ⟨.lit, rfl⟩

/-! ## Verdicts change -/

/-- **The verdict on a backup changes.** Take any rule. If its verdict on `a` in the first
description, where `a` lights the lamp, differs from its verdict on `a` in the second one,
where `a` is a backup, then its verdict on `a` changes when `onlyA` is added to the first
description, or when `onlyB` is added to the second. Both additions lead to the same model
`lampVote`, see `one_variable_joins`. The same holds for `b`. -/
theorem backup_verdict_changes {β : Type} (Δ : Rule U β) (u : U) :
    (Δ.verdict lampFirst u .a .lit ≠ Δ.verdict lampSecond u .a .lit →
      Δ.verdict lampVote u .a .lit ≠ Δ.verdict lampFirst u .a .lit ∨
      Δ.verdict lampVote u .a .lit ≠ Δ.verdict lampSecond u .a .lit) ∧
    (Δ.verdict lampFirst u .b .lit ≠ Δ.verdict lampSecond u .b .lit →
      Δ.verdict lampVote u .b .lit ≠ Δ.verdict lampFirst u .b .lit ∨
      Δ.verdict lampVote u .b .lit ≠ Δ.verdict lampSecond u .b .lit) := by
  constructor <;> intro differ <;>
    refine Classical.byContradiction fun same => differ ?_
  · exact (Classical.byContradiction fun n => same (.inl fun q => n q.symm)).trans
      (Classical.byContradiction fun n => same (.inr n))
  · exact (Classical.byContradiction fun n => same (.inl fun q => n q.symm)).trans
      (Classical.byContradiction fun n => same (.inr n))

/-- The switches change places, and so do the two added variables. -/
def LampVote.swap : LampVote → LampVote
  | .a => .b | .b => .a | .onlyB => .onlyA | .onlyA => .onlyB | .lit => .lit

/-- The model `lampVote` does not tell the switches apart. -/
theorem vote_swap : NewNames LampVote.swap (lampVote (U := U)) lampVote where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    exact ⟨k.swap, by cases k <;> rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by
    intro u i s
    cases i with
    | lit =>
      show majority (s .b || s .onlyA) (s .a || s .onlyB) (!(s .b || s .a)) =
        majority (s .a || s .onlyB) (s .b || s .onlyA) (!(s .a || s .b))
      generalize s .a = a
      generalize s .b = b
      generalize s .onlyA = c
      generalize s .onlyB = d
      revert a b c d
      decide
    | _ => rfl

/-- **The verdict on the cause or on the backup changes.** Take a rule that ignores names. If
it tells `a` from `b` in the first description, then its verdict on `a` or its verdict on `b`
changes when `onlyA` is added to this description, which gives the model `lampVote`. -/
theorem cause_or_backup_changes {β : Type} (Δ : Rule U β) (names : IgnoresNames Δ) (u : U)
    (tells : Δ.verdict lampFirst u .a .lit ≠ Δ.verdict lampFirst u .b .lit) :
    Δ.verdict lampVote u .a .lit ≠ Δ.verdict lampFirst u .a .lit ∨
      Δ.verdict lampVote u .b .lit ≠ Δ.verdict lampFirst u .b .lit := by
  have alike : Δ.verdict lampVote u .b .lit = Δ.verdict lampVote u .a .lit :=
    names.verdict vote_swap u .a .lit
  refine Classical.byContradiction fun same => tells ?_
  exact (Classical.byContradiction fun n => same (.inl fun q => n q.symm)).trans
    (alike.symm.trans (Classical.byContradiction fun n => same (.inr n)))

/-! ## The verdicts of the Halpern-Pearl definition -/

/-- The names that the first description gives to the variables of `lampVia`. -/
def Via.first : Via → LampFirst
  | .direct => .a | .backup => .b | .via => .onlyB | .lit => .lit

/-- The names that the second description gives to the variables of `lampVia`. -/
def Via.second : Via → LampSecond
  | .direct => .b | .backup => .a | .via => .onlyA | .lit => .lit

/-- The first description is the model `lampVia` with new names. -/
theorem first_names : NewNames Via.first (lampFirst (U := U)) lampVia where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    cases k with
    | a => exact ⟨.direct, rfl⟩
    | b => exact ⟨.backup, rfl⟩
    | onlyB => exact ⟨.via, rfl⟩
    | lit => exact ⟨.lit, rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by intro u i s; cases i <;> rfl

/-- The second description is the same model `lampVia` with other new names. -/
theorem second_names : NewNames Via.second (lampSecond (U := U)) lampVia where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    cases k with
    | a => exact ⟨.backup, rfl⟩
    | b => exact ⟨.direct, rfl⟩
    | onlyA => exact ⟨.via, rfl⟩
    | lit => exact ⟨.lit, rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by intro u i s; cases i <;> rfl

/-- A way to show that `x` is a cause on its own in all three versions. The state `s` results
from the intervention `d`, which changes only `x` and holds other variables at their values
in the actual state `t`. The outcome differs in the two states. -/
theorem cause_of_states {ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {x y : ι}
    (xy : x ≠ y) (d : Act V) (s t : (i : ι) → V i)
    (actual : ∀ i, t i = M.eqn u i (fun j _ => t j))
    (changed : ∀ i, s i = (d i).getD (M.eqn u i (fun j _ => s j)))
    (held : ∀ i, i = x ∨ d i = none ∨ d i = some (t i)) (differ : s y ≠ t y) (v : Version) :
    v.Cause M u (fun k => k = x) y := by
  have ht : t = M.actual u := M.solve_unique u _ t actual
  have hs : s = M.solve u d := M.solve_unique u d s changed
  refine (Version.single xy).mpr (v.of_modified ⟨d, fun i => ?_, ?_⟩)
  · rw [← ht]
    exact held i
  · show ¬ (M.solve u d y = M.actual u y)
    rw [← hs, ← ht]
    exact differ

/-- **A cause and a backup.** In all three versions, the direct switch alone is a cause of
the light, and the backup switch belongs to no cause. -/
theorem via_verdicts (v : Version) (u : U) :
    v.Cause (lampVia (U := U)) u (fun k => k = .direct) .lit ∧
      ¬ v.Blames (lampVia (U := U)) u .backup .lit := by
  have cause : ∀ v : Version, v.Cause (lampVia (U := U)) u (fun k => k = .direct) .lit :=
    cause_of_states (by decide)
      (fun | .direct => some false | .via => some false | _ => none)
      (fun | .backup => true | _ => false) (fun | .via => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide)
  refine ⟨cause v, ?_⟩
  rintro ⟨C, c, hb⟩
  -- a cause with the backup switch does not contain the direct one
  have hd : ¬ C .direct := fun h =>
    absurd ((iff_of_eq (congrFun (c.alone h (cause v).2.1) .backup)).mp hb) (by decide)
  obtain ⟨w, h⟩ := Version.to_original c.2.1
  obtain ⟨x, hx⟩ := h.changes
  have wl : w .lit = none := h.others _ (.inr rfl)
  rw [lampVia_actual, lampVia_lit u _ ((ite_eq_right c.1).trans wl)] at hx
  -- so the contingency turns the direct switch off, and `via` is off as well
  have off := Bool.or_eq_false_iff.mp ((Bool.not_eq_true _).mp hx)
  have wd : w .direct = some false := by
    have e : setGroup C x w .direct = w .direct := ite_eq_right hd
    cases q : w .direct with
    | none => exact absurd ((lampVia_direct u _ (e.trans q)).symm.trans off.1) (by decide)
    | some b => exact congrArg some ((Model.solve_set _ (e.trans q)).symm.trans off.1)
  -- but then the lamp is dark while the backup switch is on
  have safe := h.safe (fun k => k = .via)
  have dark : (lampVia (U := U)).solve u
      (reset lampVia u C w (fun _ => True) (fun k => k = .via)) .via = false := by
    by_cases g : C .via
    · exact (Model.solve_set _ (reset_group g)).trans (lampVia_actual u .via)
    · have e : setGroup C x w .via = w .via := ite_eq_right g
      cases q : w .via with
      | none =>
        exact (Model.solve_set _ (reset_back (Z := fun k => k = .via) g q rfl)).trans
          (lampVia_actual u .via)
      | some b =>
        rw [Model.solve_set _ (reset_set g q trivial)]
        exact (Model.solve_set _ (e.trans q)).symm.trans off.2
  rw [lampVia_actual, lampVia_lit u _ (reset_free c.1 wl (by decide)), dark,
    Model.solve_set _ (reset_set hd wd trivial)] at safe
  exact absurd safe (by decide)

/-- The switches change places, and so do `onlyA` and `onlyB`. -/
def LampThree.swap : LampThree → LampThree
  | .a => .b | .b => .a | .onlyB => .onlyA | .onlyA => .onlyB | .both => .both | .lit => .lit

/-- The model `lampThree` does not tell the switches apart. -/
theorem three_swap : NewNames LampThree.swap (lampThree (U := U)) lampThree where
  inj := by intro i j; cases i <;> cases j <;> decide
  onto := by
    intro k
    exact ⟨k.swap, by cases k <;> rfl⟩
  rank := by intro i; cases i <;> rfl
  eqn := by
    intro u i s
    cases i with
    | both => exact Bool.and_comm _ _
    | lit =>
      show (s .onlyA || s .onlyB || s .both) = (s .onlyB || s .onlyA || s .both)
      rw [Bool.or_comm (s .onlyA)]
    | _ => rfl

/-- **The textbook verdicts.** They are the same in all three versions. In the first
description, `a` alone is a cause of the light and `b` belongs to no cause. In the second
one, `b` alone is a cause and `a` belongs to no cause. In both joint models, each of the two
switches alone is a cause. -/
theorem lamp_textbook (v : Version) (u : U) :
    (v.Cause (lampFirst (U := U)) u (fun k => k = .a) .lit ∧
      ¬ v.Blames (lampFirst (U := U)) u .b .lit) ∧
    (v.Cause (lampSecond (U := U)) u (fun k => k = .b) .lit ∧
      ¬ v.Blames (lampSecond (U := U)) u .a .lit) ∧
    (v.Cause (lampThree (U := U)) u (fun k => k = .a) .lit ∧
      v.Cause (lampThree (U := U)) u (fun k => k = .b) .lit) ∧
    (v.Cause (lampVote (U := U)) u (fun k => k = .a) .lit ∧
      v.Cause (lampVote (U := U)) u (fun k => k = .b) .lit) := by
  have names := v.ignoresNames (U := U)
  obtain ⟨cause, backup⟩ := via_verdicts v u
  have three : v.Cause (lampThree (U := U)) u (fun k => k = .a) .lit :=
    cause_of_states (by decide)
      (fun | .a => some false | .onlyB => some false | _ => none)
      (fun | .b => true | _ => false) (fun | .onlyB => false | .onlyA => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v
  have vote : v.Cause (lampVote (U := U)) u (fun k => k = .a) .lit :=
    cause_of_states (by decide)
      (fun | .a => some false | .onlyB => some false | _ => none)
      (fun | .b => true | _ => false) (fun | .onlyB => false | .onlyA => false | _ => true)
      (by intro i; cases i <;> rfl) (by intro i; cases i <;> rfl)
      (by intro i; cases i <;> simp) (by decide) v
  exact ⟨⟨(iff_of_eq (names.verdict first_names u .direct .lit)).mpr cause,
      fun h => backup ((first_names.blames v u .backup .lit).mp h)⟩,
    ⟨(iff_of_eq (names.verdict second_names u .direct .lit)).mpr cause,
      fun h => backup ((second_names.blames v u .backup .lit).mp h)⟩,
    ⟨three, (iff_of_eq (names.verdict three_swap u .a .lit)).mpr three⟩,
    ⟨vote, (iff_of_eq (names.verdict vote_swap u .a .lit)).mpr vote⟩⟩

/-! ## Declared causes -/

/-- Suppose that a model refines `lampVia`, and that the two switches and the light are
declared. Then the backup switch is not a declared cause of the light. -/
theorem backup_not_declared_in {κ : Type} {e : Via → κ} (inj : ∀ i j, e i = e j → i = j)
    {N : Model U κ (fun _ => Bool)} (ref : Refines e N lampVia) (u : U) {P : κ → Prop}
    (hP : ∀ k, P k ↔ k = e .direct ∨ k = e .backup ∨ k = e .lit) :
    ¬ DeclaredCause N u P (e .backup) (e .lit) := by
  have set : P = fun k => ∃ i, i ≠ .via ∧ e i = k := by
    funext k
    refine propext ((hP k).trans ⟨?_, ?_⟩)
    · rintro (rfl | rfl | rfl)
      · exact ⟨.direct, by decide, rfl⟩
      · exact ⟨.backup, by decide, rfl⟩
      · exact ⟨.lit, by decide, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      cases i with
      | direct => exact .inl rfl
      | backup => exact .inr (.inl rfl)
      | via => exact absurd rfl hi
      | lit => exact .inr (.inr rfl)
  rw [set]
  exact fun h => backup_not_declared u
    (declared_of_refinement (W := fun _ => Bool) inj N lampVia ref u _ _ _ h)

/-- **Nobody is a declared cause.** The two switches and the light are declared. Then neither
switch is a declared cause of the light in `lampThree`, and neither is one in `lampVote`.
Each switch is the backup in one of the two descriptions, and no further detail brings a
backup back. -/
theorem nobody_declared (u : U) :
    (¬ DeclaredCause (lampThree (U := U)) u (fun k => k = .a ∨ k = .b ∨ k = .lit) .a .lit ∧
      ¬ DeclaredCause (lampThree (U := U)) u (fun k => k = .a ∨ k = .b ∨ k = .lit) .b .lit) ∧
    (¬ DeclaredCause (lampVote (U := U)) u (fun k => k = .a ∨ k = .b ∨ k = .lit) .a .lit ∧
      ¬ DeclaredCause (lampVote (U := U)) u (fun k => k = .a ∨ k = .b ∨ k = .lit) .b .lit) := by
  have three := both_descriptions_right (U := U)
  have t₁ : Refines (fun i => (Via.first i).inThree) (lampThree (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.1 first_names.refines
  have t₂ : Refines (fun i => (Via.second i).inThree) (lampThree (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) three.2 second_names.refines
  have v₁ : Refines (fun i => (Via.first i).inVote) (lampVote (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) vote_refines_first
      first_names.refines
  have v₂ : Refines (fun i => (Via.second i).inVote) (lampVote (U := U)) lampVia :=
    Refines.trans (by intro i j; cases i <;> cases j <;> decide) vote_refines_second
      second_names.refines
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · exact backup_not_declared_in (by intro i j; cases i <;> cases j <;> decide) t₂ u
      (fun _ => or_left_comm)
  · exact backup_not_declared_in (by intro i j; cases i <;> cases j <;> decide) t₁ u
      (fun _ => Iff.rfl)
  · exact backup_not_declared_in (by intro i j; cases i <;> cases j <;> decide) v₂ u
      (fun _ => or_left_comm)
  · exact backup_not_declared_in (by intro i j; cases i <;> cases j <;> decide) v₁ u
      (fun _ => Iff.rfl)

/-- **Fewer variables are not enough.** Suppose that a model refines both descriptions, and
that the maps `f` and `g`, which place their variables in the model, agree on `b`. Then
`onlyB` and `onlyA` are different variables of this model. -/
theorem added_variables_differ {κ : Type} {f : LampFirst → κ} {g : LampSecond → κ}
    (injf : ∀ i j, f i = f j → i = j) (injg : ∀ i j, g i = g j → i = j)
    (hb : f .b = g .b) {N : Model U κ (fun _ => Bool)}
    (first : Refines f N lampFirst) (second : Refines g N lampSecond) (u : U) :
    f .onlyB ≠ g .onlyA := by
  intro same
  -- turn `b` off and leave everything else alone
  let D : Act (fun _ : κ => Bool) := fun k => if k = f .b then some false else none
  have one := first u (fun i => D (f i)) D
    ⟨fun _ => rfl, fun k hk => ite_eq_right (fun q => hk .b q.symm)⟩ .onlyB
  have two := second u (fun i => D (g i)) D
    ⟨fun _ => rfl, fun k hk => ite_eq_right (fun q => hk .b (hb.symm.trans q.symm))⟩ .onlyA
  have off₁ : (lampFirst (U := U)).solve u (fun i => D (f i)) .b = false :=
    Model.solve_set _ (ite_eq_left rfl)
  have off₂ : (lampSecond (U := U)).solve u (fun i => D (g i)) .b = false :=
    Model.solve_set _ (ite_eq_left hb.symm)
  have on₂ : (lampSecond (U := U)).solve u (fun i => D (g i)) .a = true :=
    Model.solve_free _ (ite_eq_right fun q => absurd (injg _ _ (q.trans hb)) (by decide))
  have one : N.solve u D (f .onlyB) = ((lampFirst (U := U)).solve u (fun i => D (f i)) .b &&
      !(lampFirst (U := U)).solve u (fun i => D (f i)) .a) :=
    one.trans (Model.solve_free _
      (ite_eq_right fun q => absurd (injf _ _ q) (by decide)))
  have two : N.solve u D (g .onlyA) = ((lampSecond (U := U)).solve u (fun i => D (g i)) .a &&
      !(lampSecond (U := U)).solve u (fun i => D (g i)) .b) :=
    two.trans (Model.solve_free _
      (ite_eq_right fun q => absurd (injg _ _ (q.trans hb)) (by decide)))
  rw [off₁, Bool.false_and] at one
  rw [on₂, off₂] at two
  rw [same] at one
  exact absurd (one.symm.trans two) (by decide)

end

end WhichStep.Structural
