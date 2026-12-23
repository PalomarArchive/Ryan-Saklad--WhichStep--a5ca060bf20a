module

public import WhichStep.Structural.Records
public import WhichStep.Structural.TwoMoreTestsStatement

/-! # Active routes

This file has the results about active routes that `TwoMoreTestsStatement.lean` needs.

* With one checked record, every `x` before `y` has an active route to `y` (`checked_active`). The
  route is the arrow from `x` to `y`. The record is on another route, so it keeps its actual
  value. If `x` changes, then the record is wrong, and `y` changes as well.
* With two records that have to agree, no variable has an active route to `y`
  (`followBoth_clears`). Both records are between `x` and `y`, and no route contains both. So at
  least one of them keeps its actual value, and then `y` has its actual value, too.
* The lamp: `lamp_active`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Routes -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y z : κ} {p : List κ}

/-- A route leads from an earlier variable to a later one, and all its variables are between
them. -/
theorem Route.before (r : Route N u y x p) :
    N.rank x < N.rank y ∧ ∀ k, k ∈ p → N.rank x < N.rank k ∧ N.rank k < N.rank y := by
  induction p generalizing x with
  | nil => exact ⟨Reads.before (N := N) (u := u) r, fun _ h => absurd h List.not_mem_nil⟩
  | cons z p ih =>
    obtain ⟨first, rest⟩ := r
    have l := first.before
    obtain ⟨zy, all⟩ := ih rest
    refine ⟨Nat.lt_trans l zy, fun k hk => ?_⟩
    rcases List.mem_cons.mp hk with rfl | hk
    · exact ⟨l, zy⟩
    · exact ⟨Nat.lt_trans l (all k hk).1, (all k hk).2⟩

/-- Two variables of equal rank are not both on one route. -/
theorem Route.same_rank (r : Route N u y x p) {k k' : κ} (hk : k ∈ p) (hk' : k' ∈ p)
    (e : N.rank k = N.rank k') : k = k' := by
  induction p generalizing x with
  | nil => exact absurd hk List.not_mem_nil
  | cons z p ih =>
    obtain ⟨_, rest⟩ := r
    rcases List.mem_cons.mp hk with h | h <;> rcases List.mem_cons.mp hk' with h' | h'
    · rw [h, h']
    · rw [h] at e
      exact absurd e (Nat.ne_of_lt (rest.before.2 k' h').1)
    · rw [h'] at e
      exact absurd e.symm (Nat.ne_of_lt (rest.before.2 k h).1)
    · exact ih rest h h'

/-- Two arrows in a row put the middle variable between the other two. -/
theorem Between.of_reads (first : Reads N u z x) (second : Reads N u y z) : Between N u x y z :=
  ⟨[z], ⟨first, second⟩, List.mem_singleton.mpr rfl⟩

/-- A variable between `x` and `y` is before `y`. -/
theorem Between.before (b : Between N u x y z) : N.rank z < N.rank y :=
  have ⟨_, r, h⟩ := b
  (r.before.2 z h).2

/-! ## What is held -/

variable {x' : W x}

/-- The candidate is set to the new value. -/
theorem hold_start : holdOtherRoutes N u x y p x' x = some x' := also_same _ _ _

/-- The outcome is not set. -/
theorem hold_outcome (l : N.rank x < N.rank y) : holdOtherRoutes N u x y p x' y = none :=
  (also_other _ _ fun q => Nat.lt_irrefl _ (q ▸ l)).trans
    (ite_eq_right fun h => Nat.lt_irrefl _ h.1.before)

/-- A variable of the route is not set. -/
theorem hold_route (ne : z ≠ x) (h : z ∈ p) : holdOtherRoutes N u x y p x' z = none :=
  (also_other _ _ ne).trans (ite_eq_right fun q => q.2 h)

/-- A variable of another route is held at its actual value. -/
theorem hold_other (ne : z ≠ x) (b : Between N u x y z) (h : z ∉ p) :
    holdOtherRoutes N u x y p x' z = some (N.actual u z) :=
  (also_other _ _ ne).trans (ite_eq_left ⟨b, h⟩)

/-- Every variable except `x` is left alone or held at its actual value. -/
theorem hold_or_free (ne : z ≠ x) : holdOtherRoutes N u x y p x' z = none ∨
    holdOtherRoutes N u x y p x' z = some (N.actual u z) := by
  by_cases h : Between N u x y z ∧ z ∉ p
  · exact .inr ((also_other _ _ ne).trans (ite_eq_left h))
  · exact .inl ((also_other _ _ ne).trans (ite_eq_right h))

/-- If `x` keeps its actual value, then nothing changes. -/
theorem hold_actual : N.solve u (holdOtherRoutes N u x y p (N.actual u x)) = N.actual u := by
  refine budget_empty N u fun k => .inr ?_
  by_cases q : k = x
  · subst q
    exact .inr hold_start
  · exact hold_or_free q

end

/-! ## Everybody has an active route -/

section

variable {U ι : Type} {V : ι → Type} {M : Model U ι V} {u : U} {x y : ι}

/-- **Every `x` before `y` has an active route to `y`** in the model with one checked record, as
long as both have a value other than the actual one. -/
theorem checked_active (l : M.rank x < M.rank y) (hx : ∃ a, a ≠ M.actual u x)
    (hy : ∃ b, b ≠ M.actual u y) : ActiveRoute (checked M y) u (.inl x) (.inl y) := by
  obtain ⟨a, ha⟩ := hx
  let S := (checked M y).actual u
  have act : ∀ i, S (.inl i) = M.actual u i := (checked_refines M y).actual u
  have list : S (.inr ()) = M.actual u := checked_actual
  have order : (checked M y).rank (.inl x) < (checked M y).rank (.inl y) :=
    records_order.mpr l
  have same : (checked M y).eqn u (.inl y) (fun k _ => S k) = M.actual u y :=
    (actual_eqn _ u _).symm.trans (act y)
  -- the arrow from `x` to `y`
  have direct : Reads (checked M y) u (.inl y) (.inl x) := by
    refine Reads.of_states (s := change S (.inl x) a) (s' := S) (fun i h => change_other _ _ h)
      fun q => checked_wrong l hy (fun q => ha ?_) (q.trans same)
    exact (change_same S (.inl x) a).symm.trans
      (q.symm.trans (congrFun ((change_other S (x := .inl x) a inr_ne_inl).trans list) x))
  -- the arrow from the record to `y`
  have arrow : Reads (checked M y) u (.inl y) (.inr ()) := by
    refine Reads.of_states (s := change S (.inr ()) (change (M.actual u) x a)) (s' := S)
      (fun i h => change_other _ _ h) fun q => checked_wrong l hy (fun q => ha ?_) (q.trans same)
    have at_r := congrFun (change_same S (.inr ()) (change (M.actual u) x a)) x
    have at_x := change_other S (x := .inr ()) (k := .inl x) (change (M.actual u) x a) inl_ne_inr
    exact (at_r.trans (change_same (M.actual u) x a)).symm.trans (q.trans (at_x.trans (act x)))
  -- after the change of `x`, the record is wrong
  let T := (checked M y).solve u (holdOtherRoutes (checked M y) u (.inl x) (.inl y) [] a)
  have at_x : T (.inl x) = a := Model.solve_set _ hold_start
  have at_r : T (.inr ()) = M.actual u :=
    (Model.solve_set _ (hold_other (x := .inl x) (p := []) (x' := a) inr_ne_inl
      (.of_reads (record_reads () l ha) arrow) List.not_mem_nil)).trans list
  refine ⟨[], direct, a, fun q => checked_wrong (S := T) l hy (fun q => ha ?_) ?_⟩
  · exact at_x.symm.trans (q.symm.trans (congrFun at_r x))
  · exact (Model.solve_free _ (hold_outcome order)).symm.trans (q.trans (act y))

/-! ## Nobody has an active route -/

/-- **No old variable has an active route to `y`** in the model with two records that have to
agree. This holds in every context, also for a variable that could have changed `y` alone. -/
theorem followBoth_clears (M : Model U ι V) (u : U) (x y : ι) :
    ¬ ActiveRoute (followBoth M y) u (.inl x) (.inl y) := by
  rintro ⟨p, r, x', ne⟩
  have order := r.before.1
  have l : M.rank x < M.rank y := records_order.mp order
  have act_y : (followBoth M y).actual u (.inl y) = M.actual u y :=
    (followBoth_refines M y).actual u y
  let S := (followBoth M y).solve u (holdOtherRoutes (followBoth M y) u (.inl x) (.inl y) p x')
  have out : S (.inl y) = (followBoth M y).eqn u (.inl y) (fun k _ => S k) :=
    Model.solve_free _ (hold_outcome order)
  -- `y` has changed, so the two records agree, and they do not list the actual values
  have agree : S (.inr false) = S (.inr true) := Classical.byContradiction fun q =>
    ne (out.trans ((followBoth_differ q).trans act_y.symm))
  have changed : M.eqn u y (fun j _ => (S (.inr false) : (i : ι) → V i) j) ≠ M.actual u y :=
    fun q => ne (out.trans ((followBoth_agree agree).trans (q.trans act_y.symm)))
  have both : ∀ b, S (.inr b) = S (.inr false) := fun
    | false => rfl
    | true => agree.symm
  have moved : ∀ b, S (.inr b) ≠ M.actual u := fun b q => changed (by
    rw [(both b).symm.trans q]
    exact (actual_eqn M u y).symm)
  -- so `x` has changed as well
  have hx : x' ≠ M.actual u x := by
    intro q
    have q : x' = (followBoth M y).actual u (.inl x) :=
      q.trans ((followBoth_refines M y).actual u x).symm
    refine moved false ?_
    show (followBoth M y).solve u _ _ = _
    rw [q, hold_actual]
    exact followBoth_actual false
  -- both records are between `x` and `y`
  have between : ∀ b, Between (followBoth M y) u (.inl x) (.inl y) (.inr b) := by
    intro b
    refine .of_reads (record_reads b l hx) (Reads.of_states (s := S)
      (s' := change S (.inr b) (M.actual u)) (fun i h => (change_other _ _ h).symm) fun q => ?_)
    refine changed ((followBoth_agree agree).symm.trans (q.trans (followBoth_differ ?_)))
    cases b with
    | false =>
      have at_t := change_other S (x := .inr false) (k := .inr true) (M.actual u) (by simp)
      exact fun q => moved true
        (at_t.symm.trans (q.symm.trans (change_same S (.inr false) (M.actual u))))
    | true =>
      have at_f := change_other S (x := .inr true) (k := .inr false) (M.actual u) (by simp)
      exact fun q => moved false
        (at_f.symm.trans (q.trans (change_same S (.inr true) (M.actual u))))
  -- one of them is not on the route, so it is held at its actual value
  have free : ∃ b, (Sum.inr b : ι ⊕ Bool) ∉ p := by
    refine Classical.byContradiction fun no => ?_
    have all : ∀ b, (Sum.inr b : ι ⊕ Bool) ∈ p := fun b =>
      Classical.byContradiction fun h => no ⟨b, h⟩
    exact absurd (r.same_rank (all false) (all true) rfl) (by simp)
  obtain ⟨b, hb⟩ := free
  exact moved b ((Model.solve_set _ (hold_other inr_ne_inl (between b) hb)).trans
    (followBoth_actual b))

end

/-! ## The lamp -/

section

variable {U κ : Type} {N : Model U κ (fun _ => Bool)} {u : U}

/-- **A switch and its backup.** The light `y` is on if the switch `x` is on or if `h` is on. The
variable `h` is on if the backup `z` is on and `x` is off. Both switches are on. This is the form
of the first description of the lamp and of the second one. -/
structure Backup (N : Model U κ (fun _ => Bool)) (u : U) (x z h y : κ) : Prop where
  /-- The switches, `h` and the light are different variables. -/
  apart : x ≠ h ∧ x ≠ z ∧ h ≠ z ∧ y ≠ x
  /-- The switch is on, whatever the other variables are. -/
  switch : ∀ s : κ → Bool, N.eqn u x (fun k _ => s k) = true
  /-- The backup is on as well. -/
  backup : ∀ s : κ → Bool, N.eqn u z (fun k _ => s k) = true
  /-- The equation of `h`. -/
  gate : ∀ s : κ → Bool, N.eqn u h (fun k _ => s k) = (s z && !s x)
  /-- The equation of the light. -/
  light : ∀ s : κ → Bool, N.eqn u y (fun k _ => s k) = (s x || s h)

/-- The actual values: `h` is off, and everything else is on. -/
theorem Backup.actual {x z h y : κ} (b : Backup N u x z h y) :
    N.actual u x = true ∧ N.actual u h = false ∧ N.actual u y = true := by
  have hx : N.actual u x = true := (actual_eqn N u x).trans (b.switch _)
  refine ⟨hx, (actual_eqn N u h).trans ((b.gate _).trans ?_),
    (actual_eqn N u y).trans ((b.light _).trans ?_)⟩
  · rw [hx]; exact Bool.and_false _
  · rw [hx]; rfl

/-- There is an arrow from the switch to the light. -/
theorem Backup.direct {x z h y : κ} (b : Backup N u x z h y) : Reads N u y x := by
  refine Reads.of_states (s := fun k => decide (k = x)) (s' := fun _ => false)
    (fun i hi => decide_eq_false hi) ?_
  rw [b.light, b.light]
  simp

/-- The switch has an active route to the light. -/
theorem Backup.active {x z h y : κ} (b : Backup N u x z h y) : ActiveRoute N u x y := by
  obtain ⟨xh, xz, hz, yx⟩ := b.apart
  obtain ⟨_, act_h, act_y⟩ := b.actual
  -- there are two more arrows
  have first : Reads N u h x := by
    refine Reads.of_states (s := fun k => decide (k = z)) (s' := fun k => decide (k = z ∨ k = x))
      (fun i hi => by simp [hi]) ?_
    rw [b.gate, b.gate]
    simp [xz]
  have second : Reads N u y h := by
    refine Reads.of_states (s := fun k => decide (k = h)) (s' := fun _ => false)
      (fun i hi => decide_eq_false hi) ?_
    rw [b.light, b.light]
    simp
  refine ⟨[], b.direct, false, ?_⟩
  have at_x : N.solve u (holdOtherRoutes N u x y [] false) x = false :=
    Model.solve_set _ hold_start
  have at_h : N.solve u (holdOtherRoutes N u x y [] false) h = false :=
    (Model.solve_set _ (hold_other xh.symm (.of_reads first second) List.not_mem_nil)).trans act_h
  rw [Model.solve_free _ (hold_outcome b.direct.before), b.light, at_x, at_h, act_y]
  simp

/-- The backup has no active route to the light. -/
theorem Backup.not_active {x z h y : κ} (b : Backup N u x z h y) : ¬ ActiveRoute N u z y := by
  rintro ⟨p, r, v, ne⟩
  obtain ⟨_, xz, _, _⟩ := b.apart
  obtain ⟨act_x, _, act_y⟩ := b.actual
  have at_x : N.solve u (holdOtherRoutes N u z y p v) x = true := by
    rcases hold_or_free (N := N) (u := u) (y := y) (p := p) (x' := v) xz with free | held
    · rw [Model.solve_free _ free, b.switch]
    · rw [Model.solve_set _ held, act_x]
  refine ne ?_
  rw [Model.solve_free _ (hold_outcome r.before.1), b.light, at_x, act_y]
  rfl

/-- **The full log, seen from one switch.** The light `y` is on if one of three variables is on.
The variable `both` is on if both switches are on, `only` if just `x` is on, and `rest` if just
`z` is on. Both switches are on. -/
structure FullLog (N : Model U κ (fun _ => Bool)) (u : U) (x z both only rest y : κ) : Prop where
  /-- The variables are different. -/
  apart : x ≠ z ∧ both ≠ x ∧ only ≠ x ∧ rest ≠ x ∧ only ≠ both ∧ rest ≠ both ∧ only ≠ z ∧
    rest ≠ z ∧ both ≠ z
  /-- Both switches are on, whatever the other variables are. -/
  switches : ∀ s : κ → Bool, N.eqn u x (fun k _ => s k) = true ∧ N.eqn u z (fun k _ => s k) = true
  /-- The equation of `both`. -/
  at_both : ∀ s : κ → Bool, N.eqn u both (fun k _ => s k) = (s x && s z)
  /-- The equation of `only`. -/
  at_only : ∀ s : κ → Bool, N.eqn u only (fun k _ => s k) = (s x && !s z)
  /-- The equation of `rest`. -/
  at_rest : ∀ s : κ → Bool, N.eqn u rest (fun k _ => s k) = (s z && !s x)
  /-- The equation of the light. -/
  light : ∀ s : κ → Bool, N.eqn u y (fun k _ => s k) = (s only || s rest || s both)

/-- The actual values: `only` and `rest` are off, and everything else is on. -/
theorem FullLog.actual {x z both only rest y : κ} (f : FullLog N u x z both only rest y) :
    N.actual u x = true ∧ N.actual u z = true ∧ N.actual u both = true ∧
      N.actual u only = false ∧ N.actual u rest = false ∧ N.actual u y = true := by
  have hx : N.actual u x = true := (actual_eqn N u x).trans (f.switches _).1
  have hz : N.actual u z = true := (actual_eqn N u z).trans (f.switches _).2
  have hb : N.actual u both = true := by
    rw [actual_eqn, f.at_both, hx, hz]; rfl
  refine ⟨hx, hz, hb, ?_, ?_, ?_⟩
  · rw [actual_eqn, f.at_only, hx, hz]; rfl
  · rw [actual_eqn, f.at_rest, hx, hz]; rfl
  · rw [actual_eqn, f.light, hb]; exact Bool.or_true _

/-- There is an arrow from the switch `x` to `both`. -/
theorem FullLog.to_both {x z both only rest y : κ} (f : FullLog N u x z both only rest y) :
    Reads N u both x := by
  refine Reads.of_states (s := fun _ => true) (s' := fun k => decide (k ≠ x))
    (fun i hi => by simp [hi]) ?_
  rw [f.at_both, f.at_both]
  simp

/-- There are arrows from `only`, `rest` and `both` to the light. -/
theorem FullLog.to_light {x z both only rest y : κ} (f : FullLog N u x z both only rest y)
    {j : κ} (hj : j = only ∨ j = rest ∨ j = both) : Reads N u y j := by
  refine Reads.of_states (s := fun k => decide (k = j)) (s' := fun _ => false)
    (fun i hi => decide_eq_false hi) ?_
  rw [f.light, f.light]
  rcases hj with rfl | rfl | rfl <;> simp

/-- In the full log the switch `x` has an active route to the light. It leads through `both`. -/
theorem FullLog.active {x z both only rest y : κ} (f : FullLog N u x z both only rest y) :
    ActiveRoute N u x y := by
  obtain ⟨xz, bx, ox, rx, ob, rb, oz, rz, bz⟩ := f.apart
  obtain ⟨_, _, _, act_o, act_r, act_y⟩ := f.actual
  -- there are two more arrows from `x`
  have to_only : Reads N u only x := by
    refine Reads.of_states (s := fun k => decide (k = x)) (s' := fun _ => false)
      (fun i hi => decide_eq_false hi) ?_
    rw [f.at_only, f.at_only]
    simp [xz.symm]
  have to_rest : Reads N u rest x := by
    refine Reads.of_states (s := fun _ => true) (s' := fun k => decide (k ≠ x))
      (fun i hi => by simp [hi]) ?_
    rw [f.at_rest, f.at_rest]
    simp [xz.symm]
  have route : Route N u y x [both] := ⟨f.to_both, f.to_light (.inr (.inr rfl))⟩
  refine ⟨[both], route, false, ?_⟩
  have at_x : N.solve u (holdOtherRoutes N u x y [both] false) x = false :=
    Model.solve_set _ hold_start
  have at_o : N.solve u (holdOtherRoutes N u x y [both] false) only = false :=
    (Model.solve_set _ (hold_other ox (.of_reads to_only (f.to_light (.inl rfl)))
      fun h => ob (List.mem_singleton.mp h))).trans act_o
  have at_r : N.solve u (holdOtherRoutes N u x y [both] false) rest = false :=
    (Model.solve_set _ (hold_other rx (.of_reads to_rest (f.to_light (.inr (.inl rfl))))
      fun h => rb (List.mem_singleton.mp h))).trans act_r
  have at_b : N.solve u (holdOtherRoutes N u x y [both] false) both = false := by
    rw [Model.solve_free _ (hold_route bx (List.mem_singleton.mpr rfl)), f.at_both, at_x]
    rfl
  rw [Model.solve_free _ (hold_outcome route.before.1), f.light, at_o, at_r, at_b, act_y]
  simp

/-- The first description has the switch `a` and the backup `b`. -/
theorem lampFirst_backup (u : U) : Backup (lampFirst (U := U)) u .a .b .onlyB .lit where
  apart := by decide
  switch _ := rfl
  backup _ := rfl
  gate _ := rfl
  light _ := rfl

/-- The second description has the switch `b` and the backup `a`. -/
theorem lampSecond_backup (u : U) : Backup (lampSecond (U := U)) u .b .a .onlyA .lit where
  apart := by decide
  switch _ := rfl
  backup _ := rfl
  gate _ := rfl
  light _ := rfl

/-- The full log, seen from the switch `a`. -/
theorem lampThree_a (u : U) :
    FullLog (lampThree (U := U)) u .a .b .both .onlyA .onlyB .lit where
  apart := by decide
  switches _ := ⟨rfl, rfl⟩
  at_both _ := rfl
  at_only _ := rfl
  at_rest _ := rfl
  light s := by
    show (s .onlyB || s .onlyA || s .both) = _
    rw [Bool.or_comm (s .onlyB)]

/-- The full log, seen from the switch `b`. -/
theorem lampThree_b (u : U) :
    FullLog (lampThree (U := U)) u .b .a .both .onlyB .onlyA .lit where
  apart := by decide
  switches _ := ⟨rfl, rfl⟩
  at_both s := Bool.and_comm (s .a) (s .b)
  at_only _ := rfl
  at_rest _ := rfl
  light _ := rfl

/-- **Active routes on the lamp.** In the first description only `a` has an active route to the
light, in the second one only `b`, and in the full log both have one. -/
theorem lamp_active (u : U) :
    (ActiveRoute (lampFirst (U := U)) u .a .lit ∧ ¬ ActiveRoute (lampFirst (U := U)) u .b .lit) ∧
    (¬ ActiveRoute (lampSecond (U := U)) u .a .lit ∧ ActiveRoute (lampSecond (U := U)) u .b .lit) ∧
    (ActiveRoute (lampThree (U := U)) u .a .lit ∧ ActiveRoute (lampThree (U := U)) u .b .lit) :=
  ⟨⟨(lampFirst_backup u).active, (lampFirst_backup u).not_active⟩,
    ⟨(lampSecond_backup u).not_active, (lampSecond_backup u).active⟩,
    (lampThree_a u).active, (lampThree_b u).active⟩

end

end WhichStep.Structural
