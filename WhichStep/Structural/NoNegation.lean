module

public import WhichStep.Structural.NoNegationStatement

/-! # Models without negation: who is blamed, and who is not

The proofs in this file rest on one comparison (`Increasing.compare`). Let all equations be
increasing, and compare two interventions. If every variable that is set is at least as high
under the second one, then so are all variables.

Three facts about blame follow. Let `p` be the actual value of `y`.
* Holding variables at their actual values does not help a group to pass
  (`holding_is_useless`).
* A variable whose value is not `p` is never blamed (`Increasing.other_value`). Neither is a
  variable that acts only through one other variable whose value is not `p` (`Screens.clears`).
* Suppose that `y` keeps the value `p` if a group `G` is set to the other value, and loses it
  if `x` is set to the other value as well (`Decides`). Then all four definitions blame `x`
  (`Decides.blames`), also in every refinement (`Decides.persists`).

All arguments treat `0` and `1` in the same way.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## Comparing two interventions -/

/-- A yes/no value is not its own opposite. -/
theorem not_self_ne {p : Bool} (h : (!p) = p) : False := by cases p <;> exact Bool.noConfusion h

/-- There are only two values. -/
theorem eq_not {a p : Bool} (h : a ≠ p) : a = !p := by
  cases a <;> cases p <;> first | rfl | exact absurd rfl h

section

variable {U κ : Type}

/-- Set all members of `G` to `b`, and leave the other variables alone. -/
noncomputable def allTo (G : κ → Prop) (b : Bool) : Act (fun _ : κ => Bool) :=
  fun k => if G k then some b else none

variable {N : Model U κ (fun _ => Bool)} {u : U} {p b : Bool} {G G' C : κ → Prop} {k x y h : κ}

/-- A member of `G` is set. -/
theorem allTo_in (g : G k) : allTo G b k = some b := ite_eq_left g

/-- Other variables are left alone. -/
theorem allTo_out (g : ¬ G k) : allTo G b k = none := ite_eq_right g

/-- An increasing equation, seen from either of the two values. If every input that has the
value `p` keeps it, then so does the equation. -/
theorem Increasing.up (inc : Increasing N) (p : Bool) {a a' : (j : κ) → N.rank j < N.rank k → Bool}
    (le : ∀ j l, a j l = p → a' j l = p) (e : N.eqn u k a = p) : N.eqn u k a' = p := by
  cases p with
  | true => exact inc u k a a' le e
  | false =>
    refine Bool.eq_false_iff.mpr fun q => ?_
    refine Bool.eq_false_iff.mp e (inc u k a' a (fun j l r => ?_) q)
    refine Classical.byContradiction fun n => ?_
    rw [le j l (Bool.eq_false_iff.mpr n)] at r
    cases r

/-- **Comparing two interventions.** Suppose that each variable is either left alone by both,
or has the value `p` under `d'` if it has it under `d`. Then the second alternative holds for
all variables. -/
theorem Increasing.compare (inc : Increasing N) (p : Bool) {d d' : Act (fun _ : κ => Bool)}
    (start : ∀ k, (d k = none ∧ d' k = none) ∨ (N.solve u d k = p → N.solve u d' k = p)) :
    ∀ k, N.solve u d k = p → N.solve u d' k = p := by
  have key : ∀ r k, N.rank k = r → N.solve u d k = p → N.solve u d' k = p := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr e
      rcases start k with ⟨f, f'⟩ | h
      · rw [N.solve_free f] at e
        rw [N.solve_free f']
        exact inc.up p (fun j l => ih _ (hr ▸ l) j rfl) e
      · exact h e
  exact fun k => key _ k rfl

/-- If two interventions treat `k` in the same way, then the assumption of the comparison holds
at `k`. -/
theorem start_same {d d' : Act (fun _ : κ => Bool)} (same : d k = d' k) :
    (d k = none ∧ d' k = none) ∨ (N.solve u d k = p → N.solve u d' k = p) := by
  cases hd : d k with
  | none => exact .inl ⟨rfl, same.symm.trans hd⟩
  | some v =>
    refine .inr fun q => ?_
    rw [N.solve_set (same.symm.trans hd), ← N.solve_set (u := u) hd]
    exact q

/-- If `d` sets `k` to the opposite of `p`, then the assumption of the comparison holds at
`k`. -/
theorem start_other {d d' : Act (fun _ : κ => Bool)} (set : d k = some (!p)) :
    (d k = none ∧ d' k = none) ∨ (N.solve u d k = p → N.solve u d' k = p) :=
  .inr fun q => (not_self_ne ((N.solve_set set).symm.trans q)).elim

/-- If members of a group are set to the opposite of `p`, then no variable gets the value `p`
that does not have it actually. -/
theorem Increasing.allTo_le (inc : Increasing N) (q : N.solve u (allTo G (!p)) k = p) :
    N.actual u k = p := by
  refine inc.compare p (d' := fun _ => none) (fun j => ?_) k q
  by_cases g : G j
  · exact start_other (d' := fun _ => none) (allTo_in g)
  · exact .inl ⟨allTo_out g, rfl⟩

/-- If fewer variables are set to the opposite of `p`, then every variable with the value `p`
keeps it. -/
theorem Increasing.allTo_mono (inc : Increasing N) (sub : ∀ k, G k → G' k)
    (q : N.solve u (allTo G' (!p)) k = p) : N.solve u (allTo G (!p)) k = p := by
  refine inc.compare p (fun j => ?_) k q
  by_cases g : G' j
  · exact start_other (allTo_in g)
  · exact .inl ⟨allTo_out g, allTo_out (fun h => g (sub j h))⟩

/-! ## Holding variables is useless -/

/-- If a group passes in the modified version, then `y` changes when all members of the group
get the opposite of the actual value of `y` and nothing is held. -/
theorem Increasing.all_other (inc : Increasing N) (pass : Passes N u (Keeps N u y) C) :
    N.solve u (allTo C (!N.actual u y)) y ≠ N.actual u y := by
  obtain ⟨d, budget, ne⟩ := pass
  refine fun q => ne (inc.compare (N.actual u y) (fun k => ?_) y q)
  by_cases c : C k
  · exact start_other (allTo_in c)
  · rcases (budget k).resolve_left c with e | e
    · exact .inl ⟨allTo_out c, e⟩
    · exact .inr fun r => (N.solve_set e).trans (inc.allTo_le r)

/-- Without negation, the modified version agrees with but-for about groups. -/
theorem Increasing.passes_iff (inc : Increasing N) :
    Passes N u (Keeps N u y) C ↔ CanChange N u C y :=
  ⟨fun pass => ⟨_, fun _ c => allTo_out c, inc.all_other pass⟩, CanChange.passes⟩

/-- If a refinement has increasing equations, then so does the model that it refines. -/
theorem Increasing.of_refines {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun _ => Bool)} (ref : Refines (W := fun _ => Bool) e N M)
    (inc : Increasing N) : Increasing M := by
  intro u k a b le q
  -- give the variables that the equation does not read the value `0`
  let full : ((j : ι) → M.rank j < M.rank k → Bool) → ι → Bool :=
    fun c j => if l : M.rank j < M.rank k then c j l else false
  let act : ((j : ι) → M.rank j < M.rank k → Bool) → Act (fun _ : ι => Bool) :=
    fun c j => if j = k then none else some (full c j)
  have in_N : ∀ c, M.eqn u k c = N.solve u (push (W := fun _ => Bool) e (act c)) (e k) := by
    intro c
    rw [ref u _ _ (push_lifts (W := fun _ => Bool) inj (act c)) k]
    refine Eq.trans ?_ (M.eqn_eq_solve u k (full c))
    congr 1
    funext j l
    exact (dite_eq_left l).symm
  rw [in_N] at q ⊢
  refine inc.compare true (fun i => ?_) _ q
  by_cases t : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := t
    have at_j : ∀ c, push (W := fun _ => Bool) e (act c) (e j) = act c j := fun c =>
      push_old (W := fun _ => Bool) inj (act c) j
    by_cases r : j = k
    · exact .inl ⟨(at_j a).trans (ite_eq_left r), (at_j b).trans (ite_eq_left r)⟩
    · right
      rw [N.solve_set ((at_j a).trans (ite_eq_right r)),
        N.solve_set ((at_j b).trans (ite_eq_right r))]
      intro s
      by_cases l : M.rank j < M.rank k
      · exact (dite_eq_left l).trans (le j l ((dite_eq_left l).symm.trans s))
      · exact Bool.noConfusion ((dite_eq_right l).symm.trans s)
  · have new : ∀ j, e j ≠ i := fun j r => t ⟨j, r⟩
    exact .inl ⟨push_new (W := fun _ => Bool) _ new, push_new (W := fun _ => Bool) _ new⟩

/-- Without negation, a refinement changes no verdict of the modified version about groups of
old variables. -/
theorem Increasing.modified_cause {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun _ => Bool)} (ref : Refines (W := fun _ => Bool) e N M)
    (inc : Increasing N) {y : ι} {C : ι → Prop} :
    Version.modified.Cause N u (fun k => ∃ i, C i ∧ e i = k) (e y) ↔
      Version.modified.Cause M u C y := by
  have pass : ∀ C : ι → Prop, Version.modified.Passes N u (fun k => ∃ i, C i ∧ e i = k) (e y) ↔
      Version.modified.Passes M u C y := fun C =>
    inc.passes_iff.trans ((iff_of_eq (canChange_stable _ _ (fun _ => Bool) e inj N M ref u C
      y)).trans (inc.of_refines inj ref).passes_iff.symm)
  constructor
  · rintro ⟨hy, q, least⟩
    refine ⟨fun c => hy ⟨y, c, rfl⟩, (pass C).mp q, fun D sub r k hk => ?_⟩
    obtain ⟨i, hi, s⟩ := least (fun k => ∃ i, D i ∧ e i = k)
      (fun k ⟨i, hi, s⟩ => ⟨i, sub i hi, s⟩) ((pass D).mpr r) (e k) ⟨k, hk, rfl⟩
    exact inj _ _ s ▸ hi
  · rintro ⟨hy, q, least⟩
    refine ⟨fun ⟨i, hi, s⟩ => hy (inj _ _ s ▸ hi), (pass C).mpr q, fun D sub r k hk => ?_⟩
    have image : (fun k => ∃ i, D (e i) ∧ e i = k) = D := by
      funext k
      refine propext ⟨fun ⟨i, hi, s⟩ => s ▸ hi, fun hk => ?_⟩
      obtain ⟨i, _, s⟩ := sub k hk
      exact ⟨i, s.symm ▸ hk, s⟩
    obtain ⟨i, hi, rfl⟩ := hk
    refine least (fun i => D (e i)) (fun i hi => ?_) ((pass _).mp (by rw [image]; exact r)) i hi
    obtain ⟨j, hj, s⟩ := sub _ hi
    exact inj _ _ s ▸ hj

/-- **Holding variables is useless without negation.** -/
theorem holding_is_useless : HoldingIsUseless :=
  ⟨fun _ _ _ inc _ _ _ => inc.passes_iff,
    fun _ _ _ _ inj _ _ ref inc _ _ _ => inc.modified_cause inj ref⟩

/-! ## Who is not blamed -/

/-- The group `G` without `x`. -/
def groupWithout (G : κ → Prop) (x : κ) : κ → Prop := fun k => G k ∧ k ≠ x

/-- A variable is not blamed if every passing group that contains it still passes without it. -/
theorem Version.not_blamed {W : κ → Type} {N : Model U κ W} (v : Version)
    (drop : ∀ G : κ → Prop, G x → ¬ G y → v.Passes N u G y → v.Passes N u (groupWithout G x) y) :
    ¬ v.Blames N u x y := by
  rintro ⟨G, ⟨hy, pass, least⟩, hx⟩
  exact (least _ (fun _ h => h.1) (drop G hx hy pass) x hx).2 rfl

/-- In a model without negation, a direct NESS cause has the same value as its effect. -/
theorem Increasing.direct_same (inc : Increasing N) (h : DirectNess N u x y) :
    N.actual u x = N.actual u y := by
  obtain ⟨S, _, suf, need⟩ := h
  refine Classical.byContradiction fun ne => need fun s hs => ?_
  let t : κ → Bool := fun k => if k = x then N.actual u x else s k
  refine inc.up (N.actual u y) (a := fun j _ => t j) (fun j _ q => ?_) (suf t fun k hk => ?_)
  · by_cases r : j = x
    · exact absurd ((ite_eq_left r).symm.trans q) ne
    · exact (ite_eq_right r).symm.trans q
  · by_cases r : k = x
    · rw [r]
      exact ite_eq_left rfl
    · exact (ite_eq_right r).trans (hs k ⟨hk, r⟩)

/-- In a model without negation, a NESS cause has the same value as its effect. -/
theorem Increasing.ness_same (inc : Increasing N) (h : Ness N u x y) :
    N.actual u x = N.actual u y := by
  replace h : Relation.TransGen (DirectNess N u) x y := h
  induction h with
  | single h => exact inc.direct_same h
  | tail _ h ih => exact ih.trans (inc.direct_same h)

/-- **A variable that does not have the value of `y` is not blamed**, by none of the four
definitions. In a passing group, such a variable can as well keep its actual value. -/
theorem Increasing.other_value (inc : Increasing N) (ne : N.actual u x ≠ N.actual u y)
    (t : FourTests) : ¬ t.Blames N u x y := by
  have hx : N.actual u x = !N.actual u y := eq_not ne
  -- one step for all versions: `x` is set to its actual value
  have step : ∀ d d' : Act (fun _ : κ => Bool), d x = some (!N.actual u y) →
      (∀ k, k ≠ x → d k = d' k) → N.solve u d y = N.actual u y → N.solve u d' y = N.actual u y :=
    fun d d' at_x same => inc.compare _ (fun k => by
      by_cases q : k = x
      · rw [q]; exact start_other at_x
      · exact start_same (same k q)) y
  have older : ∀ (G : κ → Prop) (w : Act (fun _ : κ => Bool)), G x → ¬ G y →
      Contingency N u G y w → ∃ w', Contingency N u (groupWithout G x) y w' ∧
        ((∀ P Z, N.solve u (reset N u G w P Z) y = N.actual u y) →
          ∀ P Z, N.solve u (reset N u (groupWithout G x) w' P Z) y = N.actual u y) := by
    intro G w gx gy c
    let w' : Act (fun _ : κ => Bool) := fun k => if k = x then some (!N.actual u y) else w k
    have at_x : w' x = some (!N.actual u y) := ite_eq_left rfl
    have at_k : ∀ k, k ≠ x → w' k = w k := fun k q => ite_eq_right q
    have group : ∀ k, k ≠ x → groupWithout G x k = G k := fun k q =>
      propext ⟨fun g => g.1, fun g => ⟨g, q⟩⟩
    have back : ∀ P Z, N.solve u (reset N u G w P Z) y = N.actual u y →
        N.solve u (reset N u (groupWithout G x) w' P Z) y = N.actual u y := by
      intro P Z
      refine step _ _ ((reset_group gx).trans (congrArg some hx)) (fun k q => ?_)
      unfold reset
      rw [group k q, at_k k q]
    refine ⟨w', ⟨fun k hk => ?_, ?_, fun Z => back _ Z (c.safe Z)⟩, fun h P Z => back P Z (h P Z)⟩
    · have q : k ≠ x := fun q => hk.elim (fun g => g.2 q) (fun r => gy (r ▸ q ▸ gx))
      rw [at_k k q]
      exact c.others k (hk.imp (fun g => g.1) id)
    · obtain ⟨v, hv⟩ := c.changes
      refine ⟨v, fun q => hv (step _ _ ((ite_eq_right fun g => g.2 rfl).trans at_x)
        (fun k q => ?_) q)⟩
      unfold setGroup
      rw [group k q, at_k k q]
  cases t with
  | ness => exact fun h => ne (inc.ness_same h)
  | version v =>
    refine v.not_blamed fun G gx gy pass => ?_
    cases v with
    | original =>
      obtain ⟨w, c⟩ := pass
      obtain ⟨w', c', _⟩ := older G w gx gy c
      exact ⟨w', c'⟩
    | updated =>
      obtain ⟨w, c, parts⟩ := pass
      obtain ⟨w', c', parts'⟩ := older G w gx gy c
      exact ⟨w', c', parts' parts⟩
    | modified =>
      obtain ⟨d, budget, change⟩ := pass
      let d' : Act (fun _ : κ => Bool) := fun k => if k = x then some (!N.actual u y) else d k
      refine ⟨d', fun k => ?_, fun q => change (step d' d (ite_eq_left rfl)
        (fun k r => ite_eq_right r) q)⟩
      by_cases q : k = x
      · refine .inr (.inr ((ite_eq_left q).trans ?_))
        rw [q, hx]
      · rw [show d' k = d k from ite_eq_right q]
        exact (budget k).imp (fun g => ⟨g, q⟩) id

end

end WhichStep.Structural
