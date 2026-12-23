module

public import WhichStep.Structural.Gallow
public import WhichStep.Structural.GallowGivenStatement

/-! # When verdicts of Gallow's theory stay

This file proves `NoStaysAtRest` and `YesStaysRemarkable` from `GallowGivenStatement.lean`.

* `no_stays_at_rest`. A path outside of a causal network leads from one of its variables to another
  one, and both have deviant actual values. So none of them is an added variable at rest. If there
  is at most one old variable with such a value, there is no such path, and `x` alone could have
  changed `y`.
* `yes_stays_remarkable`. The intervention changes some variables of the refinement. The network
  consists of the arrows between them that lie on paths from `x` to `y` (`changedPaths`). The
  contrasts are the values after the intervention. All variables on the network change. So their
  actual values are more deviant than their contrasts, and paths outside of the network do not
  matter.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

/-! ## A "no" that stays -/

/-- **A "no" that stays.** -/
theorem no_stays_at_rest : NoStaysAtRest := by
  intro U ι V M dev u x y size xy single ν V' N size' ref
  have both := sum_finite size size'
  refine ⟨fun ⟨_, _, n, c, h, _⟩ => ?_, fun alone => alone_gallow both _
    (fun q => xy (Sum.inl.inj q)) ((canChange_single inl_inj ref).mpr alone)⟩
  obtain ⟨l, all⟩ := both
  -- a deviant actual value belongs to an old variable
  have old : ∀ k, withGrades dev (atRest N u) k (N.actual u k) (c k) →
      ∃ i, k = .inl i ∧ ∃ v, dev i (M.actual u i) v := by
    intro k hk
    match k with
    | .inl i => exact ⟨i, rfl, c (.inl i), (congrArg (fun a => dev i a (c (.inl i)))
        (ref.actual u i)).mp hk⟩
    | .inr a =>
      have less : atRest N u a (c (.inr a)) < atRest N u a (N.actual u (.inr a)) := hk
      rw [show atRest N u a (N.actual u (.inr a)) = 0 from ite_eq_left rfl] at less
      exact absurd less (Nat.not_lt_zero _)
  refine (canChange_single inl_inj ref).mp (h.alone (finiteBefore_of_list _ l all)
    fun d r hd hr out => ?_)
  obtain ⟨first, last⟩ := h.deviant d r hd hr out
  obtain ⟨i, rfl, hi⟩ := old d first
  obtain ⟨j, rfl, hj⟩ := old r last
  obtain rfl := single i j hi hj
  exact Nat.lt_irrefl _ out.before

/-! ## A "yes" that stays -/

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {dev : Deviance W} {u : U} {x y : κ}
  {t : (k : κ) → W k}

/-- An arrow between two variables that do not have their actual values in the state `t`. -/
def ChangedArrow (N : Model U κ W) (u : U) (t : (k : κ) → W k) (j k : κ) : Prop :=
  Reads N u k j ∧ t j ≠ N.actual u j ∧ t k ≠ N.actual u k

/-- **All arrows on paths of changed variables** from `x` to `y`. -/
def changedPaths (N : Model U κ W) (u : U) (t : (k : κ) → W k) (x y j k : κ) : Prop :=
  ChangedArrow N u t j k ∧ (x = j ∨ Relation.TransGen (ChangedArrow N u t) x j) ∧
    (k = y ∨ Relation.TransGen (ChangedArrow N u t) k y)

/-- A path of changed variables to `y` that starts at `x` or after `x` consists of such arrows. -/
theorem changedPaths_path {k : κ} (h : Relation.TransGen (ChangedArrow N u t) k y)
    (reach : x = k ∨ Relation.TransGen (ChangedArrow N u t) x k) :
    Relation.TransGen (changedPaths N u t x y) k y := by
  refine (path_rec h (fun k => Relation.TransGen (ChangedArrow N u t) k y ∧
    ((x = k ∨ Relation.TransGen (ChangedArrow N u t) x k) →
      Relation.TransGen (changedPaths N u t x y) k y))
    (fun k arrow => ⟨.single arrow, fun reach => .single ⟨arrow, reach, .inl rfl⟩⟩)
    fun i k arrow ⟨rest, ih⟩ => ⟨path_cons arrow (.inr rest), fun reach => ?_⟩).2 reach
  exact path_cons ⟨arrow, reach, .inr rest⟩ (.inr (ih (.inr (path_snoc reach arrow))))

/-- **The changed variables are a causal network.** Let the intervention `d` change `y`. Apart from
`x`, it only holds variables at their actual values. If every variable that changes has an actual
value that is more deviant than its new value, then the network `changedPaths` is causal. -/
theorem changedPaths_causal (fin : FiniteBefore N) (xy : x ≠ y) {d : Act W}
    (held : ∀ k, k ≠ x → d k = none ∨ d k = some (N.actual u k))
    (ne : N.solve u d y ≠ N.actual u y)
    (deviant : ∀ k, N.solve u d k ≠ N.actual u k → dev k (N.actual u k) (N.solve u d k)) :
    CausalNetwork N dev u x y (changedPaths N u (N.solve u d) x y) (N.solve u d) := by
  -- a variable that changes is not held
  have free : ∀ k, k ≠ x → N.solve u d k ≠ N.actual u k → d k = none := fun k hk h =>
    (held k hk).resolve_right fun q => h (Model.solve_set _ q)
  -- it is `x`, or a path of changed variables leads from `x` to it
  have reach : ∀ r k, N.rank k = r → N.solve u d k ≠ N.actual u k →
      x = k ∨ Relation.TransGen (ChangedArrow N u (N.solve u d)) x k := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro k hr h
      by_cases q : k = x
      · exact .inl q.symm
      · obtain ⟨j, reads, hj⟩ := changed_input fin (free k q h) h
        exact .inr (path_snoc (ih _ (hr ▸ reads.before) j rfl hj) ⟨reads, hj, h⟩)
  have path := (reach _ y rfl ne).resolve_left xy
  have after : ∀ {j k}, changedPaths N u (N.solve u d) x y j k →
      Relation.TransGen (ChangedArrow N u (N.solve u d)) x k := fun h => path_snoc h.2.1 h.1
  have changed : ∀ {k}, OnNetwork (changedPaths N u (N.solve u d) x y) k →
      N.solve u d k ≠ N.actual u k := by
    rintro k (⟨_, h⟩ | ⟨_, h⟩)
    · exact h.1.2.2
    · exact h.1.2.1
  refine ⟨fun _ _ h => h.1.1, fun j k h => h.2.2.imp id fun p => changedPaths_path p
    (.inr (after h)), ⟨fun _ _ h => Reads.before h.1.1, fun j k h => ?_, ?_, fun k ⟨i, hi⟩ => ?_,
    ne⟩, fun a r ha hr _ => ⟨deviant a (changed ha), deviant r (changed hr)⟩⟩
  · rcases h.2.1 with q | p
    · exact .inl q.symm
    · obtain ⟨i, last, before⟩ := path_last p
      exact .inr ⟨i, last, before, .inr (path_cons h.1 h.2.2)⟩
  · obtain ⟨j, last, before⟩ := path_last path
    exact ⟨j, last, before, .inl rfl⟩
  · have kx : k ≠ x := by
      rintro rfl
      exact Nat.lt_irrefl _ (path_rank N.rank (fun _ _ h => Reads.before h.1) (after hi))
    refine (Model.solve_free _ (free k kx hi.1.2.2)).trans (eqn_of_reads fin fun j hj reads => ?_)
    by_cases m : changedPaths N u (N.solve u d) x y j k
    · exact (ite_eq_left m).symm
    · refine Eq.trans ?_ (ite_eq_right m).symm
      exact Classical.byContradiction fun h =>
        m ⟨⟨reads, h, hi.1.2.2⟩, reach _ j rfl h, hi.2.2⟩

end

/-- **A "yes" that stays.** -/
theorem yes_stays_remarkable : YesStaysRemarkable := by
  have general : ∀ (U ι : Type) (V : ι → Type) (M : Model U ι V) (dev : Deviance V) (u : U)
      (x y : ι) (d : Act V), (∃ l : List ι, ∀ i, i ∈ l) → x ≠ y →
      (∀ i, i ≠ x → d i = none ∨ d i = some (M.actual u i)) → M.solve u d y ≠ M.actual u y →
      (∀ i, M.solve u d i ≠ M.actual u i → dev i (M.actual u i) (M.solve u d i)) →
      ∀ (ν : Type) (V' : ν → Type) (N : Model U (ι ⊕ ν) (Sum.elim V V')),
        (∃ l : List ν, ∀ a, a ∈ l) → Refines (Sum.inl (α := ι)) N M →
        GallowCause N (withGrades dev (remarkable N u)) u (.inl x) (.inl y) := by
    intro U ι V M dev u x y d size xy held ne deviant ν V' N size' ref
    have both := sum_finite size size'
    -- the same intervention in the refinement
    let D : Act (Sum.elim V V') := fun | .inl i => d i | .inr _ => none
    have same : ∀ i, N.solve u D (.inl i) = M.solve u d i :=
      ref u d D ⟨fun _ => rfl, fun k hk => match k with
        | .inl i => absurd rfl (hk i)
        | .inr _ => rfl⟩
    have act : ∀ i, N.actual u (.inl i) = M.actual u i := ref.actual u
    have fin : FiniteBefore N := by
      obtain ⟨l, all⟩ := both
      exact finiteBefore_of_list _ l all
    have held' : ∀ k, k ≠ .inl x → D k = none ∨ D k = some (N.actual u k) := by
      intro k hk
      cases k with
      | inl i =>
        exact (held i fun q => hk (congrArg _ q)).imp id fun q =>
          q.trans (congrArg some (act i).symm)
      | inr _ => exact .inl rfl
    have deviant' : ∀ k, N.solve u D k ≠ N.actual u k →
        withGrades dev (remarkable N u) k (N.actual u k) (N.solve u D k) := by
      intro k hk
      cases k with
      | inl i =>
        have := deviant i fun q => hk ((same i).trans (q.trans (act i).symm))
        rw [← act i, ← same i] at this
        exact this
      | inr _ => exact remarkable_deviant hk
    obtain ⟨n, c, h, least, _⟩ := (changedPaths_causal fin (fun q => xy (Sum.inl.inj q)) held'
      (fun q => ne ((same y).symm.trans (q.trans (act y)))) deviant').minimal both
    exact ⟨c (.inl x), c (.inl y), n, c, h, least, rfl, rfl⟩
  refine ⟨general, fun U ν u V' N size' ref => ?_⟩
  -- turn the switch `a` off and hold `onlyB`
  let d : Act (fun _ : LampFirst => Bool) := fun
    | .a => some false | .onlyB => some false | _ => none
  obtain ⟨act_a, act_h, act_lit⟩ := (lampFirst_backup u).actual
  have at_a : (lampFirst (U := U)).solve u d .a = false := Model.solve_set _ rfl
  have at_h : (lampFirst (U := U)).solve u d .onlyB = false := Model.solve_set _ rfl
  have at_b : (lampFirst (U := U)).solve u d .b = (lampFirst (U := U)).actual u .b :=
    (Model.solve_free _ rfl).trans (((lampFirst_backup u).backup _).trans
      ((actual_eqn _ u _).trans ((lampFirst_backup u).backup _)).symm)
  have at_lit : (lampFirst (U := U)).solve u d .lit = false := by
    refine (Model.solve_free _ rfl).trans (((lampFirst_backup u).light _).trans ?_)
    rw [at_a, at_h]
    rfl
  refine general U LampFirst (fun _ => Bool) lampFirst onIsDeviant u .a .lit d
    ⟨[.a, .b, .onlyB, .lit], fun k => by cases k <;> decide⟩ (by decide) (fun k hk => ?_)
    (by rw [at_lit, act_lit]; exact Bool.false_ne_true) (fun k hk => ?_) ν V' N size' ref
  · cases k with
    | a => exact absurd rfl hk
    | b => exact .inl rfl
    | onlyB => exact .inr (congrArg some act_h.symm)
    | lit => exact .inl rfl
  · cases k with
    | a => exact ⟨act_a, at_a⟩
    | b => exact absurd at_b hk
    | onlyB => exact absurd (at_h.trans act_h.symm) hk
    | lit => exact ⟨act_lit, at_lit⟩

end WhichStep.Structural
