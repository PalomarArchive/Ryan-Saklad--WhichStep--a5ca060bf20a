module

public import WhichStep.Structural.ProductivePaths

/-! # Two added variables clear every productive actual cause

Let `f` be the old equation of `y`. The first added variable `T` computes `f`. The second one,
`U`, compares `T` with `f`. If they agree, it has the value `*` (`none`). If not, it has the
value of `f`. The new equation of `y` returns `T` if `U` is `*`, and `U` otherwise.

As long as `U` and `y` are not set, `y` has the value of `f`, whatever is done to `T`
(`clearing_free`). So nothing that is done to `T` alone can change `y`, and `U` cannot be held,
because it moves. Every path to `y` ends through `T` or `U` (`clearing_reads`). This rules out
all old variables, in every context and in both readings (`clearing_clears`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type} (M : Model U ι V) (y : ι)

/-- The model with the two added variables `T` and `U`. -/
noncomputable def clearing :
    Model U (ι ⊕ Two) (Sum.elim V (TwoVal (V y) (Option (V y)))) :=
  addTwo M y (fun u s => M.eqn u y (fun j _ => s j))
    (fun u s t => if t = M.eqn u y (fun j _ => s j) then none
      else some (M.eqn u y (fun j _ => s j)))
    (fun _ _ t o => o.getD t)

/-- It is a refinement. -/
theorem clearing_refines : Refines (Sum.inl (α := ι)) (clearing M y) M :=
  addTwo_refines M y _ _ _ (fun u s => by rw [ite_eq_left rfl]; rfl)

variable (u : U) {D D' : Act (Sum.elim V (TwoVal (V y) (Option (V y))))}

/-- **As long as `y` and the second added variable are not set, `y` has the value that the old
model gives it**, whatever is done to the first one. -/
theorem clearing_free (hy : D (.inl y) = none) (h : D (.inr .second) = none) :
    (clearing M y).solve u D (.inl y) = M.solve u (fun j => D (.inl j)) y := by
  have e := addTwo_outcome M y (fun u s => M.eqn u y (fun j _ => s j))
    (fun u s t => if t = M.eqn u y (fun j _ => s j) then none
      else some (M.eqn u y (fun j _ => s j))) (fun _ _ t o => o.getD t) u hy
  rw [addTwo_second _ _ _ _ _ _ h, addTwo_trunc, eqn_trunc] at e
  rw [M.solve_free (d := fun j => D (.inl j)) hy]
  refine Eq.trans e ?_
  by_cases q : news (clearing M y) u D .first =
      M.eqn u y (fun j _ => M.solve u (fun j => D (.inl j)) j)
  · exact (congrArg (fun o : Option (V y) => o.getD _) (ite_eq_left q)).trans q
  · exact congrArg (fun o : Option (V y) => o.getD _) (ite_eq_right q)

/-- So two interventions that do the same to the old variables, and leave `y` and the second
added variable alone, have the same effect on `y`. -/
theorem clearing_same (hy : D (.inl y) = none) (h : D (.inr .second) = none)
    (h' : D' (.inr .second) = none) (old : ∀ j, D' (.inl j) = D (.inl j)) :
    (clearing M y).solve u D' (.inl y) = (clearing M y).solve u D (.inl y) := by
  rw [clearing_free M y u hy h, clearing_free M y u ((old y).trans hy) h', funext old]

/-- The first added variable has the value that the old model gives to `y`, if it is not set. -/
theorem clearing_first (hy : D (.inl y) = none) (h : D (.inr .first) = none) :
    (clearing M y).solve u D (.inr .first) = M.solve u (fun j => D (.inl j)) y := by
  refine (addTwo_first M y _ _ _ u h).trans ?_
  rw [addTwo_trunc, eqn_trunc, M.solve_free (d := fun j => D (.inl j)) hy]

/-- The second added variable has the value `*` if the first one has the value that the old
model gives to `y`. If not, then it has another value. -/
theorem clearing_second (hy : D (.inl y) = none) (h : D (.inr .second) = none) :
    (clearing M y).solve u D (.inr .second) = (none : Option (V y)) ↔
      (clearing M y).solve u D (.inr .first) = M.solve u (fun j => D (.inl j)) y := by
  have e : (clearing M y).solve u D (.inr .second) = _ := addTwo_second M y _ _ _ u h
  rw [addTwo_trunc, eqn_trunc, ← M.solve_free (d := fun j => D (.inl j)) hy] at e
  rw [e]
  by_cases q : news (clearing M y) u D .first = M.solve u (fun j => D (.inl j)) y
  · exact ⟨fun _ => q, fun _ => ite_eq_left q⟩
  · exact ⟨fun n => absurd ((ite_eq_right q).symm.trans n) nofun, fun h => absurd h q⟩

/-- The outcome reads only the two added variables. -/
theorem clearing_reads {k : ι ⊕ Two} (h : Reads (clearing M y) u (.inl y) k) :
    k = .inr .first ∨ k = .inr .second := by
  obtain ⟨s, t, same, ne⟩ := reads_iff.mp h
  refine Classical.byContradiction fun n => ne ?_
  rw [not_or] at n
  refine (addTwo_eqn_outcome M y _ _ _ u s).trans
    (Eq.trans ?_ (addTwo_eqn_outcome M y _ _ _ u t).symm)
  show Option.getD (s (.inr .second)) (s (.inr .first)) =
    Option.getD (t (.inr .second)) (t (.inr .first))
  rw [same _ (Ne.symm n.1), same _ (Ne.symm n.2)]

/-- **No old variable is a productive actual cause of `y`.** This holds in every context and in
both readings. -/
theorem clearing_clears (r : Reading) (x : ι) :
    ¬ Productive r (clearing M y) u (.inl x) (.inl y) := by
  rintro ⟨x', w, works, -⟩
  obtain ⟨dep, path⟩ := works_iff.mp works
  obtain ⟨p, reads, hp⟩ := path.last
  have py := reads.before
  -- the last variable before `y` on the path is `T` or `U`, so C2 applies to it
  have hp : (clearing M y).rank (.inl x) < (clearing M y).rank p ∧
      OnPath r (clearing M y) u (.inl y) ((clearing M y).actual u (.inl y)) (.inl x) x' w p := by
    refine hp.resolve_left (fun q => ?_)
    subst q
    exact (clearing_reads M y u reads).elim nofun nofun
  obtain ⟨xp, free, moves, p', w', -, inner, -⟩ := hp
  have xy : (Sum.inl y : ι ⊕ Two) ≠ .inl x := fun q => by rw [q] at py; omega
  rcases clearing_reads M y u reads with rfl | rfl
  · -- `T` fails C1: `U` moves, so it is not held, and then `T` does not matter
    obtain ⟨dep, -⟩ := works_iff.mp inner
    have rest : (clearing M y).actual u (.inr .second) = (none : Option (V y)) :=
      (clearing_second M y u (D := fun _ => none) rfl rfl).mpr (clearing_first M y u rfl rfl)
    have second : w' (.inr .second) = none := by
      refine Classical.byContradiction fun n => dep.other ?_
      have still := (clearing_second M y u (D := setOne (.inr .first) p')
        (also_other _ _ inl_ne_inr) (also_other _ _ second_ne_first)).mp
          ((dep.keeps _ n).trans rest)
      refine (Model.solve_set _ (also_same _ _ _)).symm.trans (still.trans (Eq.trans ?_
        (clearing_first M y u (D := fun _ => none) rfl rfl).symm))
      exact congrArg (fun d => M.solve u d y) (funext fun j => also_other _ _ inl_ne_inr)
    refine dep.changes ((clearing_same M y u (D := w') dep.outside.2 second
      ((also_other _ _ second_ne_first).trans second)
      (fun j => also_other _ _ inl_ne_inr)).trans ?_)
    exact dep.least w' (fun k h => .inr h) (.inl dep.outside.1) ⟨_, .inl rfl, dep.outside.1⟩
  · -- `U` moves only if `T` is held, and `T` can be dropped
    have hy : also w (.inl x) x' (.inl y) = none := (also_other _ _ xy).trans dep.outside.2
    have h2 : also w (.inl x) x' (.inr .second) = none := (also_other _ _ inr_ne_inl).trans free
    have held : w (.inr .first) ≠ none := by
      refine fun h => moves ?_
      refine ((clearing_second M y u hy h2).mpr (clearing_first M y u hy
        ((also_other _ _ inr_ne_inl).trans h))).trans ?_
      exact ((clearing_second M y u (D := fun _ => none) rfl rfl).mpr
        (clearing_first M y u rfl rfl)).symm
    let d : Act (Sum.elim V (TwoVal (V y) (Option (V y)))) :=
      fun k => if k = .inr .first then none else also w (.inl x) x' k
    have other : ∀ k, k ≠ .inr .first → d k = also w (.inl x) x' k := fun k h => ite_eq_right h
    refine dep.changes ((clearing_same M y u (D := also w (.inl x) x') (D' := d) hy h2
      ((other _ second_ne_first).trans h2) (fun j => other _ inl_ne_inr)).symm.trans ?_)
    refine dep.least d (fun k h => ?_) (.inr ((other _ inl_ne_inr).trans (also_same _ _ _)))
      ⟨.inr .first, .inr held, ite_eq_left rfl⟩
    by_cases q : k = .inl x
    · exact .inl q
    · refine .inr (fun n => h ?_)
      by_cases f : k = .inr .first
      · exact ite_eq_left f
      · exact (other k f).trans ((also_other _ _ q).trans n)

end

/-- **Two added variables are enough to clear everything before the outcome.** -/
theorem two_variables_clear : TwoVariablesClear :=
  fun _ _ _ M y => ⟨_, clearing M y, clearing_refines M y, fun r u x =>
    clearing_clears M y u r x⟩

end WhichStep.Structural
