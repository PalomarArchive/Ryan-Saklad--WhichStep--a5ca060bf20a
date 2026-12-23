module

public import WhichStep.Structural.DeclaredCauses

/-! # Fixing one variable

`N.fix x v` is the model `N` in which the equation of `x` is replaced by the constant `v`. An
intervention on the fixed model has the same effect as the intervention on `N` that sets `x` to
`v` as well, unless it sets `x` already (`fix_solve`). The arrows of the fixed model are those
of `N`, except that `x` reads nothing (`reads_fix`). A refinement stays a refinement if the same
variable is fixed at the same value in both models (`Refines.fix`).

The file also has facts about interventions that set one variable, and two ways to find an
arrow. They compare two interventions (`Reads.of_solve`) or two states (`Reads.of_states`).
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type}

/-- The model in which `x` is **fixed** at `v`. This value replaces the equation of `x`. All
other equations stay as they are. -/
noncomputable def Model.fix (M : Model U κ W) (x : κ) (v : W x) : Model U κ W where
  rank := M.rank
  eqn u k a := if h : k = x then h ▸ v else M.eqn u k a

variable {N : Model U κ W} {u : U} {x : κ}

/-! ## Equations and solutions of the fixed model -/

/-- The equation of the fixed variable is the constant. -/
theorem fix_eqn_self (v : W x) (a : (j : κ) → N.rank j < N.rank x → W j) :
    (N.fix x v).eqn u x a = v :=
  dite_eq_left rfl

/-- The other equations stay as they are. -/
theorem fix_eqn_other (v : W x) {k : κ} (q : k ≠ x)
    (a : (j : κ) → N.rank j < N.rank k → W j) : (N.fix x v).eqn u k a = N.eqn u k a :=
  dite_eq_right q

/-- **Interventions on the fixed model.** The intervention `d` has the same effect on the fixed
model as `d'` has on `N`. Here `d'` does the same as `d`, but it also sets `x` to `v` if `d`
leaves `x` alone. -/
theorem fix_solve (v : W x) {d d' : Act W} (at_x : d' x = some ((d x).getD v))
    (others : ∀ k, k ≠ x → d' k = d k) : (N.fix x v).solve u d = N.solve u d' := by
  apply Model.solve_unique
  intro k
  rw [Model.solve]
  by_cases q : k = x
  · subst q
    rw [at_x]
    exact congrArg _ (fix_eqn_self v _)
  · rw [others k q]
    exact congrArg _ (fix_eqn_other v q _)

/-- If the intervention leaves `x` alone, then `x` has the value `v`. -/
theorem fix_solve_free (v : W x) {d : Act W} (h : d x = none) :
    (N.fix x v).solve u d = N.solve u (also d x v) :=
  fix_solve v (by rw [h]; exact also_same _ _ _) (fun _ q => also_other _ _ q)

/-- If the intervention sets `x`, then it does not matter that `x` was fixed. -/
theorem fix_solve_set (v : W x) {d : Act W} {w : W x} (hd : d x = some w) :
    (N.fix x v).solve u d = N.solve u d :=
  fix_solve v (by rw [hd]; rfl) (fun _ _ => rfl)

/-- The intervention `d`, with `x` set to `v` unless `d` sets it already. -/
noncomputable def orElse (d : Act W) (x : κ) (v : W x) : Act W :=
  also d x ((d x).getD v)

/-- Other variables are treated as `d` says. -/
theorem orElse_other {d : Act W} {v : W x} {k : κ} (h : k ≠ x) : orElse d x v k = d k :=
  also_other _ _ h

/-- The variable `x` is set to `v` if `d` leaves it alone. -/
theorem orElse_free {d : Act W} {v : W x} (h : d x = none) : orElse d x v x = some v :=
  (also_same _ _ _).trans (by rw [h]; rfl)

/-- Interventions on the fixed model, in terms of `orElse`. -/
theorem fix_solve_orElse (N : Model U κ W) (u : U) (x : κ) (v : W x) (d : Act W) :
    (N.fix x v).solve u d = N.solve u (orElse d x v) :=
  fix_solve v (also_same _ _ _) (fun _ q => also_other _ _ q)

/-- If `N` refines `M`, then it still does so after a variable of `M` is fixed at the same value
in both. -/
theorem Refines.fix {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) (x : ι) (v : W (e x)) :
    Refines e (N.fix (e x) v) (M.fix x v) := by
  intro u d D lift i
  rw [fix_solve_orElse N, fix_solve_orElse M]
  refine ref u _ _ ?_ i
  unfold orElse
  rw [← lift.1 x]
  exact lift.also inj x _

/-! ## Setting one variable -/

/-- The intervention that sets only `x`, to `v`. -/
noncomputable abbrev setOne (x : κ) (v : W x) : Act W := also (fun _ => none) x v

/-- The actual state of the fixed model is what happens in `N` when only `x` is set. -/
theorem fix_actual (v : W x) : (N.fix x v).actual u = N.solve u (also (fun _ => none) x v) :=
  fix_solve_free v rfl

/-- Setting `x` to its actual value changes nothing. -/
theorem solve_own (N : Model U κ W) (u : U) (x : κ) :
    N.solve u (also (fun _ => none) x (N.actual u x)) = N.actual u := by
  refine budget_empty N u fun k => .inr ?_
  by_cases q : k = x
  · subst q
    exact .inr (also_same _ _ _)
  · exact .inl (also_other _ _ q)

/-- Two interventions that agree on all variables of rank at most `n` have the same effect on
these variables. -/
theorem solve_congr {d d' : Act W} {n : Nat} (same : ∀ k, N.rank k ≤ n → d k = d' k) :
    ∀ k, N.rank k ≤ n → N.solve u d k = N.solve u d' k :=
  N.hold u d' d (fun k => N.rank k ≤ n)
    (fun _ _ h l => Nat.le_of_lt (Nat.lt_of_lt_of_le l h)) (fun k h => .inl (same k h))

/-- A variable before `x` has its actual value when only `x` is set. -/
theorem solve_setOne_before {k : κ} {v : W x} (h : N.rank k < N.rank x) :
    N.solve u (setOne x v) k = N.actual u k :=
  solve_congr (n := N.rank k)
    (fun _ l => also_other _ _ (fun q => by subst q; omega)) k (Nat.le_refl _)

/-- **Setting one old variable** has the same effect in a refinement as in the old model. -/
theorem Refines.setOne {ι : Type} {e : ι → κ} (inj : ∀ i j, e i = e j → i = j)
    {M : Model U ι (fun i => W (e i))} (ref : Refines e N M) (u : U) (x : ι) (v : W (e x))
    (i : ι) : N.solve u (Structural.setOne (e x) v) (e i) = M.solve u (Structural.setOne x v) i :=
  ref u _ _ (Lifts.also inj ⟨fun _ => rfl, fun _ _ => rfl⟩ x v) i

/-! ## Arrows -/

/-- In the fixed model `x` reads nothing. All other arrows stay. -/
theorem reads_fix {v : W x} {k j : κ} :
    Reads (N.fix x v) u k j ↔ k ≠ x ∧ Reads N u k j := by
  constructor
  · rintro ⟨a, a', same, ne⟩
    have q : k ≠ x := by
      rintro rfl
      exact ne ((fix_eqn_self (N := N) v a).trans (fix_eqn_self (N := N) v a').symm)
    exact ⟨q, a, a', same, fun e =>
      ne ((fix_eqn_other (N := N) v q a).trans (e.trans (fix_eqn_other (N := N) v q a').symm))⟩
  · rintro ⟨q, a, a', same, ne⟩
    exact ⟨a, a', same, fun e =>
      ne ((fix_eqn_other (N := N) v q a).symm.trans (e.trans (fix_eqn_other (N := N) v q a')))⟩

/-- **An arrow from two interventions.** Two interventions leave `k` alone and give it different
values. All variables before `k`, except perhaps `j`, have the same values under both. Then `k`
reads `j`. -/
theorem Reads.of_solve {k j : κ} {d d' : Act W} (h : d k = none) (h' : d' k = none)
    (same : ∀ i, i ≠ j → N.rank i < N.rank k → N.solve u d i = N.solve u d' i)
    (ne : N.solve u d k ≠ N.solve u d' k) : Reads N u k j := by
  refine ⟨fun i _ => N.solve u d i, fun i _ => N.solve u d' i, fun i l q => same i q l, ?_⟩
  rw [← N.solve_free h, ← N.solve_free h']
  exact ne

/-- **An arrow from two states.** Two states differ at most in `j`, and the equation of `k` gives
different values in them. Then `k` reads `j`. -/
theorem Reads.of_states {k j : κ} {s s' : (i : κ) → W i} (same : ∀ i, i ≠ j → s i = s' i)
    (ne : N.eqn u k (fun i _ => s i) ≠ N.eqn u k (fun i _ => s' i)) : Reads N u k j :=
  ⟨_, _, fun i _ q => same i q, ne⟩

end

end WhichStep.Structural
