module

public import WhichStep.Structural.Older

/-! # Single causes, holds, contingencies and restored flags

Tools for models with a few variables.

* `held_cause`: a variable that changes the outcome while others are held is a cause on its own in
  all three definitions.
* `older_contingency` and `older_cause`: the same for the updated and the original definition with a
  contingency.
* `not_passes_of_restored`: a group cannot pass if the outcome stays changed after the restoration.
  The restoration gives the group its actual values and may also put back some flags.
* `cause_iff_single`: if some variables pass alone and no group without them passes, then these
  single variables are all causes.
* `addOne_old`, `addOne_flag` and `addOne_end`: the values in a model with one added variable.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

section Causes

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {u : U} {x y : κ} {v : Version}

/-- **A cause by holds.** Set `x`, leave every other variable alone or hold it at its actual value,
and let this change the outcome. Then `x` alone is a cause in all three definitions. -/
theorem held_cause (v : Version) (ne : x ≠ y) {d : Act W}
    (held : ∀ k, k ≠ x → d k = none ∨ d k = some (N.actual u k))
    (changes : N.solve u d y ≠ N.actual u y) : v.Cause N u (fun k => k = x) y :=
  (Version.single ne).mpr
    (v.of_modified ⟨d, fun k => (Classical.em (k = x)).imp id (held k), changes⟩)

/-- **An accepted contingency.** Let `d` set `x` and treat every other variable as the contingency
`w` does, and let `d` change the outcome. Suppose the outcome has its actual value whenever `x` has
its actual value and each other variable is left alone, or set as in `w`, or set to its actual
value. Then `w` is a contingency for `x`, and condition (ii) also holds if only a part of it is
set. -/
theorem older_contingency (ne : x ≠ y) {w d : Act W} {a : W x}
    (hx : w x = none) (hy : w y = none) (set : d x = some a) (same : ∀ k, k ≠ x → d k = w k)
    (changes : N.solve u d y ≠ N.actual u y)
    (safe : ∀ e : Act W, e x = some (N.actual u x) → e y = none →
      (∀ k, k ≠ x → e k = none ∨ e k = w k ∨ e k = some (N.actual u k)) →
      N.solve u e y = N.actual u y) :
    Contingency N u (fun k => k = x) y w ∧
      ∀ P Z : κ → Prop, N.solve u (reset N u (fun k => k = x) w P Z) y = N.actual u y := by
  have restored (P Z : κ → Prop) :
      N.solve u (reset N u (fun k => k = x) w P Z) y = N.actual u y := by
    by_cases z : Z y
    · exact N.solve_set (reset_back (C := fun k => k = x) (Ne.symm ne) hy z)
    refine safe _ (reset_group (C := fun k => k = x) rfl)
      (reset_free (C := fun k => k = x) (Ne.symm ne) hy z) fun k hk => ?_
    cases e : w k with
    | none =>
      by_cases zk : Z k
      · exact .inr (.inr (reset_back (C := fun k => k = x) hk e zk))
      · exact .inl (reset_free (C := fun k => k = x) hk e zk)
    | some b =>
      by_cases pk : P k
      · exact .inr (.inl (reset_set (C := fun k => k = x) hk e pk))
      · exact .inl (reset_unset (C := fun k => k = x) hk e pk)
  have eq : setGroup (fun k => k = x) (N.solve u d) w = d := by
    funext k
    by_cases hk : k = x
    · subst hk
      exact (ite_eq_left rfl).trans ((congrArg some (N.solve_set set)).trans set.symm)
    · exact (ite_eq_right hk).trans (same k hk).symm
  refine ⟨⟨?_, ⟨N.solve u d, ?_⟩, restored fun _ => True⟩, restored⟩
  · rintro k (rfl | rfl)
    · exact hx
    · exact hy
  · rw [eq]
    exact changes

/-- **A cause by a contingency.** Under the assumptions of `older_contingency`, `x` alone is a cause
in the updated and in the original definition. -/
theorem older_cause (older : v ≠ .modified) (ne : x ≠ y) {w d : Act W} {a : W x}
    (hx : w x = none) (hy : w y = none) (set : d x = some a) (same : ∀ k, k ≠ x → d k = w k)
    (changes : N.solve u d y ≠ N.actual u y)
    (safe : ∀ e : Act W, e x = some (N.actual u x) → e y = none →
      (∀ k, k ≠ x → e k = none ∨ e k = w k ∨ e k = some (N.actual u k)) →
      N.solve u e y = N.actual u y) : v.Cause N u (fun k => k = x) y := by
  have updated : Version.updated.Passes N u (fun k => k = x) y :=
    ⟨w, older_contingency ne hx hy set same changes safe⟩
  refine (Version.single ne).mpr ?_
  cases v with
  | modified => exact (older rfl).elim
  | updated => exact updated
  | original => exact original_of_updated updated

/-- **The restoration test.** Suppose the outcome, once some intervention `d` changes it, stays
changed under every intervention `d'` with these properties. All members of the group `C` have
their actual values. A flag, which is a variable in `F` outside the group, has its actual value or
the value that it has under `d`. All other variables are treated as in `d`. Then `C` passes in none
of the three definitions. -/
theorem not_passes_of_restored {C F : κ → Prop} (hy : ¬ C y) (yF : ¬ F y)
    (stays : ∀ d d' : Act W, d y = none → d' y = none →
      (∀ k, C k → d' k = some (N.actual u k)) →
      (∀ k, ¬ C k → F k → d' k = some (N.actual u k) ∨ d' k = some (N.solve u d k)) →
      (∀ k, ¬ C k → ¬ F k → d' k = d k) →
      N.solve u d y ≠ N.actual u y → N.solve u d' y ≠ N.actual u y) :
    ¬ v.Passes N u C y := by
  intro p
  obtain ⟨w, h⟩ := Version.to_original p
  obtain ⟨c, changed⟩ := h.changes
  have wy : w y = none := h.others y (.inr rfl)
  refine stays (setGroup C c w) (reset N u C w (fun _ => True) F) ((ite_eq_right hy).trans wy)
    (reset_free hy wy yF) (fun k => reset_group) (fun k out flag => ?_) (fun k out plain => ?_)
    changed (h.safe _)
  · cases e : w k with
    | none => exact .inl (reset_back out e flag)
    | some b =>
      refine .inr ((reset_set out e trivial).trans (congrArg some ?_))
      exact (N.solve_set ((ite_eq_right out).trans e)).symm
  · refine Eq.trans ?_ (ite_eq_right out).symm
    cases e : w k with
    | none => exact reset_free out e plain
    | some b => exact reset_set out e trivial

/-- **All causes are single.** Let every variable in `P` pass alone, and let no group pass that has
no member in `P`. Then the causes are exactly the single members of `P`. -/
theorem cause_iff_single {P : κ → Prop} (out : ¬ P y)
    (pass : ∀ x, P x → v.Passes N u (fun k => k = x) y)
    (stuck : ∀ C : κ → Prop, ¬ C y → (∀ x, P x → ¬ C x) → ¬ v.Passes N u C y) (G : κ → Prop) :
    v.Cause N u G y ↔ ∃ x, P x ∧ G = fun k => k = x := by
  constructor
  · intro h
    refine Classical.byContradiction fun no => ?_
    exact stuck G h.1 (fun x hx mem => no ⟨x, hx, h.alone mem (pass x hx)⟩) h.2.1
  · rintro ⟨x, hx, rfl⟩
    have ne : x ≠ y := fun e => out (e ▸ hx)
    exact (Version.single ne).mpr (pass x hx)

end Causes

/-! ### The values in a model with one added variable -/

section Added

variable {U ι : Type} {V : ι → Type} (M : Model U ι V) (y : ι) {T : Type}
  (g : U → ((i : ι) → V i) → T) (f : U → ((i : ι) → V i) → T → V y) (u : U)
  (D : Act (Sum.elim V fun _ : Unit => T))

/-- An old variable other than the outcome follows its old equation, unless it is set. -/
theorem addOne_old {i : ι} (ne : i ≠ y) :
    (addOne M y g f).solve u D (.inl i) =
      (D (.inl i)).getD (M.eqn u i fun j _ => (addOne M y g f).solve u D (.inl j)) := by
  cases e : D (.inl i) with
  | none => exact addOne_other M y g f u ne e
  | some v => exact (addOne M y g f).solve_set e

/-- The added variable follows its equation, unless it is set. It reads the variables before the
outcome. -/
theorem addOne_flag {b : T}
    (read : g u (trunc M u (olds (addOne M y g f) u D) (M.rank y)) = b) :
    (addOne M y g f).solve u D (.inr ()) = (D (.inr ())).getD b := by
  cases e : D (.inr ()) with
  | none => exact (addOne_new M y g f u e).trans read
  | some v => exact (addOne M y g f).solve_set e

/-- The outcome follows its new equation, unless it is set. -/
theorem addOne_end {b : V y}
    (read : f u (trunc M u (olds (addOne M y g f) u D) (M.rank y))
      ((addOne M y g f).solve u D (.inr ())) = b) :
    (addOne M y g f).solve u D (.inl y) = (D (.inl y)).getD b := by
  cases e : D (.inl y) with
  | none => exact (addOne_outcome M y g f u e).trans read
  | some v => exact (addOne M y g f).solve_set e

/-- The added variable and the outcome read the current value of every variable before the
outcome. -/
theorem trunc_early (x : (i : ι) → V i) {i : ι} {n : Nat} (l : M.rank i < n) :
    trunc M u x n i = x i :=
  ite_eq_left l

end Added

end WhichStep.Joint
