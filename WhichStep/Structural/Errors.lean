module

public import WhichStep.Structural.DeclaredCauses
public import WhichStep.Structural.Older

/-! # How many answers a verdict rests on

The models `M` and `T` have the same variables. Suppose that they give the same results for
some interventions. When do they give the same verdict on a single variable `x` under the
modified definition?

* If `x` alone is a cause of `y` in `M`, then two interventions are enough: the one that sets
  nothing and one more (`yes_rests_on_two`).
* If `x` alone is not a cause of `y` in `M`, then it is enough that the two models agree about the
  one that sets nothing and about all interventions `probe M u x S v`. These give `x` a nonactual
  value `v` and hold a set `S` at actual values. The set `S` contains only variables other than
  `x` and `y` of which `x` alone is a cause in `M` (`no_rests_on_probes`).

The order of the variables in `T` can be another one than in `M`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U ι : Type} {V : ι → Type} {M T : Model U ι V} {u : U} {x y : ι}

/-- **A yes rests on two answers.** Let `x` alone be a cause of `y` in `M`. For some intervention
`d` the following holds. If `T` has the same actual values as `M` and gives `y` the same value
under `d`, then `x` alone is a cause of `y` in `T`. -/
theorem yes_rests_on_two (h : Version.modified.Cause M u (fun k => k = x) y) :
    ∃ d : Act V, ∀ T : Model U ι V, (∀ k, T.actual u k = M.actual u k) →
      T.solve u d y = M.solve u d y → Version.modified.Cause T u (fun k => k = x) y := by
  have ne : x ≠ y := fun q => h.1 q.symm
  obtain ⟨d, budget, change⟩ := h.2.1
  refine ⟨d, fun T act same => (Version.single ne).mpr ⟨d, fun k => ?_, fun keeps => change ?_⟩⟩
  · rw [act]
    exact budget k
  · exact same.symm.trans (Eq.trans keeps (act y))

/-- Give `x` the value `v`, and hold the members of `S` at their actual values. -/
noncomputable def probe (M : Model U ι V) (u : U) (x : ι) (S : ι → Prop) (v : V x) : Act V :=
  also (fun k => if S k then some (M.actual u k) else none) x v

/-- If `x` alone is not a cause of `k`, then `k` keeps its actual value under every intervention
that changes only `x` and holds other variables at their actual values. -/
theorem keeps_of_not_cause {k : ι} (ne : x ≠ k)
    (h : ¬ Version.modified.Cause M u (fun j => j = x) k) {d : Act V}
    (budget : Budget M u (fun j => j = x) d) : M.solve u d k = M.actual u k :=
  Classical.byContradiction fun change => h ((Version.single ne).mpr ⟨d, budget, change⟩)

/-- **A no rests on all probes.** Let `x` alone not be a cause of `y` in `M`. Let `T` have the
same actual values as `M`, and let both models give the same results for all interventions
`probe M u x S v` where `v` is not the actual value of `x` and where `S` contains only variables
other than `x` and `y` of which `x` alone is a cause in `M`. Then `x` alone is not a cause of `y`
in `T` either. -/
theorem no_rests_on_probes (h : ¬ Version.modified.Cause M u (fun k => k = x) y)
    (act : ∀ k, T.actual u k = M.actual u k)
    (same : ∀ (S : ι → Prop) (v : V x), v ≠ M.actual u x →
      (∀ k, S k → k ≠ x ∧ k ≠ y ∧ Version.modified.Cause M u (fun j => j = x) k) →
      ∀ k, T.solve u (probe M u x S v) k = M.solve u (probe M u x S v) k) :
    ¬ Version.modified.Cause T u (fun k => k = x) y := by
  intro cause
  have xy : x ≠ y := fun q => cause.1 q.symm
  obtain ⟨d, budget, change⟩ := cause.2.1
  have change : T.solve u d y ≠ T.actual u y := change
  -- `d` gives `x` a nonactual value
  obtain ⟨v, hv, nonactual⟩ : ∃ v, d x = some v ∧ v ≠ M.actual u x := by
    refine Classical.byContradiction fun none_ => change (congrFun (budget_empty T u fun k => ?_) y)
    refine .inr ((budget k).elim (fun q => ?_) id)
    subst q
    cases hd : d k with
    | none => exact .inl rfl
    | some v =>
      refine .inr (congrArg some (Classical.byContradiction fun n => none_ ⟨v, hd, fun q => n ?_⟩))
      exact q.trans (act k).symm
  -- first hold only the variables of which `x` is a cause in `M`
  obtain ⟨S, inS⟩ : ∃ S : ι → Prop, ∀ k, S k ↔ d k ≠ none ∧ k ≠ x ∧ k ≠ y ∧
    Version.modified.Cause M u (fun j => j = x) k := ⟨_, fun _ => Iff.rfl⟩
  have at_x : probe M u x S v x = some v := also_same _ x v
  have others : ∀ k, k ≠ x → probe M u x S v k = if S k then some (M.actual u k) else none :=
    fun k hk => also_other (fun k => if S k then some (M.actual u k) else none) v hk
  have only_x : Budget M u (fun j => j = x) (probe M u x S v) := by
    intro k
    by_cases hk : k = x
    · exact .inl hk
    · rw [others k hk]
      by_cases hS : S k
      · exact .inr (.inr (ite_eq_left hS))
      · exact .inr (.inl (ite_eq_right hS))
  -- in both models all other variables that `d` holds keep their values, and so does `y`
  have keeps : ∀ k, k ≠ x → d k ≠ none ∨ k = y → ¬ S k →
      T.solve u (probe M u x S v) k = T.actual u k := by
    intro k hk hd hS
    rw [same S v nonactual (fun k h => ((inS k).mp h).2) k, act]
    refine keeps_of_not_cause (Ne.symm hk) (fun c => ?_) only_x
    rcases Classical.em (k = y) with q | q
    · exact h (q ▸ c)
    · exact hS ((inS k).mpr ⟨hd.resolve_right q, hk, q, c⟩)
  -- so nothing changes when these are held as well
  have step := T.hold u (probe M u x S v) d (fun _ => True) (fun _ _ _ _ => trivial)
    (fun k _ => by
      by_cases hk : k = x
      · subst hk
        exact .inl (hv.trans at_x.symm)
      · rcases (budget k).resolve_left hk with q | q
        · have hS : ¬ S k := fun h => ((inS k).mp h).1 q
          exact .inl (q.trans ((others k hk).trans (ite_eq_right hS)).symm)
        · by_cases hS : S k
          · exact .inl (q.trans ((congrArg some (act k)).trans
              ((others k hk).trans (ite_eq_left hS)).symm))
          · exact .inr (q.trans (congrArg some
              (keeps k hk (.inl fun n => nomatch n.symm.trans q) hS).symm)))
    y trivial
  exact change (step.trans (keeps y (Ne.symm xy) (.inr rfl) fun h => ((inS y).mp h).2.2.1 rfl))

end

end WhichStep.Structural
