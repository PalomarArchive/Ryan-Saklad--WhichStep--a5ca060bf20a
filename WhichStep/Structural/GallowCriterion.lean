module

public import WhichStep.Structural.Gallow
public import WhichStep.Structural.GallowCriterionBuild
public import WhichStep.Structural.GallowCriterionCopy
public import WhichStep.Structural.GallowCriterionNecessary

/-! # Which verdicts are possible if the added variables are at rest?

A witness on the old variables is enough. If a variable other than the candidate must violate
its equation, take a changed departure before the first such violation. A copy of this one
departure variable suffices for every return. The construction works for any grades of the
copy. For the opposite verdict use the refinement of `grades_decide`.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical
namespace RestWitness

section

variable {U ι : Type} {V : ι → Type} {P : Model U ι V} {u : U} {s : (i : ι) → V i}
  {x y d : ι} {dev : Deviance V}

/-- The contrasts are the prescribed state on the original variables and the actual value
on the copy. -/
theorem solution (diff : s d ≠ P.actual u d)
    (rank : ∀ k, k ≠ x → ¬ Obeys P u s k → P.rank d < P.rank k) :
    let t : (k : ι ⊕ Unit) → CopyVal V d k := fun
      | .inl i => s i
      | .inr _ => P.actual u d
    t = ((copy P u s x d).fix (.inr ()) (P.actual u d)).solve u (setOne (.inl x) (s x)) := by
  intro t
  let N := copy P u s x d
  apply Model.solve_unique
  intro k
  cases k with
  | inr z =>
    cases z
    rw [show setOne (W := CopyVal V d) (.inl x) (s x) (.inr ()) = none from
      also_other _ _ inr_ne_inl]
    exact (fix_eqn_self (N := N) (x := .inr ()) (u := u) (P.actual u d) _).symm
  | inl i =>
    by_cases q : i = x
    · subst i
      rw [show setOne (W := CopyVal V d) (.inl x) (s x) (.inl x) = some (s x) from
        also_same _ _ _]
      rfl
    have ne : (Sum.inl i : ι ⊕ Unit) ≠ .inl x := fun e => q (Sum.inl.inj e)
    rw [show setOne (W := CopyVal V d) (.inl x) (s x) (.inl i) = none from also_other _ _ ne]
    refine Eq.trans ?_ (fix_eqn_other (N := N) (u := u) (x := .inr ()) (k := .inl i)
      (P.actual u d) inl_ne_inr (fun j _ => t j)).symm
    rw [show N = copy P u s x d from rfl, eqn]
    by_cases h : Obeys P u s i
    · exact Eq.trans h (ite_eq_right fun p => p.1.2.2 h).symm
    · exact (ite_eq_left ⟨⟨rank i q h, q, h⟩, diff⟩).symm

/-- The copy realizes a causal network, whatever grades are used for it. -/
theorem realizes (size : ∃ l : List ι, ∀ i, i ∈ l) (xy : x ≠ y)
    (ne : s y ≠ P.actual u y) (diff : s d ≠ P.actual u d)
    (dep : dev d (P.actual u d) (s d))
    (later : ∀ k, k ≠ x → ¬ Obeys P u s k →
      P.rank d < P.rank k ∧ dev k (P.actual u k) (s k))
    (grades : Unit → V d → Nat) :
    GallowCause (copy P u s x d) (withGrades dev grades) u (.inl x) (.inl y) := by
  let N := copy P u s x d
  let t : (k : ι ⊕ Unit) → CopyVal V d k := fun
    | .inl i => s i
    | .inr _ => P.actual u d
  let F := N.fix (.inr ()) (P.actual u d)
  have act : ∀ i, N.actual u (.inl i) = P.actual u i := refines.actual u
  have actual : F.actual u = N.actual u := by
    have z : N.actual u (.inr ()) = P.actual u d := (actual_eqn N u (.inr ())).trans (act d)
    exact (fix_solve_free (N := N) (u := u) (x := .inr ()) (P.actual u d)
      (d := fun _ => none) rfl).trans
      (z ▸ solve_own N u (.inr ()))
  have both := sum_finite size (ν := Unit) ⟨[()], fun _ => List.mem_singleton.mpr rfl⟩
  have fin : FiniteBefore F := by
    obtain ⟨l, all⟩ := both
    exact finiteBefore_of_list _ l all
  have cut : ∀ i k, Reads N u (.inr ()) i → Reads N u k (.inr ()) → Reads N u k i := by
    intro i k hi hk
    obtain ⟨j, rfl, sw⟩ := child hk
    rw [parent hi]
    exact direct sw diff
  have net : CausalNetwork N (withGrades dev grades) u (.inl x) (.inl y)
      (allPaths F u (.inl x) (.inl y)) t := by
    refine lift_network _ fin actual (fun q => xy (Sum.inl.inj q)) inl_ne_inr cut
      (fun q => ne (q.trans (act y))) (solution diff (fun k q h => (later k q h).1)) ?_ ?_
    · intro j hj
      rw [parent hj, act]
      exact dep
    · intro k hk
      obtain ⟨i, rfl, sw⟩ := child hk
      rw [act]
      exact (later i sw.2.1 sw.2.2).2
  obtain ⟨n, c, h, least, _⟩ := net.minimal both
  exact ⟨_, _, n, c, h, least, rfl, rfl⟩

end

end RestWitness

/-- Both verdicts for added variables at rest can be tested from the old model alone. -/
theorem gallow_at_rest_criterion : GallowAtRestCriterion := by
  intro U ι V M dev u x y size xy
  obtain ⟨ν, V', N, size', ref, decide⟩ :=
    grades_decide U ι V M y (fun a => M.actual a y) size
  have yes := (decide u dev x xy).1
  refine ⟨⟨?_, ?_⟩, ⟨?_, fun cannot => ⟨ν, V', N, size', ref, fun q => cannot (yes.mp q)⟩⟩⟩
  · rintro ⟨ν, V', N, size', ref, h⟩
    obtain ⟨l, all⟩ := sum_finite size size'
    exact restWitness_of_cause (finiteBefore_of_list _ l all) ref h
  · rintro ⟨P, s, same, ne, witness⟩
    have act : P.actual u = M.actual u := same u (fun _ => none)
    rw [← act] at witness ne
    by_cases ex : ∃ n, ∃ i, P.rank i = n ∧ i ≠ x ∧ ¬ Obeys P u s i
    · obtain ⟨_, ⟨i, rfl, ix, bad⟩, min⟩ := exists_least ex
      obtain ⟨d, lt, diff, dep⟩ := (witness i ix bad).2
      have later : ∀ k, k ≠ x → ¬ Obeys P u s k →
          P.rank d < P.rank k ∧ dev k (P.actual u k) (s k) := by
        intro k q h
        have bound := Nat.le_of_not_lt fun l => min (P.rank k) l ⟨k, rfl, q, h⟩
        exact ⟨Nat.lt_of_lt_of_le lt bound, (witness k q h).1⟩
      let A := RestWitness.copy P u s x d
      refine ⟨Unit, fun _ => V d, A, ⟨[()], fun _ => List.mem_singleton.mpr rfl⟩, ?_,
        RestWitness.realizes size xy ne diff dep later _⟩
      have hr : Refines (Sum.inl (α := ι)) A P := RestWitness.refines
      intro a e D lift k
      exact (hr a e D lift k).trans (congrFun (same a e) k)
    · have sol : s = P.solve u (setOne x (s x)) := by
        apply Model.solve_unique
        intro k
        by_cases q : k = x
        · subst k
          rw [show setOne x (s x) x = some (s x) from also_same _ _ _]
          rfl
        · rw [show setOne x (s x) k = none from also_other _ _ q]
          have obey : Obeys P u s k :=
            Classical.byContradiction fun h => ex ⟨_, k, rfl, q, h⟩
          exact obey
      refine ⟨ν, V', N, size', ref, yes.mpr ⟨setOne x (s x), fun _ q => also_other _ _ q, ?_⟩⟩
      exact fun q => ne ((congrFun (sol.trans (same u _)) y).trans (q.trans (congrFun act y).symm))
  · rintro ⟨ν, V', N, size', ref, no⟩ alone
    exact no (alone_gallow (sum_finite size size') _ (fun q => xy (Sum.inl.inj q))
      ((canChange_single inl_inj ref).mpr alone))

/-- An original causal network supplies a witness without changing the order. -/
theorem GallowCause.restWitness {U ι : Type} {V : ι → Type} {M : Model U ι V}
    {dev : Deviance V} {u : U} {x y : ι} (cause : GallowCause M dev u x y)
    (fin : FiniteBefore M) : RestWitness M dev u x y := by
  obtain ⟨_, _, n, c, h, _⟩ := cause
  let D : Act V := fun i => if OnNetwork n i then some (c i) else none
  have on : ∀ i, OnNetwork n i → M.solve u D i = c i := fun _ q => M.solve_set (ite_eq_left q)
  exact ⟨M, M.solve u D, fun _ _ => rfl,
    fun q => h.network.differs ((on y (.inl h.network.arrives)).symm.trans q),
    fun _ => h.departure fin on (fun _ q => ite_eq_right q)⟩

/-- **When the verdict is final for added variables at rest.** -/
theorem gallow_at_rest_final : GallowAtRestFinal := by
  intro U ι V M dev u x y size xy
  obtain ⟨yes, no⟩ := gallow_at_rest_criterion U ι V M dev u x y size xy
  constructor
  · intro same
    by_cases alone : CanChange M u (fun k => k = x) y
    · exact .inl alone
    refine .inr fun h => ?_
    obtain ⟨ν, V', N, size', ref, pos⟩ := yes.mpr h
    obtain ⟨τ, W, A, sizeA, refA, neg⟩ := no.mpr alone
    exact neg ((same τ W A sizeA refA).mpr ((same ν V' N size' ref).mp pos))
  · intro verdict ν V' N size' ref
    rcases verdict with alone | none
    · exact ⟨fun _ => alone_gallow size _ xy alone, fun _ =>
        alone_gallow (sum_finite size size') _ (fun q => xy (Sum.inl.inj q))
          ((canChange_single inl_inj ref).mpr alone)⟩
    · obtain ⟨l, all⟩ := size
      exact ⟨fun h => absurd (yes.mp ⟨ν, V', N, size', ref, h⟩) none,
        fun h => absurd (h.restWitness (finiteBefore_of_list _ l all)) none⟩

end WhichStep.Structural
