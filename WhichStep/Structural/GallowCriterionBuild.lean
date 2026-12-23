module

public import WhichStep.Structural.Normality
public import WhichStep.Structural.Records

/-! # A single copy realizes the changes in a witness

Copy a changed variable `d`. At each later variable that must disobey its equation, use
its prescribed value if and only if the copy disagrees. Interventions on the original
variables never trigger the exception. Holding just the copy at its actual value triggers
all exceptions when the candidate is changed.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical
namespace RestWitness

variable {U ι : Type} {V : ι → Type} {P : Model U ι V} {u : U} {s : (i : ι) → V i}
  {x d : ι}

/-- The additional variable repeats the value of `d`. -/
abbrev CopyVal (V : ι → Type) (d : ι) := Sum.elim V (fun _ : Unit => V d)

/-- The equation may switch to the prescribed value only at a later violation. -/
def Switch (P : Model U ι V) (u : U) (s : (i : ι) → V i) (x d k : ι) : Prop :=
  P.rank d < P.rank k ∧ k ≠ x ∧ ¬ Obeys P u s k

/-- Add a copy of `d` and check it at the variables to be switched. -/
noncomputable def copy (P : Model U ι V) (u : U) (s : (i : ι) → V i) (x d : ι) :
    Model U (ι ⊕ Unit) (CopyVal V d) where
  rank
    | .inl i => 2 * P.rank i
    | .inr _ => 2 * P.rank d + 1
  eqn a k t := match k, t with
    | .inr _, t => t (.inl d) (Nat.lt_succ_self _)
    | .inl i, t =>
      let usual := P.eqn a i fun j _ => t (.inl j)
        (by show 2 * P.rank j < 2 * P.rank i; omega)
      if h : Switch P u s x d i then
        if t (.inl d) (by show 2 * P.rank d < 2 * P.rank i; have := h.1; omega) =
           t (.inr ()) (by show 2 * P.rank d + 1 < 2 * P.rank i; have := h.1; omega)
        then usual else s i
      else usual

theorem eqn (a : U) (t : (k : ι ⊕ Unit) → CopyVal V d k) (i : ι) :
    (copy P u s x d).eqn a (.inl i) (fun k _ => t k) =
      if Switch P u s x d i ∧ t (.inl d) ≠ t (.inr ()) then s i
      else P.eqn a i (fun j _ => t (.inl j)) := by
  by_cases h : Switch P u s x d i
  · simp [copy, h]
    rfl
  · simp [copy, h]

theorem refines : Refines (Sum.inl (α := ι)) (copy P u s x d) P := by
  intro a e D lift
  let N := copy P u s x d
  have same : N.solve a D (.inr ()) = N.solve a D (.inl d) :=
    N.solve_free (lift.2 _ (fun _ => inl_ne_inr))
  refine fun i => congrFun (P.solve_unique a e (fun j => N.solve a D (.inl j)) ?_) i
  intro j
  cases he : e j with
  | some w => exact N.solve_set ((lift.1 _).trans he)
  | none =>
    exact (N.solve_free ((lift.1 _).trans he)).trans ((eqn a (N.solve a D) j).trans
      (ite_eq_right fun h => h.2 same.symm))

/-- The only parent of the copy is `d`. -/
theorem parent {j : ι ⊕ Unit} (h : Reads (copy P u s x d) u (.inr ()) j) :
    j = .inl d := by
  obtain ⟨a, b, same, diff⟩ := h
  exact Classical.byContradiction fun q => diff (same (.inl d) (Nat.lt_succ_self _) (Ne.symm q))

/-- A reader of the copy is a switched variable. -/
theorem child {k : ι ⊕ Unit} (h : Reads (copy P u s x d) u k (.inr ())) :
    ∃ i, k = .inl i ∧ Switch P u s x d i := by
  rcases k with i | ⟨⟩
  · refine ⟨i, rfl, Classical.byContradiction fun no => ?_⟩
    obtain ⟨a, b, same, diff⟩ := h
    apply diff
    simp only [copy]
    refine Eq.trans (dite_eq_right no) (Eq.trans ?_ (dite_eq_right no).symm)
    congr 1
    funext j hj
    exact same (.inl j) _ inl_ne_inr
  · exact absurd h.before (Nat.lt_irrefl _)

/-- Each switched variable also reads `d` directly. Compare the witness state with the
one differing at `d` alone, leaving the copy at its witness value. -/
theorem direct {i : ι} (h : Switch P u s x d i) (diff : s d ≠ P.actual u d) :
    Reads (copy P u s x d) u (.inl i) (.inl d) := by
  let t : (k : ι ⊕ Unit) → CopyVal V d k := fun
    | .inl j => s j
    | .inr _ => s d
  let t' := change t (.inl d) (P.actual u d)
  have wrong : t' (.inl d) ≠ t' (.inr ()) := fun q =>
    diff ((change_other t (P.actual u d) (x := .inl d) (k := .inr ()) inr_ne_inl).symm.trans
      (q.symm.trans (change_same _ _ _)))
  refine Reads.of_states (s := t') (s' := t) (fun _ ne => change_other _ _ ne) ?_
  rw [eqn, eqn, ite_eq_left ⟨h, wrong⟩, ite_eq_right (fun q => q.2 rfl)]
  exact h.2.2

end RestWitness

end WhichStep.Structural
