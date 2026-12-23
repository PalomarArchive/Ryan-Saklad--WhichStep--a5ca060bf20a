module

public import WhichStep.Structural.GallowCriterionStatement
public import WhichStep.Structural.GallowNetworks

/-! # Extracting a witness from a causal network

Set the variables of the network to their contrasts. Whenever a variable on it violates its
equation, a changed input has been omitted. Trace this change back to the network. Both ends
of the resulting outside path are old variables if all added variables are at rest.
-/

@[expose] public section

namespace WhichStep.Structural

open Classical

section

variable {U κ : Type} {W : κ → Type} {N : Model U κ W} {dev : Deviance W} {u : U} {x y : κ}
  {n : κ → κ → Prop} {c : (k : κ) → W k}

/-- Every violation of an equation away from the candidate has a changed departure variable. -/
theorem CausalNetwork.departure (h : CausalNetwork N dev u x y n c) (fin : FiniteBefore N)
    {D : Act W} (on : ∀ i, OnNetwork n i → N.solve u D i = c i)
    (free : ∀ i, ¬ OnNetwork n i → D i = none) {k : κ} (ne : k ≠ x)
    (bad : ¬ Obeys N u (N.solve u D) k) :
    dev k (N.actual u k) (N.solve u D k) ∧
      ∃ j, N.rank j < N.rank k ∧ N.solve u D j ≠ N.actual u j ∧
        dev j (N.actual u j) (N.solve u D j) := by
  have hk : OnNetwork n k := by
    exact Classical.byContradiction fun q => bad (N.solve_free (free k q))
  have reached : ∀ r i, N.rank i = r → N.solve u D i ≠ N.actual u i →
      ∃ j, OnNetwork n j ∧ N.solve u D j ≠ N.actual u j ∧ (j = i ∨ Outside N u n j i) := by
    intro r
    induction r using Nat.strongRecOn with
    | ind r ih =>
      intro i hr change
      by_cases hi : OnNetwork n i
      · exact ⟨i, hi, change, .inl rfl⟩
      obtain ⟨l, reads, diff⟩ := changed_input fin (free i hi) change
      obtain ⟨j, hj, dj, p⟩ := ih _ (hr ▸ reads.before) l rfl diff
      exact ⟨j, hj, dj, .inr (path_snoc p ⟨reads, fun m => hi (.inl ⟨l, m⟩)⟩)⟩
  refine Classical.byContradiction fun no => bad ((on k hk).trans
    ((h.network.contrast k ((h.parent hk).resolve_left ne)).trans (eqn_of_reads fin ?_)))
  intro i _ reads
  by_cases m : n i k
  · exact (ite_eq_left m).trans (on i (.inr ⟨k, m⟩)).symm
  refine (ite_eq_right m).trans (Classical.byContradiction fun diff => ?_)
  obtain ⟨j, hj, dj, p⟩ := reached _ i rfl (Ne.symm diff)
  have out : Outside N u n j k := path_snoc p ⟨reads, m⟩
  obtain ⟨first, last⟩ := h.deviant j k hj hk out
  rw [← on k hk] at last
  rw [← on j hj] at first
  exact no ⟨last, j, out.before, dj, first⟩

end

/-- Project the state of the network to the original variables. -/
theorem restWitness_of_cause {U ι ν : Type} {V : ι → Type} {V' : ν → Type}
    {M : Model U ι V} {dev : Deviance V} {u : U} {x y : ι}
    {N : Model U (ι ⊕ ν) (Sum.elim V V')} (fin : FiniteBefore N)
    (ref : Refines (Sum.inl (α := ι)) N M)
    (cause : GallowCause N (withGrades dev (atRest N u)) u (.inl x) (.inl y)) :
    RestWitness M dev u x y := by
  obtain ⟨_, _, n, c, h, _⟩ := cause
  let D : Act (Sum.elim V V') := fun i => if OnNetwork n i then some (c i) else none
  let s := N.solve u D
  have on : ∀ i, OnNetwork n i → s i = c i := fun _ q => N.solve_set (ite_eq_left q)
  have bad {k} := h.departure fin (D := D) on (fun _ q => ite_eq_right q) (k := k)
  have old : ∀ k, withGrades dev (atRest N u) k (N.actual u k) (s k) →
      ∃ i, k = .inl i ∧ dev i (M.actual u i) (s (.inl i)) := by
    intro k hk
    cases k with
    | inl i => exact ⟨i, rfl, (congrArg (fun a => dev i a (s (.inl i))) (ref.actual u i)).mp hk⟩
    | inr a =>
      have less : atRest N u a (s (.inr a)) < atRest N u a (N.actual u (.inr a)) := hk
      rw [show atRest N u a (N.actual u (.inr a)) = 0 from ite_eq_left rfl] at less
      exact absurd less (Nat.not_lt_zero _)
  have obey : ∀ k, (∀ i, Sum.inl i ≠ k) → Obeys N u s k := by
    intro k fresh
    refine Classical.byContradiction fun q => ?_
    obtain ⟨i, hi, _⟩ := old k (bad (Ne.symm (fresh x)) q).1
    exact fresh i hi.symm
  let P : Model U ι V := N.project (W := Sum.elim V V') Sum.inl
  have proj : Refines (Sum.inl (α := ι)) N P := N.refines_project inl_inj
  refine ⟨P, fun i => s (.inl i), fun a d => funext fun i =>
    (proj a d _ (push_lifts (W := Sum.elim V V') inl_inj d) i).symm.trans
      (ref a d _ (push_lifts (W := Sum.elim V V') inl_inj d) i),
    fun q => h.network.differs ((on _ (.inl h.network.arrives)).symm.trans
      (q.trans (ref.actual u y).symm)), fun i ne wrong => ?_⟩
  obtain ⟨hi, j, lt, diff, hj⟩ := bad (k := .inl i) (fun q => ne (Sum.inl.inj q))
    fun eq => wrong (Eq.trans eq (proj.eqn_of_obeys inl_inj u obey i))
  obtain ⟨l, rfl, hl⟩ := old j hj
  obtain ⟨k, eq, hk⟩ := old _ hi
  have : i = k := Sum.inl.inj eq
  subst k
  exact ⟨hk, l, lt, fun q => diff (q.trans (ref.actual u l).symm), hl⟩

end WhichStep.Structural
