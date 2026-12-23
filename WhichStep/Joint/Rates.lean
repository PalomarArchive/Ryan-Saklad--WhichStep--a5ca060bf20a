module

public import WhichStep.Joint.Lists
public import WhichStep.Joint.RateStatement

/-! # Exact events and posterior probabilities of properties of the blamed list -/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {V : Type} {T : ℕ} {g : List V → Bool} {i : Fin T}
    {ν : Type} {W : ν → Type}

/-- A modified singleton witness forces blame under every definition,
whether one counts singleton causes or membership in any cause. -/
theorem compulsory {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (v : Version) (member : Bool) {u : List V → V} (p : Pass g {i} u) :
    StepVerdict N i v member u := by
  have yes := ((fixed_true v g {i} u).mpr ⟨Finset.card_singleton _, p⟩ _ _ N ref).mpr rfl
  rw [old_single.mpr (group_singleton i)] at yes
  cases member with
  | false => exact yes
  | true => exact ⟨_, yes, rfl⟩

/-- Every model has a unique list of members. -/
theorem members_list (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W))
    (v : Version) (u : List V → V) : BlamedList N (members N v u) v u := by
  intro i
  simp [members]

/-- Choose any feasible list at each table. A single refinement obtains
the choices for all three definitions, with each member a singleton cause. -/
theorem list_event [Nontrivial V] (g : List V → Bool)
    (Q : (List V → V) → Finset (Fin T) → Prop) (R : (List V → V) → Prop)
    (ok : ∀ u, ∃ S : Finset (Fin T), ¬ Pass g Sᶜ u ∧ (Q u S ↔ R u)) :
    ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      (∀ v, (fun u => Q u (members N v u)) = R) ∧
      ∀ u (v : Version), AllLists N (members N v u) u := by
  classical
  choose S feasible verdict using ok
  obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g S
  have all (u) := (lists u).mpr (feasible u)
  have eq (v u) : members N v u = S u := by
    ext i
    exact ((members_list N v u) i).symm.trans ((all u v).1 i)
  refine ⟨ν, W, N, ref, ?_, ?_⟩
  · intro v
    funext u
    rw [eq]
    exact propext (verdict u)
  · intro u v
    rw [eq]
    exact all u

/-- A posterior spectrum for every predicate of the entire list. -/
theorem list_rates : ListRates := by
  intro V _ _ T g s Q Ω _ μ _ K f _ v p
  constructor
  · rintro ⟨ν, W, N, ref, mass⟩
    refine ⟨fun u => Q u (members N v u), fun u => ?_, mass⟩
    exact ⟨members N v u, list_excludes ref (members_list N v u), Iff.rfl⟩
  · rintro ⟨R, ok, mass⟩
    obtain ⟨ν, W, N, ref, eq, _⟩ := list_event g Q R ok
    exact ⟨ν, W, N, ref, by rwa [eq]⟩

/-- All or none of the designated steps can be named together on any
event containing their compulsory tables. Every other step is always a
singleton cause, under every version. -/
theorem group_event [Nontrivial V] {D : Finset (Fin T)} (R : (List V → V) → Prop)
    (incl : ∀ u, Pass g D u → R u) :
    ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ u (v : Version) (j : Fin T) (member : Bool),
        StepVerdict N j v member u ↔ R u ∨ j ∉ D := by
  classical
  let S (u : List V → V) := (if R u then ∅ else D)ᶜ
  have hit (u) : ¬ Pass g (S u)ᶜ u := by
    by_cases h : R u
    · simp only [S, h, ite_true, compl_compl, Pass]
      have empty : group (∅ : Finset (Fin T)) = fun _ => False := by
        funext x
        cases x <;> simp [group]
      rw [empty]
      exact passes_empty _ _ _ rfl
    · simp only [S, h, ite_false, compl_compl]
      exact fun p => h (incl u p)
  obtain ⟨ν, W, N, ref, lists⟩ := list_refinement g S
  refine ⟨ν, W, N, ref, fun u v j member => ?_⟩
  have all := (lists u).mpr (hit u) v
  have enter : j ∈ S u ↔ R u ∨ j ∉ D := by
    by_cases h : R u <;> simp [S, h]
  cases member with
  | true => exact (all.1 j).trans enter
  | false =>
    exact ⟨fun h => enter.mp ((all.1 j).mp ⟨fun k => k = .inl (some j), h, rfl⟩),
      fun h => all.2 j (enter.mpr h)⟩

/-- Counting participants in any cause, at least one group member is
unavoidable exactly when the group passes. -/
theorem group_rates : GroupRates := by
  intro V _ _ T g s D ne Ω _ μ _ K f _ v p
  constructor
  · rintro ⟨ν, W, N, ref, mass⟩
    refine ⟨fun u => ∃ i ∈ D, i ∈ members N v u, fun u pass => ?_, mass⟩
    exact (meets_iff (A := fun C => Pass g C u) pass_mono _).mpr
      (list_excludes ref (members_list N v u)) D pass
  · rintro ⟨R, incl, mass⟩
    obtain ⟨ν, W, N, ref, ev⟩ := group_event R incl
    have eq : (fun u => ∃ i ∈ D, i ∈ members N v u) = R := by
      funext u
      apply propext
      constructor
      · rintro ⟨j, hj, mem⟩
        exact ((ev u v j true).mp ((members_list N v u j).mpr mem)).resolve_right (not_not.mpr hj)
      · intro h
        obtain ⟨j, hj⟩ := ne
        exact ⟨j, hj, (members_list N v u j).mp ((ev u v j true).mpr (.inl h))⟩
    exact ⟨ν, W, N, ref, by rwa [eq]⟩

/-- If an event contains the compulsory tables, one refinement makes it the
exact event of blaming the step under both conventions and all three tests.
Every other step is blamed as a singleton throughout. -/
theorem step_event [Nontrivial V] (R : (List V → V) → Prop)
    (incl : ∀ u, Pass g {i} u → R u) :
    ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      (∀ v member, StepVerdict N i v member = R) ∧
      ∀ u (v : Version) (j : Fin T), j ≠ i →
        v.Cause N u (fun k => k = .inl (some j)) (.inl none) := by
  obtain ⟨ν, W, N, ref, ev⟩ := group_event R incl
  refine ⟨ν, W, N, ref, ?_, ?_⟩
  · intro v member
    funext u
    exact propext (by simpa using ev u v i member)
  · intro u v j ne
    exact (ev u v j false).mpr (.inr (by simpa using ne))

/-- The spectrum is exactly the set of posterior masses of events containing
the compulsory tables. The same refinement works for all samplers at once
when the desired event is fixed. -/
theorem step_rates : StepRates := by
  intro V _ _ T g s i Ω _ μ _ K f _ v member p
  constructor
  · rintro ⟨ν, W, N, ref, mass⟩
    exact ⟨StepVerdict N i v member, fun _ => compulsory ref v member, mass⟩
  · rintro ⟨R, incl, mass⟩
    obtain ⟨ν, W, N, ref, eq, _⟩ := step_event R incl
    exact ⟨ν, W, N, ref, by rwa [eq]⟩

end WhichStep.Joint
