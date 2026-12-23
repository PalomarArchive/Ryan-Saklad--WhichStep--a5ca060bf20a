module

public import WhichStep.Joint.NessStatement
public import WhichStep.Joint.Refinements

/-! # A list of NESS causes is exactly a closed set with the outcome added

Use the structural sufficiency and transitivity theorems from `WhichStep.Structural.Ness`.
The witness works at once for NESS and all versions of Halpern–Pearl.
-/

@[expose] public section

namespace WhichStep.Joint

open Structural

variable {V : Type} {T : ℕ} {g : List V → Bool} {S : Finset (Fin T)} {u : List V → V}

/-- The variables protected from outside edits are the outcome and the listed steps. -/
def protectedSet (S : Finset (Fin T)) : Option (Fin T) → Prop
  | none => True
  | some i => i ∈ S

/-- The protected set suffices for each of its members, at this table. -/
def ClosedList (g : List V → Bool) (S : Finset (Fin T)) (u : List V → V) : Prop :=
  ∀ y, protectedSet S y → Suffices (model T g) u (protectedSet S) y

/-- Changing only unlisted variables cannot alter the equation of any listed
step at the factual values of the other listed steps. Otherwise some unlisted
step is a NESS cause of this step and hence of the outcome. -/
theorem nessList_closed {ν : Type} {W : ν → Type}
    {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)}
    (ref : Refines (Sum.inl (α := Option (Fin T))) N (model T g))
    (fin : FiniteReasons N u) (h : NessList N S u) : ClosedList g S u := by
  classical
  intro y hy x hx
  let M := model T g
  by_contra bad
  have p : Passes M u (Keeps M u y) (fun i => ¬ protectedSet S i) := by
    refine ⟨fun i => if i = y then none else some (x i), fun i => ?_, fun q => bad ?_⟩
    · by_cases marked : protectedSet S i
      · by_cases eq : i = y
        · exact .inr (.inl (ite_eq_left eq))
        · exact .inr (.inr ((ite_eq_right eq).trans (congrArg some (hx i marked))))
      · exact .inl marked
    · apply (M.eqn_eq_solve u y x).trans
      change M.solve u _ y = M.actual u y at q
      convert q using 2
      funext i
      by_cases eq : i = y <;> simp [eq]
  have pass := passes_persists (W := Sum.elim (Value V) W)
    (e := Sum.inl (α := Option (Fin T))) inl_inj N M ref u y _ p
  obtain ⟨_, ⟨i, hi, rfl⟩, c⟩ := ness_of_passes fin
    (fun ⟨i, hi, eq⟩ => hi (Sum.inl.inj eq ▸ hy)) pass
  cases i with
  | none => exact hi trivial
  | some i =>
    apply hi
    apply (h i).mp
    cases y with
    | none => exact c
    | some j => exact c.trans ((h j).mpr hy)

/-- The largest attainable event for an arbitrary table-dependent NESS list. Only one new variable
per old variable is needed. All listed steps are also the singleton causes
under the three HP versions wherever the list is attainable. -/
theorem adaptive_ness_list_refinement [Nontrivial V] (g : List V → Bool) (S : (List V → V) → Finset (Fin T)) :
    ∃ N : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T))
      (Sum.elim (Value V) (Value V)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      (∀ u, FiniteReasons N u) ∧
      ∀ u, (NessList N (S u) u ↔ ClosedList g (S u) u) ∧
        (ClosedList g (S u) u → AllLists N (S u) u) := by
  classical
  let M := model T g
  let C (u : List V → V) (y i : Option (Fin T)) :=
    M.rank i < M.rank y ∧ (ClosedList g (S u) u → protectedSet (S u) y → protectedSet (S u) i)
  have rules : NessRules M C := by
    constructor
    · intro u y G low p
      have ny : ¬ G y := fun hy => Nat.lt_irrefl _ (low y hy)
      by_contra miss
      obtain ⟨i, hi, _⟩ := Version.member (v := .modified) p ny
      have no : ¬ (ClosedList g (S u) u → protectedSet (S u) y → protectedSet (S u) i) :=
        fun imp => miss ⟨i, hi, low i hi, imp⟩
      obtain ⟨closed, no⟩ := Classical.not_imp.mp no
      obtain ⟨hy, _⟩ := Classical.not_imp.mp no
      obtain ⟨d, budget, changed⟩ := p
      apply changed
      exact keeps_of_suffices closed (fun j hj =>
        (budget j).resolve_left fun hj' => miss ⟨j, hj', low j hj', fun _ _ => hj⟩) y hy
    · rintro u y z ⟨zy, hz⟩ i ⟨iz, hi⟩
      exact ⟨iz.trans zy, fun closed hy => hi closed (hz closed hy)⟩
  obtain ⟨N, ref, reasons, causes⟩ := ness_realized M C (fun _ _ _ h => h.1)
    (fun _ y i _ => ⟨step_alternatives i _, step_alternatives y _⟩) rules
  have fin (u) : FiniteReasons N u := reasons u fun _ =>
    ⟨Finset.univ.toList, fun i _ => by simp⟩
  refine ⟨N, ref, fin, fun u => ⟨⟨nessList_closed ref (fin u), ?_⟩, ?_⟩⟩
  · intro closed i
    refine ((causes u none).1 _).trans (old_inl.trans ?_)
    exact ⟨fun h => h.2 closed trivial, fun hi => ⟨i.isLt, fun _ _ => hi⟩⟩
  · intro closed v
    have single (i : Fin T) (hi : i ∈ S u) :
        v.Cause N u (fun k => k = .inl (some i)) (.inl none) :=
      ((causes u none).2 v _).mpr ⟨some i, ⟨i.isLt, fun _ _ => hi⟩, rfl⟩
    refine ⟨fun i => ⟨?_, fun hi => ⟨_, single i hi, rfl⟩⟩, single⟩
    rintro ⟨G, cause, mem⟩
    obtain ⟨j, hj, rfl⟩ := ((causes u none).2 v G).mp cause
    have eq : some i = j := Sum.inl.inj mem
    subst j
    exact hj.2 closed trivial

/-- The largest attainable event for a given NESS list. Only one new variable
per old variable is needed. All listed steps are also the singleton causes
under the three HP versions wherever the list is attainable. -/
theorem ness_list_refinement [Nontrivial V] (g : List V → Bool) (S : Finset (Fin T)) :
    ∃ N : Model (List V → V) (Option (Fin T) ⊕ Option (Fin T))
      (Sum.elim (Value V) (Value V)),
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      (∀ u, FiniteReasons N u) ∧
      ∀ u, (NessList N S u ↔ ClosedList g S u) ∧
        (ClosedList g S u → AllLists N S u) := by
  exact adaptive_ness_list_refinement g (fun _ => S)

end WhichStep.Joint
