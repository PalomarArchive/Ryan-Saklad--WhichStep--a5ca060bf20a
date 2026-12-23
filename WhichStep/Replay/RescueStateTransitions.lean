module

public import WhichStep.Replay.RescueFewStatesGrid
public import WhichStep.Replay.RescueStateTransitionsStatement

/-! # Compressing the grid tests to simultaneous responses in states

Conditionally on the complete map of successor states, draw each state's token
from its law given that successor. Positive-probability maps never ask for a
conditioning event of zero mass. This gives a right inverse to projection on
the sets of permissible laws at each step.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsProbVec IsRowStochastic IsCoupling pushMass pushMass_comp
  pushMass_integral isProbVec_pushMass le_pushMass_apply mixRows isProbVec_mixRows pushMass_mixRows
  tensor isProbVec_tensor pushMass_eval_tensor_of_normalized)

universe u v

namespace StateAgent

variable {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
  {A : StateAgent V X} {r : ℕ}

omit [DecidableEq V] in
theorem transitions_valid (hA : ∀ x, IsProbVec (A.law r x)) (x : X) :
    IsProbVec (A.transitions.law r x) :=
  isProbVec_pushMass (A.next r x) (hA x)

/-- Every joint law of successor states with the prescribed marginals is induced
by a joint law of tokens with the original prescribed marginals. -/
theorem successorMap_lift (hA : ∀ x, IsProbVec (A.law r x))
    {p : (X → X) → ℝ} (hp : p ∈ A.transitions.answerLaws r) :
    ∃ π ∈ A.answerLaws r, pushMass (A.successorMap r) π = p := by
  let _ : Nonempty V := (hA A.start).nonempty
  let J (x y : X) (b : V) := if A.next r x b = y then A.law r x b else 0
  have coupled (x : X) : IsCoupling (A.transitions.law r x) (A.law r x) (J x) := by
    refine ⟨fun y b => ?_, fun y => rfl, fun b => ?_⟩
    · unfold J
      split <;> simp [(hA x).nonneg]
    · simp [J]
  choose K valid joint marginal using fun x =>
    (coupled x).exists_isRowStochastic_jointMass
  let R (ψ : X → X) := tensor (fun x => K x (ψ x))
  have vr : IsRowStochastic R := fun ψ => isProbVec_tensor fun x => valid x (ψ x)
  have marg (x : X) (ψ : X → X) : pushMass (fun φ => φ x) (R ψ) = K x (ψ x) :=
    pushMass_eval_tensor_of_normalized (fun y => K y (ψ y)) x
      (fun y _ => (valid y (ψ y)).sum_eq_one)
  have supports (ψ : X → X) (hψ : p ψ ≠ 0) (φ : X → V) (hφ : R ψ φ ≠ 0) :
      A.successorMap r φ = ψ := by
    funext x
    have pos : 0 < A.transitions.law r x (ψ x) := by
      rw [← hp.2 x]
      exact ((hp.1.nonneg ψ).lt_of_ne hψ.symm).trans_le
        (le_pushMass_apply hp.1.nonneg (fun f => f x) ψ)
    have pos' : 0 < K x (ψ x) (φ x) := by
      rw [← marg]
      exact (((vr ψ).nonneg φ).lt_of_ne hφ.symm).trans_le
        (le_pushMass_apply (vr ψ).nonneg (fun f => f x) φ)
    have positive : 0 < J x (ψ x) (φ x) := by
      rw [joint x]
      exact mul_pos pos pos'
    by_contra ne
    change A.next r x (φ x) ≠ ψ x at ne
    simp [J,ne] at positive
  refine ⟨mixRows p R, ⟨isProbVec_mixRows vr hp.1,fun x => ?_⟩,?_⟩
  · rw [pushMass_mixRows]
    funext b
    simp only [marg, mixRows]
    have e := pushMass_integral (fun ψ : X → X => ψ x) p (fun y => K x y b)
    rw [hp.2 x] at e
    exact e.symm.trans (congrFun (marginal x).symm b)
  · rw [pushMass_mixRows]
    funext ψ
    unfold mixRows
    rw [Finset.sum_eq_single ψ]
    · by_cases h : p ψ = 0
      · simp [h]
      have e : pushMass (A.successorMap r) (R ψ) ψ = 1 := by
        rw [← (vr ψ).sum_eq_one]
        refine Finset.sum_congr rfl fun φ _ => ?_
        by_cases hz : R ψ φ = 0
        · simp [hz]
        · simp [supports ψ h φ hz]
      simp [e]
    · intro ψ' _ ne
      by_cases h : p ψ' = 0
      · simp [h]
      apply mul_eq_zero_of_right
      apply Finset.sum_eq_zero
      intro φ _
      by_cases hz : R ψ' φ = 0
      · simp [hz]
      · simp [supports ψ' h φ hz,ne]
    · simp

theorem successorMap_image (hA : ∀ x, IsProbVec (A.law r x)) :
    pushMass (A.successorMap r) '' A.answerLaws r = A.transitions.answerLaws r := by
  ext p
  refine ⟨?_, successorMap_lift hA⟩
  rintro ⟨π,hπ,rfl⟩
  refine ⟨isProbVec_pushMass _ hπ.1, fun x => ?_⟩
  rw [pushMass_comp]
  exact (pushMass_comp (fun φ : X → V => φ x) (A.next r x) π).symm.trans
    (congrArg (pushMass (A.next r x)) (hπ.2 x))

omit [DecidableEq V] in
theorem stepBack_transitions (π : (X → V) → ℝ) (w : X → X → ℝ) :
    A.transitions.stepBack r (pushMass (A.successorMap r) π) w = A.stepBack r π w := by
  funext x y
  exact pushMass_integral (A.successorMap r) π (fun ψ => w (ψ x) (ψ y))

theorem rescueTables_transitions (hA : ∀ t x, IsProbVec (A.law t x)) (n r : ℕ) :
    A.rescueTables n r = A.transitions.rescueTables n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [rescueTables, rescueTables, ih, ← successorMap_image (hA r)]
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_image, exists_exists_and_eq_and,
      stepBack_transitions]

theorem gridProgram_transitions (hA : ∀ x, IsProbVec (A.law r x)) {N : ℕ} (hN : 0 < N)
    (i' i : GridTable X N) :
    (A.gridProgram N r i' i).IsSolvable ↔ (A.transitions.gridProgram N r i' i).IsSolvable := by
  rw [gridProgram_isSolvable_iff (hA A.start) hN,
    gridProgram_isSolvable_iff (transitions_valid hA A.start) hN,
    ← successorMap_image hA]
  simp only [Set.mem_image, exists_exists_and_eq_and, stepBack_transitions]

theorem gridTables_transitions (hA : ∀ t x, IsProbVec (A.law t x)) {N : ℕ} (hN : 0 < N)
    (n r : ℕ) : A.gridTables N n r = A.transitions.gridTables N n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    classical
    ext i
    simp only [gridTables,Finset.mem_filter,ih,gridProgram_transitions (hA r) hN]

end StateAgent

/-- Projection on successor states preserves the exact recursion and the full grid pass. -/
theorem rescueStateTransitions : RescueStateTransitions.{u,v} := by
  intro V X _ _ _ _ A hA
  exact ⟨fun r => StateAgent.successorMap_image (hA r), StateAgent.rescueTables_transitions hA,
    fun {_} hN r => StateAgent.gridProgram_transitions (hA r) hN,
    fun {_} hN => StateAgent.gridTables_transitions hA hN⟩

end WhichStep.Replay
