module

public import WhichStep.Parents.ParentStages

/-! # Finitely many seeds suffice

`Recovers` asks for a random seed with finitely many values. A procedure could draw its tree from
any probability space, for example by tossing coins forever. If there are finitely many answers,
this gives nothing new. A tree matters only through the function that sends a full table of answers
to the returned set. There are finitely many such functions. So one tree for each of them, drawn
with the probability of this function, has the same error on every population.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset MeasureTheory Basic.Decision Basic.Probability Basic.Sampling Basic.Sequence

universe u v

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v}

/-- **A random tree from any probability space can be replaced by one with finitely many seeds.**
The hypothesis `meas` says that the returned set is a random variable for each table of answers. -/
theorem recovers_of_random_tree [Finite Y] {r n T : ℕ} {γ δ : ℝ} {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (tree : Ω → QueryTree (UnitQuery (Fin n) I) Y (Finset I))
    (meas : ∀ answers, MeasurableFibres fun ω => (tree ω).run answers)
    (cost : ∀ ω answers, (tree ω).depth answers ≤ T)
    (err : ∀ {U : Type} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I},
      IsProbVec w → ParentSignal F w S γ → #S ≤ r → ∫ ω, treeError (tree ω) F w S ∂P ≤ δ) :
    Recovers I Y r γ δ T := by
  classical
  have := Fintype.ofFinite Y
  let B := (UnitQuery (Fin n) I → Y) → Finset I
  let β : Ω → B := fun ω answers => (tree ω).run answers
  have fib : MeasurableFibres β := fun b => by
    have : {ω | β ω = b} = ⋂ answers, {ω | (tree ω).run answers = b answers} := by
      ext ω
      rw [Set.mem_iInter]
      exact funext_iff
    rw [this]
    exact MeasurableSet.iInter fun answers => meas answers _
  have seed : IsProbVec fun b : B => P.real {ω | β ω = b} :=
    IsCalibrated.isProbVec fib fun _ => rfl
  obtain ⟨ω₀⟩ : Nonempty Ω := nonempty_of_isProbabilityMeasure P
  let pick (b : B) : Ω := if h : ∃ ω, β ω = b then h.choose else ω₀
  refine Recovers.of_fintype seed (fun b => tree (pick b)) (fun b answers => cost _ _)
    fun {U} _ F w S law signal hS => ?_
  let g (b : B) : ℝ := ∑ z : Fin n → U, tensor (fun _ => w) z *
    if b (unitAnswers F z) = S then 0 else 1
  have value (ω : Ω) : treeError (tree ω) F w S = g (β ω) := treeError_eq_sum _
  refine (le_of_eq ?_).trans (err law signal hS)
  simp_rw [value]
  rw [integral_comp_eq_sum_fibres fib g]
  refine sum_congr rfl fun b _ => ?_
  by_cases h : ∃ ω, β ω = b
  · have : β (pick b) = b := by
      simp only [pick, dite_eq_left h]
      exact h.choose_spec
    rw [this]
  · have : {ω | β ω = b} = ∅ := Set.eq_empty_of_forall_notMem fun ω hω => h ⟨ω, hω⟩
    simp [this]

end WhichStep.Parents
