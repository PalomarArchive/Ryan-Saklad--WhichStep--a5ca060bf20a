module

public import WhichStep.Replay.RescueStateGridCount
public import WhichStep.Replay.RescueStateTransitions
public import WhichStep.Replay.StateElimination

/-! # From integer token counts to one bounded grid test -/

@[expose] public section

namespace WhichStep.Replay.StateAgent

open Basic.Probability (IsProbVec pushMass)
open Basic.Feasibility (LinearProgram)
open Counted

variable {V X : Type} [Fintype V] [Fintype X] [DecidableEq X] {N D r : ℕ}
  {A : StateAgent V X} {M : X → V → ℕ}

omit [Fintype X] in
private theorem sum_scaled (hM : ∀ x b, (D : ℝ) * A.law r x b = M x b) (x y : X) :
    (D : ℝ) * A.transitions.law r x y = transitionSum M (A.next r) x y := by
  simp [transitions, pushMass, Finset.mul_sum, mul_ite, hM, transitionSum]

/-- The integer coefficients and right sides are a common positive multiple
of the real system (for positive D), with both signs of every equality. -/
theorem transition_presentation (hM : ∀ x b, (D : ℝ) * A.law r x b = M x b)
    (i' i : GridTable X N) :
    StateElimination.Presents (A.transitions.gridProgram N r i' i) D
      (Matrix.of (transitionCoeff D i')) (transitionRhs D M (A.next r) i) := by
  constructor
  · rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,s⟩ | φ) ψ
    · simp [LinearProgram.inequalityRows, gridProgram, transitionCoeff, mul_ite]
    · change (D : ℝ) * -(if ψ x = y then 1 else 0) =
        ((if ψ x = y then -(D : ℤ) else 0 : ℤ) : ℝ)
      split <;> simp
    · change (D : ℝ) * ((if s then 2 else -2) * (i' (ψ x) (ψ y) : ℝ)) =
        (transitionCoeff D i' (.inr (.inr (.inl (x,y,s)))) ψ : ℝ)
      cases s <;> simp [transitionCoeff]
    · change (D : ℝ) * -((1 : Matrix (X → X) (X → X) ℝ) φ ψ) =
        ((if φ = ψ then -(D : ℤ) else 0 : ℤ) : ℝ)
      rw [Matrix.one_apply]
      split <;> simp
  · rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,s⟩ | φ)
    · exact sum_scaled hM x y
    · simp [LinearProgram.inequalityRhs, gridProgram, transitionRhs, sum_scaled hM]
    · cases s <;> simp [LinearProgram.inequalityRhs, gridProgram, transitionRhs]
    · simp [LinearProgram.inequalityRhs, transitionRhs]

private theorem scaled_bound {a : ℤ} (ha : |a| ≤ 2 * (N : ℤ) + 1) :
    |(D : ℤ) * a| ≤ ((D * (2 * N + 1) : ℕ) : ℤ) := by
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg D)]
  push_cast
  exact mul_le_mul_of_nonneg_left ha (Int.natCast_nonneg D)

private theorem sum_le_denominator (hA : ∀ x, IsProbVec (A.law r x))
    (hM : ∀ x b, (D : ℝ) * A.law r x b = M x b) (x y : X) :
    transitionSum M (A.next r) x y ≤ D := by
  have h := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) D)
    ((transitions_valid hA x).le_one y)
  rw [sum_scaled hM] at h
  exact_mod_cast h

private theorem entry_bounds (hA : ∀ x, IsProbVec (A.law r x))
    (hM : ∀ x b, (D : ℝ) * A.law r x b = M x b) (i' i : GridTable X N) :
    (∀ e ψ, |transitionCoeff D i' e ψ| ≤ ((D * (2 * N + 1) : ℕ) : ℤ)) ∧
    ∀ e, |transitionRhs D M (A.next r) i e| ≤ ((D * (2 * N + 1) : ℕ) : ℤ) := by
  have d : D ≤ D * (2 * N + 1) := Nat.le_mul_of_pos_right _ (by omega)
  constructor
  · rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,s⟩ | φ) ψ
    · simp only [transitionCoeff]; split <;> rw [abs_le] <;> omega
    · simp only [transitionCoeff]; split <;> rw [abs_le] <;> omega
    · apply scaled_bound
      have := (i' (ψ x) (ψ y)).isLt
      rw [abs_le]
      split <;> constructor <;> omega
    · simp only [transitionCoeff]; split <;> rw [abs_le] <;> omega
  · rintro (⟨x,y⟩ | ⟨x,y⟩ | ⟨x,y,s⟩ | φ)
    · have := sum_le_denominator hA hM x y
      rw [transitionRhs,abs_le]; omega
    · have := sum_le_denominator hA hM x y
      rw [transitionRhs,abs_le]; omega
    · apply scaled_bound
      have := (i x y).isLt
      rw [abs_le]
      split <;> constructor <;> omega
    · simp [transitionRhs]

private theorem input_bits (D N : ℕ) :
    (D * (2 * N + 1)).size ≤ D.size + N.size + 1 := by
  rw [Nat.size_le,pow_succ,pow_add,mul_assoc]
  exact Nat.mul_lt_mul_of_le_of_lt (Nat.lt_size_self D).le
    (by have := Nat.lt_size_self N; omega) (by positivity)

private theorem max_size_le {a b c : ℕ} (ha : a.size ≤ c) (hb : b.size ≤ c) :
    (max a b).size ≤ c := by
  rcases le_total a b with e | e
  · rwa [max_eq_right e]
  · rwa [max_eq_left e]

private theorem card_rows (X : Type) [Fintype X] [DecidableEq X] :
    Fintype.card (TransitionRow X) = 4 * Fintype.card X ^ 2 +
      Fintype.card X ^ Fintype.card X := by
  simp [TransitionRow]
  ring

/-- Integer elimination on the successor maps replaces the token-level LP in
each grid test. Only the preparation of right sides scans the vocabulary. -/
theorem transitionTest : TransitionTest := by
  intro V X _ _ _ _ A r D M N hD hN hA hM i' i
  let C := D * (2 * N + 1)
  let a := Matrix.of (transitionCoeff D i')
  let b := transitionRhs D M (A.next r) i
  let P := A.transitions.gridProgram N r i' i
  have rep : StateElimination.Presents P D a b := transition_presentation hM i' i
  obtain ⟨ha,hb⟩ := entry_bounds hA hM i' i
  have correct := StateElimination.solvable_iff hD rep
  have steps := StateElimination.solve_steps a b
  have bits := StateElimination.solve_size a b (C := (C : ℤ)) ha hb
  let k := Fintype.card X
  let q := Fintype.card V
  let d := k ^ k
  let rows := 4 * k ^ 2 + d
  have nr : Fintype.card (TransitionRow X) = rows := card_rows X
  have nd : Fintype.card (X → X) = d := Fintype.card_fun
  rw [nr,nd] at steps
  rw [nd, Int.toNat_natCast] at bits
  let prepA := table fun e => table fun ψ =>
    (⟨a e ψ, 3 * k + 8, max (2 * N + 1) (a e ψ).natAbs⟩ : Counted ℤ)
  let prepB := table fun e =>
    (⟨b e, 4 * q + 8, max q (max D (max (2 * N + 1) (b e).natAbs))⟩ : Counted ℤ)
  refine ⟨correct.symm.trans (gridProgram_transitions hA hN i' i).symm,?_,?_⟩
  · change prepA.steps + (prepB.steps + (StateElimination.solve a b).steps) ≤ _
    have aSteps : prepA.steps = rows * (d * (3 * k + 8 + 1) + 1) := by
      simp only [prepA,table_steps,Finset.sum_const,Finset.card_univ,smul_eq_mul,nr,nd]
    have bSteps : prepB.steps = rows * (4 * q + 8 + 1) := by
      simp only [prepB,table_steps,Finset.sum_const,Finset.card_univ,smul_eq_mul,nr]
    rw [aSteps,bSteps]
    exact Nat.add_le_add_left (Nat.add_le_add_left steps _) _
  · change (max prepA.largest (max prepB.largest (StateElimination.solve a b).largest)).size ≤ _
    let cap := max rows (max q C)
    have dc : D ≤ C := Nat.le_mul_of_pos_right _ (by omega)
    have nc : 2 * N + 1 ≤ C := Nat.le_mul_of_pos_left _ hD
    have rc : rows ≤ cap := le_max_left _ _
    have qc : q ≤ cap := le_trans (le_max_left _ _) (le_max_right _ _)
    have cc : C ≤ cap := le_trans (le_max_right _ _) (le_max_right _ _)
    have aa : prepA.largest ≤ cap := by
      refine table_largest_le (nr.le.trans rc) fun e =>
        table_largest_le (nd.le.trans ((Nat.le_add_left _ _).trans rc)) fun ψ =>
          max_le (nc.trans cc) (le_trans ?_ cc)
      change (transitionCoeff D i' e ψ).natAbs ≤ C
      rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
      exact ha e ψ
    have bb : prepB.largest ≤ cap := by
      refine table_largest_le (nr.le.trans rc) fun e =>
        max_le qc (max_le (dc.trans cc) (max_le (nc.trans cc) (le_trans ?_ cc)))
      change (transitionRhs D M (A.next r) i e).natAbs ≤ C
      rw [← Nat.cast_le (α := ℤ),Int.natCast_natAbs]
      exact hb e
    have cb : C.size + 1 ≤ D.size + N.size + 2 := Nat.succ_le_succ (input_bits D N)
    have capBits : cap.size ≤ transitionBits k q N D := by
      refine max_size_le (le_max_left _ _) (max_size_le ?_ ?_)
      · exact le_trans (le_max_left _ _) (le_max_right _ _)
      · have l : C.size ≤ (D.size + N.size + 2) * 2 ^ d :=
          le_trans (Nat.le_of_succ_le cb) (Nat.le_mul_of_pos_right _ (by positivity))
        exact l.trans ((le_max_right _ _).trans (le_max_right _ _))
    refine max_size_le ((Nat.size_le_size aa).trans capBits)
      (max_size_le ((Nat.size_le_size bb).trans capBits) ?_)
    exact (bits.trans (Nat.mul_le_mul_right _ cb)).trans
      ((le_max_right _ _).trans (le_max_right _ _))

/-- The integer grid algorithm approximates both ends of the range over state
samplers with the stated arithmetic and bit bounds, using successor-state
elimination in every test. -/
theorem rescueGridCount : RescueGridCount := rescueGridCount_of_test transitionTest

end WhichStep.Replay.StateAgent
