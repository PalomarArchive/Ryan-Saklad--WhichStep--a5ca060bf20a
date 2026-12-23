module

public import WhichStep.Joint.PassHallProgramStatement
public import WhichStep.Replay.StateElimination

/-! # Applying integer elimination to the envelope constraints -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Feasibility Replay
open Basic.Probability Matrix

variable {E : Type} [Fintype E] [DecidableEq E]

private theorem hallProgram_feasible (α : ℕ) (cap : Finset E → ℕ) (area : E → ℕ)
    (t : ℕ) (w : E → ℝ) :
    (hallProgram α cap area t ℝ).IsFeasible w ↔ IsProbVec w ∧
      (∀ S : Finset E, (α : ℝ) * ∑ e ∈ S, w e ≤ cap S) ∧ ∑ e, w e * area e ≤ t := by
  let P := hallProgram α cap area t ℝ
  have total (i : Unit) : (P.eqRow *ᵥ w) i = ∑ e, w e := by
    simp [P, hallProgram, mulVec, dotProduct]
  have subset (S : Finset E) : (P.leRow *ᵥ w) (some S) = (α : ℝ) * ∑ e ∈ S, w e := by
    simp [P, hallProgram, mulVec, dotProduct, ite_mul, Finset.mul_sum]
  have cost : (P.leRow *ᵥ w) none = ∑ e, w e * area e := by
    simp [P, hallProgram, mulVec, dotProduct, mul_comm]
  constructor
  · intro h
    exact ⟨⟨h.nonneg, (total ()).symm.trans (congrFun h.eq ())⟩,
      fun S => (subset S).symm.trans_le (h.le (some S)), cost.symm.trans_le (h.le none)⟩
  · rintro ⟨law, h, bound⟩
    refine ⟨law.nonneg, funext fun i => (total i).trans law.sum_eq_one, ?_⟩
    intro i
    cases i with
    | none => exact cost.trans_le bound
    | some S => exact (subset S).trans_le (h S)

theorem hallProgramTest : HallProgramTest := by
  intro E _ _ α cap area t C pos hα hc ha ht
  let P := hallProgram α cap area t ℝ
  let Z := hallProgram α cap area t ℤ
  have eq : StateElimination.Presents P 1 Z.inequalityRows Z.inequalityRhs := by
    constructor
    · rintro (u | u | (_ | S) | e) j
      · change (↑(1 : ℕ) : ℝ) * 1 = ↑(1 : ℤ)
        norm_num
      · change (↑(1 : ℕ) : ℝ) * (-1) = ↑(-1 : ℤ)
        norm_num
      · change (↑(1 : ℕ) : ℝ) * area j = ↑(↑(area j) : ℤ)
        norm_num
      · change (↑(1 : ℕ) : ℝ) * (if j ∈ S then (α : ℝ) else 0) =
          ↑(if j ∈ S then (α : ℤ) else 0)
        split <;> norm_num
      · change (↑(1 : ℕ) : ℝ) * -(1 : Matrix E E ℝ) e j = ↑(-(1 : Matrix E E ℤ) e j)
        by_cases same : e = j <;> simp [Matrix.one_apply, same]
    · rintro (u | u | (_ | S) | e) <;>
        simp [P, Z, LinearProgram.inequalityRhs, hallProgram]
  have rows : ∀ i j, |Z.inequalityRows i j| ≤ (C : ℤ) := by
    rintro (u | u | (_ | S) | e) j
    · change |(1 : ℤ)| ≤ (C : ℤ)
      norm_num; omega
    · change |(-1 : ℤ)| ≤ (C : ℤ)
      norm_num; omega
    · change |(area j : ℤ)| ≤ (C : ℤ)
      simpa using ha j
    · change |if j ∈ S then (α : ℤ) else 0| ≤ (C : ℤ)
      split <;> simp [hα]
    · change |-(1 : Matrix E E ℤ) e j| ≤ (C : ℤ)
      by_cases same : e = j <;> simp [Matrix.one_apply, same]; omega
  have rhs : ∀ i, |Z.inequalityRhs i| ≤ (C : ℤ) := by
    rintro (u | u | (_ | S) | e) <;>
      simp [Z, LinearProgram.inequalityRhs, hallProgram] <;> try omega
    exact hc S
  have count : Fintype.card (Unit ⊕ Unit ⊕ Option (Finset E) ⊕ E) =
      3 + 2 ^ Fintype.card E + Fintype.card E := by
    simp [Fintype.card_finset]
    omega
  refine ⟨(StateElimination.solvable_iff (by decide) eq).symm.trans
    (exists_congr fun w => hallProgram_feasible α cap area t w), ?_, ?_⟩
  · rw [← count]
    exact StateElimination.solve_steps _ _
  · have size := StateElimination.solve_size Z.inequalityRows Z.inequalityRhs rows rhs
    rw [Int.toNat_natCast] at size
    exact size

end WhichStep.Joint
