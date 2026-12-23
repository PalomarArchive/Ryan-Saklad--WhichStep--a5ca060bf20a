module

public import WhichStep.Replay.FewTimeStatement

/-! # Projecting and extending feasible flows -/

@[expose] public section

namespace WhichStep.Replay.FewTime.PairFlow

open Basic.Probability (IsCoupling)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)

variable {V : Type} [Fintype V] (P : PairFlow V) {K : TokenKernel V}

abbrev Next := P.Col ⊕ P.Col × P.Labels × V × V

def parent (x : P.Next → ℝ) (j : P.Col) := x (.inl j)

def children (x : P.Next → ℝ) (j : P.Col) (i : P.Labels) (b b' : V) :=
  x (.inr (j, i, b, b'))

theorem feasible (x : P.Next → ℝ) :
    (P.extend K).rules.IsFeasible x ↔ P.rules.IsFeasible (P.parent x) ∧
      ∀ j i, IsCoupling (fun b => K (P.left j i) b * P.parent x j)
        (fun b => K (P.right j i) b * P.parent x j) (P.children x j i) := by
  classical
  rw [LinearProgram.isFeasible_iff, LinearProgram.isFeasible_iff]
  have base (e : P.Eqn) :
      ∑ k, (P.extend K).rules.eqRow (.inl e) k * x k =
        ∑ j, P.rules.eqRow e j * P.parent x j := by
    simp [extend, Fintype.sum_sum_type, parent]
  have row (j : P.Col) (i : P.Labels) (b : V) :
      ∑ k, (P.extend K).rules.eqRow (.inr (j, i, .inl b)) k * x k = 0 ↔
        ∑ y, P.children x j i b y = K (P.left j i) b * P.parent x j := by
    simp [extend, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_irrel, children, parent, neg_add_eq_zero]
    rw [Finset.sum_comm]
    simp [eq_comm]
  have col (j : P.Col) (i : P.Labels) (b : V) :
      ∑ k, (P.extend K).rules.eqRow (.inr (j, i, .inr b)) k * x k = 0 ↔
        ∑ y, P.children x j i y b = K (P.right j i) b * P.parent x j := by
    simp [extend, Fintype.sum_sum_type, Fintype.sum_prod_type, ite_mul,
      Finset.sum_ite_irrel, children, parent, neg_add_eq_zero]
    exact eq_comm
  constructor
  · rintro ⟨nonneg, eq, -⟩
    exact ⟨⟨fun j => nonneg (.inl j), fun e => (base e).symm.trans (eq (.inl e)),
      fun e => e.elim⟩, fun j i => ⟨fun b b' => nonneg (.inr (j, i, b, b')),
        fun b => (row j i b).mp (eq (.inr (j, i, .inl b))),
        fun b => (col j i b).mp (eq (.inr (j, i, .inr b)))⟩⟩
  · rintro ⟨⟨nonneg, eq, -⟩, joint⟩
    refine ⟨?_, ?_, fun e => e.elim⟩
    · rintro (j|⟨j,i,b,b'⟩)
      · exact nonneg j
      · exact (joint j i).nonneg b b'
    · rintro (e|⟨j,i,b|b⟩)
      · exact (base e).trans (eq e)
      · exact (row j i b).mpr ((joint j i).row b)
      · exact (col j i b).mpr ((joint j i).col b)

variable (K) (c : List V → List V → ℝ)

theorem objective (x : P.Next → ℝ) :
    ∑ k, ((P.extend K).program c).cost k * x k =
      ∑ j, ∑ i, P.weight j i * ∑ b, ∑ b', P.children x j i b b' *
        c (P.left j i ++ [b]) (P.right j i ++ [b']) := by
  simp [program, extend, Fintype.sum_sum_type, Fintype.sum_prod_type, children,
    Finset.mul_sum, mul_comm, mul_left_comm]

end WhichStep.Replay.FewTime.PairFlow
