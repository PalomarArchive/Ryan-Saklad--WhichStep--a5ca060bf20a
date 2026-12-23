module

public import WhichStep.Replay.FewTimeStatement

/-! # The number of rows and columns in the expanded programs -/

@[expose] public section

namespace WhichStep.Replay.FewTime

open Basic.Sequence (TokenKernel)
open Basic.Compatibility (pairCostProgramSize)
open scoped Finset

variable {V : Type} [Fintype V] {K : TokenKernel V}

theorem PairFlow.extend_size (P : PairFlow V) (K : TokenKernel V) :
    (P.extend K).size ≤ P.size * (2 + 2 * Fintype.card V + 2 * Fintype.card V ^ 2) := by
  simp only [PairFlow.size, PairFlow.extend, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_unit, mul_one]
  ring_nf
  omega

/-- The expansion is polynomial in the length of the explicit trees since the
alphabet has at least two tokens and the trees have `n ^ m` leaves each. -/
theorem PairFlow.unroll_size (P : PairFlow V) (K : TokenKernel V) (m : ℕ)
    (n : 2 ≤ Fintype.card V) :
    (P.unroll K m).size ≤ P.size * (Fintype.card V ^ m) ^ 4 := by
  induction m generalizing P with
  | zero => simp [PairFlow.unroll]
  | succ m ih =>
    have step : 2 + 2 * Fintype.card V + 2 * Fintype.card V ^ 2 ≤ Fintype.card V ^ 4 := by
      set n' := Fintype.card V
      obtain ⟨k, eq⟩ := Nat.exists_eq_add_of_le n
      rw [eq]
      ring_nf
      omega
    rw [PairFlow.unroll]
    refine (ih _).trans ((Nat.mul_le_mul_right _ ((P.extend_size K).trans
      (Nat.mul_le_mul_left _ step))).trans_eq ?_)
    rw [pow_succ _ m, mul_pow]
    ring

variable [DecidableEq V] {h h' : List V} {n₁ n₂ : ℕ}

theorem branches_size (first : #{b | 0 < K h b} ≤ n₁)
    (second : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂) :
    #(branches K h) ≤ n₁ * n₂ := by
  unfold branches
  refine Finset.card_biUnion_le.trans ?_
  calc
    _ ≤ ∑ _b ∈ Finset.univ.filter (fun b => 0 < K h b), n₂ :=
      Finset.sum_le_sum fun b hb => Finset.card_image_le.trans
        (second b (Finset.mem_filter.mp hb).2)
    _ ≤ _ := by simpa using Nat.mul_le_mul_right n₂ first

theorem group_size (l : #{b | 0 < K h b} ≤ n₁) (r : #{b | 0 < K h' b} ≤ n₁)
    (l' : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂)
    (r' : ∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂) :
    #(group K h h') ≤ 2 * n₁ * n₂ := by
  rw [group, Finset.card_disjSum, mul_assoc, two_mul]
  exact Nat.add_le_add (branches_size l l') (branches_size r r')

/-- Rows plus columns plus labels, for one explicit program. -/
theorem program_size (l : #{b | 0 < K h b} ≤ n₁) (r : #{b | 0 < K h' b} ≤ n₁)
    (l' : ∀ b, 0 < K h b → #{a | 0 < K (h ++ [b]) a} ≤ n₂)
    (r' : ∀ b, 0 < K h' b → #{a | 0 < K (h' ++ [b]) a} ≤ n₂)
    (P : TwoStepLaws V) (j : ℕ) (n : 2 ≤ Fintype.card V) :
    let B := 2 * n₁ * n₂
    let q := Fintype.card V
    ((initial K h h' P).unroll K j).size ≤
      (1 + B * q + q ^ B + q ^ B + q ^ B * B ^ 2) * (q ^ j) ^ 4 := by
  let B := 2 * n₁ * n₂
  have small := group_size l r l' r'
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨cols, rows, -⟩ := pairCostProgramSize (V := V)
    (together K h h').group 1 B fun _ _ => small
  rw [one_mul] at rows cols
  refine ((initial K h h' P).unroll_size K j n).trans (Nat.mul_le_mul_right _ ?_)
  refine Nat.add_le_add (Nat.add_le_add rows cols) (Nat.mul_le_mul cols ?_)
  change Fintype.card (group K h h' × group K h h') ≤ B ^ 2
  rw [Fintype.card_prod, Fintype.card_coe, sq]
  exact Nat.mul_le_mul small small

end WhichStep.Replay.FewTime
