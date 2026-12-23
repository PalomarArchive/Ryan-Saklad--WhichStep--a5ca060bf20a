module

public import WhichStep.Replay.RescueTimeLinearStatement

/-! # A common denominator for the explicit history trees -/

@[expose] public section

namespace WhichStep.Replay

open Basic.Sequence (TokenKernel)

namespace RescueTime

theorem OnGrid.of_dvd {V : Type*} {K : TokenKernel V} {m D E : ℕ} {h : List V}
    (grid : OnGrid K D m h) (dvd : D ∣ E) : OnGrid K E m h := by
  obtain ⟨k, rfl⟩ := dvd
  induction m generalizing h with
  | zero => trivial
  | succ m ih =>
    refine ⟨fun b => ?_, fun b => ih (grid.2 b)⟩
    rw [Nat.cast_mul, ← mul_assoc]
    exact Subring.mul_mem _ (grid.1 b) (natCast_mem _ k)

variable {n : ℕ} (k : List (Fin n) → Fin n → ℚ) (g : List (Fin n) → Bool)

private theorem tree_grid (m : ℕ) (h : List (Fin n)) :
    ∃ D : ℕ, 0 < D ∧ D ≤ 2 ^ HistoryTree.length m (historyTree k g m h) ∧
      OnGrid (fun a b => (k a b : ℝ)) D m h := by
  induction m generalizing h with
  | zero => exact ⟨1, Nat.one_pos, by simp [HistoryTree.length], trivial⟩
  | succ m ih =>
    choose d pos bound grid using fun b => ih (h ++ [b])
    let w (b : Fin n) := (k h b).den * d b
    refine ⟨∏ b, w b, Finset.prod_pos (fun b _ => Nat.mul_pos (k h b).den_pos (pos b)),
      ?_, ?_⟩
    · rw [HistoryTree.length, historyTree, ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod fun b _ => ?_
      dsimp only
      rw [pow_add, pow_add]
      have le := (Nat.lt_size_self (k h b).den).le.trans
        (Nat.le_mul_of_pos_left _ (by positivity : 0 < 2 ^ (k h b).num.toNat.size))
      exact Nat.mul_le_mul le (bound b)
    · have factor (b : Fin n) : w b ∣ ∏ i, w i := Finset.dvd_prod_of_mem w (Finset.mem_univ b)
      refine ⟨fun b => ?_, fun b => (grid b).of_dvd ((dvd_mul_left _ _).trans (factor b))⟩
      obtain ⟨t, ht⟩ := (show (k h b).den ∣ ∏ i, w i from
        (dvd_mul_right _ _).trans (factor b))
      have ne : ((k h b).den : ℝ) ≠ 0 := by exact_mod_cast (k h b).den_ne_zero
      dsimp only
      rw [ht, Nat.cast_mul, ← mul_assoc, Rat.cast_def, div_mul_cancel₀ _ ne]
      exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

/-- The product of all input denominators has at most one more digit than the
length of the two trees. Only probabilities appearing in these trees are needed. -/
theorem input_grid (m : ℕ) (h h' : List (Fin n)) :
    ∃ D : ℕ, 0 < D ∧
      D.size ≤ HistoryTree.length m (historyTree k g m h) +
        HistoryTree.length m (historyTree k g m h') + 1 ∧
      OnGrid (fun a b => (k a b : ℝ)) D m h ∧ OnGrid (fun a b => (k a b : ℝ)) D m h' := by
  obtain ⟨d, hd, le, grid⟩ := tree_grid k g m h
  obtain ⟨e, he, le', grid'⟩ := tree_grid k g m h'
  refine ⟨d * e, Nat.mul_pos hd he, ?_, grid.of_dvd (dvd_mul_right _ _),
    grid'.of_dvd (dvd_mul_left _ _)⟩
  rw [← Nat.size_pow, pow_add]
  exact Nat.size_le_size (Nat.mul_le_mul le le')

end RescueTime

end WhichStep.Replay
