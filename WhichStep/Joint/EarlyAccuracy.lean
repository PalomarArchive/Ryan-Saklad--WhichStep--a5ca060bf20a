module

public import WhichStep.Joint.EarlyAccuracyStatement

/-! # Checking the approximation parameters -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open PassGrid

private theorem enough {x δ : ℝ} (pos : 0 < δ) :
    x ≤ δ * (⌈x / δ⌉₊ : ℝ) := by
  rw [mul_comm]
  exact (div_le_iff₀ pos).mp (Nat.le_ceil _)

/-- The budgets depend only on the number of sites and the tolerance. -/
theorem accuracy : Accuracy := by
  intro n δ hn pos m M N L Q τ
  have : Nonempty (Grid m) := ⟨⟨fun _ => 0, monotone_const⟩⟩
  have k : 0 < Fintype.card (Grid m) := Fintype.card_pos
  have hm : 0 < m := Nat.ceil_pos.mpr (by positivity : 0 < 2 / δ)
  have hM : 0 < M :=
    Nat.ceil_pos.mpr (by positivity : 0 < (n : ℝ) ^ 2 * Fintype.card (Grid m) / δ ^ 2)
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity : 0 < (n : ℝ) / δ)
  have hL : 0 < L := by
    change 0 < (Fintype.card (Grid m) ^ M * (N + 1) * n) ^ n
    positivity
  have hQ : 0 < Q :=
    Nat.ceil_pos.mpr (by positivity : 0 < ((n : ℝ) + 1) * n * L / δ)
  have hτ : 0 < τ := by
    change 0 < δ / (2 * (n : ℝ) * L)
    positivity
  refine ⟨hm, hM, hN, hQ, hτ, (div_le_iff₀ (by positivity)).mpr (enough pos),
    enough (sq_pos_of_pos pos), enough pos, ?_, ?_⟩
  · change 2 * (n : ℝ) * L * (δ / (2 * n * L)) ≤ δ
    exact (mul_div_cancel₀ δ (by positivity : 2 * (n : ℝ) * L ≠ 0)).le
  · rw [← mul_div_assoc, mul_one]
    exact (div_le_iff₀ (by positivity)).mpr (enough pos)

end WhichStep.Joint.EarlyPass
