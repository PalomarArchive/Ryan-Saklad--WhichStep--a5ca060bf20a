module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size

/-! # Bit length of a product of two natural numbers -/

@[expose] public section

namespace WhichStep.Joint

/-- A cross product takes at most the sum of the two bit lengths. -/
theorem grid_size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a (Nat.le_of_lt (Nat.lt_size_self b)))
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self a) (Nat.pow_pos (by decide)))

end WhichStep.Joint
