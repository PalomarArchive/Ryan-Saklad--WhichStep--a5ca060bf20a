module

public import WhichStep.Joint.PassGridBitsBase
public import WhichStep.Joint.PassGridCostsStatement

/-! # Exact rational costs for both grid programs -/

@[expose] public section

namespace WhichStep.Joint

open PassGrid (Grid)

private theorem geometricDistance_fraction (p : ℕ) {q : ℕ} (hq : 0 < q) {m k : ℕ} (hk : k ≤ m) :
    geometricDistanceNumerator p q m k ≤ (p + 3 * q) ^ m ∧
    (1 + (p : ℝ) / q / 3)⁻¹ ^ k =
      (geometricDistanceNumerator p q m k : ℝ) / ↑((p + 3 * q) ^ m : ℕ) := by
  let a := p + 3 * q
  have ha : (0 : ℝ) < a := by dsimp [a]; positivity
  have pow : a ^ m = a ^ k * a ^ (m - k) := by rw [← pow_add, Nat.add_sub_of_le hk]
  constructor
  · exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_left _ p) k)).trans_eq pow.symm
  · have ratio : (1 + (p : ℝ) / q / 3)⁻¹ = ((3 * q : ℕ) : ℝ) / a := by
      have eq : 1 + (p : ℝ) / q / 3 = (a : ℝ) / ↑(3 * q : ℕ) := by
        unfold a
        push_cast
        field_simp
        ring
      rw [eq, inv_div]
    change _ = (((3 * q) ^ k * a ^ (m - k) : ℕ) : ℝ) / ↑(a ^ m : ℕ)
    rw [ratio, pow]
    simp only [Nat.cast_mul, Nat.cast_pow, div_pow]
    exact (mul_div_mul_right _ _ (show (a : ℝ) ^ (m - k) ≠ 0 by positivity)).symm

/-- Each boundary has an explicit numerator over the common denominator. -/
theorem geometricEdge_fraction (p : ℕ) {q : ℕ} (hq : 0 < q) (m k : ℕ) :
    geometricEdgeNumerator p q m k ≤ (p + 3 * q) ^ m ∧
    GeometricGrid.edge (1 + (p : ℝ) / q / 3) m k =
      (geometricEdgeNumerator p q m k : ℝ) / ↑((p + 3 * q) ^ m : ℕ) := by
  have one := div_self (show (↑((p + 3 * q) ^ m : ℕ) : ℝ) ≠ 0 by positivity)
  unfold geometricEdgeNumerator GeometricGrid.edge
  split_ifs with hk
  · obtain ⟨le, eq⟩ := geometricDistance_fraction p hq hk
    exact ⟨Nat.sub_le _ _, by rw [eq, Nat.cast_sub le, sub_div, one]⟩
  · exact ⟨le_rfl, one.symm⟩

/-- Heights share the denominator of the column boundaries. -/
theorem geometricLevel_fraction (p : ℕ) {q : ℕ} (hq : 0 < q) (m k : ℕ) :
    geometricLevelNumerator p q m k ≤ (p + 3 * q) ^ m ∧
    GeometricGrid.level (1 + (p : ℝ) / q / 3) m k =
      (geometricLevelNumerator p q m k : ℝ) / ↑((p + 3 * q) ^ m : ℕ) := by
  unfold geometricLevelNumerator GeometricGrid.level
  split_ifs with zero
  · simp
  · exact geometricDistance_fraction p hq (by omega)

private theorem edgeNumerator_mono (p q m : ℕ) : Monotone (geometricEdgeNumerator p q m) := by
  refine monotone_nat_of_le_succ fun k => ?_
  unfold geometricEdgeNumerator
  split_ifs with hk hk'
  · apply Nat.sub_le_sub_left
    unfold geometricDistanceNumerator
    rw [show m - k = m - (k + 1) + 1 by omega, pow_succ, pow_succ, mul_assoc, mul_comm
      (3 * q) ((p + 3 * q) ^ (m - (k + 1)))]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
  · exact Nat.sub_le _ _
  · omega
  · exact le_rfl

theorem passGridCosts : PassGridCosts := by
  constructor
  · intro m e
    refine ⟨?_, by simp [PassGrid.area, gridAreaNumerator]⟩
    exact (Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      show (e.val j).val ≤ m from Nat.le_of_lt_succ (e.val j).isLt).trans_eq (by simp [sq])
  intro p q hq m e
  let a := p + 3 * q
  let f := geometricEdgeNumerator p q m
  have mon : Monotone f := edgeNumerator_mono p q m
  have sum : (∑ j : Fin (m + 1), (f (j.val + 1) - f j.val)) = a ^ m := by
    rw [Fin.sum_univ_eq_sum_range (fun k => f (k + 1) - f k), Finset.sum_range_tsub mon]
    simp [f, geometricEdgeNumerator, geometricDistanceNumerator, a]
  rw [two_mul, pow_add]
  constructor
  · calc
      geometricAreaNumerator p q e ≤ ∑ j : Fin (m + 1), (f (j.val + 1) - f j.val) * a ^ m :=
        Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _
          (geometricLevel_fraction p hq m (e.val j).val).1
      _ = a ^ m * a ^ m := by rw [← Finset.sum_mul, sum]
  · rw [GeometricGrid.area, geometricAreaNumerator, Nat.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [(geometricEdge_fraction p hq m (j.val + 1)).2, (geometricEdge_fraction p hq m j.val).2,
      (geometricLevel_fraction p hq m (e.val j).val).2, ← sub_div, div_mul_div_comm,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (mon (Nat.le_succ _))]

/-- The two numbers in a uniform grid cost each occupy at most twice the number of
bits in its resolution. -/
theorem gridArea_size {m : ℕ} (e : Grid m) :
    (gridAreaNumerator e).size ≤ (m ^ 2).size ∧ (m ^ 2).size ≤ 2 * m.size := by
  refine ⟨Nat.size_le_size (passGridCosts.1 e).1, ?_⟩
  rw [sq, two_mul]
  exact grid_size_mul_le _ _

end WhichStep.Joint
