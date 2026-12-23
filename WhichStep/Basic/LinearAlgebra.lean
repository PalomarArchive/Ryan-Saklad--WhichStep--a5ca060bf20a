module

public import Mathlib.Tactic

/-! # Clearing the denominators of a finite rational vector

The product of the denominators gives a positive common denominator. The numerators
can be taken to be natural numbers when the coordinates are nonnegative.
-/

@[expose] public section

namespace WhichStep.Basic.LinearAlgebra

/-- A finite family of rationals has a positive common denominator. -/
theorem exists_common_denominator {ι : Type*} [Fintype ι] (a : ι → ℚ) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ z : ℤ, (D : ℚ) * a i = (z : ℚ) := by
  classical
  let D := ∏ i, (a i).den
  refine ⟨D, Finset.prod_pos (fun i _ => (a i).pos), fun i => ?_⟩
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun j => (a j).den) (Finset.mem_univ i)
  refine ⟨(a i).num * (m : ℤ), ?_⟩
  rw [show D = (a i).den * m from hm]
  simp only [Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  rw [mul_right_comm, Rat.den_mul_eq_num]

/-- A finite family of nonnegative rationals is a family of naturals over one
positive common denominator. -/
theorem exists_common_denominator_nat {ι : Type*} [Fintype ι] (a : ι → ℚ)
    (ha : ∀ i, 0 ≤ a i) :
    ∃ D : ℕ, 0 < D ∧ ∀ i, ∃ n : ℕ, a i = (n : ℚ) / D := by
  obtain ⟨D, hD, hz⟩ := exists_common_denominator a
  refine ⟨D, hD, fun i => ?_⟩
  obtain ⟨z, hz⟩ := hz i
  have hD' : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
  have hz0 : 0 ≤ z := by
    have : (0 : ℚ) ≤ z := hz ▸ mul_nonneg (Nat.cast_nonneg _) (ha i)
    exact_mod_cast this
  refine ⟨z.toNat, ?_⟩
  rw [eq_div_iff hD', mul_comm, hz]
  exact_mod_cast (Int.toNat_of_nonneg hz0).symm

end WhichStep.Basic.LinearAlgebra
