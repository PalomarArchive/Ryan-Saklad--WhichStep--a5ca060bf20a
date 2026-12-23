module

public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A product of factors between zero and one -/

@[expose] public section

namespace WhichStep.Basic.Analysis

open Set Filter
open scoped Topology

/-! ### A union bound for products -/

/-- For factors in `[0, 1]`, `1 - ∏ rᵢ ≤ ∑ (1 - rᵢ)`: the failure probability of a product of
independent successes is at most the sum of the single failure probabilities. -/
theorem one_sub_prod_le_sum_one_sub {I : Type*} (S : Finset I) (r : I → ℝ)
    (lo : ∀ i ∈ S, 0 ≤ r i) (hi : ∀ i ∈ S, r i ≤ 1) :
    1 - ∏ i ∈ S, r i ≤ ∑ i ∈ S, (1 - r i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have prev := ih (fun i h => lo i (Finset.mem_insert_of_mem h))
      (fun i h => hi i (Finset.mem_insert_of_mem h))
    have ceiling : ∏ i ∈ S, r i ≤ 1 := Finset.prod_le_one₀
      (fun i h => lo i (Finset.mem_insert_of_mem h)) (fun i h => hi i (Finset.mem_insert_of_mem h))
    nlinarith [mul_nonneg (sub_nonneg.mpr (hi a (Finset.mem_insert_self _ _))) (sub_nonneg.mpr ceiling)]

end WhichStep.Basic.Analysis
