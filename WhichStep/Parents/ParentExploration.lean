module

public import WhichStep.Basic.Combinatorics
public import WhichStep.Parents.ParentExplorationStatement

/-! # Why a disagreement is worth further tests on that unit

Every output other than the second endpoint's contributes at least one cube's worth of
sensitivity weight. A missed direction loses at most half the weight. Counting these
losses gives a bound for any randomized exploration, without requiring independent
discoveries or even a random second endpoint.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Combinatorics

universe u v w

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]

/-- The sum of sensitivity weights on all points differing from one fixed answer. -/
theorem sensitivity_weight (f : (I → Bool) → Y) (y : I → Bool) :
    (#(univ.image f) - 1) * 2 ^ Fintype.card I ≤
      ∑ x with f x ≠ f y, (2 : ℕ) ^ #(sensitive f x) := by
  let T := (univ.image f).erase (f y)
  have maps : ∀ x ∈ univ.filter (fun z => f z ≠ f y), f x ∈ T := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem f (mem_univ x)⟩
  have hcard : #T = #(univ.image f) - 1 := card_erase_of_mem (mem_image_of_mem f (mem_univ y))
  rw [← sum_fiberwise_of_maps_to maps, ← hcard, ← Nat.nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro a ha
  obtain ⟨ne, inside⟩ := mem_erase.mp ha
  obtain ⟨z, _, he⟩ := mem_image.mp inside
  let A := univ.filter (fun x => f x = a)
  have eq : (univ.filter (fun x => f x ≠ f y)).filter (fun x => f x = a) = A := by
    ext x
    simp [A]
    exact fun h => h.symm ▸ ne
  rw [eq]
  refine le_trans (cube_boundary_sum A ⟨z, mem_filter.mpr ⟨mem_univ z, he⟩⟩) (le_of_eq ?_)
  apply sum_congr rfl
  intro x hx
  have same : f x = a := (mem_filter.mp hx).2
  have dirs : boundaryDirections A x = sensitive f x := by
    ext i
    simp [boundaryDirections, sensitive, A, same]
  rw [dirs]

/-- The exact integer inequality when every sensitive direction is found, with a guaranteed
first discovery even at a point of zero sensitivity. -/
theorem full_sensitivity_gain (f : (I → Bool) → Y) (y : I → Bool) :
    (#(univ.image f) - 1) * 2 ^ Fintype.card I ≤
      2 * ∑ x with f x ≠ f y, ((2 : ℕ) ^ max #(sensitive f x) 1 - 1) := by
  refine le_trans (sensitivity_weight f y) ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_left #(sensitive f x) 1)
  have h1 := Nat.pow_le_pow_right (by decide : 0 < 2) (le_max_right #(sensitive f x) 1)
  omega

omit [Fintype I] in
private theorem charge_missed (S D : Finset I) (found : D.Nonempty) :
    2 * 2 ^ #S ≤ 4 * ((2 : ℕ) ^ #D - 1) + #(S \ D) * 2 ^ #S := by
  have enough : 2 ≤ (2 : ℕ) ^ #D :=
    (show 2 ^ 1 ≤ (2 : ℕ) ^ #D from Nat.pow_le_pow_right (by decide) (card_pos.mpr found))
  have count : #S ≤ #D + #(S \ D) := by
    have h := card_union_le D (S \ D)
    exact (card_le_card (show S ⊆ D ∪ (S \ D) by intro i hi; simp; tauto)).trans h
  have weight := Nat.pow_le_pow_right (by decide : 0 < 2) count
  rcases lt_or_ge #(S \ D) 2 with small | large
  · interval_cases #(S \ D) <;> simp [pow_succ] at weight ⊢ <;> omega
  · exact (Nat.mul_le_mul_right _ large).trans (Nat.le_add_left ..)

omit [Fintype I] in
private theorem mean_charge {U : Type w} [Fintype U] {w : U → ℝ} {η : ℝ}
    (law : IsProbVec w) (S : Finset I) (D : U → Finset I)
    (found : ∀ u, (D u).Nonempty) (budget : (∑ u, w u * (#(S \ D u) : ℝ)) ≤ η) :
    (2 - η) * 2 ^ #S ≤ 4 * ∑ u, w u * ((2 : ℝ) ^ #(D u) - 1) := by
  have point (u : U) :
      w u * (2 * 2 ^ #S) ≤ 4 * (w u * ((2 : ℝ) ^ #(D u) - 1)) +
        (w u * (#(S \ D u) : ℝ)) * 2 ^ #S := by
    have h := charge_missed S (D u) (found u)
    have real : (2 : ℝ) * 2 ^ #S ≤ 4 * (2 ^ #(D u) - 1) + (#(S \ D u) : ℝ) * 2 ^ #S := by
      have h1 : 1 ≤ (2 : ℕ) ^ #(D u) := Nat.one_le_pow _ _ (by decide)
      have h' : (2 : ℝ) * 2 ^ #S + 4 ≤ 4 * 2 ^ #(D u) + (#(S \ D u) : ℝ) * 2 ^ #S := by
        exact_mod_cast (show 2 * 2 ^ #S + 4 ≤ 4 * 2 ^ #(D u) + #(S \ D u) * 2 ^ #S by omega)
      linarith
    convert mul_le_mul_of_nonneg_left real (law.1 u) using 1
    ring
  have h := sum_le_sum (s := univ) fun u _ => point u
  rw [← sum_mul, law.2, one_mul, sum_add_distrib, ← mul_sum, ← sum_mul] at h
  linarith [mul_le_mul_of_nonneg_right budget (show 0 ≤ (2 : ℝ) ^ #S by positivity)]

/-- **Same-unit gain.** This also covers the exact exploration inequality by taking
zero expected misses. -/
theorem sameUnitGain : SameUnitGain.{u, v, w} := by
  intro I _ _ Y _ U _ f y found w η law small one misses
  have hw : ((#(univ.image f) - 1 : ℕ) : ℝ) * 2 ^ Fintype.card I ≤
      ∑ x with f x ≠ f y, (2 : ℝ) ^ #(sensitive f x) := by
    exact_mod_cast sensitivity_weight f y
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hw (by linarith : 0 ≤ 2 - η)) ?_
  rw [mul_sum, mul_sum]
  apply sum_le_sum
  intro x hx
  have hit := (mem_filter.mp hx).2
  exact mean_charge law (sensitive f x) (found x) (one x hit) (misses x hit)

end WhichStep.Parents
