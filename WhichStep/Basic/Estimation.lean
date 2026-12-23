module

public import WhichStep.Basic.Compatibility

/-! # The expected error of an empirical law

Only the first two moments of the indicators of the cells enter the bounds. A cell of mass `p a` has
the expected squared error `p a * (1 - p a) / (n + 1)` for `n + 1` samples
(`empirical_squared_error`). This gives three bounds on the expected total variation distance between
the empirical law and `p`, each at most the next. Here `s` is the number of values of positive mass.

* `empiricalDeviation n p = (∑ a, √(p a * (1 - p a) / (n + 1))) / 2`
  (`expected_tv_le_empiricalDeviation`).
* `√(s * (1 - ∑ a, p a ^ 2) / (n + 1)) / 2` (`expected_tv_bound_collision`).
* `√((s - 1) / (n + 1)) / 2` (`expected_tv_bound`).
-/

@[expose] public section

namespace WhichStep.Basic.Estimation

open Probability (totalVariation IsProbVec collisionMass sum_mul_one_sub_eq
  card_support_mul_one_sub_collisionMass_self_le)
open Compatibility.Inflation (empirical hit)

noncomputable section

variable {Ω A : Type*} [Fintype Ω] [Fintype A] [DecidableEq A] {n : ℕ}

private theorem weighted_abs_le_sqrt (μ : Ω → ℝ) (hμ : IsProbVec μ)
    (f : Ω → ℝ) :
    (∑ w, μ w * |f w|) ≤ Real.sqrt (∑ w, μ w * (f w)^2) := by
  obtain ⟨nonneg, norm⟩ := hμ
  apply Real.le_sqrt_of_sq_le
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ (f := μ)
    (g := fun w => μ w * (f w)^2) (r := fun w => μ w * |f w|)
    (fun w _ => nonneg w) (fun w _ => mul_nonneg (nonneg w) (sq_nonneg _))
    (fun w _ => by rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
  simpa only [norm, one_mul] using h

omit [Fintype A] in
/-- The exact expected squared error of one empirical cell. The
two-copy hypothesis is the indicator-product moment furnished by
pairwise independence with the prescribed marginal. -/
theorem empirical_squared_error (μ : Ω → ℝ) (norm : ∑ w, μ w = 1)
    (sample : Ω → Fin (n+1) → A) (a : A) (p : ℝ)
    (one : ∀ i, ∑ w, μ w * hit (sample w i) a = p)
    (two : ∀ i j, i ≠ j → ∑ w, μ w * hit (sample w i) a * hit (sample w j) a = p^2) :
    (∑ w, μ w * (empirical (sample w) a - p)^2) = p * (1-p) / ((n : ℝ)+1) := by
  let centered (i : Fin (n+1)) (w : Ω) := hit (sample w i) a - p
  have mom (i j : Fin (n+1)) :
      (∑ w, μ w * centered i w * centered j w) = if i = j then p*(1-p) else 0 := by
    have term (w : Ω) : μ w * centered i w * centered j w =
        μ w * hit (sample w i) a * hit (sample w j) a -
          (μ w * hit (sample w i) a) * p - (μ w * hit (sample w j) a) * p + μ w * p^2 := by
      dsimp [centered]
      ring
    simp only [term, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, one, norm, one_mul]
    by_cases eq : i = j
    · subst j
      have square :
          (∑ w, μ w * hit (sample w i) a * hit (sample w i) a) = ∑ w, μ w * hit (sample w i) a := by
        apply Finset.sum_congr rfl
        intro w _
        by_cases observed : sample w i = a <;> simp [hit, observed]
      rw [square, one, ite_eq_left rfl]
      ring
    · rw [two i j eq, ite_eq_right eq]
      ring
  have positive : 0 < (n : ℝ)+1 := by positivity
  have center_sum (w : Ω) : empirical (sample w) a - p =
      (∑ i, centered i w) / ((n : ℝ)+1) := by
    rw [empirical]
    simp only [centered, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
    field_simp [positive.ne']
  have square_sum (w : Ω) : (∑ i, centered i w)^2 =
      ∑ i, ∑ j, centered i w * centered j w := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  calc
    _ = (∑ w, ∑ i, ∑ j, μ w * centered i w * centered j w) / ((n : ℝ)+1)^2 := by
      simp only [center_sum, div_pow, square_sum, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum,
        mul_assoc]
    _ = (∑ i : Fin (n+1), ∑ j : Fin (n+1), if i = j then p*(1-p) else 0) / ((n : ℝ)+1)^2 := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_comm]
      simp only [mom]
    _ = _ := by
      simp [nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ]
      field_simp [positive.ne']

omit [DecidableEq A] in
/-- Half the sum of the standard deviations of the cells of the empirical law of `n + 1` samples
from `p`: `(∑ a, √(p a * (1 - p a) / (n + 1))) / 2`. -/
def empiricalDeviation (n : ℕ) (p : A → ℝ) : ℝ :=
  (∑ a, Real.sqrt (p a * (1 - p a) / ((n : ℝ) + 1))) / 2

/-- **Expected error of an empirical law, cell by cell.** The expected total variation between the
empirical law of `n + 1` samples and `p` is at most `(∑ a, √(p a * (1 - p a) / (n + 1))) / 2`. The
two-copy same-cell moments suffice, so full joint independence of the sampled tables is
unnecessary. The size of the support does not enter. -/
theorem expected_tv_le_empiricalDeviation (μ : Ω → ℝ) (hμ : IsProbVec μ)
    (sample : Ω → Fin (n+1) → A) (p : A → ℝ)
    (one : ∀ i a, ∑ w, μ w * hit (sample w i) a = p a)
    (two : ∀ i j, i ≠ j → ∀ a, ∑ w, μ w * hit (sample w i) a * hit (sample w j) a = (p a)^2) :
    (∑ w, μ w * totalVariation (empirical (sample w)) p) ≤ empiricalDeviation n p := by
  have oneCell (a : A) : (∑ w, μ w * |empirical (sample w) a - p a|) ≤
      Real.sqrt (p a * (1 - p a) / ((n : ℝ) + 1)) := by
    have h := weighted_abs_le_sqrt μ hμ (fun w => empirical (sample w) a - p a)
    rwa [empirical_squared_error μ hμ.sum_eq_one sample a (p a) (fun i => one i a)
      (fun i j hij => two i j hij a)] at h
  have rearrange : (∑ w, μ w * totalVariation (empirical (sample w)) p) =
      (∑ a, ∑ w, μ w * |empirical (sample w) a - p a|) / 2 := by
    simp only [totalVariation, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
    rw [Finset.sum_comm]
  rw [rearrange]
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => oneCell a) (by norm_num)

section Comparison

variable {p : A → ℝ}

omit [DecidableEq A] in
/-- **The deviation against the exact second moment.** For a probability vector with `s` atoms of
positive mass, the deviation of the empirical law of `n + 1` samples is at most
`√(s * (1 - ∑ a, p a ^ 2) / (n + 1)) / 2`. -/
theorem empiricalDeviation_le_collision (n : ℕ) (hp : IsProbVec p) :
    empiricalDeviation n p ≤ Real.sqrt (((Finset.univ.filter (fun a => 0 < p a)).card *
      (1 - collisionMass p p) : ℝ) / ((n : ℝ)+1)) / 2 := by
  let s := Finset.univ.filter (fun a => 0 < p a)
  have outside (a : A) (notIn : a ∉ s) : p a = 0 :=
    le_antisymm (le_of_not_gt fun h => notIn (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩))
      (hp.nonneg a)
  have cell_nonneg (a : A) : 0 ≤ p a * (1 - p a) / ((n : ℝ) + 1) :=
    div_nonneg (mul_nonneg (hp.nonneg a) (sub_nonneg.mpr (hp.le_one a))) (by positivity)
  have restrict : ∑ a, Real.sqrt (p a * (1 - p a) / ((n : ℝ) + 1)) =
      ∑ a ∈ s, Real.sqrt (p a * (1 - p a) / ((n : ℝ) + 1)) :=
    (Finset.sum_subset (Finset.subset_univ _) fun a _ h => by simp [outside a h]).symm
  have total : ∑ a ∈ s, p a * (1 - p a) / ((n : ℝ) + 1) =
      (1 - collisionMass p p) / ((n : ℝ) + 1) := by
    rw [← Finset.sum_div, ← sum_mul_one_sub_eq hp.sum_eq_one]
    congr 1
    exact Finset.sum_subset (Finset.subset_univ _) fun a _ h => by simp [outside a h]
  have cs := Real.sum_sqrt_mul_sqrt_le (s := s) (f := fun _ => (1 : ℝ))
    (g := fun a => p a * (1 - p a) / ((n : ℝ) + 1)) (fun _ => zero_le_one) cell_nonneg
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, nsmul_eq_mul, mul_one, total] at cs
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← mul_div_assoc] at cs
  unfold empiricalDeviation
  rw [restrict]
  exact div_le_div_of_nonneg_right cs (by norm_num)

omit [DecidableEq A] in
/-- **The second-moment bound against the support bound.** For a probability vector with `s` atoms
of positive mass, `√(s * (1 - ∑ a, p a ^ 2) / (n + 1)) / 2 ≤ √((s - 1) / (n + 1)) / 2`. -/
theorem collision_rate_le_support_rate (n : ℕ) (hp : IsProbVec p) :
    Real.sqrt (((Finset.univ.filter (fun a => 0 < p a)).card * (1 - collisionMass p p) : ℝ) /
        ((n : ℝ)+1)) / 2 ≤
      Real.sqrt (((Finset.univ.filter (fun a => 0 < p a)).card - 1 : ℝ) / ((n : ℝ)+1)) / 2 :=
  div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
    (card_support_mul_one_sub_collisionMass_self_le hp) (by positivity))) (by norm_num)

end Comparison

/-- **Expected error of an empirical law, with the exact second moment.** The expected total
variation between the empirical law of `n + 1` samples and `p` is at most
`√(s * (1 - ∑ a, p a ^ 2) / (n + 1)) / 2`, where `s` is the support size of `p`. This is the bound
of `expected_tv_bound` when `p` is uniform on its support and strictly smaller otherwise.
-/
theorem expected_tv_bound_collision (μ : Ω → ℝ) (hμ : IsProbVec μ)
    (sample : Ω → Fin (n+1) → A) (p : A → ℝ)
    (hp : IsProbVec p)
    (one : ∀ i a, ∑ w, μ w * hit (sample w i) a = p a)
    (two : ∀ i j, i ≠ j → ∀ a, ∑ w, μ w * hit (sample w i) a * hit (sample w j) a = (p a)^2) :
    (∑ w, μ w * totalVariation (empirical (sample w)) p) ≤
      Real.sqrt (((Finset.univ.filter (fun a => 0 < p a)).card * (1 - collisionMass p p) : ℝ) /
        ((n : ℝ)+1)) / 2 :=
  (expected_tv_le_empiricalDeviation μ hμ sample p one two).trans
    (empiricalDeviation_le_collision n hp)

/-- The expected total variation between the empirical law of `n + 1` samples
and `p` is at most `sqrt ((s - 1) / (n + 1)) / 2`, where `s` is the support size of `p`.
The two-copy same-cell moments suffice, so full joint independence of
the sampled tables is unnecessary. -/
theorem expected_tv_bound (μ : Ω → ℝ) (hμ : IsProbVec μ)
    (sample : Ω → Fin (n+1) → A) (p : A → ℝ)
    (hp : IsProbVec p)
    (one : ∀ i a, ∑ w, μ w * hit (sample w i) a = p a)
    (two : ∀ i j, i ≠ j → ∀ a, ∑ w, μ w * hit (sample w i) a * hit (sample w j) a = (p a)^2) :
    (∑ w, μ w * totalVariation (empirical (sample w)) p) ≤
      Real.sqrt (((Finset.univ.filter (fun a => 0 < p a)).card - 1 : ℝ) / ((n : ℝ)+1)) / 2 :=
  (expected_tv_bound_collision μ hμ sample p hp one two).trans (collision_rate_le_support_rate n hp)

end

end WhichStep.Basic.Estimation
