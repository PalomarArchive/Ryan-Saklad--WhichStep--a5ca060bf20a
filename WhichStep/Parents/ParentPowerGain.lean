module

public import WhichStep.Basic.Combinatorics
public import WhichStep.Parents.ParentPowerGainStatement

/-! # What a disagreement is worth, measured with any exponent

A label of mass `p` has on average at least `log₂ (1/p)` sensitive directions per point. This is
the edge isoperimetry of the cube. By convexity its points contribute at least `p^(1-t)` to the
mean of `2^(t s)`, where `s` is the number of sensitive directions. An exploration that misses few
directions on average loses only a constant factor (`powerGain`).

The exponent `t = 1` counts the attained labels and gives the rate of the search with exploration.
For `t < 1` the bound grows with the chance `q` of a disagreement: it is at least of order
`q^(1-t)` (`powerGain_hit`). With `t = 1/2` this shows that a search makes fast progress as long
as many settings have an unusual answer.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Combinatorics

universe u v w

variable {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y]

/-- **Sensitivity weights with any exponent.** Give each point whose answer differs from `f y`
weight `2^(t s)`, where `s` is its number of sensitive directions. A label of mass `p` contributes
at least `p^(1-t)` to the mean weight. At `t = 1` this is `sensitivity_weight`. -/
theorem sensitivity_rpow_weight (f : (I → Bool) → Y) (y : I → Bool) {t : ℝ} (ht : 0 ≤ t) :
    ∑ a ∈ (univ.image f).erase (f y), pushMass f (uniformVec (I → Bool)) a ^ (1 - t) ≤
      ∑ x with f x ≠ f y, uniformVec (I → Bool) x * (2 : ℝ) ^ (t * #(sensitive f x)) := by
  have maps : ∀ x ∈ univ.filter (fun z => f z ≠ f y), f x ∈ (univ.image f).erase (f y) := by
    intro x hx
    exact mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem f (mem_univ x)⟩
  rw [← sum_fiberwise_of_maps_to maps]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨ne, inside⟩ := mem_erase.mp ha
  obtain ⟨z, _, he⟩ := mem_image.mp inside
  let A := univ.filter (fun x => f x = a)
  have eq : (univ.filter (fun x => f x ≠ f y)).filter (fun x => f x = a) = A := by
    ext x
    simp [A]
    exact fun h => h.symm ▸ ne
  have pos : (0 : ℝ) < #A := Nat.cast_pos.mpr (card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_univ z, he⟩⟩)
  have mass : pushMass f (uniformVec (I → Bool)) a = #A / 2 ^ Fintype.card I := by
    rw [pushMass_uniformVec_apply]
    simp [A]
  have dirs : ∀ x ∈ A, boundaryDirections A x = sensitive f x := by
    intro x hx
    have same : f x = a := (mem_filter.mp hx).2
    ext i
    simp [boundaryDirections, sensitive, A, same]
  rw [eq, mass, sum_congr rfl fun x hx => by rw [← dirs x hx]]
  simp only [uniformVec_apply, ← mul_sum]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (rpow_boundary_sum A ht) (by positivity))
  have cube : (0 : ℝ) < 2 ^ Fintype.card I := by positivity
  rw [Real.rpow_sub (by positivity), Real.rpow_one, ← inv_div (#A : ℝ),
    Real.inv_rpow (by positivity)]
  simp
  ring

/-- **Gain with any exponent.** Jensen's inequality is used twice, first over the seed of the
exploration and then over the points of each label. -/
theorem powerGain : PowerGain.{u, v, w} := by
  intro I _ _ Y _ U _ f y found w η t law ht one misses
  have two : (1 : ℝ) ≤ 2 := by norm_num
  have half : (2 : ℝ) ^ (-t) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos two (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left (sensitivity_rpow_weight f y ht)
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _))) ?_
  rw [mul_sum]
  refine sum_le_sum fun x hx => ?_
  have hit := (mem_filter.mp hx).2
  have jensen := convexOn_exp.map_sum_le (t := univ) (w := w)
    (p := fun u => t * #(found x u) * Real.log 2) (fun u _ => law.nonneg u) law.sum_eq_one
    (fun _ _ => Set.mem_univ _)
  have weight (z : ℝ) : Real.exp (z * Real.log 2) = (2 : ℝ) ^ z := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  simp only [smul_eq_mul, weight] at jensen
  have mean : (2 : ℝ) ^ (t * (#(sensitive f x) - η)) ≤ ∑ u, w u * (2 : ℝ) ^ (t * #(found x u)) := by
    refine le_trans ?_ jensen
    rw [← weight, Real.exp_le_exp]
    have count : (#(sensitive f x) : ℝ) - η ≤ ∑ u, w u * #(found x u) := by
      have each (u : U) : w u * #(sensitive f x) ≤
          w u * #(found x u) + w u * #(sensitive f x \ found x u) := by
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ?_ (law.nonneg u)
        have h := card_le_card (show sensitive f x ⊆ found x u ∪ (sensitive f x \ found x u) by
          intro i hi
          simp only [mem_union, mem_sdiff]
          tauto)
        exact_mod_cast h.trans (card_union_le _ _)
      have h := sum_le_sum (s := univ) fun u _ => each u
      rw [← sum_mul, law.sum_eq_one, one_mul, sum_add_distrib] at h
      linarith [misses x hit]
    have l2 : 0 ≤ Real.log 2 := Real.log_nonneg two
    calc t * (#(sensitive f x) - η) * Real.log 2
        ≤ t * (∑ u, w u * #(found x u)) * Real.log 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left count ht) l2
      _ = _ := by
          rw [mul_sum, sum_mul]
          exact sum_congr rfl fun u _ => by ring
  have point (u : U) : w u * ((1 - (2 : ℝ) ^ (-t)) * 2 ^ (t * #(found x u))) ≤
      w u * ((2 : ℝ) ^ (t * #(found x u)) - 1) := by
    refine mul_le_mul_of_nonneg_left ?_ (law.nonneg u)
    have h : (1 : ℝ) ≤ 2 ^ (-t) * 2 ^ (t * #(found x u)) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.one_le_rpow two ?_
      have : (1 : ℝ) ≤ #(found x u) := by exact_mod_cast card_pos.mpr (one x hit u)
      nlinarith
    linarith
  have sum := sum_le_sum (s := univ) fun u _ => point u
  simp only [mul_left_comm (w _), ← mul_sum] at sum
  have split : (2 : ℝ) ^ (t * (#(sensitive f x) - η)) =
      2 ^ (-(t * η)) * 2 ^ (t * #(sensitive f x)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  rw [split] at mean
  calc (1 - (2 : ℝ) ^ (-t)) * 2 ^ (-(t * η)) *
        (uniformVec (I → Bool) x * 2 ^ (t * #(sensitive f x)))
      = uniformVec (I → Bool) x * ((1 - (2 : ℝ) ^ (-t)) *
          (2 ^ (-(t * η)) * 2 ^ (t * #(sensitive f x)))) := by ring
    _ ≤ uniformVec (I → Bool) x * ((1 - (2 : ℝ) ^ (-t)) *
          ∑ u, w u * (2 : ℝ) ^ (t * #(found x u))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left mean (by linarith))
          (uniformVec_pos _).le
    _ ≤ _ := mul_le_mul_of_nonneg_left sum (uniformVec_pos _).le

/-- **Gain in terms of the chance of a disagreement.** Let `q > 0` be the probability that the
answer at a uniform setting differs from `f y`. Then the gain with exponent `t` is at least
`(1 - 2^(-t)) 2^(-t η) q^(1-t)`. -/
theorem powerGain_hit {U : Type w} [Fintype U] (f : (I → Bool) → Y) (y : I → Bool)
    (found : (I → Bool) → U → Finset I) {w : U → ℝ} {η t : ℝ} (law : IsProbVec w) (ht : 0 ≤ t)
    (one : ∀ x, f x ≠ f y → ∀ u, (found x u).Nonempty)
    (misses : ∀ x, f x ≠ f y → (∑ u, w u * (#(sensitive f x \ found x u) : ℝ)) ≤ η)
    (hit : 0 < ∑ x with f x ≠ f y, uniformVec (I → Bool) x) :
    (1 - (2 : ℝ) ^ (-t)) * 2 ^ (-(t * η)) *
        (∑ x with f x ≠ f y, uniformVec (I → Bool) x) ^ (1 - t) ≤
      ∑ x with f x ≠ f y, uniformVec (I → Bool) x *
        ∑ u, w u * ((2 : ℝ) ^ (t * #(found x u)) - 1) := by
  have half : (2 : ℝ) ^ (-t) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (by linarith) (Real.rpow_nonneg (by norm_num) _)))
    (powerGain f y found law ht one misses)
  set q := ∑ x with f x ≠ f y, uniformVec (I → Bool) x
  have total : q = ∑ a ∈ (univ.image f).erase (f y), pushMass f (uniformVec (I → Bool)) a := by
    have maps : ∀ x ∈ univ.filter (fun z => f z ≠ f y), f x ∈ (univ.image f).erase (f y) := by
      intro x hx
      exact mem_erase.mpr ⟨(mem_filter.mp hx).2, mem_image_of_mem f (mem_univ x)⟩
    simp only [q]
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun a ha => ?_
    rw [pushMass, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext x
    simp
    exact fun h => h.symm ▸ (mem_erase.mp ha).1
  have nonneg (a : Y) : 0 ≤ pushMass f (uniformVec (I → Bool)) a :=
    pushMass_nonneg f (fun x => (uniformVec_pos x).le) a
  calc q ^ (1 - t) = ∑ a ∈ (univ.image f).erase (f y),
        pushMass f (uniformVec (I → Bool)) a * q ^ (-t) := by
        rw [← sum_mul, ← total, sub_eq_add_neg, Real.rpow_add hit, Real.rpow_one]
    _ ≤ _ := by
        refine sum_le_sum fun a ha => ?_
        rcases (nonneg a).eq_or_lt with zero | pos
        · rw [← zero, zero_mul]
          exact Real.rpow_nonneg le_rfl _
        · rw [sub_eq_add_neg, Real.rpow_add pos, Real.rpow_one]
          refine mul_le_mul_of_nonneg_left ?_ pos.le
          refine Real.rpow_le_rpow_of_nonpos pos ?_ (by linarith)
          rw [total]
          exact single_le_sum (fun a _ => nonneg a) ha

end WhichStep.Parents
