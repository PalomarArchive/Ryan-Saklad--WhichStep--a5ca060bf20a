module

public import WhichStep.Basic.Patching2

/-! # The Shapley value as an integral

A player joins the coalition of all players that arrived before it. If each of the other `n - 1`
players arrives before the time `x` with probability `x`, on its own, then the players that arrived
before `x` are a given set of `k` players with probability `x ^ k * (1 - x) ^ (n - 1 - k)`. The mean
over the time `x` in `[0, 1]` of the marginal contribution is the Shapley value.

* `integral_pow_mul_one_sub_pow`: the integral of `x ^ k * (1 - x) ^ m` over `[0, 1]` is
  `k! m! / (k + m + 1)!`.
* `shapleyValue_coalitions_of_finset`: the same formula when the players are the members of a finite
  set.
* `sum_weight_mul_prod`: for products over the players the sum over all coalitions is one integral
  of a product. `sum_weight_mul_sub_prod` applies it to the marginal contributions of a player in a
  game whose worth is a product, `shapleyValue_prod`. With one other player the integral is a mean
  of two numbers (`integral_mix`).

The integral is Owen's formula for the Shapley value, with the multilinear extension of the game
([Owen, *Multilinear extensions of games*, 1972](https://doi.org/10.1287/mnsc.18.5.64)).
-/

@[expose] public section

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Shapley

open Finset
open scoped Nat
open Patching (coalitionDerivative_singleton interactionWeight probabilisticInteraction
  probabilisticInteraction_eq shapleyInteraction shapleyInteraction_singleton)

/-! ### The weights -/

/-- The integral of `x ^ k * (1 - x) ^ m` over the unit interval is `k! m! / (k + m + 1)!`. -/
theorem integral_pow_mul_one_sub_pow (k m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ k * (1 - x) ^ m = k ! * m ! / (k + m + 1)! := by
  induction m generalizing k with
  | zero =>
    have ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have ne' : (k : ℝ) + 1 ≠ 0 := by positivity
    simp only [pow_zero, mul_one, integral_pow, add_zero, Nat.factorial_succ, Nat.factorial_zero,
      Nat.cast_mul, Nat.cast_one, Nat.cast_add]
    field_simp
    simp
  | succ m ih =>
    have deriv (x : ℝ) : HasDerivAt (fun x : ℝ => x ^ (k + 1) * (1 - x) ^ (m + 1))
        ((k + 1 : ℝ) * (x ^ k * (1 - x) ^ (m + 1)) - (m + 1 : ℝ) * (x ^ (k + 1) * (1 - x) ^ m))
        x := by
      have left := hasDerivAt_pow (k + 1) x
      have right := ((hasDerivAt_id x).const_sub 1).fun_pow (m + 1)
      refine (left.mul right).congr_deriv ?_
      simp only [id_eq, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      ring
    have cont (i j : ℕ) : IntervalIntegrable (fun x : ℝ => x ^ i * (1 - x) ^ j)
        MeasureTheory.volume 0 1 :=
      (by fun_prop : Continuous fun x : ℝ => x ^ i * (1 - x) ^ j).intervalIntegrable _ _
    have total := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun x _ => deriv x) (((cont _ _).const_mul _).sub ((cont _ _).const_mul _))
    rw [intervalIntegral.integral_sub ((cont _ _).const_mul _) ((cont _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih (k + 1)] at total
    have pos : (0 : ℝ) < k + 1 := by positivity
    have ne : ((k + m + 2)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [show k + 1 + m + 1 = k + m + 2 by ring] at total
    rw [show k + (m + 1) + 1 = k + m + 2 by ring, eq_div_iff ne]
    simp only [one_pow, sub_self, zero_pow (Nat.succ_ne_zero _), mul_zero, zero_mul, sub_zero,
      Nat.factorial_succ k, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at total
    rw [Nat.factorial_succ m, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    field_simp at total
    rw [mul_zero] at total
    linarith [(mul_eq_zero.mp total).resolve_left pos.ne']

/-- With one other player the integral of the mixed factor is the mean of the two factors. -/
theorem integral_mix (a b : ℝ) : ∫ x in (0 : ℝ)..1, (x * a + (1 - x) * b) = (a + b) / 2 := by
  have eq : (fun x : ℝ => x * a + (1 - x) * b) = fun x => b + x * (a - b) := by
    funext x; ring
  rw [eq, intervalIntegral.integral_add intervalIntegrable_const
    ((by fun_prop : Continuous fun x : ℝ => x * (a - b)).intervalIntegrable _ _),
    intervalIntegral.integral_mul_const, integral_id]
  simp
  ring

/-! ### Products over the players -/

section Products

variable {ι : Type*} [DecidableEq ι]

/-- **One integral for all coalitions.** Let the members of a coalition `S ⊆ B` have the factors `a`
and the others the factors `b`. The weighted sum over all coalitions of the products is the integral
of the product of the mixed factors `x * a r + (1 - x) * b r`. -/
theorem sum_weight_mul_prod (B : Finset ι) (a b : ι → ℝ) :
    ∑ S ∈ B.powerset, ((#S)! * (#B - #S)! / (#B + 1)! : ℝ) *
        ((∏ r ∈ S, a r) * ∏ r ∈ B \ S, b r) =
      ∫ x in (0 : ℝ)..1, ∏ r ∈ B, (x * a r + (1 - x) * b r) := by
  have expand (x : ℝ) : ∏ r ∈ B, (x * a r + (1 - x) * b r) =
      ∑ S ∈ B.powerset, x ^ #S * (1 - x) ^ (#B - #S) * ((∏ r ∈ S, a r) * ∏ r ∈ B \ S, b r) := by
    rw [prod_add]
    refine sum_congr rfl fun S hS => ?_
    rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const,
      card_sdiff_of_subset (mem_powerset.mp hS)]
    ring
  simp only [expand]
  rw [intervalIntegral.integral_finsetSum fun S _ =>
    (by fun_prop : Continuous fun x : ℝ => x ^ #S * (1 - x) ^ (#B - #S) *
      ((∏ r ∈ S, a r) * ∏ r ∈ B \ S, b r)).intervalIntegrable _ _]
  refine sum_congr rfl fun S hS => ?_
  have le := card_le_card (mem_powerset.mp hS)
  rw [intervalIntegral.integral_mul_const, integral_pow_mul_one_sub_pow,
    show #S + (#B - #S) + 1 = #B + 1 by omega]

/-- The weighted sum of the marginal contributions of the player `i` in the game on `A` whose worth
is a product: the members of a coalition have the factors `a` and the others the factors `b`. -/
theorem sum_weight_mul_sub_prod (A : Finset ι) {i : ι} (hi : i ∈ A) (a b : ι → ℝ) :
    ∑ S ∈ (A.erase i).powerset, ((#S)! * (#A - 1 - #S)! / (#A)! : ℝ) *
        ((∏ r ∈ A, if r ∈ insert i S then a r else b r) -
          ∏ r ∈ A, if r ∈ S then a r else b r) =
      (a i - b i) * ∫ x in (0 : ℝ)..1, ∏ r ∈ A.erase i, (x * a r + (1 - x) * b r) := by
  rw [← sum_weight_mul_prod, mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have sub := mem_powerset.mp hS
  have out : i ∉ S := fun h => (mem_erase.mp (sub h)).1 rfl
  have card : #(A.erase i) = #A - 1 := card_erase_of_mem hi
  have card' : #A - 1 + 1 = #A := Nat.sub_add_cancel (card_pos.mpr ⟨i, hi⟩)
  have rest : ∏ r ∈ A.erase i, (if r ∈ S then a r else b r) =
      (∏ r ∈ S, a r) * ∏ r ∈ A.erase i \ S, b r := by
    rw [prod_ite, filter_mem_eq_inter, inter_eq_right.mpr sub, filter_notMem_eq_sdiff]
  have rest' : ∏ r ∈ A.erase i, (if r ∈ insert i S then a r else b r) =
      (∏ r ∈ S, a r) * ∏ r ∈ A.erase i \ S, b r := by
    rw [← rest]
    refine prod_congr rfl fun r hr => ?_
    simp only [mem_insert, (mem_erase.mp hr).1, false_or]
  rw [← mul_prod_erase A _ hi, ← mul_prod_erase A _ hi, rest, rest', card, card',
    ite_eq_left (mem_insert_self i S), ite_eq_right out]
  ring

end Products

/-! ### The Shapley value -/

section Value

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- **The Shapley value with factorial weights.** The Shapley value of `i` is the sum over the
coalitions `S` of other players of the marginal contribution `v (insert i S) - v S`, with the weight
`k! (n - 1 - k)! / n!` for `k` members among `n` players. -/
theorem shapleyValue_eq_sum (v : Finset I → ℝ) (i : I) :
    shapleyValue v i = ∑ S ∈ (univ.erase i).powerset,
      ((#S)! * (Fintype.card I - 1 - #S)! / (Fintype.card I)! : ℝ) * (v (insert i S) - v S) := by
  have card : #(univ.erase i) = Fintype.card I - 1 := by
    rw [card_erase_of_mem (mem_univ i), card_univ]
  have card' : Fintype.card I - 1 + 1 = Fintype.card I :=
    Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i⟩)
  let w (S : Finset I) : ℝ := (#S)! * (Fintype.card I - 1 - #S)! / (Fintype.card I)!
  have weight (U : Finset I) : interactionWeight w {i} U =
      if {i} ⊆ U then 1 / ((#(U \ {i}) : ℝ) + 1) else 0 := by
    unfold interactionWeight
    by_cases hU : {i} ⊆ U
    · rw [ite_eq_left hU, ite_eq_left hU, sdiff_singleton_eq_erase]
      have key := sum_weight_mul_prod (univ.erase i) (fun _ => 1) fun r => if r ∈ U then 0 else 1
      rw [card, card'] at key
      have left : ∀ S ∈ (univ.erase i).powerset, (if U \ {i} ⊆ S then w S else 0) =
          ((#S)! * (Fintype.card I - 1 - #S)! / (Fintype.card I)! : ℝ) *
            ((∏ _r ∈ S, 1) * ∏ r ∈ univ.erase i \ S, if r ∈ U then 0 else 1) := by
        intro S _
        by_cases hS : U \ {i} ⊆ S
        · rw [ite_eq_left hS, prod_const_one, one_mul, prod_eq_one, mul_one]
          intro r hr
          obtain ⟨hr, out⟩ := mem_sdiff.mp hr
          refine ite_eq_right fun mem => out (hS (mem_sdiff.mpr ⟨mem, ?_⟩))
          simpa using hr
        · rw [ite_eq_right hS]
          obtain ⟨r, hr, out⟩ := not_subset.mp hS
          obtain ⟨mem, ne⟩ := mem_sdiff.mp hr
          have zero : ∏ r ∈ univ.erase i \ S, (if r ∈ U then (0 : ℝ) else 1) = 0 :=
            prod_eq_zero (i := r) (by simpa [out] using ne) (ite_eq_left mem)
          rw [zero, mul_zero, mul_zero]
      have right (x : ℝ) : ∏ r ∈ univ.erase i, (x * 1 + (1 - x) * if r ∈ U then 0 else 1) =
          x ^ #(U \ {i}) := by
        have same (r : I) : (x * 1 + (1 - x) * if r ∈ U then 0 else 1) =
            if r ∈ U then x else 1 := by
          split_ifs <;> ring
        simp only [same]
        rw [prod_ite, prod_const, prod_const_one, mul_one]
        congr 2
        ext r
        simp [and_comm]
      rw [sum_congr rfl left, key]
      simp only [right, integral_pow]
      simp
    · rw [ite_eq_right hU, ite_eq_right hU]
  rw [← shapleyInteraction_singleton, shapleyInteraction]
  simp only [← weight]
  rw [← probabilisticInteraction_eq, probabilisticInteraction, sdiff_singleton_eq_erase]
  simp only [coalitionDerivative_singleton, w]

/-- The Shapley value of a player in a game whose worth is a product over the players: the members
of a coalition have the factors `a` and the others the factors `b`. -/
theorem shapleyValue_prod (a b : I → ℝ) (i : I) :
    shapleyValue (fun S => ∏ r, if r ∈ S then a r else b r) i =
      (a i - b i) * ∫ x in (0 : ℝ)..1, ∏ r ∈ univ.erase i, (x * a r + (1 - x) * b r) := by
  rw [shapleyValue_eq_sum, ← sum_weight_mul_sub_prod univ (mem_univ i), card_univ]

/-- **The players of a finite set.** Let the players be the members of the finite set `A`, and let
the worth of a coalition be the value of `v`. The Shapley value of `i` is the sum over the subsets
`S` of the other members, with the weight `k! (n - 1 - k)! / n!` for `k` members of `S` among `n`
members of `A`. -/
theorem shapleyValue_coalitions_of_finset {ι : Type*} [DecidableEq ι] (A : Finset ι)
    (v : Finset ι → ℝ) {i : ι} (hi : i ∈ A) :
    shapleyValue (fun S : Finset {r // r ∈ A} => v (S.map (Function.Embedding.subtype _)))
        ⟨i, hi⟩ =
      ∑ S ∈ (A.erase i).powerset, ((#S)! * (#A - 1 - #S)! / (#A)! : ℝ) *
        (v (insert i S) - v S) := by
  rw [shapleyValue_eq_sum]
  refine sum_nbij' (fun S => S.map (Function.Embedding.subtype _)) (fun S => S.subtype (· ∈ A))
    ?_ ?_ ?_ ?_ ?_
  · intro S hS
    rw [mem_powerset] at hS ⊢
    intro r hr
    obtain ⟨r', hr', rfl⟩ := mem_map.mp hr
    have ne := (mem_erase.mp (hS hr')).1
    exact mem_erase.mpr ⟨fun e => ne (Subtype.ext e), r'.2⟩
  · intro S hS
    rw [mem_powerset] at hS ⊢
    intro r hr
    have ne := (mem_erase.mp (hS (mem_subtype.mp hr))).1
    exact mem_erase.mpr ⟨fun e => ne (congrArg Subtype.val e), mem_univ r⟩
  · intro S _
    ext r
    simp
  · intro S hS
    rw [mem_powerset] at hS
    ext r
    simp only [mem_map, mem_subtype, Function.Embedding.subtype_apply, Subtype.exists,
      exists_and_right, exists_eq_right]
    exact ⟨fun h => h.2, fun h => ⟨(mem_erase.mp (hS h)).2, h⟩⟩
  · intro S _
    simp only [card_map, Fintype.card_coe, map_insert, Function.Embedding.subtype_apply]

end Value

end Shapley

end WhichStep.Basic.Sensitivity.Pivotality
