module

public import WhichStep.Basic.Sensitivity

/-! # Möbius coefficients of a game on coalitions, part 2 -/

@[expose] public section

section

/-! ## Scaling a coalition game -/

open Finset
open WhichStep.Basic.Sensitivity.Pivotality

namespace WhichStep.Basic.Patching

/-! ### Scaling the interactions and the Shapley value -/

section Linear

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem coalitionInteraction_smul (c : ℝ) (w : Finset I → ℝ) (T : Finset I) :
    coalitionInteraction (fun S => c * w S) T = c * coalitionInteraction w T := by
  simp only [coalitionInteraction, mul_sum]
  refine sum_congr rfl fun A _ => by ring

/-- The Shapley value is homogeneous. -/
theorem shapleyValue_smul (c : ℝ) (w : Finset I → ℝ) (i : I) :
    Shapley.shapleyValue (fun S => c * w S) i = c * Shapley.shapleyValue w i := by
  simp only [Shapley.shapleyValue, Spectrum.shapley, coalitionInteraction_smul, mul_sum]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

end Linear

end WhichStep.Basic.Patching

end

section

/-! ## The equal split of the effect of a coalition

The joint effect of a game is the sum of the Möbius coefficients of its nonempty coalitions
(`joint_effect_eq`). If every coalition splits its coefficient equally among its members, the shares
add up to the joint effect (`sum_shares_eq`).
-/

open Finset
open WhichStep.Basic.Sensitivity.Pivotality

namespace WhichStep.Basic.Patching

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Summing interactions and shares -/

/-- The joint effect is the total of the coefficients of the nonempty
coalitions. -/
theorem joint_effect_eq (v : Finset I → ℝ) :
    v univ - v ∅ =
      ∑ S, (coalitionInteraction v S - if S = ∅ then coalitionInteraction v S else 0) := by
  have hu := (coalitionEffectReconstruction v).1 univ
  rw [powerset_univ] at hu
  rw [hu, sum_sub_distrib]
  simp [Shapley.coalitionInteraction_empty]

private theorem sum_mem_swap (g : Finset I → ℝ) :
    ∑ i, ∑ S, (if i ∈ S then g S else 0) = ∑ S, (S.card : ℝ) * g S := by
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]

/-- Efficiency of the equal split: the shares add up to the joint effect. -/
theorem sum_shares_eq (v : Finset I → ℝ) :
    ∑ i, (∑ S, if i ∈ S then coalitionInteraction v S / S.card else 0) = v univ - v ∅ := by
  rw [sum_mem_swap, joint_effect_eq]
  refine sum_congr rfl fun S _ => ?_
  by_cases h : S = ∅
  · subst h
    simp
  · have hc : (S.card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h))
    rw [ite_eq_right h, sub_zero]
    field_simp

end WhichStep.Basic.Patching

end

noncomputable section

/-! ## Interaction indices as linear functionals of the Möbius transform

The derivative of a game with respect to a coalition `T` is a sum of Möbius coefficients
(`coalitionDerivative_eq`). So a probabilistic interaction index, a weighted sum of such derivatives,
is a linear functional of the coefficients (`probabilisticInteraction_eq`). At a single site the
Shapley interaction index is the Shapley value (`shapleyInteraction_singleton`).
-/

namespace WhichStep.Basic.Patching

open Finset
open Sensitivity.Pivotality

section Derivative

variable {I : Type*} [DecidableEq I]

/-- The discrete derivative of the game `v` with respect to the coalition `T`
at the coalition `S`: `∑_{L ⊆ T} (-1) ^ |T \ L| v (S ∪ L)`. -/
def coalitionDerivative (v : Finset I → ℝ) (T S : Finset I) : ℝ :=
  ∑ L ∈ T.powerset, (-1 : ℝ) ^ (T \ L).card * v (S ∪ L)

/-- The derivative with respect to one site is its marginal contribution. -/
theorem coalitionDerivative_singleton (v : Finset I → ℝ) (i : I) (S : Finset I) :
    coalitionDerivative v {i} S = v (insert i S) - v S := by
  have hj : ({i} : Finset I).powerset = {∅, {i}} := by
    ext t
    simp [subset_singleton_iff]
  rw [coalitionDerivative, hj, sum_pair (Ne.symm (singleton_ne_empty i))]
  simp only [sdiff_empty, card_singleton, sdiff_self, bot_eq_empty, card_empty, union_empty,
    pow_one, pow_zero, one_mul, neg_one_mul]
  rw [union_comm, ← insert_eq]
  ring

/-- **The derivative is a sum of interactions.** For `S` disjoint from `T`,
the derivative of `v` with respect to `T` at `S` is the sum of the subset
Möbius coefficients of the coalitions `T ∪ U`, `U ⊆ S`. At `S = ∅` it is the
coefficient of `T`; at `T = {u}` it is the conditional-effect identity of
`coalitionEffectReconstruction`. -/
theorem coalitionDerivative_eq (v : Finset I → ℝ) (T : Finset I) :
    ∀ S : Finset I, Disjoint S T →
      coalitionDerivative v T S = ∑ U ∈ S.powerset, coalitionInteraction v (T ∪ U) := by
  induction T using Finset.induction_on with
  | empty =>
    intro S _
    simp only [coalitionDerivative, powerset_empty, sum_singleton, sdiff_empty, card_empty,
      pow_zero, one_mul, union_empty, empty_union]
    exact (sum_powerset_coalitionInteraction v S).symm
  | @insert u T hu ih =>
    intro S hS
    have huS : u ∉ S := fun h => disjoint_left.mp hS h (mem_insert_self u T)
    have hST : Disjoint S T := disjoint_of_subset_right (subset_insert u T) hS
    have hS' : Disjoint (insert u S) T := disjoint_insert_left.mpr ⟨hu, hST⟩
    have step : coalitionDerivative v (insert u T) S =
        coalitionDerivative v T (insert u S) - coalitionDerivative v T S := by
      have plain : ∑ L ∈ T.powerset, (-1 : ℝ) ^ (insert u T \ L).card * v (S ∪ L) =
          -∑ L ∈ T.powerset, (-1 : ℝ) ^ (T \ L).card * v (S ∪ L) := by
        rw [← sum_neg_distrib]
        refine sum_congr rfl fun L hL => ?_
        have huL : u ∉ L := fun h => hu (mem_powerset.mp hL h)
        rw [insert_sdiff_of_notMem _ huL, card_insert_of_notMem (fun h => hu (mem_sdiff.mp h).1),
          pow_succ]
        ring
      have added : ∑ L ∈ T.powerset,
          (-1 : ℝ) ^ (insert u T \ insert u L).card * v (S ∪ insert u L) =
          ∑ L ∈ T.powerset, (-1 : ℝ) ^ (T \ L).card * v (insert u S ∪ L) := by
        refine sum_congr rfl fun L _ => ?_
        rw [insert_sdiff_insert, sdiff_insert_of_notMem hu, union_insert, insert_union]
      rw [coalitionDerivative, sum_powerset_insert hu, coalitionDerivative, coalitionDerivative,
        plain, added]
      ring
    rw [step, ih (insert u S) hS', ih S hST, sum_powerset_insert huS, add_sub_cancel_left]
    refine sum_congr rfl fun U _ => ?_
    rw [union_insert, insert_union]

end Derivative

section Values

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The probabilistic interaction index of `T` with weights `w` on the
coalitions outside `T`: the `w`-weighted sum of the derivatives of `v` with
respect to `T`. -/
def probabilisticInteraction (w : Finset I → ℝ) (v : Finset I → ℝ) (T : Finset I) : ℝ :=
  ∑ S ∈ (univ \ T).powerset, w S * coalitionDerivative v T S

/-- The coefficient of the coalition `U` in the probabilistic interaction index
of `T`: the `w`-mass of the coalitions outside `T` that contain `U \ T`, when
`T ⊆ U`, and `0` otherwise. -/
def interactionWeight (w : Finset I → ℝ) (T U : Finset I) : ℝ :=
  if T ⊆ U then ∑ S ∈ (univ \ T).powerset, if U \ T ⊆ S then w S else 0 else 0

/-- Reindexing the coalitions inside `S` by their union with a disjoint `T`. -/
private theorem sum_powerset_union_eq (g : Finset I → ℝ) {T S : Finset I} (h : Disjoint S T) :
    ∑ U ∈ S.powerset, g (T ∪ U) = ∑ U, if T ⊆ U ∧ U \ T ⊆ S then g U else 0 := by
  rw [← sum_filter]
  refine sum_nbij' (fun U => T ∪ U) (fun U => U \ T) ?_ ?_ ?_ ?_ ?_
  · intro U hU
    have hUS := mem_powerset.mp hU
    have hdis : Disjoint T U := (disjoint_of_subset_left hUS h).symm
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨subset_union_left, by rw [union_sdiff_cancel_left hdis]; exact hUS⟩
  · intro U hU
    exact mem_powerset.mpr (mem_filter.mp hU).2.2
  · intro U hU
    exact union_sdiff_cancel_left (disjoint_of_subset_left (mem_powerset.mp hU) h).symm
  · intro U hU
    exact union_sdiff_of_subset (mem_filter.mp hU).2.1
  · intro U _
    rfl

/-- **Probabilistic interaction indices are linear functionals of the Möbius
transform.** The index of `T` with weights `w` is
`∑_U interactionWeight w T U · d U`, where `d = coalitionInteraction v`. -/
theorem probabilisticInteraction_eq (w : Finset I → ℝ) (v : Finset I → ℝ) (T : Finset I) :
    probabilisticInteraction w v T = ∑ U, interactionWeight w T U * coalitionInteraction v U := by
  have hdis (S : Finset I) (hS : S ∈ (univ \ T).powerset) : Disjoint S T :=
    disjoint_of_subset_left (mem_powerset.mp hS) Finset.sdiff_disjoint
  calc probabilisticInteraction w v T
      = ∑ S ∈ (univ \ T).powerset, ∑ U,
          if T ⊆ U ∧ U \ T ⊆ S then w S * coalitionInteraction v U else 0 := by
        refine sum_congr rfl fun S hS => ?_
        rw [coalitionDerivative_eq v T S (hdis S hS),
          sum_powerset_union_eq (coalitionInteraction v) (hdis S hS), mul_sum]
        exact sum_congr rfl fun U _ => by split_ifs <;> ring
    _ = ∑ U, interactionWeight w T U * coalitionInteraction v U := by
        rw [sum_comm]
        refine sum_congr rfl fun U _ => ?_
        unfold interactionWeight
        by_cases hTU : T ⊆ U
        · rw [ite_eq_left hTU, sum_mul]
          refine sum_congr rfl fun S _ => ?_
          by_cases hUS : U \ T ⊆ S
          · rw [ite_eq_left ⟨hTU, hUS⟩, ite_eq_left hUS]
          · rw [ite_eq_right fun h => hUS h.2, ite_eq_right hUS, zero_mul]
        · rw [ite_eq_right hTU, zero_mul]
          exact sum_eq_zero fun S _ => ite_eq_right fun h => hTU h.1

/-! ### The Shapley interaction index -/

/-- The Shapley interaction index of `T` in its Möbius form,
`∑_{U ⊇ T} d U / (|U \ T| + 1)`. -/
def shapleyInteraction (v : Finset I → ℝ) (T : Finset I) : ℝ :=
  ∑ U, (if T ⊆ U then 1 / (((U \ T).card : ℝ) + 1) else 0) * coalitionInteraction v U

/-- At a singleton the Shapley interaction index is the Shapley value. -/
theorem shapleyInteraction_singleton (v : Finset I → ℝ) (i : I) :
    shapleyInteraction v {i} = Shapley.shapleyValue v i := by
  rw [shapleyInteraction, Shapley.shapleyValue, Spectrum.shapley]
  refine sum_congr rfl fun U _ => ?_
  by_cases hi : i ∈ U
  · have hc : ((U \ {i}).card : ℝ) + 1 = U.card := by
      have h1 : 1 ≤ U.card := card_pos.mpr ⟨i, hi⟩
      rw [card_sdiff_of_subset (singleton_subset_iff.mpr hi), card_singleton, Nat.cast_sub h1,
        Nat.cast_one]
      ring
    rw [ite_eq_left (singleton_subset_iff.mpr hi), ite_eq_left hi, hc]
    ring
  · rw [ite_eq_right (fun h => hi (singleton_subset_iff.mp h)), ite_eq_right hi, zero_mul]

end Values

end WhichStep.Basic.Patching

end

section

/-! ## Properties of the Shapley value on all games

The Shapley value is additive (`shapleyValue_add`), ignores constants (`shapleyValue_add_const`), and
pays a null player nothing on every game (`shapleyValue_of_null`), without the normalization
`v ∅ = 0` of the axioms.
-/

open Finset
open WhichStep.Basic.Sensitivity.Pivotality

namespace WhichStep.Basic.Patching

variable {I : Type*} [Fintype I] [DecidableEq I]

omit [Fintype I] in
theorem coalitionInteraction_add (v w : Finset I → ℝ) (T : Finset I) :
    coalitionInteraction (v + w) T = coalitionInteraction v T + coalitionInteraction w T := by
  simp [coalitionInteraction, mul_add, sum_add_distrib]

/-- The Shapley value is additive on all games. -/
theorem shapleyValue_add (v w : Finset I → ℝ) :
    Shapley.shapleyValue (v + w) = Shapley.shapleyValue v + Shapley.shapleyValue w := by
  funext i
  simp only [Shapley.shapleyValue, Spectrum.shapley, Pi.add_apply, coalitionInteraction_add,
    ← sum_add_distrib]
  refine sum_congr rfl fun S _ => ?_
  split_ifs <;> ring

/-- A constant game has Shapley value zero. -/
theorem shapleyValue_const (c : ℝ) : Shapley.shapleyValue (fun _ : Finset I => c) = 0 := by
  let e : Finset I → ℝ := fun S => if S = ∅ then c else 0
  have he : (fun _ : Finset I => c) = Spectrum.closed e := by
    funext S
    unfold Spectrum.closed
    rw [sum_eq_single ∅ (fun T _ hT => by simp [e, hT]) (by simp)]
    simp [e]
  funext i
  rw [he, Shapley.shapleyValue_closed]
  refine sum_eq_zero fun S _ => ?_
  split_ifs with hi
  · have : S ≠ ∅ := ne_empty_of_mem hi
    simp [e, this]
  · rfl

/-- Adding a constant leaves the Shapley value unchanged. -/
theorem shapleyValue_add_const (v : Finset I → ℝ) (c : ℝ) :
    Shapley.shapleyValue (fun S => v S + c) = Shapley.shapleyValue v := by
  have : (fun S => v S + c) = v + fun _ => c := rfl
  rw [this, shapleyValue_add, shapleyValue_const, add_zero]

/-- A null player has Shapley value zero, on every game. -/
theorem shapleyValue_of_null (v : Finset I → ℝ) {i : I} (h : NullPlayer v i) :
    Shapley.shapleyValue v i = 0 := by
  have norm : Shapley.shapleyValue (fun S => v S + -v ∅) i = 0 :=
    Shapley.shapleyValue_shapleyAxioms.null _ (by simp) i fun S => by
      rw [h S]
  rwa [shapleyValue_add_const] at norm

/-- The efficiency of the Shapley value on every game: the attributions add up to
the worth of the grand coalition minus that of the empty one. -/
theorem shapleyValue_sum (v : Finset I → ℝ) :
    ∑ i, Shapley.shapleyValue v i = v univ - v ∅ :=
  sum_shares_eq v

/-- The unanimity game of a nonempty `N` pays `1 / |N|` to each member of `N`. -/
theorem shapleyValue_unanimity {N : Finset I} {i : I} (hi : i ∈ N) :
    Shapley.shapleyValue (fun T => if N ⊆ T then (1 : ℝ) else 0) i = 1 / N.card := by
  rw [Shapley.axioms_unanimity Shapley.shapleyValue_shapleyAxioms ⟨i, hi⟩ 1 i, ite_eq_left hi]

omit [Fintype I] in
/-- Players outside the support of a game are null. -/
theorem nullPlayer_of_support {N : Finset I} {w : Finset I → ℝ} (hw : ∀ S, w S = w (S ∩ N))
    {i : I} (hi : i ∉ N) : NullPlayer w i := fun S => by
  rw [hw (insert i S), insert_inter_of_notMem hi, ← hw S]

end WhichStep.Basic.Patching

end
