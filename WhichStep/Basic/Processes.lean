module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import WhichStep.Basic.Numerics
public import WhichStep.Basic.Sequence

/-! # Chains with a common state, and runs that part -/

@[expose] public section

section

/-! ## Chains with a common reachable state

Suppose a finite chain stays inside a set of states from which a given state is reachable.
For state scores in `[0, 1]`, the expected averages converge to the same value from every
starting point in that set. The mean times to the common state bound a solution of the
Poisson equation for the score.
-/

namespace WhichStep.Basic.Processes

open Filter Matrix Topology
open Probability (IsRowStochastic)

universe u

variable {X : Type u}

/-- The state `w` can be reached from the state `z`: a number of steps of positive probability leads
from `z` to `w`. The number can be zero, so every state can be reached from itself. -/
def Reaches (P : X → X → ℝ) : X → X → Prop :=
  Relation.ReflTransGen fun z w => 0 < P z w

/-- `S` is a nonempty set of states that a run with the step law `P` cannot leave, and the state
`goal` can be reached from every state in `S`. -/
structure HasCommonState (P : X → X → ℝ) (S : Set X) (goal : X) : Prop where
  nonempty : S.Nonempty
  closed : ∀ z ∈ S, ∀ w, 0 < P z w → w ∈ S
  reaches : ∀ z ∈ S, Reaches P z goal

variable [Fintype X] [DecidableEq X]

/-- The probability that a run from the state `z` is not in the state `goal` at the start and not
after any of the first `n` steps. -/
noncomputable def avoidChance (P : X → X → ℝ) (goal : X) : ℕ → X → ℝ
  | 0, z => if z = goal then 0 else 1
  | n + 1, z => if z = goal then 0 else ∑ w, P z w * avoidChance P goal n w

/-- `d` is the mean number of steps that a run from the state `z` takes to the state `goal`. The
mean of a count is the sum over `n = 0, 1, 2, …` of the probability that the count is larger than
`n`. -/
def IsMeanSteps (P : X → X → ℝ) (goal z : X) (d : ℝ) : Prop :=
  HasSum (fun n => avoidChance P goal n z) d

/-- `ρ` is the average score of an endless run from the state `z`: the mean of the average score of
the first `n` states tends to `ρ`. The mean score of the state after `i` steps is
`((P ^ i) *ᵥ r) z`. -/
def IsLongAverage (P : Matrix X X ℝ) (r : X → ℝ) (z : X) (ρ : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (∑ i ∈ Finset.range n, ((P ^ i) *ᵥ r) z) / n) atTop (𝓝 ρ)

/-- If a finite chain stays in a set of states from which the same state is reachable, the
expected averages of a score in `[0, 1]` converge to a common limit `ρ`. The mean hitting
times `d z` are finite. A solution of `h = r - ρ + P h` on that set satisfies `h goal = 0`
and `-ρ * d z ≤ h z ≤ (1 - ρ) * d z`. -/
def CommonStatePoisson : Prop :=
  ∀ {X : Type u} [Fintype X] [DecidableEq X] (P : Matrix X X ℝ) (S : Set X) (goal : X) (r : X → ℝ),
    IsRowStochastic P → HasCommonState P S goal → (∀ z ∈ S, r z ∈ Set.Icc (0 : ℝ) 1) →
    ∃ (ρ : ℝ) (d h : X → ℝ), ρ ∈ Set.Icc (0 : ℝ) 1 ∧ (∀ z ∈ S, IsLongAverage P r z ρ) ∧
      (∀ z ∈ S, IsMeanSteps P goal z (d z)) ∧ h goal = 0 ∧
      (∀ z ∈ S, h z = r z - ρ + ∑ w, P z w * h w) ∧
      ∀ z ∈ S, -ρ * d z ≤ h z ∧ h z ≤ (1 - ρ) * d z

end WhichStep.Basic.Processes

end

section

/-! ## Chains that can always get back to one state: proof -/

namespace WhichStep.Basic.Processes

open Filter Finset Matrix Topology
open Probability (IsRowStochastic)

universe u

variable {X : Type u} [Fintype X] {P : Matrix X X ℝ} {S : Set X} {goal : X}

omit [Fintype X] in
/-- The common state is one of the states of the set. -/
theorem HasCommonState.goal_mem (common : HasCommonState P S goal) : goal ∈ S := by
  obtain ⟨⟨z, hz⟩, closed, reaches⟩ := common
  have path := reaches z hz
  clear reaches
  induction path with
  | refl => exact hz
  | tail _ step ih => exact closed _ ih _ step

/-- The mean after one step of a function that is not negative on `S` is not negative. -/
private theorem mean_nonneg (rows : IsRowStochastic P) (common : HasCommonState P S goal)
    {u : X → ℝ} (hu : ∀ z ∈ S, 0 ≤ u z) {z : X} (hz : z ∈ S) : 0 ≤ ∑ w, P z w * u w := by
  refine sum_nonneg fun w _ => ?_
  rcases (rows.nonneg z w).eq_or_lt with none | pos
  · rw [← none, zero_mul]
  · exact mul_nonneg pos.le (hu w (common.closed z hz w pos))

/-- **Minimum principle.** Let `S` be a set of states that a run cannot leave, and let `goal` be
reachable from every state in `S`. If `u` is at least its mean after one step in every state of `S`
except `goal`, and `u goal` is not negative, then `u` is not negative on `S`. -/
theorem nonneg_of_mean_le (rows : IsRowStochastic P) (common : HasCommonState P S goal)
    {u : X → ℝ} (atGoal : 0 ≤ u goal)
    (mean : ∀ z ∈ S, z ≠ goal → ∑ w, P z w * u w ≤ u z) {z : X} (hz : z ∈ S) : 0 ≤ u z := by
  obtain ⟨m, hm, least⟩ := Set.exists_min_image S u S.toFinite ⟨z, hz⟩
  refine le_trans ?_ (least z hz)
  by_contra! neg
  have spread {w : X} (path : Reaches P m w) : w ∈ S ∧ u w = u m := by
    induction path with
    | refl => exact ⟨hm, rfl⟩
    | @tail b c _ step ih =>
      obtain ⟨hb, same⟩ := ih
      have hc := common.closed b hb c step
      refine ⟨hc, (least c hc).antisymm' ?_⟩
      have apart : b ≠ goal := by
        rintro rfl
        linarith
      have term (w : X) : 0 ≤ P b w * (u w - u m) := by
        rcases (rows.nonneg b w).eq_or_lt with zero | pos
        · rw [← zero, zero_mul]
        · exact mul_nonneg pos.le (sub_nonneg.mpr (least w (common.closed b hb w pos)))
      have total : ∑ w, P b w * (u w - u m) ≤ 0 := by
        have := mean b hb apart
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, rows.sum_eq_one, one_mul]
        linarith
      have one := (single_le_sum (fun w _ => term w) (mem_univ c)).trans total
      by_contra! more
      exact absurd one (not_le.mpr (mul_pos step (sub_pos.mpr more)))
  have := (spread (common.reaches m hm)).2
  linarith

variable [DecidableEq X]

/-- The Poisson equation as a linear map. The value of `f` at `goal` plays the part of the average
`ρ`, and the other values are those of `h`, with `h goal = 0`. -/
private noncomputable def poissonMap (P : Matrix X X ℝ) (S : Set X) (goal : X) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f := by
    classical
    exact fun z => if z ∈ S then
      Function.update f goal 0 z + f goal - ∑ w, P z w * Function.update f goal 0 w else f z
  map_add' f g := by
    funext z
    have split (w : X) : Function.update (f + g) goal 0 w =
        Function.update f goal 0 w + Function.update g goal 0 w := by
      by_cases hw : w = goal <;> simp [hw]
    by_cases hz : z ∈ S
    · simp only [hz, ite_true, split, mul_add, sum_add_distrib, Pi.add_apply]
      ring
    · simp [hz]
  map_smul' c f := by
    funext z
    have split (w : X) : Function.update (c • f) goal 0 w = c * Function.update f goal 0 w := by
      by_cases hw : w = goal <;> simp [hw]
    by_cases hz : z ∈ S
    · simp only [hz, ite_true, split, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sub,
        mul_add, mul_sum]
      congr 1
      exact sum_congr rfl fun w _ => by ring
    · simp [hz]

/-- The equation for the mean number of steps to `goal` as a linear map. -/
private noncomputable def stepsMap (P : Matrix X X ℝ) (S : Set X) (goal : X) :
    (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun f := by
    classical
    exact fun z => if z ∈ S ∧ z ≠ goal then f z - ∑ w, P z w * f w else f z
  map_add' f g := by
    funext z
    by_cases hz : z ∈ S ∧ z ≠ goal
    · simp only [hz, ne_eq, not_false_eq_true, and_self, ite_true, mul_add, sum_add_distrib,
        Pi.add_apply]
      ring
    · simp [hz]
  map_smul' c f := by
    funext z
    by_cases hz : z ∈ S ∧ z ≠ goal
    · simp only [hz, ne_eq, not_false_eq_true, and_self, ite_true, Pi.smul_apply, smul_eq_mul,
        RingHom.id_apply, mul_sub, mul_sum]
      congr 1
      exact sum_congr rfl fun w _ => by ring
    · simp [hz]

/-- The probability of missing `goal` is not negative. -/
theorem avoidChance_nonneg (rows : IsRowStochastic P) (n : ℕ) (z : X) :
    0 ≤ avoidChance P goal n z := by
  induction n generalizing z with
  | zero => simp only [avoidChance]; split <;> norm_num
  | succ n ih =>
    simp only [avoidChance]
    split
    · exact le_rfl
    · exact sum_nonneg fun w _ => mul_nonneg (rows.nonneg z w) (ih w)

section Solutions

variable (rows : IsRowStochastic P) (common : HasCommonState P S goal)
include rows common

/-- The Poisson equation has a solution on `S`. -/
private theorem exists_poisson (r : X → ℝ) :
    ∃ (ρ : ℝ) (h : X → ℝ), h goal = 0 ∧ ∀ z ∈ S, h z = r z - ρ + ∑ w, P z w * h w := by
  have hgoal := common.goal_mem
  have injective : Function.Injective (poissonMap P S goal) := by
    refine (injective_iff_map_eq_zero (poissonMap P S goal).toAddMonoidHom).mpr fun f zero => ?_
    set h := Function.update f goal 0 with hh
    have h0 : h goal = 0 := by simp [hh]
    have eq (z : X) (hz : z ∈ S) : h z + f goal - ∑ w, P z w * h w = 0 := by
      have := congrFun zero z
      simpa [poissonMap, hz] using this
    have up (low : f goal ≤ 0) : ∀ z ∈ S, 0 ≤ h z := fun z hz =>
      nonneg_of_mean_le rows common h0.ge (fun z hz _ => by linarith [eq z hz]) hz
    have down (high : 0 ≤ f goal) : ∀ z ∈ S, 0 ≤ (-h) z := fun z hz =>
      nonneg_of_mean_le rows common (by simp [h0])
        (fun z hz _ => by
          simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
          linarith [eq z hz]) hz
    have zeroAvg : f goal = 0 := by
      rcases le_total (f goal) 0 with low | high
      · have := mean_nonneg rows common (up low) hgoal
        linarith [eq goal hgoal]
      · have := mean_nonneg rows common (down high) hgoal
        simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at this
        linarith [eq goal hgoal]
    funext z
    by_cases hz : z ∈ S
    · by_cases hg : z = goal
      · rw [hg, zeroAvg]; rfl
      · have one := up zeroAvg.le z hz
        have two := down zeroAvg.ge z hz
        have : h z = f z := by simp [hh, hg]
        rw [← this]
        exact (neg_nonneg.mp two).antisymm one
    · have := congrFun zero z
      simpa [poissonMap, hz] using this
  obtain ⟨f, hf⟩ := LinearMap.injective_iff_surjective.mp injective r
  refine ⟨f goal, Function.update f goal 0, by simp, fun z hz => ?_⟩
  have := congrFun hf z
  simp only [poissonMap, LinearMap.coe_mk, AddHom.coe_mk, hz, ite_true] at this
  linarith

/-- The mean number of steps to `goal` is finite. It is zero at `goal`, and at every other state of
`S` it is one more than its mean after one step. -/
private theorem exists_meanSteps :
    ∃ d : X → ℝ, (∀ z ∈ S, IsMeanSteps P goal z (d z)) ∧ d goal = 0 ∧
      ∀ z ∈ S, z ≠ goal → d z = 1 + ∑ w, P z w * d w := by
  have atGoal (n : ℕ) : avoidChance P goal n goal = 0 := by cases n <;> simp [avoidChance]
  have injective : Function.Injective (stepsMap P S goal) := by
    refine (injective_iff_map_eq_zero (stepsMap P S goal).toAddMonoidHom).mpr fun f zero => ?_
    have eq (z : X) (hz : z ∈ S) (hg : z ≠ goal) : f z - ∑ w, P z w * f w = 0 := by
      have := congrFun zero z
      simpa [stepsMap, hz, hg] using this
    have f0 : f goal = 0 := by
      have := congrFun zero goal
      simpa [stepsMap] using this
    funext z
    by_cases hz : z ∈ S
    · have one : 0 ≤ f z := nonneg_of_mean_le rows common f0.ge
        (fun z hz hg => by linarith [eq z hz hg]) hz
      have two : 0 ≤ (-f) z := nonneg_of_mean_le rows common (by simp [f0])
        (fun z hz hg => by
          simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
          linarith [eq z hz hg]) hz
      exact (neg_nonneg.mp two).antisymm one
    · have := congrFun zero z
      simpa [stepsMap, hz] using this
  classical
  obtain ⟨e, he⟩ := LinearMap.injective_iff_surjective.mp injective
    fun z => if z ∈ S ∧ z ≠ goal then 1 else 0
  have e0 : e goal = 0 := by
    have := congrFun he goal
    simpa [stepsMap] using this
  have eEq (z : X) (hz : z ∈ S) (hg : z ≠ goal) : e z = 1 + ∑ w, P z w * e w := by
    have := congrFun he z
    simp only [stepsMap, LinearMap.coe_mk, AddHom.coe_mk, hz, hg, ne_eq, not_false_eq_true,
      and_self, ite_true] at this
    linarith
  have partialSum (n : ℕ) : ∀ z ∈ S, ∑ i ∈ range n, avoidChance P goal i z ≤ e z := by
    induction n with
    | zero =>
      intro z hz
      simpa using nonneg_of_mean_le rows common e0.ge
        (fun z hz hg => by linarith [eEq z hz hg]) hz
    | succ n ih =>
      intro z hz
      by_cases hg : z = goal
      · rw [hg, e0]
        exact (sum_eq_zero fun i _ => atGoal i).le
      · rw [sum_range_succ']
        simp only [avoidChance, hg, ite_false]
        rw [sum_comm, eEq z hz hg, add_comm]
        refine add_le_add_right (sum_le_sum fun w _ => ?_) 1
        rw [← mul_sum]
        rcases (rows.nonneg z w).eq_or_lt with none | pos
        · rw [← none, zero_mul, zero_mul]
        · exact mul_le_mul_of_nonneg_left (ih w (common.closed z hz w pos)) pos.le
  have summable (z : X) (hz : z ∈ S) : Summable fun n => avoidChance P goal n z :=
    summable_of_sum_range_le (fun n => avoidChance_nonneg rows n z) fun n => partialSum n z hz
  refine ⟨fun z => ∑' n, avoidChance P goal n z, fun z hz => (summable z hz).hasSum, ?_, ?_⟩
  · simp [atGoal]
  · intro z hz hg
    dsimp only
    rw [(summable z hz).tsum_eq_zero_add]
    simp only [avoidChance, hg, ite_false]
    congr 1
    have each (w : X) : Summable fun n => P z w * avoidChance P goal n w := by
      rcases (rows.nonneg z w).eq_or_lt with none | pos
      · simp only [← none, zero_mul]
        exact summable_zero
      · exact (summable w (common.closed z hz w pos)).mul_left _
    rw [Summable.tsum_finsetSum fun w _ => each w]
    exact sum_congr rfl fun w _ => tsum_mul_left

end Solutions

/-- The sum of the mean scores of the first `n` states, from a solution of the Poisson equation. -/
private theorem sum_mean_scores (rows : IsRowStochastic P) (common : HasCommonState P S goal)
    {r h : X → ℝ} {ρ : ℝ}
    (eq : ∀ z ∈ S, h z = r z - ρ + ∑ w, P z w * h w) (n : ℕ) {z : X} (hz : z ∈ S) :
    ∑ i ∈ range n, ((P ^ i) *ᵥ r) z = n * ρ + (h z - ((P ^ n) *ᵥ h) z) := by
  have next (i : ℕ) (f : X → ℝ) (z : X) :
      ((P ^ (i + 1)) *ᵥ f) z = ∑ w, P z w * ((P ^ i) *ᵥ f) w := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    rfl
  have term (i : ℕ) : ∀ z ∈ S,
      ((P ^ i) *ᵥ r) z = ((P ^ i) *ᵥ h) z - ((P ^ (i + 1)) *ᵥ h) z + ρ := by
    induction i with
    | zero =>
      intro z hz
      rw [next]
      simp only [pow_zero, one_mulVec]
      linarith [eq z hz]
    | succ i ih =>
      intro z hz
      rw [next i r, next i h, next (i + 1) h, ← sum_sub_distrib]
      have : ρ = ∑ w, P z w * ρ := by rw [← sum_mul, rows.sum_eq_one, one_mul]
      rw [this, ← sum_add_distrib]
      refine sum_congr rfl fun w _ => ?_
      rcases (rows.nonneg z w).eq_or_lt with none | pos
      · simp [← none]
      · rw [ih w (common.closed z hz w pos)]
        ring
  rw [sum_congr rfl fun i _ => term i z hz, sum_add_distrib, sum_range_sub']
  simp only [pow_zero, one_mulVec, sum_const, card_range, nsmul_eq_mul]
  ring

/-- A solution of the Poisson equation gives the average score of an endless run. -/
theorem isLongAverage_of_poisson (rows : IsRowStochastic P)
    (common : HasCommonState P S goal) {r h : X → ℝ} {ρ : ℝ}
    (eq : ∀ z ∈ S, h z = r z - ρ + ∑ w, P z w * h w) {z : X} (hz : z ∈ S) :
    IsLongAverage P r z ρ := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ w, |h w| ≤ B :=
    ⟨∑ w, |h w|, fun w => single_le_sum (fun v _ => abs_nonneg (h v)) (mem_univ w)⟩
  have bound (n : ℕ) (w : X) : |((P ^ n) *ᵥ h) w| ≤ B := by
    induction n generalizing w with
    | zero => simpa using hB w
    | succ n ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      calc |∑ v, P w v * ((P ^ n) *ᵥ h) v| ≤ ∑ v, |P w v * ((P ^ n) *ᵥ h) v| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ v, P w v * B := sum_le_sum fun v _ => by
            rw [abs_mul, abs_of_nonneg (rows.nonneg w v)]
            exact mul_le_mul_of_nonneg_left (ih v) (rows.nonneg w v)
        _ = B := by rw [← sum_mul, rows.sum_eq_one, one_mul]
  rw [IsLongAverage, tendsto_iff_dist_tendsto_zero]
  have small : Tendsto (fun n : ℕ => 2 * B / n) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat (2 * B)
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ small
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [sum_mean_scores rows common eq n hz, Real.dist_eq]
  have : (n * ρ + (h z - ((P ^ n) *ᵥ h) z)) / n - ρ = (h z - ((P ^ n) *ᵥ h) z) / n := by
    field_simp
    ring
  rw [this, abs_div, abs_of_pos hn']
  refine div_le_div_of_nonneg_right ?_ hn'.le
  calc |h z - ((P ^ n) *ᵥ h) z| ≤ |h z| + |((P ^ n) *ᵥ h) z| := abs_sub _ _
    _ ≤ 2 * B := by linarith [hB z, bound n z]

/-- **One state that can be reached from all others.** -/
theorem commonStatePoisson : CommonStatePoisson.{u} := by
  intro X _ _ P S goal r rows common score
  have hgoal := common.goal_mem
  obtain ⟨ρ, h, h0, eq⟩ := exists_poisson rows common r
  obtain ⟨d, hd, d0, dEq⟩ := exists_meanSteps rows common
  have low : 0 ≤ ρ := by
    by_contra! neg
    have up : ∀ z ∈ S, 0 ≤ h z := fun z hz => nonneg_of_mean_le rows common h0.ge
      (fun z hz _ => by linarith [eq z hz, (score z hz).1]) hz
    linarith [eq goal hgoal, mean_nonneg rows common up hgoal, (score goal hgoal).1]
  have high : ρ ≤ 1 := by
    by_contra! more
    have down : ∀ z ∈ S, 0 ≤ (-h) z := fun z hz =>
      nonneg_of_mean_le rows common (by simp [h0])
        (fun z hz _ => by
          simp only [Pi.neg_apply, mul_neg, sum_neg_distrib]
          linarith [eq z hz, (score z hz).2]) hz
    have := mean_nonneg rows common down hgoal
    simp only [Pi.neg_apply, mul_neg, sum_neg_distrib] at this
    linarith [eq goal hgoal, (score goal hgoal).2]
  refine ⟨ρ, d, h, ⟨low, high⟩, fun z hz => isLongAverage_of_poisson rows common eq hz, hd, h0, eq,
    fun z hz => ⟨?_, ?_⟩⟩
  · have key : 0 ≤ h z + ρ * d z := by
      refine nonneg_of_mean_le (u := fun w => h w + ρ * d w) rows common (by simp [h0, d0])
        (fun z hz hg => ?_) hz
      have : ∑ w, P z w * (h w + ρ * d w) = ∑ w, P z w * h w + ρ * ∑ w, P z w * d w := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [this, dEq z hz hg]
      linarith [eq z hz, (score z hz).1]
    linarith
  · have key : 0 ≤ (1 - ρ) * d z - h z := by
      refine nonneg_of_mean_le (u := fun w => (1 - ρ) * d w - h w) rows common
        (by simp [h0, d0]) (fun z hz hg => ?_) hz
      have : ∑ w, P z w * ((1 - ρ) * d w - h w) =
          (1 - ρ) * ∑ w, P z w * d w - ∑ w, P z w * h w := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun w _ => by ring
      rw [this, dEq z hz hg]
      linarith [eq z hz, (score z hz).2]
    linarith

/-- The expected average score tends to the same limit `ρ` from every state in `S`.
Let `D` be the largest mean hitting time of the common state. The Poisson equation has a
solution on `S` taking values between `-ρ * D` and `(1 - ρ) * D`. -/
theorem exists_poisson_range (rows : IsRowStochastic P) (common : HasCommonState P S goal)
    {r : X → ℝ} (score : ∀ z ∈ S, r z ∈ Set.Icc (0 : ℝ) 1) :
    ∃ (ρ D : ℝ) (φ : X → ℝ), (∀ z ∈ S, IsLongAverage P r z ρ) ∧
      IsGreatest {d | ∃ z ∈ S, IsMeanSteps P goal z d} D ∧ 0 ≤ D ∧
      (∀ z ∈ S, φ z = r z - ρ + ∑ w, P z w * φ w) ∧ ∀ z, φ z ∈ Set.Icc (-ρ * D) (-ρ * D + D) := by
  classical
  obtain ⟨ρ, d, h, ⟨low, high⟩, average, steps, -, eq, bounds⟩ :=
    commonStatePoisson P S goal r rows common score
  obtain ⟨m, hm, most⟩ := Set.exists_max_image S d S.toFinite common.nonempty
  have nonneg (z : X) (hz : z ∈ S) : 0 ≤ d z :=
    (steps z hz).nonneg fun n => avoidChance_nonneg rows n z
  have hD := nonneg m hm
  refine ⟨ρ, d m, fun z => if z ∈ S then h z else 0, average, ⟨⟨m, hm, steps m hm⟩, ?_⟩, hD, ?_,
    fun z => ?_⟩
  · rintro d' ⟨z, hz, hd'⟩
    exact (hd'.unique (steps z hz)).trans_le (most z hz)
  · intro z hz
    simp only [hz, ite_true]
    rw [eq z hz]
    congr 1
    refine sum_congr rfl fun w _ => ?_
    rcases (rows.nonneg z w).eq_or_lt with none | pos
    · rw [← none, zero_mul, zero_mul]
    · rw [ite_eq_left (common.closed z hz w pos)]
  · by_cases hz : z ∈ S
    · simp only [hz, ite_true]
      have up : (1 - ρ) * d z ≤ (1 - ρ) * d m :=
        mul_le_mul_of_nonneg_left (most z hz) (sub_nonneg.mpr high)
      have down : ρ * d z ≤ ρ * d m := mul_le_mul_of_nonneg_left (most z hz) low
      constructor <;> linarith [(bounds z hz).1, (bounds z hz).2]
    · simp only [hz, ite_false]
      have one := mul_nonneg low hD
      have two := mul_nonneg (sub_nonneg.mpr high) hD
      constructor <;> linarith

end WhichStep.Basic.Processes

end

section

namespace WhichStep.Basic.Processes

open MeasureTheory

/-- Potential histories before any of the first `n` replies. -/
abbrev AuditHistory (V : Type*) (n : ℕ) := Σ k : Fin n, Fin k.val → V

end WhichStep.Basic.Processes

end

section

/-! ## The expected statistic after some steps of a kernel -/

namespace WhichStep.Basic.Processes

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Expected statistic after n steps under a kernel on token histories.
The kernel may be substochastic, as it is on surviving paired histories. -/
def walk (w : Sequence.TokenKernel V) (g : List V → ℝ) : ℕ → List V → ℝ
  | 0, h => g h
  | t+1, h => ∑ v, w h v * walk w g t (h ++ [v])

-- `sum_cons` lives in `WhichStep.Basic.Sequence`.

omit [DecidableEq V] in
theorem walk_eq_trace (w : Sequence.TokenKernel V) (g : List V → ℝ) (n : ℕ) (h : List V) :
    walk w g n h = ∑ x, Sequence.traceMass w h n x * g (h ++ List.ofFn x) := by
  induction n generalizing h with
  | zero => simp [walk, Sequence.traceMass]
  | succ n ih =>
    rw [Sequence.sum_cons]
    simp only [walk, ih, Finset.mul_sum, Sequence.traceMass, Fin.cons_zero, Fin.tail_cons,
      List.ofFn_succ, Fin.cons_succ, List.append_assoc, List.cons_append, List.nil_append,
      mul_assoc]

end WhichStep.Basic.Processes

end

section

/-! ## Two rows of cells on one uniform number

A row of cumulative cuts divides `[0, 1)` into cells (`Cuts`). One uniform number that is read with
two rows of cuts gives a coupling of the two laws of the cells (`uniform_coupling`). The two cells
differ with probability at most the sum of the distances of the cuts (`uniform_hazard_bound`).
-/

noncomputable section

namespace WhichStep.Basic.Processes

open MeasureTheory
open Probability (IsCoupling disagreement disagreement_eq)

/-- Cumulative cuts can coincide, covering masked/zero-width tokens. -/
structure Cuts (n : ℕ) where
  F : ℕ → ℝ
  start : F 0 = 0
  finish : F n = 1
  mono : Monotone F

def Cuts.mass (p : Cuts n) (i : Fin n) := p.F (i.val+1) - p.F i.val

def uniformCell (p q : Cuts n) (i j : Fin n) :=
  volume.real (Set.Ico (p.F i) (p.F (i.val+1)) ∩ Set.Ico (q.F j) (q.F (j.val+1)))

private theorem cuts_total (p : Cuts n) : ∑ i, p.mass i = 1 := by
  rw [show (∑ i, p.mass i) = ∑ k ∈ Finset.range n, (p.F (k+1) - p.F k) from
    Fin.sum_univ_eq_sum_range (fun j => p.F (j+1)-p.F j) n,Finset.sum_range_sub,p.start,p.finish]
  norm_num

private theorem row (p q : Cuts n) (i : Fin n) : ∑ j, uniformCell p q i j = p.mass i := by
  let clip := fun x => max (p.F i) (min (p.F (i.val+1)) x)
  have lo : 0 ≤ p.F i := p.start ▸ p.mono (Nat.zero_le _)
  have hi : p.F (i.val+1) ≤ 1 := p.finish ▸ p.mono i.isLt
  have ends := p.mono (Nat.le_succ i.val)
  have term (j : Fin n) : uniformCell p q i j = clip (q.F (j.val+1)) - clip (q.F j) := by
    simp only [uniformCell,Set.Ico_inter_Ico,Real.volume_real_Ico,clip]
    have := q.mono (Nat.le_succ j.val)
    grind
  simp_rw [term]
  rw [Fin.sum_univ_eq_sum_range (fun j => clip (q.F (j+1)) - clip (q.F j)),Finset.sum_range_sub
    (fun k => clip (q.F k)),q.start,q.finish]
  simp only [clip,Cuts.mass]
  grind

theorem uniform_coupling (p q : Cuts n) : IsCoupling p.mass q.mass (uniformCell p q) := by
  refine ⟨fun _ _ => measureReal_nonneg,row p q,fun j => ?_⟩
  simpa only [uniformCell,Set.inter_comm] using row q p j

theorem uniform_hazard_bound {n : ℕ} (p q : Cuts n) :
    disagreement (uniformCell p q) ≤ ∑ k ∈ Finset.range n, |p.F k-q.F k| := by
  rw [disagreement_eq (uniform_coupling p q),cuts_total]
  have diag (k : Fin n) : uniformCell p q k k = max 0 (min (p.F (k.val+1)) (q.F (k.val+1)) -
      max (p.F k.val) (q.F k.val)) := by simp [uniformCell,Set.Ico_inter_Ico,Real.volume_real_Ico,max_comm]
  simp_rw [diag]
  rw [Fin.sum_univ_eq_sum_range (fun k => max 0 (min (p.F (k+1)) (q.F (k+1)) - max (p.F k) (q.F k))) n,
    ← Numerics.Quantile.fragility_overlap n p.F q.F p.start p.finish]
  exact Numerics.Quantile.fragility_bound _ _ _ (p.start.trans q.start.symm) (p.finish.trans q.finish.symm)

end WhichStep.Basic.Processes

end

end
