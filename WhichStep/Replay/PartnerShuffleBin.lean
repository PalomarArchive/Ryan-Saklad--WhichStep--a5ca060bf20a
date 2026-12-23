module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import WhichStep.Basic.Sampling

/-! # Equal bins for a uniform random seed

The inverse-CDF cells use the half-open convention. Assigning the remaining endpoint
to the final cell gives a diameter estimate valid at every point of the closed interval.
-/

@[expose] public section

namespace WhichStep.Replay.ContinuousPartners

open Basic.Sampling Basic.Probability
open MeasureTheory Set
open scoped unitInterval

noncomputable section

namespace Shuffle

variable {N : ℕ}

/-- A half-open slice of the seed interval. -/
def slice (l w : ℝ) : Set I := {x | l ≤ (x : ℝ) ∧ (x : ℝ) < l + w}

theorem measurable_slice (l w : ℝ) : MeasurableSet (slice l w) :=
  measurable_subtype_coe measurableSet_Ico

theorem slice_mass {l w : ℝ} (hl : 0 ≤ l) (hw : 0 ≤ w) (hi : l + w ≤ 1) :
    volume.real (slice l w) = w := by
  have image : Subtype.val '' slice l w = Ico l (l + w) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, hl.trans hx.1, hx.2.le.trans hi⟩, hx, rfl⟩
  rw [measureReal_def, unitInterval.volume_apply, image, Real.volume_Ico,
    add_sub_cancel_left, ENNReal.toReal_ofReal hw]

theorem end_mass (p : Fin N → ℝ) : cumulative p N = ∑ a, p a := by
  simp [cumulative]

/-- A slice with a prescribed total width can itself be subdivided by cumulative sums. -/
theorem hit {p : Fin N → ℝ} {v : ℝ} (lo : 0 ≤ v) (hi : v < ∑ a, p a) :
    ∃ a, inverseCell p v a := by
  have end' : v < cumulative p N := by rwa [end_mass]
  have ex : ∃ k, v < cumulative p k := ⟨N, end'⟩
  have pos : 0 < Nat.find ex := by
    by_contra! hn
    have h := Nat.find_spec ex
    rw [Nat.eq_zero_of_le_zero hn, cumulative_start] at h
    exact lo.not_gt h
  have le := Nat.find_min' ex end'
  refine ⟨⟨Nat.find ex - 1, by omega⟩, le_of_not_gt (Nat.find_min ex (by dsimp; omega)), ?_⟩
  change v < cumulative p (Nat.find ex - 1 + 1)
  rw [Nat.sub_add_cancel pos]
  exact Nat.find_spec ex

variable [NeZero N]

/-- Left endpoint of bin `a`. -/
def base (a : Fin N) := cumulative (uniformVec (Fin N)) a.val

theorem base_nonneg (a : Fin N) : 0 ≤ base a :=
  cumulative_nonneg _ isProbVec_uniformVec.nonneg _

omit [NeZero N] in
theorem next (a : Fin N) :
    cumulative (uniformVec (Fin N)) (a.val + 1) = base a + (N : ℝ)⁻¹ := by
  have h := cumulative_step (uniformVec (Fin N)) a
  rw [uniformVec_apply, Fintype.card_fin, one_div] at h
  unfold base
  linarith

theorem top (a : Fin N) : base a + (N : ℝ)⁻¹ ≤ 1 := by
  rw [← next]
  exact cumulative_le_one _ isProbVec_uniformVec _

theorem in_bin (x : I) (hx : x ≠ 1) :
    ∃ a : Fin N, x ∈ slice (base a) (N : ℝ)⁻¹ := by
  have lt : (x : ℝ) < 1 := lt_of_le_of_ne x.2.2 fun eq => hx (Subtype.ext eq)
  obtain ⟨a, ha⟩ := hit (p := uniformVec (Fin N)) x.2.1
    (by rwa [isProbVec_uniformVec.sum_eq_one])
  exact ⟨a, ha.1, by rw [← next]; exact ha.2⟩

end Shuffle

open Shuffle

/-- The equal-width bin containing a seed. The point 1 is in the last bin. -/
def bin (N : ℕ) [NeZero N] (x : I) : Fin N :=
  if h : x = 1 then ⟨N - 1, by have := NeZero.ne N; omega⟩ else (in_bin x h).choose

variable {N : ℕ} [NeZero N]

theorem bin_iff {x : I} (hx : x ≠ 1) (a : Fin N) :
    bin N x = a ↔ x ∈ slice (base a) (N : ℝ)⁻¹ := by
  rw [bin, dite_eq_right hx]
  have cell (b : Fin N) (h : x ∈ slice (base b) (N : ℝ)⁻¹) :
      inverseCell (uniformVec (Fin N)) x b := ⟨h.1, by rw [next]; exact h.2⟩
  have h := (in_bin (N := N) x hx).choose_spec
  exact ⟨fun eq => eq ▸ h, fun ha =>
    inverseCell_unique _ isProbVec_uniformVec.nonneg (cell _ h) (cell _ ha)⟩

@[fun_prop]
theorem measurable_bin (N : ℕ) [NeZero N] : Measurable (bin N) := by
  apply measurable_to_countable'
  intro a
  have eq : bin N ⁻¹' {a} =
      (slice (base a) (N : ℝ)⁻¹ \ {1}) ∪ (if bin N 1 = a then {1} else ∅) := by
    ext x
    by_cases hx : x = 1
    · subst x
      split <;> simp_all
    · split <;> simp [hx, bin_iff hx]
  rw [eq]
  exact ((measurable_slice _ _).diff (measurableSet_singleton _)).union
    (by split <;> simp)

theorem bin_mass (a : Fin N) : volume.real (bin N ⁻¹' {a}) = (N : ℝ)⁻¹ := by
  have eq : bin N ⁻¹' {a} =ᵐ[volume] slice (base a) (N : ℝ)⁻¹ := by
    filter_upwards [Measure.ae_ne volume (1 : I)] with x hx
    exact bin_iff hx a
  rw [measureReal_def, measure_congr eq]
  exact slice_mass (base_nonneg a) (by positivity) (Shuffle.top a)

private theorem bin_bounds (x : I) :
    base (bin N x) ≤ (x : ℝ) ∧ (x : ℝ) ≤ base (bin N x) + (N : ℝ)⁻¹ := by
  by_cases hx : x = 1
  · subst x
    have last : (bin N 1).val + 1 = N := by
      rw [bin, dite_eq_left rfl]
      exact Nat.sub_add_cancel (Nat.pos_of_ne_zero (NeZero.ne N))
    exact ⟨(le_add_of_nonneg_right (by positivity)).trans (Shuffle.top _), by
      rw [← next, last, end_mass, isProbVec_uniformVec.sum_eq_one]; exact le_rfl⟩
  · have h := (bin_iff hx (bin N x)).mp rfl
    exact ⟨h.1, h.2.le⟩

theorem dist_le_of_bin_eq {x y : I} (h : bin N x = bin N y) :
    dist x y ≤ (N : ℝ)⁻¹ := by
  have left := bin_bounds (N := N) x
  have right := bin_bounds (N := N) y
  rw [h] at left
  rw [Subtype.dist_eq, Real.dist_eq, abs_le]
  constructor <;> linarith

end

end WhichStep.Replay.ContinuousPartners
