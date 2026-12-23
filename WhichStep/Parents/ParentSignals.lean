module

public import WhichStep.Parents.ParentBisection

/-! # The chance of a new certificate

If an unknown input is pivotal, fixing any first completion leaves at least one pattern on
the common support that gives a disagreement. A uniform setting hits this entire fibre with
probability `2^(-|S|)`, irrespective of the number of irrelevant variables.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

variable {I Y U : Type*} [Fintype I] [DecidableEq I] [DecidableEq Y]
  {f : (I → Bool) → Y} {S R : Finset I} {i : I}

/-- For each fixed completion there is a second setting giving different labels. -/
theorem exists_disagreement (pivot : Pivotal f i) (unknown : i ∉ R) (x : I → Bool) :
    ∃ y, f y ≠ f (R.piecewise y x) := by
  by_contra! none
  apply pivot
  intro y z eq
  have same : R.piecewise y x = R.piecewise z x := by
    funext j
    by_cases hj : j ∈ R
    · simp only [piecewise_eq_of_mem _ _ _ hj]
      exact eq j (show j ≠ i from fun h => unknown (h ▸ hj))
    · simp [hj]
  exact (none y).trans ((congrArg f same).trans (none z).symm)

/-- The mass of all completions of any one pattern on `S`. -/
theorem uniform_pattern_mass (S : Finset I) (y : I → Bool) :
    lawOn (A := fun _ : I => Bool) (uniformVec (I → Bool)) S y = 1 / 2 ^ #S := by
  rw [lawOn_eq_pushMass]
  have h := congrFun (pushMass_restrict_uniformVec (V := fun _ : I => Bool)
    (fun i => i ∈ S)) (fun j => y j)
  unfold Finset.restrict
  simp [pushMass] at h ⊢
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro z _
  split_ifs <;> rfl

/-- The conditional chance of a disagreement for a fixed unit and first completion. -/
noncomputable def hitMass (f : (I → Bool) → Y) (R : Finset I) (x : I → Bool) : ℝ :=
  ∑ y, if f y ≠ f (R.piecewise y x) then uniformVec (I → Bool) y else 0

theorem hitMass_nonneg (f : (I → Bool) → Y) (R : Finset I) (x : I → Bool) :
    0 ≤ hitMass f R x := by
  apply sum_nonneg
  intro y _
  split
  · exact (uniformVec_pos _).le
  · exact le_rfl

/-- The lower bound on a pivotal unit, even for a fixed first completion. -/
theorem le_hitMass (dep : DependsOn f (S : Set I)) (known : R ⊆ S)
    (pivot : Pivotal f i) (unknown : i ∉ R) (x : I → Bool) :
    1 / 2 ^ #S ≤ hitMass f R x := by
  obtain ⟨y, hit⟩ := exists_disagreement pivot unknown x
  rw [← uniform_pattern_mass S y, lawOn, sum_filter]
  apply sum_le_sum
  intro z _
  by_cases agree : ∀ j ∈ S, z j = y j
  · have eq' : R.piecewise z x = R.piecewise y x := by
      funext j
      by_cases h : j ∈ R
      · simp [h, agree j (known h)]
      · simp [h]
    rw [ite_eq_left agree, dep agree, eq', ite_eq_left hit]
  · rw [ite_eq_right agree]
    split
    · exact (uniformVec_pos _).le
    · exact le_rfl

variable [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {γ : ℝ}

/-- The actual chance of progress on an independent fresh unit. -/
noncomputable def discoveryMass (F : U → (I → Bool) → Y) (w : U → ℝ) (R : Finset I) : ℝ :=
  ∑ u, w u * ∑ x, uniformVec (I → Bool) x * hitMass (F u) R x

theorem le_discoveryMass (law : IsProbVec w) (signal : ParentSignal F w S γ)
    (known : R ⊆ S) (parent : i ∈ S) (unknown : i ∉ R) :
    γ / 2 ^ #S ≤ discoveryMass F w R := by
  classical
  refine le_trans (div_le_div_of_nonneg_right (signal.2 i parent) (by positivity)) ?_
  rw [sum_div]
  apply sum_le_sum
  intro u _
  have nonneg : 0 ≤ ∑ x, uniformVec (I → Bool) x * hitMass (F u) R x :=
    sum_nonneg fun _ _ => mul_nonneg (uniformVec_pos _).le (hitMass_nonneg ..)
  rcases (law.1 u).eq_or_lt with zero | pos
  · simp [← zero]
  split
  · next pivot =>
    have hv := isProbVec_uniformVec (α := I → Bool)
    have lower : 1 / 2 ^ #S ≤ ∑ x, uniformVec (I → Bool) x * hitMass (F u) R x := by
      calc
        _ = ∑ x, uniformVec (I → Bool) x * (1 / 2 ^ #S) := by rw [← sum_mul, hv.2, one_mul]
        _ ≤ _ := sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (le_hitMass (signal.1 u pos) known pivot unknown x) (hv.1 x)
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left lower pos.le
  · rw [zero_div]
    exact mul_nonneg pos.le nonneg

/-- Each actual discovery accounts for the cost of its bisection. -/
theorem pairedPolicy_cost {b : ℕ} (bits : Fintype.card I ≤ 2 ^ b)
    (dep : DependsOn f (S : Set I)) (known : R ⊆ S) (x y : I → Bool) :
    let R' := QueryTree.run f (pairedPolicy b R x y)
    R ⊆ R' ∧ R' ⊆ S ∧ QueryTree.depth f (pairedPolicy b R x y) ≤ 2 + b * (#R' - #R) := by
  dsimp only
  by_cases eq : f y = f (R.piecewise y x)
  · obtain ⟨out, cost⟩ := pairedPolicy_same b R x y f eq
    rw [out, cost]
    exact ⟨Subset.rfl, known, Nat.le_add_right ..⟩
  · obtain ⟨⟨j, fresh, pivot, out⟩, cost⟩ := pairedPolicy_diff bits R x y f eq
    rw [out, card_insert_of_notMem fresh, Nat.add_sub_cancel_left, Nat.mul_one]
    exact ⟨subset_insert .., insert_subset ((dependsOn_iff_pivotal f S).mp dep j pivot) known, cost⟩

end WhichStep.Parents
