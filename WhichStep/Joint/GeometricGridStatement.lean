module

public import WhichStep.Joint.PassGridStatement

/-! # Relative error for grids of quantile profiles

Each positive height is bounded away from zero and the last segment is constant.
The geometric partition refines toward the right end, while heights refine toward zero.
An integer grid from the additive construction stores indices of these new heights.
-/

@[expose] public section

namespace WhichStep.Joint.GeometricGrid

open Set PassGrid

/-- Nondecreasing in the unit interval at positive levels, with a lower bound on every
positive value and a final plateau of the same minimum length. -/
def IsMesh (D : ℕ) (p : ℝ → ℝ) : Prop :=
  IsProfile p ∧ (∀ t ∈ Ioc (0 : ℝ) 1, 0 < p t → 1 / (D : ℝ) ≤ p t) ∧
    ∀ t ∈ Ioc (1 - 1 / (D : ℝ)) 1, p t = p 1

/-- From the left endpoint at zero to the final right endpoint at one. -/
noncomputable def edge (ρ : ℝ) (m k : ℕ) : ℝ := if k ≤ m then 1 - ρ⁻¹ ^ k else 1

/-- Heights, in increasing order for `ρ ≥ 1`. The first height is zero. -/
noncomputable def level (ρ : ℝ) (m k : ℕ) : ℝ :=
  if k = 0 then 0 else ρ⁻¹ ^ (m + 1 - k)

/-- The area covered by one geometric grid. -/
noncomputable def area (ρ : ℝ) (m : ℕ) (e : Grid (m + 1)) : ℝ :=
  ∑ j : Fin (m + 1), (edge ρ m (j.val + 1) - edge ρ m j.val) * level ρ m (e.val j).val

/-- The least index with height at least `x`, with the zero index used on empty input. -/
noncomputable def rank (ρ : ℝ) (m : ℕ) (x : ℝ) : Fin (m + 1 + 1) :=
  let s := Finset.univ.filter fun i : Fin (m + 1 + 1) => x ≤ level ρ m i.val
  if h : s.Nonempty then s.min' h else 0

variable {H V : Type}

/-- The grid covers the profile of this response at every right endpoint. -/
def fits (ρ : ℝ) (m : ℕ) (f : H → V → ℝ → ℝ) (h : H) (b : V) (e : Grid (m + 1)) : Prop :=
  ∀ j : Fin (m + 1), f h b (edge ρ m (j.val + 1)) ≤ level ρ m (e.val j).val

open Classical in
/-- The smallest covering grid of the maximum profile, with a zero grid if the computed
indices are not monotone. -/
noncomputable def mark [Fintype H] [Nonempty H] (ρ : ℝ) (m : ℕ)
    (f : H → V → ℝ → ℝ) (z : H → V) : Grid (m + 1) :=
  let a := fun j : Fin (m + 1) => rank ρ m (highest f z (edge ρ m (j.val + 1)))
  if ha : Monotone a then ⟨a, ha⟩ else ⟨fun _ => 0, monotone_const⟩

/-- Each answer vector has a least-area covering grid. Its area lies between the
integral of the largest profile and that integral times `ρ²`, including at zero. -/
def Bounds : Prop :=
  ∀ {H V : Type} [Fintype H] [Nonempty H] {ρ : ℝ} {m D : ℕ} {f : H → V → ℝ → ℝ},
    1 < ρ → 0 < D → (D : ℝ) ≤ ρ ^ m → (∀ h b, IsMesh D (f h b)) →
    (∀ z h, fits ρ m f h (z h) (mark ρ m f z)) ∧
    (∀ z e, (∀ h, fits ρ m f h (z h) e) → area ρ m (mark ρ m f z) ≤ area ρ m e) ∧
    (∀ z, value f z ≤ area ρ m (mark ρ m f z)) ∧
    (∀ z, area ρ m (mark ρ m f z) ≤ ρ ^ 2 * value f z)

end WhichStep.Joint.GeometricGrid
