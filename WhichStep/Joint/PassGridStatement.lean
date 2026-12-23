module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

/-! # Upper grids for a maximum of pass probabilities

Each history and answer has a nondecreasing profile on the interval of quantile levels.
For an answer at every history the cost is the integral of the largest profile.
A grid has one integer height per column. The grid fits an answer if it covers the
profile at every right endpoint. All histories share the grid.
-/

@[expose] public section

namespace WhichStep.Joint.PassGrid

open Set

variable {H V : Type} {m : ℕ}

/-- A nondecreasing profile taking values between zero and one at positive quantile levels. -/
def IsProfile (p : ℝ → ℝ) : Prop :=
  MonotoneOn p (Ioc 0 1) ∧ MapsTo p (Ioc 0 1) (Icc 0 1)

/-- Nondecreasing heights from zero through `m` for `m` columns. -/
abbrev Grid (m : ℕ) := {R : Fin m → Fin (m + 1) // Monotone R}

/-- Each of the counted squares has area `1 / m²`. -/
noncomputable def area (e : Grid m) : ℝ := (∑ j, ((e.val j).val : ℝ)) / (m : ℝ) ^ 2

/-- The height covering the right endpoint of one column. -/
noncomputable def height (p : ℝ → ℝ) (j : Fin m) : ℕ :=
  ⌈(m : ℝ) * p ((j.val + 1 : ℝ) / m)⌉₊

/-- This grid covers the specified answer at this history. -/
def fits (f : H → V → ℝ → ℝ) (h : H) (b : V) (e : Grid m) : Prop :=
  ∀ j, height (f h b) j ≤ (e.val j).val

variable [Fintype H] [Nonempty H]

/-- The largest profile at the given quantile level. -/
noncomputable def highest (f : H → V → ℝ → ℝ) (z : H → V) (t : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun h => f h (z h) t

/-- The unrounded cost of an answer vector. -/
noncomputable def value (f : H → V → ℝ → ℝ) (z : H → V) : ℝ :=
  ∫ t in (0 : ℝ)..1, highest f z t

open Classical in
/-- Round the largest profile at each right endpoint upwards. Invalid input gives the
zero grid. -/
noncomputable def mark (m : ℕ) (f : H → V → ℝ → ℝ) (z : H → V) : Grid m :=
  let a : Fin m → ℕ := height (highest f z)
  if ha : Monotone a ∧ ∀ j, a j ≤ m then
    ⟨fun j => ⟨a j, Nat.lt_succ_of_le (ha.2 j)⟩, fun _ _ le => ha.1 le⟩
  else ⟨fun _ => 0, monotone_const⟩

/-- The cost of the least grid fitting all selected answers overestimates their true
cost by at most twice the mesh, regardless of the number of histories. -/
def Bounds : Prop :=
  ∀ {H V : Type} [Fintype H] [Nonempty H] {m : ℕ} {f : H → V → ℝ → ℝ},
    0 < m → (∀ h b, IsProfile (f h b)) →
    (∀ z h, fits f h (z h) (mark m f z)) ∧
    (∀ z (e : Grid m), (∀ h, fits f h (z h) e) → value f z ≤ area e) ∧
    (∀ z, area (mark m f z) ≤ value f z + 2 / (m : ℝ))

end WhichStep.Joint.PassGrid
