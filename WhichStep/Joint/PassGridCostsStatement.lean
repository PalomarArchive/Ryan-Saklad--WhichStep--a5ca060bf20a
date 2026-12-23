module

public import WhichStep.Joint.GeometricGridStatement

/-! # Integer formulas for the grid costs

For accuracy `p / q` the reciprocal of the geometric ratio is `3q / (p + 3q)`.
At depth `m` the same denominator `(p + 3q) ^ m` represents every height and boundary.
-/

@[expose] public section

namespace WhichStep.Joint

open PassGrid (Grid)

/-- Number of occupied unit squares in a uniformly spaced grid. -/
def gridAreaNumerator {m : ℕ} (e : Grid m) : ℕ := ∑ j, (e.val j).val

/-- Numerator of the distance from one, at tick `k ≤ m`. -/
def geometricDistanceNumerator (p q m k : ℕ) : ℕ :=
  (3 * q) ^ k * (p + 3 * q) ^ (m - k)

/-- Numerator of a geometric boundary. The extra final boundary is one. -/
def geometricEdgeNumerator (p q m k : ℕ) : ℕ :=
  if k ≤ m then (p + 3 * q) ^ m - geometricDistanceNumerator p q m k else (p + 3 * q) ^ m

/-- Numerator of a geometric height. The extra lowest height is zero. -/
def geometricLevelNumerator (p q m k : ℕ) : ℕ :=
  if k = 0 then 0 else geometricDistanceNumerator p q m (m + 1 - k)

/-- Integer area of an envelope. Both axes use the same units. -/
def geometricAreaNumerator (p q : ℕ) {m : ℕ} (e : Grid (m + 1)) : ℕ :=
  ∑ j : Fin (m + 1),
    (geometricEdgeNumerator p q m (j.val + 1) - geometricEdgeNumerator p q m j.val) *
      geometricLevelNumerator p q m (e.val j).val

/-- Both grid objectives have bounded integer numerators and denominators. For the uniform
grid the denominator is `m²`, and for the geometric grid it is `(p + 3q) ^ (2m)`. -/
def PassGridCosts : Prop :=
  (∀ {m : ℕ} (e : Grid m), gridAreaNumerator e ≤ m ^ 2 ∧
    PassGrid.area e = (gridAreaNumerator e : ℝ) / ↑(m ^ 2 : ℕ)) ∧
  ∀ (p : ℕ) {q : ℕ}, 0 < q → ∀ {m : ℕ} (e : Grid (m + 1)),
    geometricAreaNumerator p q e ≤ (p + 3 * q) ^ (2 * m) ∧
    GeometricGrid.area (1 + (p : ℝ) / q / 3) m e =
      (geometricAreaNumerator p q e : ℝ) / ↑((p + 3 * q) ^ (2 * m) : ℕ)

end WhichStep.Joint
