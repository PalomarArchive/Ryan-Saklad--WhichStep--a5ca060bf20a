module

public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Nat.Size
public import WhichStep.Joint.GeometricGridStatement
public import WhichStep.Joint.PassEnvelopeThreeStatement

/-! # Relative approximation of the least attainable probability of a pass

The same envelope program uses geometric column widths and heights. The number of envelopes
is bounded by a polynomial in the common denominator at each fixed positive accuracy.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability GeometricGrid
open PassGrid (Grid)

variable {V : Type} [Fintype V] {T : ℕ}

/-- Every feasible LP solution bounds the probability for some sampler from above. The
minimum LP cost is at most a factor `1 + ε` above the least attainable probability, so
a minimum of zero is preserved exactly. -/
def RelativeGridEstimate (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (ρ ε : ℝ) (m : ℕ)
    (f : (Fin r → V) → V → ℝ → ℝ) (A : Set ℝ) : Prop :=
  (∃ L U : ℝ, IsLeast A L ∧
    IsLeast {c | ∃ (w : Grid (m + 1) → ℝ) (x : _),
      EnvelopeLP K s r (fits ρ m f) w x ∧ ∑ e, w e * area ρ m e = c} U ∧
    L ≤ U ∧ U ≤ (1 + ε) * L) ∧
  ∀ (w : Grid (m + 1) → ℝ) (x : _), EnvelopeLP K s r (fits ρ m f) w x →
    ∃ p ∈ A, p ≤ ∑ e, w e * area ρ m e

open Classical in
/-- At zero, one or two variable depths use an exact formula. At three variable depths
use the LP for the first row, with quantile profiles from the second depth. -/
def RelativeDepthEstimate [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (ρ ε : ℝ) (m : ℕ) : Prop :=
  let I := Finset.univ.filter (Varies K s D)
  let A := attainable K s (Pass g D)
  (I.card ≤ 1 ∧ IsLeast A (passBound K s g D T [])) ∨
    ∃ r ∈ I, (∀ i ∈ I, r ≤ i) ∧
      ((I.card = 2 ∧ IsLeast A (quantileValue K s g D r)) ∨
        (I.card = 3 ∧ ∃ u ∈ I, r < u ∧ (∀ i ∈ I, r < i → u ≤ i) ∧
          RelativeGridEstimate K s r ρ ε m (passProfile K s g D r u) A))

/-- The geometric grid stops as soon as the smallest positive height is at most `1 / d`.
This gives an explicit bound on the number of envelopes for denominator `d`. -/
def RelativeEstimate [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (d : ℕ) (ε : ℝ) : Prop :=
  let ρ := 1 + ε / 3
  ∃ m : ℕ, IsLeast {j : ℕ | (d : ℝ) ≤ ρ ^ j} m ∧
    m ≤ ⌈3 / ε⌉₊ * Nat.clog 2 d ∧
    Fintype.card (Grid (m + 1)) ≤ 4 * (2 * d) ^ (2 * ⌈3 / ε⌉₊) ∧
    RelativeDepthEstimate K s g D ρ ε m

open Classical in
/-- **Relative accuracy through three variable depths.** At any horizon, for a failed run
of positive probability and a kernel whose entries are multiples of `1 / d`, the estimate
holds for every relative error in `(0,1]`. -/
def PassRelative : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)), (Finset.univ.filter (Varies K s D)).card ≤ 3 →
    ∀ {d : ℕ}, 0 < d → (∀ h b, ∃ k : ℕ, K h b * (d : ℝ) = k) →
    ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → RelativeEstimate K s g D d ε

end WhichStep.Joint
