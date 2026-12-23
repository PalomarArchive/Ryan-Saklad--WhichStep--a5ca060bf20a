module

public import WhichStep.Joint.PassEnvelopeStatement
public import WhichStep.Joint.PassGridStatement

/-! # Estimating the least probability from a linear program on grids -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence PassGrid

/-- A grid program with the same answer constraints as the posterior row at step `r`.
It has an optimum within twice the mesh of the minimum of `A`. Every feasible solution
can be realized at no greater cost. -/
def GridEstimate {V : Type} [Fintype V] {T : ℕ}
    (K : TokenKernel V) (s : Fin T → V) (r : Fin T) (m : ℕ)
    (f : (Fin r → V) → V → ℝ → ℝ) (A : Set ℝ) : Prop :=
  (∃ L U : ℝ, IsLeast A L ∧
    IsLeast {c | ∃ (w : Grid m → ℝ) (x : _),
      EnvelopeLP K s r (fits f) w x ∧ ∑ e, w e * area e = c} U ∧
    L ≤ U ∧ U ≤ L + 2 / (m : ℝ)) ∧
  ∀ (w : Grid m → ℝ) (x : _), EnvelopeLP K s r (fits f) w x →
    ∃ p ∈ A, p ≤ ∑ e, w e * area e

open Classical in
/-- This estimate applies to the integral of the maximum of any monotone profiles valued
in the unit interval. At most `4 ^ m` different grids are required. -/
def PassEnvelopeGrid : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] {T : ℕ}
    {K : TokenKernel V} {s : Fin T → V} {r : Fin T},
    (∃ q, PosteriorRow K s r q) →
    ∀ {m : ℕ}, 0 < m → ∀ f : (Fin r → V) → V → ℝ → ℝ, (∀ h b, IsProfile (f h b)) →
      Fintype.card (Grid m) ≤ 4 ^ m ∧
      GridEstimate K s r m f {c | ∃ q, PosteriorRow K s r q ∧ ∑ z, q z * value f z = c}

end WhichStep.Joint
