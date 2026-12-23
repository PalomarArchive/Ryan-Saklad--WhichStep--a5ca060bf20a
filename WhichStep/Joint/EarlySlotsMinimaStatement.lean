module

public import WhichStep.Joint.EarlySlotsStatement

/-! # Minima of the independent grid and common schedule objectives -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability

/-- Both minima are attained for a compact family of early laws and compact sets of
allowed grid marginals. The grid law and schedule are each chosen independently of the
early draw. Only the number of groups selected on that draw enters the error bound. -/
def ScheduleMinima : Prop :=
  ∀ {X G Z : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] [Fintype Z]
    {M N n : ℕ} {δ : ℝ}, 0 < M → 0 < N → 0 < δ →
    (n : ℝ) ^ 2 * Fintype.card G ≤ δ ^ 2 * M → (n : ℝ) ≤ δ * N →
    ∀ (A : X → Set (G → ℝ)), (∀ x, (A x).Nonempty) → (∀ x, IsCompact (A x)) →
    (∀ x, ∀ π ∈ A x, IsProbVec π) →
    ∀ (P : Set (Z → ℝ)), P.Nonempty → IsCompact P → (∀ p ∈ P, IsProbVec p) →
    ∀ (S : Z → Finset X) (C : Z → (X → G) → ℝ), (∀ z, (S z).card ≤ n) →
    (∀ z y, C z y ∈ Set.Icc (0 : ℝ) 1) →
    (∀ z y y', (∀ x ∈ S z, y x = y' x) → C z y = C z y') →
    ∀ d : X → (Fin M → G) → ℝ, RoundedCharge A N d →
    ∃ W W' : ℝ,
      IsLeast {v | ∃ p ∈ P, ∃ q, Admits A q ∧ vectorCost p C q = v} W ∧
      IsLeast {v | ∃ p ∈ P, ∃ σ, slotCost p S C d σ = v} W' ∧
      W ≤ W' ∧ W' ≤ W + 3 * δ / 2

end WhichStep.Joint.EarlySlots
