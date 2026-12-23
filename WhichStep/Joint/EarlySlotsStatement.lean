module

public import WhichStep.Basic.Probability

/-! # Finite common schedules for a grid chosen independently of the early answers -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability

noncomputable section

variable {X G Z : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G]
  [Fintype Z] {M : ℕ}

/-- For each group, take the distance from the uniform law on its list to its closest
admissible grid law, rounded up to a multiple of `1/N`. -/
def RoundedCharge (A : X → Set (G → ℝ)) (N : ℕ) (d : X → (Fin M → G) → ℝ) : Prop :=
  ∀ x σ, ∃ π ∈ A x,
    IsMinOn (fun p => totalVariation p (pushMass σ (uniformVec (Fin M)))) (A x) π ∧
    d x σ = (⌈(N : ℝ) * totalVariation π (pushMass σ (uniformVec (Fin M)))⌉₊ : ℝ) / N ∧
    d x σ ∈ Set.Icc (0 : ℝ) 1

/-- The grid vector has an admissible marginal at every group, active or inactive. -/
def Admits (A : X → Set (G → ℝ)) (q : (X → G) → ℝ) : Prop :=
  IsProbVec q ∧ ∀ x, pushMass (fun y => y x) q ∈ A x

/-- Expected area when the joint law `q` of all grids is independent of the early law `p`. -/
def vectorCost (p : Z → ℝ) (C : Z → (X → G) → ℝ) (q : (X → G) → ℝ) : ℝ :=
  ∑ z, p z * ∑ y, q y * C z y

/-- One common slot serves every group. Only selected groups incur their rounding charges. -/
def slotCost (p : Z → ℝ) (S : Z → Finset X) (C : Z → (X → G) → ℝ)
    (d : X → (Fin M → G) → ℝ) (σ : Fin M → X → G) : ℝ :=
  ∑ z, p z * ((∑ j, C z (σ j)) / M + ∑ x ∈ S z, d x (fun j => σ j x))

/-- **Finite common schedules.** The same rounded penalties work for every early law,
including any restriction to products of early laws. Each schedule admits an independent
grid law of at most its cost. Each feasible grid law can be replaced by a fixed schedule
at additive cost at most `3δ/2` if `M ≥ n² |G| / δ²` and `N ≥ n/δ`. Here `n` bounds the
number of groups used by any one cost, not the total number of available groups. -/
def CommonSchedules : Prop :=
  ∀ {X G Z : Type} [Fintype X] [DecidableEq X] [Fintype G] [DecidableEq G] [Fintype Z]
    {M N n : ℕ} {δ : ℝ}, 0 < M → 0 < N → 0 < δ →
    (n : ℝ) ^ 2 * Fintype.card G ≤ δ ^ 2 * M → (n : ℝ) ≤ δ * N →
    ∀ (A : X → Set (G → ℝ)), (∀ x, (A x).Nonempty) → (∀ x, IsCompact (A x)) →
    (∀ x, ∀ π ∈ A x, IsProbVec π) →
    ∃ d : X → (Fin M → G) → ℝ, RoundedCharge A N d ∧
      ∀ (S : Z → Finset X) (C : Z → (X → G) → ℝ), (∀ z, (S z).card ≤ n) →
      (∀ z y, C z y ∈ Set.Icc (0 : ℝ) 1) →
      (∀ z y y', (∀ x ∈ S z, y x = y' x) → C z y = C z y') →
      (∀ σ, ∃ q, Admits A q ∧ ∀ p, IsProbVec p → vectorCost p C q ≤ slotCost p S C d σ) ∧
      (∀ p, IsProbVec p → ∀ q, Admits A q →
        ∃ σ, slotCost p S C d σ ≤ vectorCost p C q + 3 * δ / 2)

end

end WhichStep.Joint.EarlySlots
