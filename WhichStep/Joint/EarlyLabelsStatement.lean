module

public import WhichStep.Basic.Probability

/-! # From fractional labels to fixed schedules for early answers

A label contains the schedule, the rounded penalty and any special identity. Each early
choice has a coupling of its answer with its label. Positive cells describe the allowed
assignments. The law on tuples of labels may be a product of laws at different depths.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Basic.Probability

/-- **Rounding tuple probabilities down.** A subprobability table at each depth with
pointwise loss at most `s` underestimates the score of a nonnegative cost at most `b`
by at most `b` times the number of entries times `s`. -/
def ProductRounding : Prop :=
  ∀ {D : Type} {T : D → Type} [Fintype D] [DecidableEq D] [∀ j, Fintype (T j)]
    {p t : ∀ j, T j → ℝ} {s b : ℝ} {N : ℕ},
    (∀ j, IsProbVec (p j)) → (∀ j, Fintype.card (T j) ≤ N) → 0 ≤ s → 0 ≤ b →
    (∀ j a, 0 ≤ t j a ∧ t j a ≤ p j a ∧ p j a ≤ t j a + s) →
    ∀ c : (∀ j, T j) → ℝ, (∀ z, 0 ≤ c z ∧ c z ≤ b) →
      (∑ z, tensor t z * c z) ≤ (∑ z, tensor p z * c z) ∧
      (∑ z, tensor p z * c z) ≤ (∑ z, tensor t z * c z) + b * Fintype.card D * N * s

/-- **A sparse allocation in one row.** Any allowed coupling admits a replacement
with the same two marginals and no higher linear cost using only previously allowed
entries. All but at most `card Y` answers have a single label on their support. -/
def SparseAllocation : Prop :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}, IsProbVec p → IsCoupling p q J →
    ∀ w : X → Y → ℝ, ∃ (L : X → Y → ℝ) (f : X → Y) (A : Finset X),
      IsCoupling p q L ∧ (∀ x y, L x y ≠ 0 → J x y ≠ 0) ∧
      (∑ x, ∑ y, L x y * w x y) ≤ (∑ x, ∑ y, J x y * w x y) ∧
      (∀ x, p x ≠ 0 → L x (f x) ≠ 0) ∧ A.card ≤ Fintype.card Y ∧
      (∀ x, x ∈ A ↔ ∃ y, L x y ≠ 0 ∧ f x ≠ y)

/-- The cost of a joint schedule assignment is an area together with penalties at
the active rows. Both the area and each single penalty are between zero and one. -/
noncomputable def score {I X Y : Type} (active : (I → X) → Finset I)
    (area : (I → X) → (I → Y) → ℝ) (penalty : I → X → Y → ℝ)
    (a : I → X) (l : I → Y) : ℝ :=
  area a l + ∑ i ∈ active a, penalty i (a i) (l i)

/-- **Rounding fractional labels.** The tuple `z` fixes the label `label i z` at
each row and answers are drawn independently conditional on these labels. A fixed
assignment per answer suffices within twice the number of rows times the number of
labels times `τ`, when only answers of mass at most `τ` may have two different labels.
Any support constraint imposed in the fractional allocation remains valid. -/
def FixedLabels : Prop :=
  ∀ {I X Y Z : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Fintype Z]
    [Nonempty X] [Nonempty Y] [DecidableEq Y]
    {p : I → X → ℝ} {q : Z → ℝ} {J : I → X → Y → ℝ} {label : I → Z → Y} {τ : ℝ},
    IsProbVec q → 0 ≤ τ → (∀ i, IsCoupling (p i) (pushMass (label i) q) (J i)) →
    (∀ i x y y', J i x y ≠ 0 → J i x y' ≠ 0 → y ≠ y' → p i x ≤ τ) →
    ∃ (K : I → Y → X → ℝ) (f : I → X → Y),
      (∀ i, IsRowStochastic (K i)) ∧
      (∀ i, mixRows (pushMass (label i) q) (K i) = p i) ∧
      (∀ i x, p i x ≠ 0 → J i x (f i x) ≠ 0) ∧
      (∀ z, q z ≠ 0 → ∀ i x, K i (label i z) x ≠ 0 → J i x (label i z) ≠ 0) ∧
      ∀ (active : (I → X) → Finset I) (area : (I → X) → (I → Y) → ℝ)
        (penalty : I → X → Y → ℝ),
        (∀ a l, 0 ≤ area a l ∧ area a l ≤ 1) →
        (∀ i x l, 0 ≤ penalty i x l ∧ penalty i x l ≤ 1) →
        (∑ z, q z * ∑ a, tensor (fun i => K i (label i z)) a *
          score active area penalty a (fun i => f i (a i))) ≤
        (∑ z, q z * ∑ a, tensor (fun i => K i (label i z)) a *
          score active area penalty a (fun i => label i z)) +
          2 * Fintype.card I * Fintype.card Y * τ

end WhichStep.Joint.EarlyLabels
