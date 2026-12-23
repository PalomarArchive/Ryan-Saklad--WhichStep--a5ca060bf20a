module

public import WhichStep.Basic.Probability

/-! # Putting the heavy answers first within each penalty class -/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels

open Finset Basic.Probability

/-- Sort by decreasing cap, breaking ties by a fixed numbering independent of the law. -/
noncomputable def capOrder {X : Type} [Fintype X] (cap : X → ℝ) (x : X) :
    ℝ ×ₗ Fin (Fintype.card X) :=
  toLex (-cap x, Fintype.equivFin X x)

/-- The zero-based position of an answer within its class. -/
noncomputable def capRank {X K : Type} [Fintype X] (key : X → K) (cap : X → ℝ) (x : X) :
    ℕ := by
  classical
  exact #{y | key y = key x ∧ capOrder cap y < capOrder cap x}

/-- **Heavy answers form prefixes.** Permuting the occurrences of answers within their
classes preserves feasibility and puts exactly the answers of mass above `τ` in a
prefix of each class ordered by decreasing cap. -/
def HeavyPrefix : Prop :=
  ∀ {X K : Type} [Fintype X] (key : X → K) (cap p : X → ℝ) (τ : ℝ),
    IsProbVec p → (∀ x, p x ≤ cap x) → 0 < τ →
    ∃ (σ : Equiv.Perm X) (n : K → ℕ),
      (∀ x, key (σ x) = key x) ∧ (∀ x, p x ≤ cap (σ x)) ∧
      (∀ k, n k ≤ ⌊1 / τ⌋₊) ∧
      (∀ x, τ < p x ↔ capRank key cap (σ x) < n (key x))

/-- A guess fixes a schedule for each special identity and a prefix of schedules
per ordinary penalty vector. Unused positions in the fixed length tables are ignored. -/
abbrev PrefixGuess (S P L : Type) (m : ℕ) :=
  (S → L) × ((L → P) → Fin (m + 1) × (Fin m → L))

/-- The schedule forced by a guess, or no constraint for a remaining ordinary answer. -/
noncomputable def prefixSchedule {X S P L : Type} [Fintype X] {m : ℕ}
    (tag : X → Option S) (pen : X → L → P) (cap : X → ℝ)
    (g : PrefixGuess S P L m) (x : X) : Option L :=
  match tag x with
  | some s => some (g.1 s)
  | none =>
    let j := capRank (fun y => (tag y, pen y)) cap x
    let a := g.2 (pen x)
    if h : j < a.1.val then some (a.2 ⟨j, lt_of_lt_of_le h (Nat.le_of_lt_succ a.1.isLt)⟩)
    else none

/-- **Feasible guesses for a joint law.** The same draw supplies every row. The selected
schedule, penalty and special identity are unchanged on every draw. The guessed schedules
are exactly those for special or heavy answers. All other answer marginals are at most
`τ`, and the caps still hold. -/
def PrefixAssignments : Prop :=
  ∀ {I X S P L Z : Type} [Fintype X] [DecidableEq X] [Fintype Z] [Nonempty L] [DecidableEq S]
    (tag : I → X → Option S) (pen : I → X → L → P) (cap : I → X → ℝ)
    (a : I → Z → X) (l : I → X → L) (q : Z → ℝ) (τ : ℝ),
    IsProbVec q → 0 < τ →
    (∀ i x y s, tag i x = some s → tag i y = some s → x = y) →
    (∀ i x, pushMass (a i) q x ≤ cap i x) →
    ∃ (σ : I → Equiv.Perm X) (f : I → X → L) (g : I → PrefixGuess S P L ⌊1 / τ⌋₊),
      (∀ i x, tag i (σ i x) = tag i x ∧ pen i (σ i x) = pen i x ∧ f i (σ i x) = l i x) ∧
      (∀ i x, pushMass (σ i ∘ a i) q x ≤ cap i x) ∧
      (∀ i x, prefixSchedule (tag i) (pen i) (cap i) (g i) x =
        if tag i x ≠ none ∨ τ < pushMass (σ i ∘ a i) q x then some (f i x) else none)

end WhichStep.Joint.EarlyLabels
