module

public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Probability

/-! # Enumerating one-step transportation vertices

Try every subset of the product of the two positive supports. Strip cells that
are alone in a row or column, transferring the smaller of their two remaining
marginal masses. Discard candidates that cannot be stripped, or whose reconstructed
table fails the marginal, nonnegativity or support tests. The order of a finite
set's listing can be fixed arbitrarily. The numerical operations are subtraction,
addition and comparison.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsCoupling IsProbVec)
open scoped Finset

universe u

variable {V : Type u}

namespace CouplingSearch

/-- The search space contains only cells on positive rows and positive columns. -/
noncomputable def supports [Fintype V] (p q : V → ℝ) : Finset (Finset (V × V)) :=
  ((Finset.univ.filter fun x => 0 < p x) ×ˢ (Finset.univ.filter fun y => 0 < q y)).powerset

variable [DecidableEq V]

/-- The first available leaf in any fixed ordering of the current cells. -/
noncomputable def leaf (S : Finset (V × V)) : Option (V × V) :=
  S.toList.find? fun c => decide ((∀ d ∈ S, d.1 = c.1 → d = c) ∨
    (∀ d ∈ S, d.2 = c.2 → d = c))

/-- The table with mass `w` at `c` and zeros elsewhere. -/
def point (c : V × V) (w : ℝ) (x y : V) : ℝ := if (x,y) = c then w else 0

/-- Removing one cell reduces its corresponding marginal at one coordinate. -/
noncomputable def remove (p : V → ℝ) (i : V) (w : ℝ) (x : V) : ℝ :=
  p x - if x = i then w else 0

/-- Reconstruct the weights on a proposed support in one pass of leaf removals.
Call with fuel equal to the cardinality of the proposed support. -/
noncomputable def peel : ℕ → Finset (V × V) → (V → ℝ) → (V → ℝ) → Option (V → V → ℝ)
  | 0, _, _, _ => some 0
  | n+1, S, p, q =>
    match leaf S with
    | none => none
    | some c =>
      let w := min (p c.1) (q c.2)
      (peel n (S.erase c) (remove p c.1 w) (remove q c.2 w)).map
        fun L => L + point c w

/-- Test the reconstructed table by finite sums and comparisons. -/
noncomputable def candidate [Fintype V] (p q : V → ℝ) (S : Finset (V × V)) :
    Finset (V → V → ℝ) :=
  match peel #S S p q with
  | none => ∅
  | some J =>
    if (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = p x) ∧ (∀ y, ∑ x, J x y = q y) ∧
        (∀ x y, (x,y) ∉ S → J x y = 0) then {J} else ∅

end CouplingSearch

/-- Deterministic enumeration of the extreme couplings of two laws. -/
noncomputable def couplingSearch [Fintype V] [DecidableEq V] (p q : V → ℝ) :
    Finset (V → V → ℝ) :=
  (CouplingSearch.supports p q).biUnion (CouplingSearch.candidate p q)

/-- **One-step vertex enumeration.** The search returns precisely the extreme couplings,
using at most `2^(n²)` support trials when each margin has at most `n` positive entries. -/
def CouplingSearchCorrect : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {p q : V → ℝ}, IsProbVec p → IsProbVec q →
    (∀ J, J ∈ couplingSearch p q ↔ J ∈ {L | IsCoupling p q L}.extremePoints ℝ) ∧
      ∀ n : ℕ, #{x | 0 < p x} ≤ n → #{y | 0 < q y} ≤ n →
        #(CouplingSearch.supports p q) ≤ 2 ^ (n * n) ∧
        #(couplingSearch p q) ≤ n ^ (2 * n)

end WhichStep.Replay
