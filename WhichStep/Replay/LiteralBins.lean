module

public import WhichStep.Basic.Reductions
public import WhichStep.Basic.Sequence

/-! # An item and a literal in the first three steps after a change

There are two bins per variable, one for each possible truth value. Each bin has one slot per
clause and one extra slot. A variable item occupies a whole bin, a clause item occupies one
slot, and the remaining slots hold filler. The first step draws an item in the run and a bin
in the replay. The other steps draw bits. A variable item fits in two bins, but the two bins
require different relations between the bits of the run and replay.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open Basic.Reductions.ThreeColouring (Clause)
open Basic.Probability (pushMass uniformVec)
open Basic.Sequence (TokenKernel)

/-- There are two bins of size `k + 1` per variable for a formula with `k` clauses. -/
abbrev Ball (n k : ℕ) := (Fin n × Bool) × Fin (k + 1)

/-- The item in a slot of the initial allocation. -/
def item {n k : ℕ} (z : Ball n k) : ℕ :=
  if z.1.2 then
    if z.1.1.val = 0 ∧ z.2.val < k then n + z.2.val else n + k
  else z.1.1.val

/-- Bins are numbered by variable and then by sign, with positive literals last. -/
def bin {n : ℕ} (y : Fin n × Bool) : ℕ := 2 * y.1.val + y.2.toNat

variable {n k : ℕ}

theorem item_le (z : Ball n k) : item z ≤ n + k := by
  unfold item
  split_ifs <;> omega

theorem bin_lt (y : Fin n × Bool) : bin y < 2 * n := by
  have := y.2.toNat_le
  unfold bin
  omega

theorem bin_inj {y z : Fin n × Bool} (eq : bin y = bin z) : y = z := by
  obtain ⟨v, b⟩ := y
  obtain ⟨w, c⟩ := z
  cases b <;> cases c <;> simp [bin] at eq ⊢ <;> omega

/-- A variable item must take its own variable with the indicated relation on bits. A clause
item must take one of its three literals. The filler can take any bin. -/
def Fits {n : ℕ} (cs : List Clause) (x : ℕ) (c i : Bool) (y : Fin n × Bool) (j : Bool) : Prop :=
  if x < n then x = y.1.val ∧ i = (j ^^ (c && y.2))
  else if x < n + cs.length then
    let d := cs.getD (x - n) default
    (y.2, y.1.val) = d.1.1 ∨ (y.2, y.1.val) = d.1.2 ∨ (y.2, y.1.val) = d.2
  else True

/-- The three choices of the run and replay and the condition on the cost of the two claims. -/
structure HasBins {V : Type} [Fintype V] [DecidableEq V] (n : ℕ) (cs : List Clause)
    (K : TokenKernel V) (name : ℕ → V) (q : List V → List V → ℝ) : Prop where
  inj : ∀ {x y : ℕ}, x < 4 * (n + cs.length + 1) → y < 4 * (n + cs.length + 1) →
    name x = name y → x = y
  start : K [] = pushMass (fun b : Bool => name b.toNat) (uniformVec Bool)
  run : K [name 0] = pushMass (fun z : Ball n cs.length => name (item z)) (uniformVec _)
  replay : K [name 1] = pushMass (fun y : Fin n × Bool => name (bin y)) (uniformVec _)
  other : ∀ a, a ≠ name 0 → a ≠ name 1 → K [a] = Pi.single (name 0) 1
  second : ∀ x, K [name 0, x] = pushMass (fun b : Bool => name b.toNat) (uniformVec Bool)
  blank : ∀ a x, a ≠ name 0 → K [a, x] = Pi.single (name 0) 1
  third : ∀ a x b, K [a, x, b] = pushMass (fun b : Bool => name b.toNat) (uniformVec Bool)
  variableMass : ∀ v : Fin n, K [name 0] (name v.val) = 1 / ((n : ℝ) * 2)
  clauseMass : ∀ t : Fin cs.length, 0 < K [name 0] (name (n + t.val))
  nonneg : ∀ h g, 0 ≤ q h g
  zero : ∀ (x : ℕ), x ≤ n + cs.length → ∀ (c i : Bool) (y : Fin n × Bool) (j : Bool),
    q [name 0, name x, name c.toNat, name i.toNat] [name 1, name (bin y), name 0, name j.toNat] =
      0 ↔ Fits cs x c i y j

end WhichStep.Replay.LiteralBins
