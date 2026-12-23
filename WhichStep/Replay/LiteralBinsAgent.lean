module

public import WhichStep.Replay.LiteralBinsAgentMark
public import WhichStep.Replay.LiteralBinsAgentRows
public import WhichStep.Replay.LiteralBinsComplete
public import WhichStep.Replay.LiteralBinsSound

/-! # When an item and a bin can always agree

In the agent of a formula the two marks can always avoid a clash if and only if there
is an assignment that satisfies all clauses.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open Basic.Reductions.ThreeColouring (Below Clause Holds)

variable {n : ℕ} {cs : List Clause}

/-- The probabilities, support and marks realize the experiment with literal bins. -/
theorem hasBins (hn : 0 < n) :
    HasBins n cs (claims n cs) (name n cs)
      (markClash (N := size n cs) fun h r => mark n cs (h.map Fin.val) r) where
  inj := by
    intro x y hx hy eq
    exact (name_val (n := n) (cs := cs) hx).symm.trans
      ((congrArg Fin.val eq).trans (name_val hy))
  start := start_row hn
  run := run_row hn
  replay := replay_row hn
  other := other_row hn
  second := second_row hn
  blank := fixed_row hn
  third := third_row hn
  variableMass := variable_mass hn
  clauseMass := clause_mass hn
  nonneg := fun h g => Nat.cast_nonneg _
  zero := mark_zero

/-- The first three steps after the change can give compatible claims almost surely
exactly when the formula is satisfiable. -/
theorem zero_iff (hn : 0 < n) (below : ∀ c ∈ cs, Below n c) :
    0 ∈ pairValues (claims n cs)
      (markClash (N := size n cs) fun h r => mark n cs (h.map Fin.val) r) 3
      [name n cs 0] [name n cs 1] ↔ ∃ τ : ℕ → Bool, ∀ c ∈ cs, Holds τ c :=
  ⟨sound (hasBins hn), (hasBins hn).complete hn below⟩

end WhichStep.Replay.LiteralBins
