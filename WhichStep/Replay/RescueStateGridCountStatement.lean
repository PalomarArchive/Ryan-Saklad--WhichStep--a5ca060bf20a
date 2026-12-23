module

public import WhichStep.Replay.RescueStateTransitionSizesStatement

/-! # The counted backward pass on the state grid -/

@[expose] public section

namespace WhichStep.Replay.StateAgent

open Basic.Probability (IsProbVec)
open Counted

variable {V X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- Compare all entries against the terminal failure and success indicator. -/
def terminalMatch (good : X → Bool) (w : GridTable X N) : Counted Bool := do
  let bad ← search fun p : X × X => do
    let a ← look (good p.1)
    let b ← look (good p.2)
    let c ← look (w p.1 p.2)
    let hit ← look (!a && b)
    let entry ← look (if hit then Fin.last N else 0)
    look (decide (c ≠ entry))
  look (!bad)

variable [Fintype V]

/-- Test every pair of grid tables. Keep the current table if one test succeeds
with an already marked successor. -/
noncomputable def stateGridRound (D : ℕ) (M : X → V → ℕ) (next : X → V → X)
    (marks : GridTable X N → Bool) : Counted (GridTable X N → Bool) :=
  table fun w => search fun w' => do
    let marked ← look (marks w')
    let ok ← testTransitions D M next w' w
    look (marked && ok)

/-- Backward dynamic program, using a single table of marks from the next step.
The only probability data used by the program are integer numerators and a denominator. -/
noncomputable def gridPass (N D : ℕ) (M : ℕ → X → V → ℕ) (next : ℕ → X → V → X)
    (good : X → Bool) : ℕ → ℕ → Counted (GridTable X N → Bool)
  | 0, _ => do
    let _ ← Counted.number N
    table (terminalMatch good)
  | n + 1, r => do
    let s ← Counted.number (r + 1)
    let marks ← gridPass N D M next good n s
    stateGridRound D (M r) (next r) marks

/-- Scan all marked tables for the least and greatest entries at a pair of states.
Unmarked entries are replaced by the neutral values for the two comparisons. -/
def scanEnds (marks : GridTable X N → Bool) (x y : X) : Counted (ℕ × ℕ) := do
  let low ← least N fun w => do
    let ok ← look (marks w)
    let v ← look (w x y).val
    look (if ok then v else N)
  let high ← greatest fun w => do
    let ok ← look (marks w)
    let v ← look (w x y).val
    look (if ok then v else 0)
  pure (low, high)

/-- Estimate both ends of the range, in units of `1 / N`, given the two starting states. -/
noncomputable def gridEnds (N D : ℕ) (M : ℕ → X → V → ℕ) (next : ℕ → X → V → X)
    (good : X → Bool) (m r : ℕ) (x y : X) : Counted (ℕ × ℕ) := do
  let marks ← gridPass N D M next good m r
  scanEnds marks x y

/-- Operations to fill the terminal flags and update them once per step. -/
def gridWork (k q N m : ℕ) : ℕ :=
  let G := (N + 1) ^ (k ^ 2)
  1 + G * (k ^ 2 * 7 + 2) + m * (1 + G * (G * (transitionWork k q + 3) + 1))

/-- Bits for step indices, grid entries, table addresses and the transition tests. -/
def gridBits (k q N D t : ℕ) : ℕ :=
  max (transitionBits k q N D)
    (max t.size (max N.size (max (k ^ 2).size ((N + 1) ^ (k ^ 2)).size)))

/-- **Counting the state grid algorithm.** The two supplied states result from the
two histories. On the relevant steps the token laws have common denominator `D`.
The two returned numerators approximate the endpoints within `ε/2` after division by
`N`. For fixed state count, the work is polynomial in the grid resolution, horizon
and vocabulary, and the bit bound includes the integer elimination tests. -/
def RescueGridCount : Prop :=
  ∀ {V X : Type} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X) (M : ℕ → X → V → ℕ) {N D m : ℕ} {ε : ℝ} {h h' : List V},
    0 < D → 0 < N → m ≤ ε * N → h.length = h'.length →
    (∀ r x, IsProbVec (A.law r x)) →
    (∀ r, h.length ≤ r → r < h.length + m → ∀ x b, (D : ℝ) * A.law r x b = M r x b) →
    let k := Fintype.card X
    let q := Fintype.card V
    let run := gridEnds N D M A.next A.good m h.length (A.state h) (A.state h')
    run.steps ≤ gridWork k q N m + 8 * (N + 1) ^ (k ^ 2) ∧
    run.largest.size ≤ gridBits k q N D (h.length + m) ∧
    ∃ low high, A.stateValues m h h' = Set.Icc low high ∧
      |low - run.value.1 / (N : ℝ)| ≤ ε / 2 ∧ |high - run.value.2 / (N : ℝ)| ≤ ε / 2

end WhichStep.Replay.StateAgent
