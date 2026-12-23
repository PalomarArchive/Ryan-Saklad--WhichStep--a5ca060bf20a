module

public import WhichStep.Basic.Feasibility
public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: agents with few states

An agent described by states (`StateAgent`) draws its next token according to the step and the
current state. The step, state and token determine the next state, which may be the same as the
current one. The last state determines success. A run and its replay on the same noise start from
two histories of equal length. The rescue probability is the chance that the run fails and the
replay succeeds.

These statements are about the samplers that read only the step, the state and the noise. Such a
sampler answers all states of a step with one noise. So one step is a law on the maps from states
to tokens, and the chances for all pairs of states form a table of `k ^ 2` numbers, for `k` states.
Going back by one step turns the table of the later steps into another one.

* `StateRange`: the values of the rescue probability are exactly the entries of the tables that
  this recursion reaches (`StateAgent.rescueTables`), and they form a closed interval.
* `GridTablesAreClose`: a pass that keeps only tables with entries on a grid
  (`StateAgent.gridTables`) stays close to the exact tables in both directions. Each test in it asks
  whether a small linear program has a solution (`StateAgent.gridProgram`).
* `StateRangeOnGrid`: the least and the greatest entry of the kept tables are within `ε / 2` of the
  two ends of the interval.
* `GridPassSize`: how many tables the pass keeps, how many programs it solves, and how large they
  are.

For a fixed number of states all these numbers are bounded by a polynomial in `1 / ε`, the number of
steps and the number of tokens. The statements count tables, programs and the sizes of the programs,
and they have no model of computation. One outside theorem is left for an algorithm that takes
polynomial time: a linear program with rational data can be solved in polynomial time. This is a
known theorem of Khachiyan, and it is not used or proved here.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Finset
open Basic.Probability (IsProbVec pushMass)
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (LinearProgram)

universe u v

/-- An agent that is given by states. Steps are counted from zero. -/
structure StateAgent (V : Type u) (X : Type v) where
  /-- The state before the first token. -/
  start : X
  /-- The law of the next token at a step and in a state. -/
  law : ℕ → X → V → ℝ
  /-- The state after the token of a step. -/
  next : ℕ → X → V → X
  /-- The last states that count as a success. -/
  good : X → Bool

namespace StateAgent

variable {V : Type u} {X : Type v}

/-- The state that the tokens of a list lead to, from the state `x` at step `r`. -/
def stateFrom (A : StateAgent V X) : ℕ → X → List V → X
  | _, x, [] => x
  | r, x, b :: h => A.stateFrom (r + 1) (A.next r x b) h

/-- The state after a history. -/
def state (A : StateAgent V X) (h : List V) : X := A.stateFrom 0 A.start h

/-- The laws of the next token as a kernel on histories. -/
def kernel (A : StateAgent V X) : TokenKernel V := fun h => A.law h.length (A.state h)

/-- The outcome of a finished run: `1` if the last state is good, and `0` otherwise. -/
def outcome (A : StateAgent V X) (h : List V) : ℝ := if A.good (A.state h) then 1 else 0

/-- The sampler reads only the step, the state and the noise: after two histories of equal length
with the same state it gives the same token for every noise. -/
def ReadsState {U : Type*} (A : StateAgent V X) (f : List V → U → V) : Prop :=
  ∀ h h', h.length = h'.length → A.state h = A.state h' → f h = f h'

variable [Fintype V]

/-- The values that the rescue probability has under the samplers that read only the step, the
state and the noise. The run and the replay continue the histories `h` and `h'` for `m` steps. -/
def stateValues (A : StateAgent V X) (m : ℕ) (h h' : List V) : Set ℝ :=
  {r | ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
    IsProbabilityMeasure μ ∧ IsSampler A.kernel (h.length + m) μ f ∧ A.ReadsState f ∧
      pairMean μ f (rescues A.outcome) m h h' = r}

variable [DecidableEq V] [Fintype X] [DecidableEq X]

/-- The laws of the answers of step `r`: one map from states to tokens is drawn, and the token of
every state `x` has the law `A.law r x`. -/
def answerLaws (A : StateAgent V X) (r : ℕ) : Set ((X → V) → ℝ) :=
  {π | IsProbVec π ∧ ∀ x, pushMass (fun φ => φ x) π = A.law r x}

/-- Go back by step `r`. The step draws a map `φ` from states to tokens with the law `π`. The new
entry at `(x, x')` is the mean of the entry of the table `w` at the two next states. -/
def stepBack (A : StateAgent V X) (r : ℕ) (π : (X → V) → ℝ) (w : X → X → ℝ) (x x' : X) : ℝ :=
  ∑ φ : X → V, π φ * w (A.next r x (φ x)) (A.next r x' (φ x'))

/-- **The exact tables.** A table gives for every pair of states at step `r` the chance that a run
from the first state fails and its replay from the second succeeds, when `n` more tokens are drawn.
At the end this is known, and every law of the answers of a step gives one table before this
step. -/
def rescueTables (A : StateAgent V X) : ℕ → ℕ → Set (X → X → ℝ)
  | 0, _ => {fun x x' => if A.good x = false ∧ A.good x' = true then 1 else 0}
  | n + 1, r => {w | ∃ w' ∈ A.rescueTables n (r + 1), ∃ π ∈ A.answerLaws r, w = A.stepBack r π w'}

/-- A table with entries on the grid `0, 1 / N, …, 1`. The entry `i / N` is stored as `i`. -/
abbrev GridTable (X : Type v) (N : ℕ) : Type v := X → X → Fin (N + 1)

/-- **The linear program of one test.** Can some law of the answers of step `r` turn the grid table
`w'` into a table that is within `1 / (2 N)` of the grid table `w`? The unknowns are the weights
`π φ` of the maps `φ` from states to tokens. There is one equation for every state and token, and
there are two inequalities for every pair of states. They are multiplied by `2 N`, so that all
coefficients are integers between `-2 N` and `2 N`. The right sides are the given probabilities and
integers. The test does not need a cost. -/
def gridProgram (A : StateAgent V X) (N r : ℕ) (w' w : GridTable X N) :
    LinearProgram (X → V) (X × V) (X × X × Bool) ℝ where
  eqRow e φ := if φ e.1 = e.2 then 1 else 0
  eqRhs e := A.law r e.1 e.2
  leRow i φ := (if i.2.2 then 2 else -2) *
    (w' (A.next r i.1 (φ i.1)) (A.next r i.2.1 (φ i.2.1)) : ℝ)
  leRhs i := (if i.2.2 then 2 else -2) * (w i.1 i.2.1 : ℝ) + 1
  cost _ := 0

open Classical in
/-- **The tables that the pass keeps** with `n` tokens left at step `r`. It keeps a grid table if
the linear program finds that one step leads to it from a table that was kept before. -/
noncomputable def gridTables (A : StateAgent V X) (N : ℕ) : ℕ → ℕ → Finset (GridTable X N)
  | 0, _ => {fun x x' => if A.good x = false ∧ A.good x' = true then Fin.last N else 0}
  | n + 1, r => {w | ∃ w' ∈ A.gridTables N n (r + 1), (A.gridProgram N r w' w).IsSolvable}

end StateAgent

open StateAgent

/-- **Few states: the exact range.** The agent is given by states. The run and the replay start from
two histories of equal length, and `m` tokens follow. Consider the samplers that read only the step,
the state and the noise. Then the values of the rescue probability are exactly the entries at the
two states of the tables that the backward recursion reaches. They form a closed interval in
`[0, 1]`. -/
def StateRange : Prop :=
  ∀ {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X), (∀ r x, IsProbVec (A.law r x)) →
    ∀ (m : ℕ) {h h' : List V}, h.length = h'.length →
      A.stateValues m h h' = (fun w => w (A.state h) (A.state h')) '' A.rescueTables m h.length ∧
      ∃ low high, 0 ≤ low ∧ low ≤ high ∧ high ≤ 1 ∧ A.stateValues m h h' = Icc low high

/-- **The kept tables are close to the exact ones.** With `n` tokens left, every exact table is
within `n / (2 N)` of a kept one in every entry, and every kept table is within `n / (2 N)` of an
exact one. So each step adds at most the rounding error `1 / (2 N)`. -/
def GridTablesAreClose : Prop :=
  ∀ {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X), (∀ r x, IsProbVec (A.law r x)) → ∀ {N : ℕ}, 0 < N → ∀ n r : ℕ,
      (∀ w ∈ A.rescueTables n r, ∃ i ∈ A.gridTables N n r,
        ∀ x x', |w x x' - i x x' / N| ≤ n / (2 * N)) ∧
      ∀ i ∈ A.gridTables N n r, ∃ w ∈ A.rescueTables n r,
        ∀ x x', |w x x' - i x x' / N| ≤ n / (2 * N)

/-- **Few states: the range up to a small error.** Let the grid have at least `m / ε` steps. Look at
the entries of the kept tables at the two states from which the run and the replay start. The least
of them is within `ε / 2` of the lower end of the range of the rescue probability, and the greatest
is within `ε / 2` of the upper end. The range is taken over the samplers that read only the step,
the state and the noise. -/
def StateRangeOnGrid : Prop :=
  ∀ {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X), (∀ r x, IsProbVec (A.law r x)) →
    ∀ {m N : ℕ} {ε : ℝ}, 0 < N → m ≤ ε * N → ∀ {h h' : List V}, h.length = h'.length →
      ∃ low high, A.stateValues m h h' = Icc low high ∧ ∃ i j : Fin (N + 1),
        IsLeast ((fun w : GridTable X N => w (A.state h) (A.state h')) ''
          A.gridTables N m h.length) i ∧
        IsGreatest ((fun w : GridTable X N => w (A.state h) (A.state h')) ''
          A.gridTables N m h.length) j ∧
        |low - i / N| ≤ ε / 2 ∧ |high - j / N| ≤ ε / 2

/-- **The size of the pass.** Let the agent have `k` states and `q` tokens. For every number of
tokens left, at most `(N + 1) ^ (k ^ 2)` tables are kept. The pass goes back over `m` steps to
step `r`. If `n` tokens are left after a step, it solves one linear program for every kept table
after the step and every grid table before it. These are at most `m * (N + 1) ^ (2 * k ^ 2)`
programs. Each has `q ^ k` unknowns, `k * q` equations and `2 * k ^ 2` inequalities. The
coefficients are integers between `-2 N` and `2 N`, and the right sides of the inequalities are
integers between `1 - 2 N` and `1 + 2 N`. The right sides of the equations are the given
probabilities. -/
def GridPassSize : Prop :=
  ∀ {V : Type u} {X : Type v} [Fintype V] [DecidableEq V] [Fintype X] [DecidableEq X]
    (A : StateAgent V X) (N m r : ℕ),
      (∀ n r, #(A.gridTables N n r) ≤ (N + 1) ^ (Fintype.card X ^ 2)) ∧
      ∑ n ∈ Finset.range m, #(A.gridTables N n (r + (m - n))) * Fintype.card (GridTable X N) ≤
        m * (N + 1) ^ (2 * Fintype.card X ^ 2) ∧
      Fintype.card (X → V) = Fintype.card V ^ Fintype.card X ∧
      Fintype.card (X × V) = Fintype.card X * Fintype.card V ∧
      Fintype.card (X × X × Bool) = 2 * Fintype.card X ^ 2 ∧
      ∀ w' w : GridTable X N,
        (∀ e φ, ∃ z : ℤ, |z| ≤ 1 ∧ (A.gridProgram N r w' w).eqRow e φ = z) ∧
        (∀ i φ, ∃ z : ℤ, |z| ≤ 2 * N ∧ (A.gridProgram N r w' w).leRow i φ = z) ∧
        ∀ i, ∃ z : ℤ, |z - 1| ≤ 2 * N ∧ (A.gridProgram N r w' w).leRhs i = z

end WhichStep.Replay
