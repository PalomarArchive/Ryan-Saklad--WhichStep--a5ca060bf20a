module

public import Mathlib
public import WhichStep.Replay.RescueColouringStatement
public import WhichStep.Replay.RoleColouringStatement
public import WhichStep.Replay.StateAgentWordStatement

/-! # Two exact minima from graph colouring

For a graph with `k > 0` edges, let `b` be the fewest edges with equally coloured ends.
`RoleColouringMinimum` gives the least chance `b / (4 k)` of incompatible claims, for any
number of colours at least two. With three colours and the coin tests below, `RoleRescueMinimum`
gives the least chance `b / (32 k)` that a run fails and its replay succeeds.

## The agent of a graph

Let `E` be a list of `k` edges between the vertices `0, …, n - 1`. The agent first makes the claims
of `RoleColouringStatement.lean`, with three colours. Then it checks them. A claim says that the
vertex `v` has the colour `x` at the place `s`, and its number is `6 v + 3 s + x`. The run makes one
claim. The replay makes two, one for each place of its test.

| later step | the run | the replay |
|---|---|---|
| 1 | a fair bit `s`, which names a place | a blank token |
| 2 | the vertex at the place `s` of a uniform test | a uniform test `i` |
| 3 | a uniform colour `x` | a uniform pair of colours that `i` allows |
| `4 + c` | a coin if its claim has the number `c` | a coin if one of its claims has it |

Here `c` goes from `0` to `6 n - 1`. All coins are fair, and a step without a coin has a blank
token. A run fails as soon as a coin shows tails.

If the claims fit, the coin of the run is also a coin of the replay. A sampler can toss one coin for
both, and then the change rescues no failed run. If they do not fit, then the three coins are at
different steps, and the chance of a rescue is `1/2 * 1/4 = 1/8`.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsRowStochastic)

universe u v

/-! ### The agent of a graph -/

/-- The numerators of the probabilities, over the denominator `6 k` for the `k` edges in `E`. The
token `0` is a coin that shows tails. The token `j + 1` stands for the number `j`, and the token `1`
is also the blank token and a coin that shows heads. Steps are counted from zero. The state stores
two numbers `u` and `w`.

* At step `0` the token is a fair bit. This is the step of the change. The recorded token is `1`,
  and the new one is `2`.
* At step `1` the token is a fair bit after `u = 0` and blank otherwise.
* At step `2` and after `u = 0` the token is the vertex at the place `w` of a uniform test.
  Otherwise it is a uniform test. The tests of the edge with the number `i` have the numbers `2 i`
  and `2 i + 1`. The first asks for different colours, and the second for equal ones.
* At step `3` and after `u = 0` the token is a uniform colour. Otherwise it is a uniform pair of
  colours `(y₁, y₂)` that the test `w` allows, with the number `3 y₁ + y₂`.
* At step `4 + c` the token is a fair coin if `c = u` or `c = w`, and it is blank otherwise. -/
def roleParts (E : List (ℕ × ℕ)) (r u w : ℕ) : ℕ → ℕ
  | 0 => if r = u + 4 ∨ r = w + 4 then 3 * E.length else 0
  | j + 1 =>
    if r = 0 ∨ r = 1 ∧ u = 0 then if j < 2 then 3 * E.length else 0
    else if r = 1 then if j = 0 then 6 * E.length else 0
    else if r = 2 then
      if u = 0 then
        3 * ((E.countP fun e => (if w = 0 then e.1 else e.2) = j) + E.countP fun e => e.2 = j)
      else if j < 2 * E.length then 3 else 0
    else if r = 3 then
      if u = 0 then if j < 3 then 2 * E.length else 0
      else if j < 9 ∧ (j / 3 = j % 3 ↔ w % 2 = 1) then
        if w % 2 = 1 then 2 * E.length else E.length
      else 0
    else if j = 0 then if r = u + 4 ∨ r = w + 4 then 3 * E.length else 6 * E.length
    else 0

/-- The two numbers that the state stores after the token `j + 1` at step `r`, if it stored `u` and
`w` before.

* The step of the change stores which of the two runs it is: `u = 0` in the run and `u = 1` in the
  replay.
* The next two steps store what has to be known for the claims: the place `s` and the vertex `v` as
  `2 v + s` in the run, and the number of the test in the replay.
* Step `3` stores the numbers of the claims. In the run both numbers are `6 v + 3 s + x`. In the
  replay they are the numbers of the claims at the first and at the second place of the test.
* The later steps change nothing. -/
def roleMemory (E : List (ℕ × ℕ)) (r u w j : ℕ) : ℕ × ℕ :=
  if r = 0 then (j, 0)
  else if r = 1 then (u, j)
  else if r = 2 then if u = 0 then (0, 2 * j + w) else (u, j)
  else if r = 3 then
    if u = 0 then (3 * w + j, 3 * w + j)
    else
      let e := E.getD (w / 2) (0, 0)
      (6 * (if w % 2 = 0 then e.1 else e.2) + j / 3, 6 * e.2 + 3 + j % 3)
  else (u, w)

/-- The two numbers in a state are below this number. -/
def roleSize (n : ℕ) (E : List (ℕ × ℕ)) : ℕ := 6 * n + 2 * E.length + 1

/-- **The agent of a graph** with the vertices `0, …, n - 1` and the list `E` of edges. A state is
the number `2 (M u + w) + z`. Here `u` and `w` are the two stored numbers, which are below
`M = roleSize n E`. The mark `z` is `1` as soon as a coin has shown tails, and `0` before. A
finished run is a success if its mark is `0`. -/
def roleTable (n : ℕ) (E : List (ℕ × ℕ)) : StateTable :=
  let M := roleSize n E
  .ofNumbers (n + 2 * E.length + 10) (2 * (M * M)) (6 * n + 4) (6 * E.length)
    (Nat.mul_pos two_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
    (fun r x a => roleParts E r (x / 2 / M) (x / 2 % M) a)
    (fun r x a =>
      let y := roleMemory E r (x / 2 / M) (x / 2 % M) (a - 1)
      2 * (M * (y.1 % M) + y.2 % M) + if x % 2 = 1 ∨ a = 0 then 1 else 0)
    fun x => x % 2 = 0

/-- The recorded token of the question about the agent of a graph. -/
def recordedToken (n : ℕ) (E : List (ℕ × ℕ)) : Fin (roleTable n E).tokens := ⟨1, by
  exact Nat.succ_lt_succ (Nat.succ_pos _)⟩

/-- The new token of the question about the agent of a graph. -/
def newToken (n : ℕ) (E : List (ℕ × ℕ)) : Fin (roleTable n E).tokens := ⟨2, by
  exact Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))⟩

/-! ### The exact least chances -/

/-- **Claims about a colouring in two roles.** Let a graph have at least one edge, and let there be
at least two colours. Suppose that a best colouring leaves `b` of the `k` edges with two ends of one
colour. Then the least chance that the claims of the run and of its replay do not fit is
`b / (4 k)`. No sampler has a smaller chance, also none that reads the whole history, and a sampler
with a finite noise attains it. -/
def RoleColouringMinimum : Prop :=
  ∀ {n c : ℕ} {E : Type u} [Fintype E] [DecidableEq E] [Nonempty E] (first second : E → Fin n),
    2 ≤ c → IsRowStochastic (roleKernel (c := c) first second) ∧
    ∃ b : ℕ, IsLeast (Set.range (badEdges (q := c) first second)) b ∧
      (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U)
          (f : List (RoleToken n c E) → U → RoleToken n c E),
        Finite U ∧ IsProbabilityMeasure μ ∧ IsSampler (roleKernel first second) 4 μ f ∧
        pairMean μ f (misfit first second) 3 [.bit false] [.bit true] =
          b / (4 * Fintype.card E)) ∧
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List (RoleToken n c E) → U → RoleToken n c E},
        IsSampler (roleKernel first second) 4 μ f →
        b / (4 * Fintype.card E : ℝ) ≤
          pairMean μ f (misfit first second) 3 [.bit false] [.bit true]

/-- **The exact least rescue probability of the agent of a graph.** Let `E` be a nonempty list of
`k` edges between the vertices `0, …, n - 1`. The question about the agent of this graph is
well-posed. Suppose that a best assignment of three colours leaves `b` edges in the list with two
ends of one colour. Then the least chance that the run fails and its replay succeeds is
`b / (32 k)`. No sampler has a smaller chance, also none that reads the whole history, and a sampler
that has a finite noise and reads only the step, the state and the noise attains it. -/
def RoleRescueMinimum : Prop :=
  ∀ {n : ℕ} {E : List (ℕ × ℕ)}, E ≠ [] → (∀ e ∈ E, e.1 < n ∧ e.2 < n) →
    (roleTable n E).IsOneChange (6 * n + 3) (fun _ : Fin (0 + 1) => recordedToken n E)
      (newToken n E) ∧
    ∃ b : ℕ, IsLeast (Set.range fun χ : ℕ → Fin 3 => E.countP fun e => χ e.1 = χ e.2) b ∧
      (∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U)
          (f : List (Fin (roleTable n E).tokens) → U → Fin (roleTable n E).tokens),
        Finite U ∧ IsProbabilityMeasure μ ∧
        IsSampler (roleTable n E).agent.kernel (6 * n + 4) μ f ∧
        (roleTable n E).agent.ReadsState f ∧
        pairMean μ f (rescues (roleTable n E).agent.outcome) (6 * n + 3) [recordedToken n E]
          [newToken n E] = b / (32 * E.length)) ∧
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List (Fin (roleTable n E).tokens) → U → Fin (roleTable n E).tokens},
        IsSampler (roleTable n E).agent.kernel (6 * n + 4) μ f →
        b / (32 * E.length : ℝ) ≤
          pairMean μ f (rescues (roleTable n E).agent.outcome) (6 * n + 3) [recordedToken n E]
            [newToken n E]

end WhichStep.Replay
