module

public import WhichStep.Replay.AgentWordStatement
public import WhichStep.Replay.RescueProgramStatement

/-! # Statements: plans and a program for two changes in one run

A run is replayed twice on its own noise, with the token `a` at step `t` and with the token `a'` at
the same or a later step `t'`. How likely is it, given the run, that the first replay fails and the
second succeeds? The answer depends on the sampler. This file states that the plans and the program
for one change give the least and the greatest answer up to a small error. Only the bounds on the
next token are different.

* `replayBounds`: the bounds on the next token in a replay, given the run. Before the change the
  replay repeats the run. After the change a token has at most the probability that the agent gives
  it, divided by the probability of the token that the run took at this step, and at most `1`.
* `replayStart`: the history of a replay after step `t`.
* `PlansGiveTheReplayRange`: finitely many plans give the two ends of the range.
* `replayTree`: the tables of these bounds, computed from the tables of the kernel. For every number
  this takes at most one division of two fractions, which are brought to lowest terms with Euclid's
  algorithm.
* `replayEnds`: the program. It computes these tables for both replays and runs `rescueEnds` on
  them.
* `ReplayEndsCorrect`, `ReplayEndsCount`: the program finds the two ends of the range up to
  `4 * m / M`, and the number of steps it takes.
-/

@[expose] public section

namespace WhichStep.Replay

open Set Counted
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

section Definitions

/-- The bounds on the next token in the replay with `a` at step `t`, given that the run was `s`.
Before step `t` the replay has the tokens of the run, and at step `t` it has the token `a`. At a
later step let `α` be the probability that the agent gave to the token of the run at this step. Then
the token `b` after the history `h` has at most the probability `K h b / α`, and at most `1`. The
numbers can be rational or real. A history with `T` or more tokens has no next step, and the value
`K h b` there has no meaning. -/
def replayBounds {F : Type*} [Field F] [LinearOrder F] {V : Type*} [DecidableEq V] {T : ℕ}
    (K : List V → V → F) (s : Fin T → V) (t : Fin T) (a : V) (h : List V) (b : V) : F :=
  if hr : h.length < t then if b = s ⟨h.length, hr.trans t.isLt⟩ then 1 else 0
  else if h.length = t then if b = a then 1 else 0
  else if hr : h.length < T then min 1 (K h b / K (before [] s ⟨h.length, hr⟩) (s ⟨h.length, hr⟩))
  else K h b

/-- The first `t + 1` tokens of the replay with `a'` at step `t'`, for a step `t` that is not later
than `t'`. They are the tokens of the run, except that the last one is `a'` if `t` is `t'`. -/
def replayStart {V : Type*} {T : ℕ} (s : Fin T → V) (t t' : Fin T) (a' : V) : List V :=
  before [] s t ++ [if t' = t then a' else s t]

end Definitions

/-- **Plans for two changes in one run.** Take a run of positive probability and two different
changes, each to a token that the run does not have, the first at step `t` and the second at the
same or a later step. After step `t` there are `m` more steps. Let `low` and `high` be the least and
the greatest probability, given the run, that the first replay fails and the second succeeds, over
all samplers for the kernel `K`. The sets `A` and `A'` contain all plans that the two replays can
follow from step `t + 1` on up to `1 / M` under the bounds `replayBounds`, and only plans that they
can follow up to `2 / M`. Then the least and the greatest cost of a plan in `A` with a plan in `A'`
differ from `low` and `high` by at most `4 * m / M`. The numbers of places are the same as for one
change. -/
def PlansGiveTheReplayRange : Prop :=
  ∀ (m M : ℕ), 4 ≤ M →
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
      t + 1 + m = T →
    ∀ A A' : Set (Plan (draws m M) m),
      {x | Follows (draws m M) (replayBounds K s t a) g (1 / M) m (replayStart s t t a) x} ⊆ A →
      A ⊆ {x | Follows (draws m M) (replayBounds K s t a) g (2 / M) m (replayStart s t t a) x} →
      {x | Follows (draws m M) (replayBounds K s t' a') g (1 / M) m
        (replayStart s t t' a') x} ⊆ A' →
      A' ⊆ {x | Follows (draws m M) (replayBounds K s t' a') g (2 / M) m
        (replayStart s t t' a') x} →
      ∃ low high least greatest : ℝ,
        IsLeast (pairBlameValues K (rescues g) s t a t' a') low ∧
        IsGreatest (pairBlameValues K (rescues g) s t a t' a') high ∧
        IsLeast (image2 (planCost (draws m M) m) A A') least ∧
        IsGreatest (image2 (planCost (draws m M) m) A A') greatest ∧
        |least - low| ≤ 4 * m / M ∧ |greatest - high| ≤ 4 * m / M

section Program

/-- **Euclid's algorithm.** It finds the greatest common divisor of two whole numbers. Each division
with remainder is one step. -/
def euclidGcd (a b : ℕ) : Counted ℕ :=
  if a = 0 then look b else do
    let _ ← Counted.number (b % a)
    euclidGcd (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero ‹_›)

/-- The quotient `x / y` of two fractions, cut at `1`. If `y` is positive, then the last two numbers
are its numerator and its denominator in lowest terms. -/
def cutQuotient (x y : ℚ) : Counted ℚ := do
  let x ← look x
  let y ← look y
  let a ← Counted.number (x.num.toNat * y.den)
  let b ← Counted.number (x.den * y.num.toNat)
  let a ← Counted.number (min a b)
  let c ← euclidGcd a b
  let a ← Counted.number (a / c)
  let b ← Counted.number (b / c)
  pure (a / b)

variable {n T : ℕ}

/-- The number `replayBounds K s t a h b`, found from the tables of the kernel. Three comparisons
tell whether the next step lies before the change, at the change or after it, and whether there is a
next step. -/
def replayEntry (K : List (Fin n) → Fin n → ℚ) (s : Fin T → Fin n) (t : Fin T) (a : Fin n)
    (h : List (Fin n)) (b : Fin n) : Counted ℚ := do
  let _ ← look (decide (h.length < t))
  let _ ← look (decide (h.length = t))
  let _ ← look (decide (h.length < T))
  if hr : h.length < t then look (if b = s ⟨h.length, hr.trans t.isLt⟩ then 1 else 0)
  else if h.length = t then look (if b = a then 1 else 0)
  else if hr : h.length < T then
    cutQuotient (K h b) (K (before [] s ⟨h.length, hr⟩) (s ⟨h.length, hr⟩))
  else look (K h b)

/-- **The tables of a replay.** They list the bounds `replayBounds K s t a` and the outcomes for the
next `l` steps after the history `h`. They are filled cell by cell from the tables of the kernel. -/
def replayTree (K : List (Fin n) → Fin n → ℚ) (g : List (Fin n) → Bool) (s : Fin T → Fin n)
    (t : Fin T) (a : Fin n) : (l : ℕ) → List (Fin n) → Counted (HistoryTree n l)
  | 0, h => look (g h)
  | l + 1, h => table fun b => do
    let x ← replayEntry K s t a h b
    let rest ← replayTree K g s t a l (h ++ [b])
    pure (x, rest)

/-- **The program for two changes in one run.** The input consists of the tables of the kernel `K`
and of the outcome `g`, the run `s` and the two changes. The program computes the tables of the two
replays for the `m` steps after step `t`. Then it runs `rescueEnds` on them. -/
def replayEnds (m M : ℕ) (K : List (Fin n) → Fin n → ℚ) (g : List (Fin n) → Bool)
    (s : Fin T → Fin n) (t : Fin T) (a : Fin n) (t' : Fin T) (a' : Fin n) : Counted (ℕ × ℕ) := do
  let one ← replayTree K g s t a m (replayStart s t t a)
  let two ← replayTree K g s t' a' m (replayStart s t t' a')
  rescueEnds m M one two

end Program

/-- **The program finds both ends of the range for two changes in one run.** All probabilities of
the kernel `K` are rational. The run has a positive probability, the two changes are as in
`PlansGiveTheReplayRange`, and `m` steps follow the first of them. The two fractions that the
program returns differ by at most `4 * m / M` from the least and the greatest probability, given the
run, that the first replay fails and the second succeeds. -/
def ReplayEndsCorrect : Prop :=
  ∀ (m M : ℕ), 4 ≤ M → ∀ {n : ℕ} {K : List (Fin n) → Fin n → ℚ},
    IsRowStochastic (fun h b => (K h b : ℝ)) → ∀ (g : List (Fin n) → Bool) {T : ℕ}
      (s : Fin T → Fin n), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t t' : Fin T) (a a' : Fin n), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
      t + 1 + m = T →
      ∃ low high : ℝ,
        IsLeast (pairBlameValues (fun h b => (K h b : ℝ))
          (rescues fun h => if g h then 1 else 0) s t a t' a') low ∧
        IsGreatest (pairBlameValues (fun h b => (K h b : ℝ))
          (rescues fun h => if g h then 1 else 0) s t a t' a') high ∧
        |((replayEnds m M K g s t a t' a').value.1 : ℝ) / planPaths (draws m M) m - low| ≤
          4 * m / M ∧
        |((replayEnds m M K g s t a t' a').value.2 : ℝ) / planPaths (draws m M) m - high| ≤
          4 * m / M

/-- **The number of steps for two changes in one run.** All numerators and denominators of the
kernel are at most `D`, a number with `D.size` binary digits. To compute the tables of the two
replays takes at most `(26 + 8 * D.size) * (n + 1) ^ m` steps. For the rest the bound for one change
holds. In the bound on the length of the numbers the length of `D` counts twice, because the tables
of the replays contain quotients of two numbers of the kernel. For fixed `m` and `M` both bounds are
polynomials in `n` and in the length of `D`. -/
def ReplayEndsCount : Prop :=
  ∀ (m M : ℕ), 0 < M → ∀ {n D : ℕ} {K : List (Fin n) → Fin n → ℚ},
    (∀ h b, 0 ≤ K h b ∧ (K h b).num.toNat ≤ D ∧ (K h b).den ≤ D) →
    ∀ (g : List (Fin n) → Bool) {T : ℕ} (s : Fin T → Fin n) (t t' : Fin T) (a a' : Fin n),
      (replayEnds m M K g s t a t' a').steps ≤
        stepFactor m M * (n + 1) ^ (m + planCount (draws m M) (m - 1)) +
          (26 + 8 * D.size) * (n + 1) ^ m ∧
      (replayEnds m M K g s t a t' a').largest.size ≤
        2 * D.size + planCount (draws m M) (m - 1) * (n + 1).size + (stepFactor m M).size

end WhichStep.Replay
