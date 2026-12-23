module

public import Mathlib.Data.Nat.Size
public import WhichStep.Replay.RescuePlansStatement

/-! # Statements: a program for the range of the rescue probability

Two runs start from different histories of equal length and read the same noise. The program
`rescueEnds` reads the tables of the agent for the next `m` steps after both histories. It returns
two fractions, one close to the least and one close to the greatest probability that the first run
fails and the second succeeds, over all samplers for these tables.

The program goes backward through the histories. For every history it makes the table of the plans
that the history can follow up to a small error. To do this it rounds the probabilities of the next
tokens down to whole numbers of small units. Then it goes through the tokens and marks all lists of
units that the plans of the next histories can have received. At the end it compares the costs of
all pairs of plans that it accepted.

* `Counted`: a result together with the number of steps and the largest number that was written
  down. Every operation of the program is one of the operations defined here.
* `HistoryTree`, `historyTree`: the input, which is the finite tree of tables after one history.
* `acceptedPlans`: the table of the plans that a history can follow.
* `rescueEnds`: the program.
* `AcceptedPlansCorrect`: the program accepts all plans that can be followed up to `1 / M`, and only
  plans that can be followed up to `2 / M`.
* `RescueEndsCorrect`: the two fractions are within `4 * m / M` of the two ends of the range.
* `RescueEndsCount`: for fixed `m` and `M` the number of steps is at most a constant times a fixed
  power of the number of tokens. The length of every number is at most the length of the numbers in
  the input, plus a constant times the length of the number of tokens, plus a constant.
* `RescueEndsCountByLength`: so both are at most polynomials in the length of the input.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsRowStochastic)
open scoped Finset

/-! ### Computations that count what they do -/

/-- The result of a computation, the number of steps it took, and the largest whole number that it
wrote down. One step is one operation on whole numbers, one comparison or one look at a table. To
read the numbers that an operation needs is part of its step. -/
structure Counted (α : Type) where
  /-- The result. -/
  value : α
  /-- The number of steps. -/
  steps : ℕ
  /-- The largest whole number that was written down, or `0` if there was none. -/
  largest : ℕ

namespace Counted

variable {α ι κ : Type}

/-- To run two computations one after the other adds their steps. To return something that is there
already takes no step. -/
instance : Monad Counted where
  pure a := ⟨a, 0, 0⟩
  bind x f := ⟨(f x.value).value, x.steps + (f x.value).steps, max x.largest (f x.value).largest⟩

/-- Write down the result of one operation on whole numbers. This is one step. -/
def number (a : ℕ) : Counted ℕ := ⟨a, 1, a⟩

/-- Look at one cell of a table, compare two numbers or combine two answers. This is one step, and
no new number is written down. -/
def look (a : α) : Counted α := ⟨a, 1, 0⟩

/-- Fill a table with one cell for each index. Each cell costs one step in addition to the steps for
its content. The number of cells is written down, because the addresses of the cells go up to it. -/
def table [Fintype ι] (f : ι → Counted α) : Counted (ι → α) :=
  ⟨fun i => (f i).value, ∑ i, ((f i).steps + 1),
    max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest)⟩

/-- Add up one number for each index. Each addition costs one step in addition to the steps for the
number. -/
def total [Fintype ι] (f : ι → Counted ℕ) : Counted ℕ :=
  ⟨∑ i, (f i).value, ∑ i, ((f i).steps + 1),
    max (∑ i, (f i).value) (max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest))⟩

/-- Ask a question for each index, and find out whether some answer is yes. -/
def search [Fintype ι] (f : ι → Counted Bool) : Counted Bool :=
  ⟨decide (∃ i, (f i).value = true), ∑ i, ((f i).steps + 1),
    max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest)⟩

/-- The least number over all indices, or `start` if no number is smaller. -/
def least [Fintype ι] (start : ℕ) (f : ι → Counted ℕ) : Counted ℕ :=
  ⟨Finset.univ.fold min start fun i => (f i).value, ∑ i, ((f i).steps + 1),
    max start (max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest))⟩

/-- The greatest number over all indices, or `0` if there is no index. -/
def greatest [Fintype ι] (f : ι → Counted ℕ) : Counted ℕ :=
  ⟨Finset.univ.sup fun i => (f i).value, ∑ i, ((f i).steps + 1),
    max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest)⟩

/-- Copy the table `T` of marks. Then compute one cell for each index, or none, and mark this
cell in the copy. The copy costs one step for each cell. -/
def mark [Fintype ι] [Fintype κ] [DecidableEq κ] (T : κ → Bool) (f : ι → Counted (Option κ)) :
    Counted (κ → Bool) :=
  ⟨fun x => T x || decide (∃ i, (f i).value = some x),
    Fintype.card κ + ∑ i, ((f i).steps + 1),
    max (Fintype.card κ) (max (Fintype.card ι) (Finset.univ.sup fun i => (f i).largest))⟩

/-- Run one round for each entry of a list, one after the other. Each round changes the state `a`
and costs one step in addition to the steps of its body. -/
def rounds (f : ι → α → Counted α) : List ι → α → Counted α
  | [], a => ⟨a, 0, 0⟩
  | i :: rest, a =>
    ⟨(rounds f rest (f i a).value).value,
      (f i a).steps + 1 + (rounds f rest (f i a).value).steps,
      max (f i a).largest (rounds f rest (f i a).value).largest⟩

end Counted

open Counted

/-! ### The input -/

/-- The tables of an agent with `n` tokens for the next `l` steps after one history. With no step
left this is the outcome of the history. Otherwise it lists for each token `b` a number and the
tables after `b`. The number is the probability of `b`, or a bound on it. -/
def HistoryTree (n : ℕ) : ℕ → Type
  | 0 => Bool
  | l + 1 => Fin n → ℚ × HistoryTree n l

/-- The tables after the history `h`, read off from the bounds `k` and the outcome `g`. -/
def historyTree {n : ℕ} (k : List (Fin n) → Fin n → ℚ) (g : List (Fin n) → Bool) :
    (l : ℕ) → List (Fin n) → HistoryTree n l
  | 0, h => g h
  | l + 1, h => fun b => (k h b, historyTree k g l (h ++ [b]))

/-- All numerators and denominators in the tables are at most `D`. -/
def HistoryTree.NumbersAtMost {n : ℕ} (D : ℕ) : (l : ℕ) → HistoryTree n l → Prop
  | 0, _ => True
  | l + 1, t => ∀ b, (t b).1.num.toNat ≤ D ∧ (t b).1.den ≤ D ∧
      HistoryTree.NumbersAtMost D l (t b).2

/-- The length of the input: the number of binary digits of all numerators and denominators in the
tables, and one digit for each outcome. -/
def HistoryTree.length {n : ℕ} : (l : ℕ) → HistoryTree n l → ℕ
  | 0, _ => 1
  | l + 1, t => ∑ b, ((t b).1.num.toNat.size + (t b).1.den.size + HistoryTree.length l (t b).2)

/-! ### The program -/

section Program

/-- The number `x` in units of `1 / N`, rounded down and cut at `N`. -/
def unitsOf (N : ℕ) (x : ℚ) : Counted ℕ := do
  let x ← look x
  let a ← Counted.number (x.num.toNat * N)
  let b ← Counted.number (a / x.den)
  Counted.number (min b N)

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ}

/-- The list of units after the plan `a` received `s` more units. No plan has more than `N`. -/
def give (s : ℕ) (y : X → Fin (N + 1)) (a : X) : Counted (X → Fin (N + 1)) := do
  let z ← Counted.number (y a + s)
  let z ← Counted.number (min z N)
  table fun x => look (if x = a then Fin.ofNat (N + 1) z else y x)

/-- The table `T` marks the lists of units that the plans can have received from the tokens before.
Now comes a token with `s` units, and `ok` says which plans the history with this token can follow.
One such plan receives the units, or none does. -/
def addToken (s : ℕ) (ok : X → Bool) (T : (X → Fin (N + 1)) → Bool) :
    Counted ((X → Fin (N + 1)) → Bool) :=
  mark T fun p : (X → Fin (N + 1)) × X => do
    let stored ← look (T p.1)
    let allowed ← look (ok p.2)
    let y ← give s p.1 p.2
    look (if stored && allowed then some y else none)

/-- The list `a` of plans has `Q` places, and `n` is the number of tokens. Is there a marked list of
units that covers the shares of the places, except for a part of `2 * n / N`? All numbers are
multiplied by `N * Q`. -/
def covers {Q : ℕ} (n : ℕ) (T : (X → Fin (N + 1)) → Bool) (a : Fin Q → X) : Counted Bool := do
  let count ← table fun x => total fun j => look (if a j = x then 1 else 0)
  let need ← Counted.number (N * Q)
  let gap ← Counted.number (2 * n)
  let gap ← Counted.number (gap * Q)
  search fun y : X → Fin (N + 1) => do
    let stored ← look (T y)
    let s ← total fun x => do
      let u ← Counted.number (y x * Q)
      let v ← Counted.number (count x * N)
      Counted.number (min u v)
    let s ← Counted.number (s + gap)
    look (stored && decide (need ≤ s))

/-- **The plans that a history can follow.** The history is given by the tables `t` after it. With
no step left the plan has to be the outcome. Otherwise the probability `1` is cut into `n * M`
units, and the program first finds the plans of the histories with one more token. Then it marks the
lists of units that these plans can receive, token by token. It accepts a plan if a marked list
covers it. -/
def acceptedPlans (q : ℕ → ℕ) (M : ℕ) {n : ℕ} :
    (l : ℕ) → HistoryTree n l → Counted (Plan q l → Bool)
  | 0, t => table fun a : Bool => look (a == (show Bool from t))
  | l + 1, t => do
    let _ ← Counted.number (n * M)
    let units ← table fun b => unitsOf (n * M) (t b).1
    let next ← table fun b => acceptedPlans q M l (t b).2
    let empty ← table fun y : Plan q l → Fin (n * M + 1) => do
      let used ← search fun x => look (decide (0 < (y x : ℕ)))
      look !used
    let marked ← rounds (fun b T => addToken (units b) (next b) T) (List.finRange n) empty
    table fun a : Plan q (l + 1) => covers n marked a.place

/-- Two histories follow the plans `a` and `b` and draw the same places. This is the number of ways
to draw the places for which the first one fails and the second one succeeds. -/
def planHits (q : ℕ → ℕ) : (l : ℕ) → Plan q l → Plan q l → Counted ℕ
  | 0, a, b => look (if a.outcome = false ∧ b.outcome = true then 1 else 0)
  | l + 1, a, b => total fun j => do
    let x ← look (a.place j)
    let y ← look (b.place j)
    planHits q l x y

/-- The number of ways to draw the places of a plan of depth `l`. -/
def planPaths (q : ℕ → ℕ) (l : ℕ) : ℕ := ∏ i ∈ Finset.range l, q (i + 1)

/-- **The program.** The input consists of the tables `t` and `t'` after two histories, `m` steps
are left, and `1 / M` is the error allowed at every step. The program finds the plans that the two
histories can follow. Then it compares the costs of all pairs of these plans. It returns the least
and the greatest cost as the numerators of two fractions with the denominator
`planPaths (draws m M) m`. The numbers of places `draws m M` and this denominator belong to the
program, because they depend on `m` and `M` only. -/
def rescueEnds (m M : ℕ) {n : ℕ} (t t' : HistoryTree n m) : Counted (ℕ × ℕ) := do
  let A ← acceptedPlans (draws m M) M m t
  let A' ← acceptedPlans (draws m M) M m t'
  let low ← least (planPaths (draws m M) m) fun p : Plan (draws m M) m × Plan (draws m M) m => do
    let one ← look (A p.1)
    let two ← look (A' p.2)
    let c ← planHits (draws m M) m p.1 p.2
    look (if one && two then c else planPaths (draws m M) m)
  let high ← greatest fun p : Plan (draws m M) m × Plan (draws m M) m => do
    let one ← look (A p.1)
    let two ← look (A' p.2)
    let c ← planHits (draws m M) m p.1 p.2
    look (if one && two then c else 0)
  pure (low, high)

end Program

/-! ### Bounds on the number of steps -/

section Bounds

/-- The number of steps that it takes to count the ways to draw the places of two plans. -/
def hitSteps (q : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | l + 1 => q (l + 1) * (hitSteps q l + 3)

/-- A factor for the number of steps of `acceptedPlans` with `l` tokens left. It does not depend on
the number of tokens. -/
def acceptFactor (q : ℕ → ℕ) (M : ℕ) : ℕ → ℕ
  | 0 => 4
  | l + 1 => acceptFactor q M l +
      20 * planCount q l ^ 2 * planCount q (l + 1) * q (l + 1) * M ^ planCount q l

/-- The factor for the number of steps of the whole program. It depends on `m` and `M` only. -/
def stepFactor (m M : ℕ) : ℕ :=
  2 * acceptFactor (draws m M) M m +
    2 * planCount (draws m M) m ^ 2 * (hitSteps (draws m M) m + 4)

end Bounds

/-! ### What the program does -/

/-- **What the program accepts.** The numbers in the tables are bounds between `0` and `1` on the
probabilities of the next tokens. Then the program accepts every plan that the history can follow up
to `1 / M`, and every plan that it accepts can be followed up to `2 / M`. -/
def AcceptedPlansCorrect : Prop :=
  ∀ {q : ℕ → ℕ}, (∀ l, 0 < q (l + 1)) → ∀ {M n : ℕ}, 0 < M → 0 < n →
    ∀ {k : List (Fin n) → Fin n → ℚ}, (∀ h b, k h b ∈ Icc 0 1) → ∀ (g : List (Fin n) → Bool)
      (l : ℕ) (h : List (Fin n)) (a : Plan q l),
      (Follows q (fun h b => (k h b : ℝ)) (fun h => if g h then 1 else 0) (1 / M) l h a →
        (acceptedPlans q M l (historyTree k g l h)).value a = true) ∧
      ((acceptedPlans q M l (historyTree k g l h)).value a = true →
        Follows q (fun h b => (k h b : ℝ)) (fun h => if g h then 1 else 0) (2 / M) l h a)

/-- **The program finds both ends of the range.** Two runs start from different histories of equal
length, `m` tokens follow, and all probabilities of the kernel `K` are rational. Let `low` and
`high` be the least and the greatest probability that the first run fails and the second succeeds,
over all samplers for `K`. The two fractions that the program returns differ from them by at most
`4 * m / M`. So for every error `ε` it is enough to take a whole number `M` that is at least `4` and
at least `4 * m / ε`. -/
def RescueEndsCorrect : Prop :=
  ∀ (m M : ℕ), 4 ≤ M → ∀ {n : ℕ} {K : List (Fin n) → Fin n → ℚ},
    IsRowStochastic (fun h b => (K h b : ℝ)) → ∀ (g : List (Fin n) → Bool)
      {h h' : List (Fin n)}, h.length = h'.length → h ≠ h' →
      ∃ low high : ℝ,
        IsLeast (pairValues (fun h b => (K h b : ℝ))
          (rescues fun h => if g h then 1 else 0) m h h') low ∧
        IsGreatest (pairValues (fun h b => (K h b : ℝ))
          (rescues fun h => if g h then 1 else 0) m h h') high ∧
        |((rescueEnds m M (historyTree K g m h) (historyTree K g m h')).value.1 : ℝ) /
          planPaths (draws m M) m - low| ≤ 4 * m / M ∧
        |((rescueEnds m M (historyTree K g m h) (historyTree K g m h')).value.2 : ℝ) /
          planPaths (draws m M) m - high| ≤ 4 * m / M

/-- **The number of steps and the length of the numbers.** There are `n` tokens, `m` steps are left,
and all numerators and denominators in the two tables are at most `D`. Then the program takes at
most `stepFactor m M * (n + 1) ^ (m + P)` steps, where `P` is the number of plans of depth `m - 1`.
The length of every whole number that it writes down, in binary digits, is at most the length of `D`
plus `P` times the length of `n + 1` plus the length of `stepFactor m M`. For fixed `m` and `M` the
numbers `P` and `stepFactor m M` are fixed. -/
def RescueEndsCount : Prop :=
  ∀ (m M : ℕ), 0 < M → ∀ {n D : ℕ}, 0 < D → ∀ (t t' : HistoryTree n m),
    HistoryTree.NumbersAtMost D m t → HistoryTree.NumbersAtMost D m t' →
      (rescueEnds m M t t').steps ≤
        stepFactor m M * (n + 1) ^ (m + planCount (draws m M) (m - 1)) ∧
      (rescueEnds m M t t').largest.size ≤
        D.size + planCount (draws m M) (m - 1) * (n + 1).size + (stepFactor m M).size

/-- **The same bounds in terms of the length of the input.** Let `L` be the number of binary digits
of all numbers in the two tables, and let `P` be the number of plans of depth `m - 1`. Then the
program takes at most `stepFactor m M * (L + 1) ^ (m + P)` steps. Every whole number that it writes
down has at most `(P + 1) * (L + 1)` binary digits plus the length of `stepFactor m M`. For fixed
`m` and `M` both bounds are polynomials in `L`. -/
def RescueEndsCountByLength : Prop :=
  ∀ (m M : ℕ), 0 < M → ∀ {n : ℕ} (t t' : HistoryTree n m),
    (rescueEnds m M t t').steps ≤ stepFactor m M *
      (HistoryTree.length m t + HistoryTree.length m t' + 1) ^
        (m + planCount (draws m M) (m - 1)) ∧
    (rescueEnds m M t t').largest.size ≤ (planCount (draws m M) (m - 1) + 1) *
      (HistoryTree.length m t + HistoryTree.length m t' + 1) + (stepFactor m M).size

end WhichStep.Replay
