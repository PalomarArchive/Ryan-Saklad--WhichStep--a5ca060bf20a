module

public import WhichStep.Replay.LongRunsNPHardStatement

/-! # Repeating graph tests while keeping the same role

Each round asks a fresh test. The run keeps the same role throughout and the replay answers
both roles, without ever seeing which was selected. In the final phase one fair coin is
assigned to each complete sequence of claims. The number of repetitions is fixed.
-/

@[expose] public section

namespace WhichStep.Replay.Amplify

/-- Corresponding step in the one-test agent. -/
def stage (r t : ℕ) : ℕ :=
  if 2 + 2 * r ≤ t then t - (2 + 2 * r) + 4 else if t < 2 then t else 2 + t % 2

/-- A test answer appends one digit to each claim sequence and restores the place
of the run. A query or initial choice only updates the two local registers. -/
def memory (n : ℕ) (E : List (ℕ × ℕ)) (r t u w a b j : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let y := roleMemory E (stage r t) u w j
  if stage r t = 3 then (u, w % 2, roleSize n E * a + y.1, roleSize n E * b + y.2)
  else (y.1, y.2, a, b)

/-- Local registers for a query, or the two full claim codes for a coin. -/
def parts (n : ℕ) (E : List (ℕ × ℕ)) (r t x j : ℕ) : ℕ :=
  let M := roleSize n E
  let B := M ^ r
  let u := x / 2 / B / B / M
  let w := x / 2 / B / B % M
  let a := x / 2 / B % B
  let b := x / 2 % B
  roleParts E (stage r t) (if 2 + 2 * r ≤ t then a else u)
    (if 2 + 2 * r ≤ t then b else w) j

/-- Encode two local registers, two sequences of claims and a failure bit. -/
def update (n : ℕ) (E : List (ℕ × ℕ)) (r t x j : ℕ) : ℕ :=
  let M := roleSize n E
  let B := M ^ r
  let y := memory n E r t (x / 2 / B / B / M) (x / 2 / B / B % M)
    (x / 2 / B % B) (x / 2 % B) (j - 1)
  2 * (B * (B * (M * (y.1 % M) + y.2.1 % M) + y.2.2.1 % B) + y.2.2.2 % B) +
    if x % 2 = 1 ∨ j = 0 then 1 else 0

/-- State table with one change, one role bit, two steps per round and one step per
possible stored claim code. -/
def table (n : ℕ) (E : List (ℕ × ℕ)) (r : ℕ) : StateTable :=
  let M := roleSize n E
  let B := M ^ r
  .ofNumbers (n + 2 * E.length + 10) (2 * (B * (B * (M * M)))) (2 + 2 * r + B)
    (6 * E.length) (by have : 0 < M := Nat.succ_pos _; unfold B; positivity)
    (parts n E r) (update n E r) fun x => x % 2 = 0

end WhichStep.Replay.Amplify
