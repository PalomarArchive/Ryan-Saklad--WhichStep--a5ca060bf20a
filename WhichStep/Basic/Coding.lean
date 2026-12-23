module

public import Mathlib.Computability.Language
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.Data.Nat.Size

/-! # Binary and unary encodings of numbers -/

@[expose] public section

section

/-! ## Numbers in binary

Each binary digit follows a `true` bit, starting with the lowest digit. A `false` bit ends the
number. Thus `6` becomes `10 11 11 0`. The length of the code for `k` is `2 * Nat.size k + 1`.
-/

namespace WhichStep.Basic.Coding

/-- Write `k` in binary in front of `rest`: the digits from the lowest to the highest, each after a
`true`, and then a `false`. The number `0` has no digits. -/
def writeBinary (k : ℕ) (rest : List Bool) : List Bool :=
  (Nat.bits k).foldr (fun d r => true :: d :: r) (false :: rest)

/-- A number takes two letters for each binary digit and one more letter. -/
@[simp] theorem length_writeBinary (k : ℕ) (rest : List Bool) :
    (writeBinary k rest).length = 2 * Nat.size k + 1 + rest.length := by
  rw [writeBinary, ← Nat.size_eq_bits_len]
  induction Nat.bits k with
  | nil => simp [Nat.add_comm]
  | cons d ds ih =>
    simp only [List.foldr_cons, List.length_cons, ih]
    omega

/-- A list of numbers takes two letters for each binary digit and one more for each number. -/
theorem length_foldr_writeBinary (l : List ℕ) :
    (l.foldr writeBinary []).length = 2 * (l.map Nat.size).sum + l.length := by
  induction l with
  | nil => rfl
  | cons k l ih =>
    rw [List.foldr_cons, length_writeBinary, ih, List.map_cons, List.sum_cons, List.length_cons]
    ring

end WhichStep.Basic.Coding

end

section

/-! ## The unary code of a natural number -/

namespace WhichStep.Basic.Coding

/-! ### Unary naturals -/

/-- Write `k` in unary, `k` ones followed by a zero, in front of `rest`. -/
def writeUnary : ℕ → List Bool → List Bool
  | 0, rest => false :: rest
  | k + 1, rest => true :: writeUnary k rest

/-- The unary word as an explicit list. -/
theorem writeUnary_eq (k : ℕ) (rest : List Bool) :
    writeUnary k rest = List.replicate k true ++ false :: rest := by
  induction k with
  | zero => rfl
  | succ k ih => simp [writeUnary, ih, List.replicate_succ]

end WhichStep.Basic.Coding

end
