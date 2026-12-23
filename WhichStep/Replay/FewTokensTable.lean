module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Replay.AgentWordSize

/-! # Checking three claims in an agent table

After the recorded token and three steps of claims the agent draws one of `N` tests uniformly.
Its last token is a bit. For test `r` the probability of a one is `(r + mark) / N`. The marks
depend only on the four tokens before the test. The same table format works for both choices of
the step at which at most two tokens are possible.
-/

@[expose] public section

namespace WhichStep.Replay

/-- The four tokens before the test, with zeros in any unused positions. -/
def fewPrefix (h : List ℕ) : List ℕ :=
  [h.getD 0 0, h.getD 1 0, h.getD 2 0, h.getD 3 0]

/-- Numerators over the common denominator `D * N`. A test number outside the range is
reduced modulo `N` so that the rows are probabilities even at histories of probability zero. -/
def fewParts (D N : ℕ) (parts : List ℕ → ℕ → ℕ) (mark : List ℕ → ℕ → Bool)
    (h : List ℕ) (a : ℕ) : ℕ :=
  if h.length < 4 then parts h a * N
  else if h.length = 4 then if a < N then D else 0
  else
    let r := h.getD 4 0 % N
    let v := r + (mark (fewPrefix h) r).toNat
    if a = 0 then D * (N - v) else if a = 1 then D * v else 0

/-- The table with the three claim steps followed by the two tests. Token one means success. -/
def fewTable (T D N : ℕ) (parts : List ℕ → ℕ → ℕ) (mark : List ℕ → ℕ → Bool) : AgentTable :=
  AgentTable.ofNumbers T 6 (D * N) (fewParts D N parts mark) fun h => decide (h.getD 5 0 = 1)

variable {T D N : ℕ} {parts : List ℕ → ℕ → ℕ} {mark : List ℕ → ℕ → Bool}

/-- The first four rows keep the given probabilities. -/
theorem fewTable_kernel (pos : 0 < N) (h : List (Fin T)) (short : h.length < 4) (a : Fin T) :
    (fewTable T D N parts mark).kernel h a = (parts (h.map Fin.val) a : ℝ) / D := by
  change (fewParts D N parts mark (h.map Fin.val) a : ℝ) / (↑(D * N) : ℝ) = _
  simp only [fewParts, List.length_map, short, ite_true, Nat.cast_mul]
  exact mul_div_mul_right _ _ (by positivity)

end WhichStep.Replay
