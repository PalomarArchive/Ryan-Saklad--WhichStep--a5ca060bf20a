module

public import WhichStep.Replay.RescueCouplingSearchStatement
public import WhichStep.Replay.RescueProgramStatement

/-! # Integer operations for the search over extreme couplings

The marginal laws are given in integer units of a common denominator. The
algorithm never divides. Each support gives a dense table or fails. A fixed
complete scan is charged even when an earlier comparison would suffice.

The word operations are comparisons, Boolean operations, additions, subtractions
and table reads or writes. Tables have a fixed enumeration of the tokens. The
binary cost charges one bit position per word operation per bit of the longest
word, including one extra position for the zero word or a carry.
-/

@[expose] public section

namespace WhichStep.Replay.CouplingSearch

open Basic.Probability (IsCoupling)
open scoped Finset

variable {V : Type} [Fintype V]

/-- The permissible cells, from an integer test on each row and column. -/
def cells (p q : V → ℕ) : Finset (V × V) :=
  (Finset.univ.filter fun i => 0 < p i) ×ˢ (Finset.univ.filter fun j => 0 < q j)

/-- Maximum word needed for a trial's table and its partial sums. Both row and
column additions are on nonnegative numbers. -/
def totals (J : V → V → ℕ) : ℕ :=
  max (Finset.univ.sup fun i => ∑ j, J i j) (Finset.univ.sup fun j => ∑ i, J i j)

/-- Each of the two leaf tests scans ordered pairs of cells, charging endpoint
and cell comparisons, logic and indexing. The remaining passes erase the cell,
update two marginal arrays and write one dense table. -/
def pivotWork (v a : ℕ) : ℕ := 24 * (a+1)^2 + 8 * (v+1)^2

/-- Two scans for row and column sums, a support mask check and output. -/
def verifyWork (v : ℕ) : ℕ := 16 * (v+1)^2

/-- The per-trial budget allows one pivot for each permissible cell. -/
def trialWork (v a : ℕ) : ℕ := v^2 + a * pivotWork v a + verifyWork v

/-- Scan the margins, fill the cell mask and enumerate all its subsets by doubling
the current list once per permissible cell. The masks have one bit per cell. -/
def maskWork (v a : ℕ) : ℕ := 8 * (v+1)^2 + 4 * (a+1) * 2^a

/-- A proposed table may need comparison against every earlier output. -/
def insertWork (v t : ℕ) : ℕ := (t+1) * (4 * (v+1)^2)

/-- With at most `s` possible tokens on each side this is quadratic in `v`. -/
def enumerationWork (v s : ℕ) : ℕ :=
  let a := s * s
  maskWork v a + 2^a * (trialWork v a + insertWork v (2^a))

/-- Width bound for data and addresses, in bits. -/
def enumerationBits (v s D : ℕ) : ℕ := D.size + s*s + 2 * (v+1).size + 1

/-- Charge word operations at the maximum binary width of the data and addresses. -/
def bitWork {α : Type} (c : Counted α) : ℕ := c.steps * (c.largest.size + 1)

variable [DecidableEq V]

/-- Remove the mass used at the selected coordinate of one marginal. -/
def deduct (p : V → ℕ) (i : V) (w : ℕ) (x : V) : ℕ :=
  p x - if x = i then w else 0

/-- Write the chosen mass back into the reconstructed table. -/
def restore (c : V × V) (w : ℕ) (J : V → V → ℕ) (x y : V) : ℕ :=
  J x y + if (x,y) = c then w else 0

/-- Peel in integer units, accounting for every leaf search and table update.
The base case initializes a zero matrix. -/
noncomputable def integerPeel :
    ℕ → Finset (V × V) → (V → ℕ) → (V → ℕ) → Counted (Option (V → V → ℕ))
  | 0, _, _, _ => ⟨some 0, (Fintype.card V)^2, (Fintype.card V)^2⟩
  | r+1, S, p, q =>
    let scan := pivotWork (Fintype.card V) #S
    match leaf S with
    | none => ⟨none, scan, #S⟩
    | some c =>
      let w := min (p c.1) (q c.2)
      let t := integerPeel r (S.erase c) (deduct p c.1 w) (deduct q c.2 w)
      let out := t.value.map (restore c w)
      let peak := out.elim 0 fun J => Finset.univ.sup fun i => Finset.univ.sup (J i)
      ⟨out, scan + t.steps, max #S (max w (max peak t.largest))⟩

/-- An accepted table satisfies both marginal tests and uses only proposed cells. -/
noncomputable def integerTrial (p q : V → ℕ) (S : Finset (V × V)) :
    Counted (Finset (V → V → ℕ)) :=
  let t := integerPeel #S S p q
  match t.value with
  | none => ⟨∅, t.steps, t.largest⟩
  | some J =>
    let out := if (∀ x, ∑ y, J x y = p x) ∧ (∀ y, ∑ x, J x y = q y) ∧
      (∀ x y, (x,y) ∉ S → J x y = 0) then {J} else ∅
    ⟨out, t.steps + verifyWork (Fintype.card V), max t.largest (totals J)⟩

/-- The integer vertex list. The address bound covers a dense block of output
tables, indexed by subsets of the permissible cells. -/
noncomputable def integerEnumeration (p q : V → ℕ) : Counted (Finset (V → V → ℕ)) :=
  let v := Fintype.card V
  let masks := (cells p q).powerset
  let cap := #masks * (v+1)^2
  let input := max (Finset.univ.sup p) (Finset.univ.sup q)
  ⟨masks.biUnion fun S => (integerTrial p q S).value,
    maskWork v #(cells p q) +
      ∑ S ∈ masks, ((integerTrial p q S).steps + insertWork v #masks),
    max cap (max input (masks.sup fun S => (integerTrial p q S).largest))⟩

/-- **Integer enumeration of the one-step vertices.** Reading each returned
table in units of the input denominator gives exactly the extreme couplings.
The word and binary charges are polynomial for fixed support. -/
def IntegerSearchTime : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {p q : V → ℕ} {D s : ℕ},
    0 < D → ∑ i, p i = D → ∑ i, q i = D →
    #{i | 0 < p i} ≤ s → #{j | 0 < q j} ≤ s →
    let t := integerEnumeration p q
    let v := Fintype.card V
    (↑(t.value.image fun J i j => (J i j : ℝ) / D) : Set (V → V → ℝ)) =
      {J | IsCoupling (fun i => (p i : ℝ) / D) (fun j => (q j : ℝ) / D) J}.extremePoints ℝ ∧
    t.steps ≤ enumerationWork v s ∧ t.largest.size + 1 ≤ enumerationBits v s D ∧
    bitWork t ≤ enumerationWork v s * enumerationBits v s D

end WhichStep.Replay.CouplingSearch
