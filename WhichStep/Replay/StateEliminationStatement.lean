module

public import WhichStep.Basic.Feasibility
public import WhichStep.Replay.RescueProgramStatement

/-! # An integer feasibility test for linear programs of bounded dimension

Fourier–Motzkin elimination compares all lower bounds on a variable with all upper
bounds. Multiplying by the two pivot magnitudes avoids division. A discarded row
becomes the zero inequality, so the number of rows is independent of the data.

A step is an integer multiplication, subtraction, comparison or cell write.
The input is a dense integer table. The magnitude counter measures the data,
including both products and the difference before masking out an unused pair.
-/

@[expose] public section

namespace WhichStep.Replay.StateElimination

open Basic.Feasibility

universe u v w

/-- A weak linear inequality. The last entry, indexed by `none`, is the right side. -/
abbrev Row (J : Type*) := Option J → ℤ

variable {J R : Type*}

/-- Keep pivot-free rows, filling unused slots with zeros. Each cell costs one test
and one write. -/
def keep (j : J) (a : Row J) (k : Option J) : Counted ℤ :=
  let v := if a (some j) = 0 then a k else 0
  ⟨v, 2, v.natAbs⟩

/-- A positive and a negative row give a constraint free of the pivot. Each cell
costs two sign tests, two multiplications, a subtraction and a write. -/
def combine (j : J) (a b : Row J) (k : Option J) : Counted ℤ :=
  let p := a (some j) * b k
  let q := b (some j) * a k
  let d := p - q
  ⟨if 0 < a (some j) ∧ b (some j) < 0 then d else 0, 6,
    max p.natAbs (max q.natAbs d.natAbs)⟩

/-- The cells filled by a single elimination step, with their individual costs. -/
def stage (j : J) (xs : List (Row J)) : List (Option J → Counted ℤ) :=
  xs.map (keep j) ++ xs.flatMap fun a => xs.map (combine j a)

/-- The projected inequalities after one step. -/
def project (j : J) (xs : List (Row J)) : List (Row J) :=
  (stage j xs).map fun r k => (r k).value

variable [Fintype J]

/-- Eliminate the specified variables in order, then compare every remaining right
side with zero. All variables outside the list are fixed at zero. -/
def eliminateRows : List J → List (Row J) → Counted Bool
  | [], xs => ⟨xs.all (fun a => decide (0 ≤ a none)), xs.length, 0⟩
  | j :: js, xs =>
    let tab := stage j xs
    let rest := eliminateRows js (project j xs)
    let ops := (tab.map fun r => ∑ k, (r k).steps).sum
    let peak := (tab.map fun r => Finset.univ.sup fun k => (r k).largest).foldr max 0
    ⟨rest.value, ops + rest.steps, max peak rest.largest⟩

/-- The integer test using any fixed enumeration of variables and input rows. -/
noncomputable def solve [Fintype R] (A : Matrix R J ℤ) (b : R → ℤ) : Counted Bool :=
  eliminateRows Finset.univ.toList (Finset.univ.toList.map fun i k =>
    match k with
    | none => b i
    | some j => A i j)

/-- Maximum number of rows after `n` elimination steps, starting with `m` rows. -/
def rowsBound (n m : ℕ) : ℕ := (m + 1) ^ (2 ^ n)

/-- The arithmetic bound for `d` variables and `m` input rows. -/
def work (d m : ℕ) : ℕ := (6 * (d + 1) * d + 1) * rowsBound d m

/-- A scaled integer presentation of a real linear program. Costs are irrelevant to
feasibility. The number of rows includes signs and both directions of each equation. -/
def Presents {E I : Type*} [DecidableEq J] (P : LinearProgram J E I ℝ) (D : ℕ)
    (A : Matrix (E ⊕ E ⊕ I ⊕ J) J ℤ) (b : (E ⊕ E ⊕ I ⊕ J) → ℤ) : Prop :=
  (∀ i j, (D : ℝ) * P.inequalityRows i j = A i j) ∧
  (∀ i, (D : ℝ) * P.inequalityRhs i = b i)

/-- **Division-free linear feasibility.** When every entry scaled by a common positive
denominator is an integer of magnitude at most `C`, the integer test decides real
solvability in a bounded number of arithmetic steps. With the dimensions fixed the
step bound is constant and the bit bound is linear in the input bit bound. -/
def ProgramTest : Prop :=
  ∀ {J : Type u} {E : Type v} {I : Type w} [Fintype J] [Fintype E] [Fintype I]
    [DecidableEq J] (P : LinearProgram J E I ℝ) {D : ℕ} {C : ℤ},
    0 < D → 0 ≤ C →
    (∀ i j, ∃ z : ℤ, |z| ≤ C ∧ (D : ℝ) * P.inequalityRows i j = z) →
    (∀ i, ∃ z : ℤ, |z| ≤ C ∧ (D : ℝ) * P.inequalityRhs i = z) →
    ∃ (A : Matrix (E ⊕ E ⊕ I ⊕ J) J ℤ) (b : (E ⊕ E ⊕ I ⊕ J) → ℤ),
      Presents P D A b ∧ (P.IsSolvable ↔ (solve A b).value = true) ∧
      (solve A b).steps ≤ work (Fintype.card J) (Fintype.card (E ⊕ E ⊕ I ⊕ J)) ∧
      (solve A b).largest.size ≤ (C.toNat.size + 1) * 2 ^ (Fintype.card J)

end WhichStep.Replay.StateElimination
