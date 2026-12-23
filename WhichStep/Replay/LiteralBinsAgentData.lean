module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Tactic
public import WhichStep.Basic.Reductions

/-! # Numerators and marks for literal bins

An index of the check encodes a possible claim of the run, with its two bits at the end.
The run marks every index except its own. The replay marks the incompatible indices.
-/

@[expose] public section

namespace WhichStep.Replay.LiteralBins

open Basic.Reductions.ThreeColouring (Clause Literal)

/-- The number of indices in the check, also the alphabet size. -/
def size (n : ℕ) (cs : List Clause) : ℕ := 4 * (n + cs.length + 1)

/-- The first three draws and the initial bit have this common denominator. -/
def denom (n : ℕ) (cs : List Clause) : ℕ := 2 * n * (cs.length + 1)

/-- The allocation has a full bin per variable, one slot per clause and a filler. -/
def itemPart (n k a : ℕ) : ℕ :=
  if a < n then k + 1 else if a < n + k then 1
  else if a = n + k then n * (k + 1) - k else 0

/-- Numerators for the initial bit and the three choices of a claim. -/
def parts (n : ℕ) (cs : List Clause) (h : List ℕ) (a : ℕ) : ℕ :=
  let coin := if a < 2 then n * (cs.length + 1) else 0
  let blank := if a = 0 then denom n cs else 0
  if h.length = 1 then
    if h.getD 0 0 = 0 then itemPart n cs.length a
    else if h.getD 0 0 = 1 then if a < 2 * n then cs.length + 1 else 0
    else blank
  else if h.length = 2 ∧ h.getD 0 0 ≠ 0 then blank else coin

/-- The bin of a literal. -/
def literal (l : Literal) : ℕ := 2 * l.2 + l.1.toNat

/-- Whether a bin and a bit fit the claim encoded by the index. -/
def fitsNumber (n : ℕ) (cs : List Clause) (r y j : ℕ) : Bool :=
  let x := r / 4
  let c := (r / 2 % 2 == 1)
  let i := (r % 2 == 1)
  if x < n then (x == y / 2) && (i == ((j == 1) ^^ (c && (y % 2 == 1))))
  else if x < n + cs.length then
    let d := cs.getD (x - n) default
    (y == literal d.1.1) || (y == literal d.1.2) || (y == literal d.2)
  else true

/-- The marks disagree in the direction of a rescue only for incompatible claims. -/
def mark (n : ℕ) (cs : List Clause) (h : List ℕ) (r : ℕ) : Bool :=
  if h.getD 0 0 = 0 then (r != 4 * h.getD 1 0 + 2 * h.getD 2 0 + h.getD 3 0)
  else !(fitsNumber n cs r (h.getD 1 0) (h.getD 3 0))

end WhichStep.Replay.LiteralBins
