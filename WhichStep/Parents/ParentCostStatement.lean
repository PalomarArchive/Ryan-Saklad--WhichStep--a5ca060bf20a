module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Geometric
public import WhichStep.Parents.ParentDiscoveryStatement

/-! # The least number of reads that finds all functional parents

A unit answers every setting of the inputs from its own table, and a procedure may read the same
unit many times. The cost of a procedure is the largest number of reads on any transcript.

* `Recovers I Y r γ δ T`: some randomized procedure with at most `T` reads errs with probability
  at most `δ` on every admissible population. `leastReads` is the least such `T`.
* `arrayCost`: the least number of rows in a list of binary arrays that covers most sets of `r`
  columns. It involves no answers, no adaptive choices and no estimated parents.
* `ExplorationCost`: the upper bound from testing a unit further after it has shown a disagreement.
* `EveryMethodPays`: lower bounds for every procedure.
* `ExplicitRate`, `FixedConfidenceRate`: where both meet in an explicit formula.
* `GroupedArrays`: the least cost is `arrayCost + r log d` up to universal constants.
* `StageWaiting`, `WaitingRecursion`, `WaitingCost`: the sharper waiting time of the basic search.

Logarithms are natural unless a base is written.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w

/-! ### Procedures and their cost -/

/-- A read names a unit and a setting of the inputs. The same unit can be read again at any later
time. -/
abbrev UnitQuery (J I : Type*) := J × (I → Bool)

/-- The answers on independent units. Unit `j` has the table `F (z j)` and answers every read
from it. -/
def unitAnswers {I Y U J : Type*} (F : U → (I → Bool) → Y) (z : J → U) : UnitQuery J I → Y :=
  fun q => F (z q.1) q.2

/-- The probability that a fixed adaptive tree does not return `S`. The units are independent
draws from `w`. -/
noncomputable def treeError {I Y U J : Type*} [Fintype U] [Fintype J] [DecidableEq J]
    (tree : QueryTree (UnitQuery J I) Y (Finset I)) (F : U → (I → Bool) → Y) (w : U → ℝ)
    (S : Finset I) : ℝ :=
  eventMass (tensor fun _ : J => w) {z | tree.run (unitAnswers F z) ≠ S}

/-- **A randomized procedure with at most `T` reads and error at most `δ` exists.**

The procedure first draws a random seed `k` from a law `μ` on finitely many seeds. Then it runs the
adaptive tree `tree k`, which is deterministic. Each read names one of `n` fresh units and a
setting of all inputs. It may depend on all earlier answers and may return to an earlier unit. The
number of reads is at most `T` on every transcript.

The error bound holds for every admissible population. This is a law `w` on a finite set of
answer tables together with a set `S` of at most `r` inputs. The answers of every unit of positive
mass depend only on the inputs in `S`, and each input in `S` is pivotal with probability at least
`γ`. If `γ > 0`, then `S` consists of exactly the inputs that are pivotal with positive
probability (`mem_iff_pivotal`), so it is the set of functional parents.

Infinitely many seeds would change nothing. Every lower bound below is proved for each fixed tree
and then averaged over the seed, and a random tree with binary answers can be replaced by one
with finitely many seeds (`recovers_of_random_tree`). -/
def Recovers (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (r : ℕ) (γ δ : ℝ) (T : ℕ) :
    Prop :=
  ∃ (n m : ℕ) (μ : Fin m → ℝ) (tree : Fin m → QueryTree (UnitQuery (Fin n) I) Y (Finset I)),
    IsProbVec μ ∧ (∀ k answers, (tree k).depth answers ≤ T) ∧
    ∀ {U : Type} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ} {S : Finset I},
      IsProbVec w → ParentSignal F w S γ → #S ≤ r → ∑ k, μ k * treeError (tree k) F w S ≤ δ

/-- The least number of reads of a randomized procedure that returns the set of functional parents
with error probability at most `δ` for every admissible population. This is `T*` in the text. By
`ExplicitRate` such a procedure exists, so the minimum is attained. -/
noncomputable def leastReads (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (r : ℕ)
    (γ δ : ℝ) : ℕ :=
  sInf {T | Recovers I Y r γ δ T}

/-! ### Grouped arrays -/

section Arrays

variable {I : Type u} [Fintype I] [DecidableEq I]

/-- The values of a setting on the columns in `A`. -/
abbrev view (A : Finset I) (x : I → Bool) : A → Bool := fun j => x j

/-- The share of the `2 ^ |A|` patterns on the columns in `A` that occur in some row of `M`. -/
noncomputable def seen (M : Finset (I → Bool)) (A : Finset I) : ℝ :=
  #(M.image (view A)) / 2 ^ #A

/-- Hide a uniform pattern on each unit and activate it with probability `γ`. For a uniform set of
`r` columns this is the probability that no unit `j` shows its active pattern in a row of the
array `M j`. -/
noncomputable def arrayMiss (r : ℕ) (γ : ℝ) {J : Type*} [Fintype J] (M : J → Finset (I → Bool)) :
    ℝ :=
  (∑ A ∈ univ.powersetCard r, ∏ j, (1 - γ * seen (M j) A)) / (Fintype.card I).choose r

variable (I) in
/-- The least total number of rows in a finite list of arrays with `arrayMiss` at most
`δ / (1 - δ)`. Repeated rows in one array would not help, so an array is a set of rows. -/
noncomputable def arrayCost (r : ℕ) (γ δ : ℝ) : ℕ :=
  sInf {c | ∃ (n : ℕ) (M : Fin n → Finset (I → Bool)),
    ∑ j, #(M j) = c ∧ arrayMiss r γ M ≤ δ / (1 - δ)}

end Arrays

/-! ### Exploring a unit after a disagreement -/

/-- The number of attempts of the search with exploration. -/
noncomputable def attempts (r : ℕ) (η γ δ : ℝ) : ℕ :=
  ⌈2 ^ (r + 2) * Real.log (2 / δ) / ((2 - η) * γ)⌉₊

/-- The number of random probes after a disagreement. For `r = 1` no probe is needed. -/
noncomputable def probes (r : ℕ) (η : ℝ) : ℕ :=
  if r = 1 then 0 else ⌈Real.exp 1 * r * Real.log (r / η)⌉₊

/-- **Exploration after a hit.** Let `N = attempts r η γ δ`, `L = probes r η` and let `2 ^ b` be at
least the number of inputs. There is a randomized procedure with at most `2N + r(L + b)` reads and
error at most `δ`. It makes `N` attempts, each on a fresh unit. An attempt reads two random
settings that agree on the known parents. If the answers differ, it finds a new parent by bisection
and then flips `L` random sets of unknown inputs on the same unit, with one more bisection for each
new disagreement. -/
def ExplorationCost : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (b r : ℕ) (η γ δ : ℝ),
    Fintype.card I ≤ 2 ^ b → 1 ≤ r → 0 < η → η < 1 → 0 < γ → γ ≤ 1 → 0 < δ → δ ≤ 1 →
    Recovers I Y r γ δ (2 * attempts r η γ δ + r * (probes r η + b))

/-! ### What every procedure pays -/

/-- **Lower bounds for every procedure.** Let `d` be the number of inputs, `ρ = δ / (1 - δ)` and
`D = d - r + 2`. The answers may come from any type with two values. A procedure with error at most
`δ` needs at least

* `(1 - ρ) 2^r / γ` and, for `γ < 1`, `2^r log(1/ρ) / (-log(1 - γ))` reads to find a pattern of
  length `r` that is active with probability `γ`,
* `log₂ ((1 - δ) ∑_{j ≤ r} (d choose j))` reads to tell the possible sets of parents apart,
* `2^(r-2) log₂ (D / (1 + (D - 1) ρ))` reads for `r ≥ 2`, even if every unit shows every parent,
* `arrayCost I r γ δ` reads. -/
def EveryMethodPays : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [Nontrivial Y] (r T : ℕ) (γ δ : ℝ),
    1 ≤ r → r ≤ Fintype.card I → 0 < γ → γ ≤ 1 → 0 < δ → δ < 1 → Recovers I Y r γ δ T →
    let ρ : ℝ := δ / (1 - δ)
    let D : ℝ := Fintype.card I - r + 2
    (1 - ρ) * 2 ^ r / γ ≤ T ∧
    (γ < 1 → 2 ^ r * Real.log (1 / ρ) / -Real.log (1 - γ) ≤ T) ∧
    Real.logb 2 ((1 - δ) * ∑ j ∈ range (r + 1), ((Fintype.card I).choose j : ℝ)) ≤ T ∧
    (2 ≤ r → 2 ^ (r - 2) * Real.logb 2 (D / (1 + (D - 1) * ρ)) ≤ T) ∧
    arrayCost I r γ δ ≤ T

/-! ### Rates -/

/-- The order of the least number of reads: `2^r log(1/δ) / γ + r log d` for `d` inputs. -/
noncomputable def parentRate (d r : ℕ) (γ δ : ℝ) : ℝ :=
  2 ^ r * Real.log (1 / δ) / γ + r * Real.log d

/-- **An explicit rate.** There are universal constants `c, C > 0` with the following property. Let
`1 ≤ r ≤ d`, `0 < γ ≤ 1` and `0 < δ ≤ 1/4`. The least number of reads is attained and is at most
`C (2^r log(1/δ) / γ + r log d)`. It is at least `c (2^r log(1/δ) / γ + r log d)` if `γ ≤ 1/2`, or
if `r ≥ 2` and `δ ≥ 1 / (d - r + 2)`. -/
def ExplicitRate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [Nontrivial Y] (r : ℕ) (γ δ : ℝ),
      1 ≤ r → r ≤ Fintype.card I → 0 < γ → γ ≤ 1 → 0 < δ → δ ≤ 1 / 4 →
      Recovers I Y r γ δ (leastReads I Y r γ δ) ∧
      leastReads I Y r γ δ ≤ C * parentRate (Fintype.card I) r γ δ ∧
      (γ ≤ 1 / 2 ∨ 2 ≤ r ∧ 1 / ((Fintype.card I : ℝ) - r + 2) ≤ δ →
        c * parentRate (Fintype.card I) r γ δ ≤ leastReads I Y r γ δ)

/-- **The rate at a fixed confidence level.** For every `0 < δ ≤ 1/4` there is a constant `c > 0`
such that the least number of reads is at least `c (2^r log(1/δ) / γ + r log d)` for all
`1 ≤ r ≤ d` and all `0 < γ ≤ 1`. The matching upper bound is in `ExplicitRate`. -/
def FixedConfidenceRate : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 4 → ∃ c : ℝ, 0 < c ∧
    ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [Nontrivial Y] (r : ℕ) (γ : ℝ),
      1 ≤ r → r ≤ Fintype.card I → 0 < γ → γ ≤ 1 →
      c * parentRate (Fintype.card I) r γ δ ≤ leastReads I Y r γ δ

/-- **Grouped arrays.** There are universal constants `c, C > 0` such that the least number of reads
lies between `c (arrayCost + r log d)` and `C (arrayCost + r log d)` for all `1 ≤ r ≤ d`,
`0 < γ ≤ 1` and `0 < δ ≤ 1/4`. -/
def GroupedArrays : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [Nontrivial Y] (r : ℕ) (γ δ : ℝ),
      1 ≤ r → r ≤ Fintype.card I → 0 < γ → γ ≤ 1 → 0 < δ → δ ≤ 1 / 4 →
      c * (arrayCost I r γ δ + r * Real.log (Fintype.card I)) ≤ leastReads I Y r γ δ ∧
      leastReads I Y r γ δ ≤ C * (arrayCost I r γ δ + r * Real.log (Fintype.card I))

/-! ### The waiting time of the basic search -/

/-- The probability that independent geometric waiting times on `1, 2, …` with the given success
probabilities add up to more than `n`. The geometric law in Mathlib counts the failures before the
first success and starts at `0`. Hence the waiting time is `W k + 1`. -/
noncomputable def waitingTail {r : ℕ} (chance : Fin r → unitInterval) (n : ℕ) : ℝ :=
  (MeasureTheory.Measure.pi fun k => ProbabilityTheory.geometricMeasure (chance k)).real
    {W | n < ∑ k, (W k + 1)}

/-- The probability that some parent is still missing after `n` attempts, if an attempt with `k`
parents missing finds one with probability `p k`. The arguments are the number of attempts and the
number of missing parents at the start. -/
noncomputable def shortfall (p : ℕ → ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | n + 1, k + 1 => p (k + 1) * shortfall p n k + (1 - p (k + 1)) * shortfall p n (k + 1)

/-- The recursion `shortfall` computes the tail of the sum of the waiting times. -/
def WaitingRecursion : Prop :=
  ∀ {r : ℕ} (p : ℕ → ℝ) (chance : Fin r → unitInterval),
    (∀ k : Fin r, (chance k : ℝ) = p (k + 1)) → (∀ k, 0 < (chance k : ℝ)) →
    ∀ n, waitingTail chance n = shortfall p n r

/-- **The sharper waiting time.** There is a policy, the same for all populations, whose
probability of missing any parent after `n` attempts is at most the probability that `r`
independent geometric waiting times on `1, 2, …` add up to more than `n`. The `k`-th one has success
probability `2 p (1 - 2^(-k))` with `p = γ / 2^r`. -/
def StageWaiting : Prop :=
  ∀ {I : Type u} [Fintype I] [DecidableEq I] {Y : Type v} [DecidableEq Y] {b : ℕ},
    Fintype.card I ≤ 2 ^ b → ∃ P : Policy I Y,
    ∀ {U : Type w} [Fintype U] {F : U → (I → Bool) → Y} {w : U → ℝ}
      {S : Finset I} {r : ℕ} {γ : ℝ}, IsProbVec w → ParentSignal F w S γ →
      0 < γ → γ ≤ 1 → #S ≤ r → ∀ chance : Fin r → unitInterval,
      (∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) →
      ∀ n, miss P F w S n ∅ ≤ waitingTail chance n

/-- **The cost of the basic search.** If the tail in `StageWaiting` is at most `δ` after `n`
attempts, then the search that stops at `r` parents is a procedure with at most `2n + rb` reads and
error at most `δ`. -/
def WaitingCost : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) (b r n : ℕ) (γ δ : ℝ)
    (chance : Fin r → unitInterval), Fintype.card I ≤ 2 ^ b → 0 < γ → γ ≤ 1 →
    (∀ k : Fin r, (chance k : ℝ) = 2 * (γ / 2 ^ r) * (1 - 1 / 2 ^ ((k : ℕ) + 1))) →
    waitingTail chance n ≤ δ → Recovers I Y r γ δ (2 * n + r * b)

end WhichStep.Parents
