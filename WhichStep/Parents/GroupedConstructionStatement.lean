module

public import WhichStep.Parents.GroupedRateStatement

/-! # Constructing a binary covering list one bit at a time

Fix an order of the columns. A pattern on `r` columns earns weight two to the number
of previous rows where it was missed. Extend the new row one bit at a time, choosing
the larger conditional mean weight of the patterns that the completed row will hit.
The scores use integer arithmetic. The second output counts visits to patterns.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset

namespace CoveringList

variable {I : Type*} [DecidableEq I]

/-- Weight of a pattern before the next row. -/
def weight (xs : List (I → Bool)) (A : Finset I) (p : A → Bool) : ℕ :=
  2 ^ (xs.length - (xs.map (view A)).count p)

/-- Contribution of a pattern to the conditional score after fixing columns `S`.
The conditional probability of a match is scaled by two to the number of columns in `A`. -/
def credit (xs : List (I → Bool)) (S : Finset I) (x : I → Bool)
    (A : Finset I) (p : A → Bool) : ℕ :=
  if ∀ i : A, i.val ∈ S → x i = p i then weight xs A p * 2 ^ #(A ∩ S) else 0

variable [Fintype I]

/-- Total score and number of pattern visits, one per summand. -/
def evaluate (r : ℕ) (xs : List (I → Bool)) (S : Finset I) (x : I → Bool) : ℕ × ℕ :=
  ∑ A ∈ (univ : Finset I).powersetCard r, ∑ p : A → Bool, (credit xs S x A p, 1)

/-- Fill columns from the end of the supplied list. On a tie choose false. -/
def fill (r : ℕ) (xs : List (I → Bool)) : List I → (I → Bool) × ℕ
  | [] => (fun _ => false, 0)
  | i :: is =>
    let row := fill r xs is
    let x := Function.update row.1 i false
    let y := Function.update row.1 i true
    let lo := evaluate r xs (insert i is.toFinset) x
    let hi := evaluate r xs (insert i is.toFinset) y
    (if hi.1 ≤ lo.1 then x else y, row.2 + lo.2 + hi.2)

/-- Produce `N` settings in reverse chronological order and count pattern visits. -/
def build (order : List I) (r : ℕ) : ℕ → List (I → Bool) × ℕ
  | 0 => ([], 0)
  | n + 1 =>
    let prev := build order r n
    let row := fill r prev.1 order
    (row.1 :: prev.1, prev.2 + row.2)

end CoveringList

/-- **Deterministic covering list.** The list returned by `build` covers every pattern at
least `e+1` times. The cost counts one visit for each pattern in each of the two scores
compared at every bit. A visit checks the previous rows and the current partial row.
All evaluated score sums on at most `N` earlier rows fit in `N+r+b+1` bits. -/
def GroupedConstruction : Prop :=
  ∀ (I : Type*) [Fintype I] [DecidableEq I] (order : List I),
    order.Nodup → order.toFinset = univ → ∀ r e b : ℕ,
    let M := (Fintype.card I).choose r * 2 ^ r
    let N := 2 ^ (r + 1) * (e + 1 + b)
    M ≤ 2 ^ b →
    let out := CoveringList.build order r N
    out.1.length = N ∧ out.2 = 2 * Fintype.card I * N * M ∧
      (∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (out.1.map (view A)).count p) ∧
      ∀ xs : List (I → Bool), xs.length ≤ N → ∀ S x,
        (CoveringList.evaluate r xs S x).1 ≤ 2 ^ (N + r + b)

universe u v

/-- **Read cost with the constructed list.** For positive strength the budget of
the tree using two copies of the list is within a factor depending only on `r` of
every feasible adaptive read budget. When the covering index suffices to name any
pattern, the factor is fourteen, and the list itself is at most four times as long
as any covering list. Only reads count toward the budgets. -/
def GroupedConstructionRate : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y] [Nontrivial Y]
    (r e : ℕ), 1 ≤ r → r ≤ Fintype.card I →
    let d := Fintype.card I
    let b := Nat.clog 2 (d.choose r * 2 ^ r)
    let N := 2 ^ (r + 1) * (e + 1 + b)
    let L := 2 * N + 3 * r * (Nat.clog 2 d + 3 * e + 1)
    N ∈ coveringLengths I r e ∧ AdaptiveReadCorrects I Y r e L ∧
      (∀ T, AdaptiveReadCorrects I Y r e T → L ≤ (2 ^ (r + 3) + 14) * T) ∧
      (b ≤ e + 1 →
        (∀ C ∈ coveringLengths I r e, N ≤ 4 * C) ∧
        (∀ T, AdaptiveReadCorrects I Y r e T → L ≤ 14 * T))

end WhichStep.Parents
