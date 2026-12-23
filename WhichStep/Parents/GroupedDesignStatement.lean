module

public import WhichStep.Parents.GroupedReadStatement
public import WhichStep.Parents.ParentCostStatement

/-! # The cost of adaptive reads with a budget of wrong answers

A read can be repeated. Different repetitions can return different answers, but at most
`e` answers on the whole path can be wrong, even when the errors depend on earlier reads.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Sequence

universe u v w

/-- The tree outputs `out` in at most `T` reads against `f`, allowing at most `e` errors.
Every read costs one. Exactly the branches with a wrong answer spend an error. -/
def ReadGuarantee {Q : Type u} {Y : Type v} {O : Type w} (f : Q → Y) (out : O) :
    QueryTree Q Y O → ℕ → ℕ → Prop
  | .done o, _, _ => o = out
  | .ask q next, e, T =>
    0 < T ∧ ReadGuarantee f out (next (f q)) e (T - 1) ∧
      ∀ a, a ≠ f q → 0 < e → ReadGuarantee f out (next a) (e - 1) (T - 1)

/-- One adaptive tree returns the pivotal inputs on every unit having at most `r` of them,
even with up to `e` wrong answers in the whole experiment. -/
def AdaptiveReadCorrects (I : Type u) (Y : Type v) (r e T : ℕ) : Prop :=
  ∃ tree : QueryTree (I → Bool) Y (Finset I), ∀ (f : (I → Bool) → Y) (S : Finset I),
    #S ≤ r → (∀ i, i ∈ S ↔ Pivotal f i) → ReadGuarantee f S tree e T

/-- Every adaptive tree can be simulated with up to `e` wrong answers. A path with `t`
truthful reads costs at most `(e+1)t + e`, with the same output. A query may specify
both a unit and a setting. -/
def AdaptiveReadSimulation : Prop :=
  ∀ (Q : Type u) (Y : Type v) (O : Type w) (tree : QueryTree Q Y O) (e : ℕ),
    ∃ safe : QueryTree Q Y O, ∀ f : Q → Y,
      ReadGuarantee f (tree.run f) safe e ((e + 1) * tree.depth f + e)

/-- On one unit with up to `e` errors the constant path, apart from the final `e` reads,
must cover each pattern on each set of `r` switches at least `e+1` times. -/
def AdaptiveReadCover : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [Nontrivial Y] (r e T : ℕ),
    1 ≤ r → AdaptiveReadCorrects I Y r e T →
    ∃ xs : List (I → Bool), xs.length ≤ T - e ∧
      ∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p

/-- On one unit, deterministic exact recovery of at most `r` pivotal inputs among `d`
costs at least `(e+1)2^r + e` reads. For `r = d` this is attained. For comparison, a
fixed list then needs `(2e+1)2^d` reads and this many suffice. -/
def AdaptiveReadPrice : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y] [Nontrivial Y]
    (r e T : ℕ), 1 ≤ r → r ≤ Fintype.card I →
    (AdaptiveReadCorrects I Y r e T → (e + 1) * 2 ^ r + e ≤ T) ∧
    (AdaptiveReadCorrects I Y (Fintype.card I) e T ↔
      (e + 1) * 2 ^ Fintype.card I + e ≤ T) ∧
    (∀ (J : Type u) [Fintype J] (rows : J → I → Bool),
      ReadCorrects Y rows (Fintype.card I) e →
      2 ^ Fintype.card I * (2 * e + 1) ≤ Fintype.card J) ∧
    ReadCorrects Y (fun x : (I → Bool) × Fin (2 * e + 1) => x.1) (Fintype.card I) e

/-- A binary covering list of index `e+1` exists with this many rows when `b` bits
suffice to name each choice of columns and pattern. -/
def AdaptiveReadList : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (r e b : ℕ),
    (Fintype.card I).choose r * 2 ^ r ≤ 2 ^ b →
    ∃ xs : List (I → Bool), xs.length = 2 ^ (r + 1) * (e + 1 + b) ∧
      ∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p

end WhichStep.Parents
