module

public import WhichStep.Parents.GroupedDesignStatement

/-! # Recovering a sparse set of pivotal inputs with adversarial errors -/

@[expose] public section

namespace WhichStep.Parents

open Finset

universe u v

/-- Given a list that covers each pattern on every `r`-set at least `e + 1` times,
a deterministic tree recovers the pivotal inputs despite `e` arbitrary reporting errors.
It reads the list twice. For each of at most `r` new inputs it uses at most
`b + 3 * e + 1` operations of at most three reads each, where `b` bits name an input.
The same unit supplies every read, and there is no restriction on offline computation. -/
def SparseAdaptiveReads : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y] [Nonempty Y]
    (r e b : ℕ) (xs : List (I → Bool)), r ≤ Fintype.card I → Fintype.card I ≤ 2 ^ b →
    (∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p) →
    AdaptiveReadCorrects I Y r e (2 * xs.length + 3 * r * (b + 3 * e + 1))

end WhichStep.Parents
