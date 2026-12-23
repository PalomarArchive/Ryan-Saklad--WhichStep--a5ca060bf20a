module

public import WhichStep.Parents.GroupedDesignStatement

/-! # The adaptive cost of finding pivotal inputs on one unit -/

@[expose] public section

namespace WhichStep.Parents

open Finset

universe u v

/-- The lengths of lists that show every pattern on every set of `r` inputs
at least `e + 1` times. Repeated settings count separately. -/
def coveringLengths (I : Type u) (r e : ℕ) : Set ℕ :=
  {n | ∃ xs : List (I → Bool), xs.length = n ∧
    ∀ A : Finset I, #A = r → ∀ p : A → Bool, e + 1 ≤ (xs.map (view A)).count p}

/-- **Sparse recovery with wrong reports.** Let `C` be the shortest binary covering
list of strength `r` and index `e+1`, and let `b` bits suffice to name any input,
rounded up from the binary logarithm. The least worst-case cost `T` of deterministic
adaptive recovery lies between `(C + e + r b)/4` and `(13 C + 6 r b)/2`. Both minima
are attained. Only reads count, all settings are available, and at most `e` reports
in a run may be wrong. The output alphabet can have any size at least two. -/
def SparseAdaptiveRate : Prop :=
  ∀ (I : Type u) [Fintype I] [DecidableEq I] (Y : Type v) [DecidableEq Y] [Nontrivial Y]
    (r e : ℕ), 1 ≤ r → r ≤ Fintype.card I →
    let b := Nat.clog 2 (Fintype.card I)
    ∃ C T : ℕ, IsLeast (coveringLengths I r e) C ∧
      IsLeast {t | AdaptiveReadCorrects I Y r e t} T ∧
      C + e + r * b ≤ 4 * T ∧ 2 * T ≤ 13 * C + 6 * (r * b)

end WhichStep.Parents
