module

public import WhichStep.Replay.TwoWorldsStatement

/-! # Statement: two changes in one run, and the largest possible chance

A failed run is changed at two steps, one after the other, and both replays keep the noise of the
run. The first replay fails and the second succeeds with a chance that depends on the sampler. This
chance is at most the chance that the second replay succeeds. Can a sampler attain it? The statement
here says that this question, too, encodes a hard question about matrices
(`TwoChangesUpperEncodesBlocks`). `RunsThatDifferStatement.lean` has the statement for the least
possible chance.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open scoped Finset
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

/-- **Two changes in one run: the largest chance, from four later steps on.** Let `n` be positive
and even, and let `k` be any number. There are `2 n + 3` tokens, a failed run of `k + 5` tokens, a
token `a` and an outcome with the values `0` and `1`. And for every matrix `M` of zeros and ones
with `n` rows and `n` columns there is a kernel `K M`. The first change puts `a` at step `0`, so
`k + 4` steps follow it, and the second puts `a` at step `1`. They have these properties, with
`p = (n (n - 1) / 2 + 1) / n ^ 2`.

* The run has positive probability, and it does not have the token `a` at steps `0` and `1`.
* All probabilities of `K M` are multiples of `1 / (2 n)`, and each row of `K M` depends on one
  entry of `M` only.
* For every sampler with the kernel `K M`, the second replay succeeds with probability `p`, given
  the run. So the chance that the first replay fails and the second succeeds is at most `p`.
* Some sampler with the kernel `K M` attains `p`, if and only if `M` vanishes on some `n / 2` rows
  and some `n / 2` columns. -/
def TwoChangesUpperEncodesBlocks : Prop :=
  ∀ (k : ℕ) {n : ℕ}, 0 < n → Even n →
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (K : (Fin n → Fin n → Fin 2) → TokenKernel V) (g : List V → ℝ) (s : Fin (k + 5) → V) (a : V),
      Fintype.card V = 2 * n + 3 ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ g (List.ofFn s) = 0 ∧
      a ≠ s 0 ∧ a ≠ s 1 ∧
      (∀ M, IsRowStochastic (K M) ∧ (∀ r, 0 < K M (before [] s r) (s r)) ∧
        ∀ h b, ∃ j : ℕ, j ≤ 2 * n ∧ K M h b = j / (2 * n)) ∧
      (∀ h, ∃ i j, ∀ M M' : Fin n → Fin n → Fin 2, M i j = M' i j → K M h = K M' h) ∧
      ∀ M,
        (∀ {U : Type} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler (K M) (k + 5) μ f →
          blame μ f g s 1 a = (n * (n - 1) / 2 + 1) / n ^ 2 ∧
            pairBlame μ f (rescues g) s 0 a 1 a ≤ (n * (n - 1) / 2 + 1) / n ^ 2) ∧
        ((∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler (K M) (k + 5) μ f ∧
            pairBlame μ f (rescues g) s 0 a 1 a = (n * (n - 1) / 2 + 1) / n ^ 2) ↔
        ∃ A B : Finset (Fin n), #A = n / 2 ∧ #B = n / 2 ∧ ∀ i ∈ A, ∀ j ∈ B, M i j = 0)

end WhichStep.Replay
