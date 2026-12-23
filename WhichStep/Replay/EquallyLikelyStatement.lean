module

public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: equally likely tokens, and tokens with copies

The recursion over pairs of histories (`pairLow`, `pairHigh`) bounds the answer to every question
about two worlds on one noise. For some kernels no sampler attains its ends once five tokens follow
the change. These statements say that the gap comes from tokens that leave no room for chance.

* `EquallyLikelyRangeAttained`: if at each later step all histories have the same number of possible
  tokens, all equally likely, then every value between the ends occurs, for every question and for
  every number of steps.
* `CopiesMakeExact`: give every token copies that nobody can tell apart in the outcome, for instance
  synonyms or a choice without effect, such that all copies are equally likely. The ends of the
  recursion do not change, and now every value between them occurs.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel)

universe u

/-- **Equally likely tokens: every value occurs, for every number of steps.** Two runs start from
different histories of equal length. At each of the `m` later steps all histories have the same
number of possible tokens, all equally likely. Then for every question `c` about the two complete
runs all values between the two ends of the recursion occur. -/
def EquallyLikelyRangeAttained : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (c : List V → List V → ℝ) {m : ℕ} {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ {N : ℕ → ℕ}, (∀ g : List V, h.length ≤ g.length → g.length < h.length + m →
      ∀ a, K g a = 0 ∨ K g a = 1 / N g.length) →
    ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) c m h h')
        (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h'),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧ pairMean μ f c m h h' = r

/-- The kernel `K` with copies of the tokens. The token `(a, j)` is copy `j` of `a`. After every
history the token `a` has `N * K g a` possible copies, and each of them has the probability
`1 / N`. The next token depends on the history only through the tokens, not through the copies. -/
noncomputable def copies {V : Type u} (K : TokenKernel V) (N : ℕ) : TokenKernel (V × Fin N) :=
  fun g x => if (x.2 : ℝ) < N * K (g.map Prod.fst) x.1 then 1 / N else 0

/-- **Copies make the recursion exact.** Let all probabilities of `K` be multiples of `1 / N`, and
give the tokens copies as in `copies`. Take two different histories of equal length and any question
`c` that does not ask for the copies. Then the values that occur under samplers with the copied
kernel are exactly the numbers between the two ends of the recursion for `K`. -/
def CopiesMakeExact : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {N : ℕ}, (∀ g a, ∃ k : ℕ, K g a = k / N) →
    ∀ (c : List V → List V → ℝ) (m : ℕ) {h h' : List (V × Fin N)}, h.length = h'.length →
    h ≠ h' → ∀ r : ℝ,
      (∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U)
          (f : List (V × Fin N) → U → V × Fin N),
        IsProbabilityMeasure μ ∧ IsSampler (copies K N) (h.length + m) μ f ∧
          pairMean μ f (fun g g' => c (g.map Prod.fst) (g'.map Prod.fst)) m h h' = r) ↔
      r ∈ Icc
        (pairLow (fun g => {K g}) (fun g => {K g}) c m (h.map Prod.fst) (h'.map Prod.fst))
        (pairHigh (fun g => {K g}) (fun g => {K g}) c m (h.map Prod.fst) (h'.map Prod.fst))

end WhichStep.Replay
