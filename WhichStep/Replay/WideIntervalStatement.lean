module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: the interval for the blame of a step is wide

`StepBlameStatement` finds the interval of all blames that agree with the reruns of an agent.
Here outcomes are `0` (failure) and `1` (success), and the question is how short this interval can
be. Write `v` for the success chance of reruns after the change. What counts is how likely the
tokens were that the run took after the change.

* `BlameIsWide`: if each of them had probability at most one half, the interval reaches `0` or `1`.
* `BlameIsFar`, `BlameIsFarAttained`: if each had probability at most `1 / k`, the upper end is at
  least the chance that one of `k` independent reruns succeeds, and the lower end is at most the
  chance that all `k` succeed. With many later steps these two bounds are best possible.
* `BlameIsFarInSmallSteps`: if every single token changes the chance of success only a little, the
  interval misses only exponentially little, also when the tokens of the run were likely.
* `BlameFewSteps`: only steps at which a token can change the chance of success count for the
  distance between the blame and the success chance of reruns.
* `QuickBoundAttained`: the bound `v / Π`, where `Π` is the product of the probabilities of the
  later tokens, is best possible.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u v

/-- **One end is trivial.** If every token that the run took after step `t` had probability at
most one half, the lower end of the interval is `0` or the upper end is `1`. -/
def BlameIsWide : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) → ∀ (t : Fin T) (a : V),
      (∀ r, t < r → K (before [] s r) (s r) ≤ 1 / 2) →
      worstBlame K g s t a = 0 ∨ bestBlame K g s t a = 1

/-- **The other end is far.** If every token that the run took after step `t` had probability at
most `1 / k`, and reruns after the change succeed with probability `v`, then the lower end is at
most `v ^ k` and the upper end is at least `1 - (1 - v) ^ k`. -/
def BlameIsFar : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) → ∀ (t : Fin T) (a : V),
    ∀ k : ℕ, 0 < k → (∀ r, t < r → K (before [] s r) (s r) ≤ 1 / k) →
      worstBlame K g s t a ≤ rerunBlame K g s t a ^ k ∧
        1 - (1 - rerunBlame K g s t a) ^ k ≤ bestBlame K g s t a

/-- **Best possible for many steps.** For every positive integer `k`, every `v` in `[0, 1]` and
every `ε > 0`, there is a two-token agent with a run whose later tokens all had probability
`1 / k`. Reruns after a change of the first step succeed with probability `v`, and the lower
endpoint is at least `v ^ k - ε`. Another such example has upper endpoint at most
`1 - (1 - v) ^ k + ε`. -/
def BlameIsFarAttained : Prop :=
  ∀ k : ℕ, 0 < k → ∀ v ∈ Icc (0 : ℝ) 1, ∀ ε > 0, ∀ upper : Bool,
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (n : ℕ) (s : Fin (n + 1) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r, 0 < r → K (before [] s r) (s r) = 1 / k) ∧
      rerunBlame K g s 0 (!s 0) = v ∧
      if upper then bestBlame K g s 0 (!s 0) ≤ 1 - (1 - v) ^ k + ε
      else v ^ k - ε ≤ worstBlame K g s 0 (!s 0)

/-- **Small steps.** Suppose that every token that the run took after step `t` had probability at
most `β`, and that after the change no possible token lowers the chance of success by more than
`κ`. If reruns after the change succeed with probability `v`, the lower end is at most
`exp (-2 * (1 - β) * (1 - v) / κ)`. If no possible token raises the chance of success by more than
`κ`, the upper end is at least `1 - exp (-2 * (1 - β) * v / κ)`. -/
def BlameIsFarInSmallSteps : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) → ∀ (t : Fin T) (a : V),
    ∀ {β κ : ℝ}, β ≤ 1 → 0 < κ → (∀ r, t < r → K (before [] s r) (s r) ≤ β) →
      ((∀ (h : List V) (b : V), t < h.length → h.length < T → 0 < K h b →
          value K g (T - h.length) h - κ ≤ value K g (T - (h.length + 1)) (h ++ [b])) →
        worstBlame K g s t a ≤ Real.exp (-2 * (1 - β) * (1 - rerunBlame K g s t a) / κ)) ∧
      ((∀ (h : List V) (b : V), t < h.length → h.length < T → 0 < K h b →
          value K g (T - (h.length + 1)) (h ++ [b]) ≤ value K g (T - h.length) h + κ) →
        1 - Real.exp (-2 * (1 - β) * rerunBlame K g s t a / κ) ≤ bestBlame K g s t a)

/-- **Only steps that matter count.** Let `D r` bound the difference that the token of step `r`
can make to the expected outcome. For every sampler, the blame of step `t` differs from the
expected outcome of plain reruns by at most the sum of `(1 - α r) * D r` over the later steps `r`,
where `α r` is the probability that the run gave to its token at step `r`. -/
def BlameFewSteps : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t : Fin T) (a : V), a ≠ s t → ∀ D : ℕ → ℝ,
      (∀ (h : List V) (b b' : V), t < h.length → h.length < T → 0 < K h b → 0 < K h b' →
        value K g (T - (h.length + 1)) (h ++ [b]) - value K g (T - (h.length + 1)) (h ++ [b']) ≤
          D h.length) →
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f →
        |blame μ f g s t a - rerunBlame K g s t a| ≤
          ∑ r ∈ Finset.Ico (t.val + 1) T, (1 - taken K s r) * D r

/-- **The quick bound is best possible.** Let `Π` be the product of the probabilities `α r` that a
run gave to its tokens after the change. No blame exceeds `v / Π`. For all given `α` (at least
one) and `v` in `[0, 1]`, an agent with two tokens has the upper end `min 1 (v / Π)`. -/
def QuickBoundAttained : Prop :=
  ∀ (n : ℕ) (α : Fin (n + 1) → ℝ), (∀ r, α r ∈ Ioc (0 : ℝ) 1) → ∀ v ∈ Icc (0 : ℝ) 1,
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 2) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r : Fin (n + 1), K (before [] s r.succ) (s r.succ) = α r) ∧
      rerunBlame K g s 0 (!s 0) = v ∧ bestBlame K g s 0 (!s 0) = min 1 (v / ∏ r, α r)

end WhichStep.Replay
