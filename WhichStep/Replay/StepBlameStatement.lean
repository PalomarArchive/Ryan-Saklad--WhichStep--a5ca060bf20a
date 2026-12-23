module

public import WhichStep.Basic.Bounds

/-! # Statements: what reruns say about the blame of one step

An agent writes a run of `T` tokens. After the history `h` the next token has the law `K h`.
Reruns of the agent, with any tokens overwritten, show the kernel `K` and nothing else.

A sampler turns one fresh noise per step into tokens with these laws, and many samplers have the
same kernel. A replay keeps the noise of a finished run `s`, puts another token at step `t` and
computes the later tokens again. The blame of step `t` against the token `a` is the expected
outcome of this replay, given that the run was `s`. For an outcome with the values `0` (failure)
and `1` (success) and a failed run it is the chance that the change would have saved the run.

Steps are counted from zero: step `t` is the one whose history has `t` tokens. The statements
say which blames are possible when only `K` is known.

* `BlameRange`, `BlameRangeAttained`: an interval for every step and token, found by one
  backward pass, and one sampler that realises any choice from all intervals at once.
* `BlameCases`, `BlameFullRange`: when the interval is one point, and when it is `[0, 1]`.
* `BlameCertainty`, `BlameRanking`: when reruns settle whether a change saves the run, and when
  they settle which of two changes is more likely to save it.
* `BlameRerunError`: how far the success chance of plain reruns can be from the blame.
* `OppositeBlame`: two inverse CDFs that list the same three tokens in different orders and
  blame different steps with certainty.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Bounds (lowerTail upperTail)
open Basic.Decision (expectation)
open Basic.Probability (IsProbVec IsRowStochastic)
open Basic.Sampling (IsCalibrated IsCalibratedOn MeasurableFibres inverseCDF uniformRank)
open Basic.Sequence (TokenKernel before rollout tapeLaw traceMass)

universe u v

section Definitions

variable {V : Type u} {U : Type v}

/-- A sampler of `T` steps for the kernel `K`: after every history `h` of fewer than `T` tokens,
the answer `f h` to one fresh noise of law `μ` has the law `K h`. -/
structure IsSampler [MeasurableSpace U] (K : TokenKernel V) (T : ℕ) (μ : Measure U)
    (f : List V → U → V) : Prop where
  fibres : ∀ h, MeasurableFibres (f h)
  law : ∀ h : List V, h.length < T → IsCalibrated μ (f h) (K h)

/-- The sampler with the token of step `t` replaced by `a`. -/
def changed (f : List V → U → V) (t : ℕ) (a : V) : List V → U → V :=
  fun h z => if h.length = t then a else f h z

/-- The blame of step `t` against the token `a` in the run `s`: the expected outcome `g` of the
replay on the same noise with `a` at step `t`, given that the run was `s`. -/
noncomputable def blame [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (g : List V → ℝ) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V) : ℝ :=
  ∫ u, g (List.ofFn (rollout (changed f t a) [] T u))
    ∂ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}

variable [Fintype V]

/-- The expected outcome when the agent draws `n` more tokens after the history `h`. -/
noncomputable def value (K : TokenKernel V) (g : List V → ℝ) (n : ℕ) (h : List V) : ℝ :=
  expectation (traceMass K h n) fun y => g (h ++ List.ofFn y)

/-- The probability that step `r` gave to the token that the run `s` has there. -/
noncomputable def taken (K : TokenKernel V) {T : ℕ} (s : Fin T → V) (r : ℕ) : ℝ :=
  if hr : r < T then K (before [] s ⟨r, hr⟩) (s ⟨r, hr⟩) else 1

/-- The least expected outcome with `n` tokens left after `h`, when every later step `r` may
draw from any part of its law of mass `α r`. -/
noncomputable def worst (K : TokenKernel V) (α : ℕ → ℝ) (g : List V → ℝ) : ℕ → List V → ℝ
  | 0, h => g h
  | n + 1, h => lowerTail (K h) (α h.length) fun b => worst K α g n (h ++ [b])

/-- The greatest expected outcome with `n` tokens left after `h`, when every later step `r` may
draw from any part of its law of mass `α r`. -/
noncomputable def best (K : TokenKernel V) (α : ℕ → ℝ) (g : List V → ℝ) : ℕ → List V → ℝ
  | 0, h => g h
  | n + 1, h => upperTail (K h) (α h.length) fun b => best K α g n (h ++ [b])

/-- The success chance of plain reruns after the change of step `t` to `a`. -/
noncomputable def rerunBlame (K : TokenKernel V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V)
    (t : Fin T) (a : V) : ℝ :=
  value K g (T - (t + 1)) (before [] s t ++ [a])

/-- The lower end of the interval for the blame of step `t` against `a`. -/
noncomputable def worstBlame (K : TokenKernel V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V)
    (t : Fin T) (a : V) : ℝ :=
  worst K (taken K s) g (T - (t + 1)) (before [] s t ++ [a])

/-- The upper end of the interval for the blame of step `t` against `a`. -/
noncomputable def bestBlame (K : TokenKernel V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V)
    (t : Fin T) (a : V) : ℝ :=
  best K (taken K s) g (T - (t + 1)) (before [] s t ++ [a])

/-- With `n` tokens left after `h`, at every history that has positive probability after `h`
either the run took a token of probability one at this step, or the expected outcome is the same
after every possible next token. -/
def Settled (K : TokenKernel V) (α : ℕ → ℝ) (g : List V → ℝ) (n : ℕ) (h : List V) : Prop :=
  ∀ (k : ℕ) (y : Fin k → V), k < n → 0 < traceMass K h k y →
    α (h.length + k) = 1 ∨
      ∀ b b', 0 < K (h ++ List.ofFn y) b → 0 < K (h ++ List.ofFn y) b' →
        value K g (n - (k + 1)) (h ++ List.ofFn y ++ [b]) =
          value K g (n - (k + 1)) (h ++ List.ofFn y ++ [b'])

/-- A heavy tree from `h` with `n` tokens left: a set of histories that contains `h`, whose
complete runs all satisfy `P`, and in which every incomplete history, say at step `r`, is
extended within the set by tokens of total probability at least `α r`. -/
def HasHeavyTree (K : TokenKernel V) (α : ℕ → ℝ) (P : List V → Prop) (n : ℕ) (h : List V) :
    Prop :=
  ∃ tree : Set (List V), h ∈ tree ∧
    (∀ h' ∈ tree, h'.length = h.length + n → P h') ∧
    ∀ h' ∈ tree, h'.length < h.length + n →
      α h'.length ≤ ∑ b, {b | h' ++ [b] ∈ tree}.indicator (K h') b

end Definitions

/-- **Range.** Fix a kernel, an outcome and a run of positive probability. Every sampler with
this kernel puts the blame of every step against every other token between `worstBlame` and
`bestBlame`. -/
def BlameRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f → ∀ (t : Fin T) (a : V), a ≠ s t →
      blame μ f g s t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a)

/-- **The whole box is attained.** Choose for every step and every other token any number in its
interval. One sampler with this kernel has all these blames at once. -/
def BlameRangeAttained : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ β : Fin T → V → ℝ,
      (∀ t a, a ≠ s t → β t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a)) →
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          ∀ t a, a ≠ s t → blame μ f g s t a = β t a

/-- **The box for samplers that read only the next-token law.** If different histories have
different next-token laws, the sampler of `BlameRangeAttained` can be one function `S` of the
next-token law and the noise that is exact for every law. -/
def BlameRangeAttainedByLaw : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    (∀ h h' : List V, h.length < T → h'.length < T → K h = K h' → h = h') →
    ∀ β : Fin T → V → ℝ,
      (∀ t a, a ≠ s t → β t a ∈ Icc (worstBlame K g s t a) (bestBlame K g s t a)) →
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (S : (V → ℝ) → U → V),
        IsProbabilityMeasure μ ∧ (∀ p, MeasurableFibres (S p)) ∧
          IsCalibratedOn {p | IsProbVec p} μ S ∧
          ∀ t a, a ≠ s t → blame μ (fun h => S (K h)) g s t a = β t a

/-- **Three cases, first part.** In the settled case both ends agree with the expected outcome of
plain reruns. Otherwise this value is strictly between them. -/
def BlameCases : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {α : ℕ → ℝ}, (∀ r, 0 < α r) → (∀ r, α r ≤ 1) → ∀ (g : List V → ℝ) (n : ℕ) (h : List V),
      (Settled K α g n h → worst K α g n h = value K g n h ∧ best K α g n h = value K g n h) ∧
      (¬ Settled K α g n h →
        worst K α g n h < value K g n h ∧ value K g n h < best K α g n h)

/-- **Three cases, second part.** For an outcome with the values `0` and `1` the lower end is `0`
exactly when there is a heavy tree of failures, and the upper end is `1` exactly when there is a
heavy tree of successes. -/
def BlameFullRange : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {α : ℕ → ℝ}, (∀ r, 0 < α r) → (∀ r, α r ≤ 1) →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) → ∀ (n : ℕ) (h : List V),
      (worst K α g n h = 0 ↔ HasHeavyTree K α (fun h' => g h' = 0) n h) ∧
      (best K α g n h = 1 ↔ HasHeavyTree K α (fun h' => g h' = 1) n h)

/-- **Certainty.** For an outcome with the values `0` and `1`, every sampler with this kernel is
certain about the effect of the change (its blame is `0` or `1`) exactly when plain reruns after
the change never succeed or always succeed. -/
def BlameCertainty : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t : Fin T) (a : V), a ≠ s t →
      ((∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
          blame μ f g s t a = 0 ∨ blame μ f g s t a = 1) ↔
        rerunBlame K g s t a = 0 ∨ rerunBlame K g s t a = 1)

/-- **Ranking.** Every sampler with this kernel gives one change at least the blame of another
exactly when the lower end of the first interval is at least the upper end of the second. -/
def BlameRanking : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') →
      ((∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
          blame μ f g s t' a' ≤ blame μ f g s t a) ↔
        bestBlame K g s t' a' ≤ worstBlame K g s t a)

/-- **Error of plain reruns.** For an outcome in `[0, 1]`, the blame differs from the expected
outcome of plain reruns by at most `1 - Π`, where `Π` is the product of the probabilities that
the run gave to its tokens after step `t`. -/
def BlameRerunError : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f → ∀ (t : Fin T) (a : V), a ≠ s t →
      |blame μ f g s t a - rerunBlame K g s t a| ≤
        1 - ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r

/-- **Same reruns, opposite blame.** There are a kernel on three tokens and a failed run of three
steps such that plain reruns after a change of step `0` and after a change of step `1` both
succeed with probability `1/2`, while two inverse CDFs that list the tokens in the orders `e` and
`e'` blame different steps with certainty. -/
def OppositeBlame : Prop :=
  ∃ (K : TokenKernel (Fin 3)) (g : List (Fin 3) → ℝ) (s : Fin 3 → Fin 3)
    (e e' : Equiv.Perm (Fin 3)),
    IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
    g (List.ofFn s) = 0 ∧ (0 : Fin 3) ≠ s 0 ∧ (0 : Fin 3) ≠ s 1 ∧
    rerunBlame K g s 0 0 = 1 / 2 ∧ rerunBlame K g s 1 0 = 1 / 2 ∧
    blame uniformRank (fun h z => e (inverseCDF (K h ∘ e) z)) g s 0 0 = 0 ∧
    blame uniformRank (fun h z => e (inverseCDF (K h ∘ e) z)) g s 1 0 = 1 ∧
    blame uniformRank (fun h z => e' (inverseCDF (K h ∘ e') z)) g s 0 0 = 1 ∧
    blame uniformRank (fun h z => e' (inverseCDF (K h ∘ e') z)) g s 1 0 = 0

end WhichStep.Replay
