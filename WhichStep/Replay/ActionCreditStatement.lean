module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: Shapley credit of the actions in one run

Some steps of a run are actions of an agent, and the other steps are answers of its world. A
finished run `s` is given. For a set `S` of actions let `coalitionValue` be the mean outcome of the
following second run, given that the first run was `s`. The actions in `S` keep the tokens that they
have in `s`, even after another history. The other actions are drawn anew, with fresh noise. The
world answers with the noise that it had in the run.

The Shapley value of this game is a credit for each action (`actionCredit`). The answers of the
world to histories that did not occur depend on its sampler, and reruns show only the kernel. So the
credit is not determined by the kernel. The statements say which credits are possible.

* `ActionCreditFormula`: the credit is one signed sum over all runs. The sampler enters only through
  the laws of the answers of the world, given the run.
* `ActionCreditRange`: the least and the greatest credit over all samplers with the same kernel come
  from one backward pass each (`leastCredit`, `greatestCredit`), and every number between them is
  the credit under some sampler.
* `ActionCreditTotal`: the credits of all actions add up to the outcome of the run minus the mean
  outcome when all actions are drawn anew and the world keeps its noise.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open scoped Nat
open Basic.Bounds (lowerTail upperTail)
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe u v

section Definitions

variable {V : Type u} {U : Type v} {T : ℕ}

/-- The steps of the second run. The noise of a step is a pair: the noise of the first run and a
fresh one. A step in `S` has the token of the run `s`, whatever the history says. Any other action,
that is a step in `A`, answers with the fresh noise. A step of the world, which is not in `A`,
answers with the noise of the first run. -/
def coalitionStep (f : List V → U → V) (A S : Finset (Fin T)) (s : Fin T → V) :
    List V → U × U → V := fun h z =>
  if hr : h.length < T then
    if (⟨h.length, hr⟩ : Fin T) ∈ S then s ⟨h.length, hr⟩
    else if (⟨h.length, hr⟩ : Fin T) ∈ A then f h z.2 else f h z.1
  else f h z.1

/-- The mean outcome when the actions in `S` keep the tokens of the run `s`, the other actions in
`A` are drawn anew and the world answers with the noise of the run, given that the run was `s`. -/
noncomputable def coalitionValue [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (g : List V → ℝ) (A : Finset (Fin T)) (s : Fin T → V) (S : Finset (Fin T)) : ℝ :=
  ∫ w, g (List.ofFn (rollout (coalitionStep f A S s) [] T w))
    ∂ProbabilityTheory.cond (tapeLaw (μ.prod μ) T) {w | rollout (fun h z => f h z.1) [] T w = s}

/-- **The Shapley credit of the action at step `t`.** The players are the actions `A`, and the worth
of a set of actions is its `coalitionValue`. The credit is the weighted sum of what the action `t`
adds to the sets `S` of other actions. A set of `k` of the `n - 1` other actions has the weight
`k! (n - 1 - k)! / n!`. -/
noncomputable def actionCredit [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (g : List V → ℝ) (A : Finset (Fin T)) (s : Fin T → V) (t : Fin T) : ℝ :=
  ∑ S ∈ (A.erase t).powerset, (S.card ! * (A.card - 1 - S.card)! / A.card ! : ℝ) *
    (coalitionValue μ f g A s (insert t S) - coalitionValue μ f g A s S)

variable [DecidableEq V]

/-- The weight `W_t(x)` of the run `x` in the credit of the action `t`. The first factor compares
the token of the run `s` at step `t` with a new draw. The product is over the other actions: each
keeps the token of `s` with probability `ξ` and is drawn anew otherwise, and `ξ` is uniform on
`[0, 1]`. -/
noncomputable def actionWeight (K : TokenKernel V) (A : Finset (Fin T)) (s : Fin T → V) (t : Fin T)
    (x : Fin T → V) : ℝ :=
  ((if x t = s t then 1 else 0) - K (before [] x t) (x t)) *
    ∫ ξ in (0 : ℝ)..1, ∏ r ∈ A.erase t,
      (ξ * (if x r = s r then 1 else 0) + (1 - ξ) * K (before [] x r) (x r))

/-- The outcome of a complete run times its weight `W_t`, as a function of the list of its tokens.
On lists of another length it is zero. -/
noncomputable def weightedOutcome (K : TokenKernel V) (g : List V → ℝ) (A : Finset (Fin T))
    (s : Fin T → V) (t : Fin T) (h : List V) : ℝ :=
  if hh : h.length = T then g h * actionWeight K A s t (fun r => h.get (r.cast hh.symm)) else 0

variable [Fintype V]

/-- The backward pass for the credit of an action, with `n` tokens left after the history `h`. A
complete run has the value `G`. At an action the values after all tokens are added. At a step of the
world the value is the one after the token of the run `s` if `h` is the history of `s`. After any
other history it is the `tail` of the values: the mean over the worst part of mass `α` of the law of
the kernel (`lowerTail`), or over the best part (`upperTail`), where `α` is the probability that the
run gave to its token at this step. -/
noncomputable def creditPass (tail : (V → ℝ) → ℝ → (V → ℝ) → ℝ) (K : TokenKernel V)
    (A : Finset (Fin T)) (s : Fin T → V) (G : List V → ℝ) : ℕ → List V → ℝ
  | 0, h => G h
  | n + 1, h =>
    if hr : h.length < T then
      if (⟨h.length, hr⟩ : Fin T) ∈ A then ∑ b, creditPass tail K A s G n (h ++ [b])
      else if h = before [] s ⟨h.length, hr⟩ then
        creditPass tail K A s G n (h ++ [s ⟨h.length, hr⟩])
      else tail (K h) (taken K s h.length) fun b => creditPass tail K A s G n (h ++ [b])
    else 0

/-- The least credit of the action `t` in the run `s`: the backward pass with the worst parts. -/
noncomputable def leastCredit (K : TokenKernel V) (g : List V → ℝ) (A : Finset (Fin T))
    (s : Fin T → V) (t : Fin T) : ℝ :=
  creditPass lowerTail K A s (weightedOutcome K g A s t) T []

/-- The greatest credit of the action `t` in the run `s`: the backward pass with the best parts. -/
noncomputable def greatestCredit (K : TokenKernel V) (g : List V → ℝ) (A : Finset (Fin T))
    (s : Fin T → V) (t : Fin T) : ℝ :=
  creditPass upperTail K A s (weightedOutcome K g A s t) T []

end Definitions

/-- **The credit is one signed sum over the runs.** Let the run `s` have positive probability. For
every sampler with the kernel `K`, the credit of the action `t` is the sum over all runs `x` of the
outcome of `x`, its weight `W_t(x)` and, for each step `r` of the world, the probability of its
token. This is the probability that the noise of step `r` gives the token `x r` after the history of
`x`, given that it gave the token `s r` after the history of `s`. -/
def ActionCreditFormula : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (A : Finset (Fin T)) {s : Fin T → V},
      (∀ r, 0 < K (before [] s r) (s r)) →
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f → ∀ t ∈ A,
        actionCredit μ f g A s t = ∑ x : Fin T → V, g (List.ofFn x) * actionWeight K A s t x *
          ∏ r ∈ Aᶜ, (ProbabilityTheory.cond μ {z | f (before [] s r) z = s r}).real
            {z | f (before [] x r) z = x r}

/-- **The range of the credit.** Let the run `s` have positive probability, and let `t` be an
action. For every sampler with the kernel `K`, the credit of `t` lies between `leastCredit` and
`greatestCredit`. Every number between them, including both ends, is the credit of `t` under some
sampler with this kernel. -/
def ActionCreditRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (A : Finset (Fin T)) {s : Fin T → V},
      (∀ r, 0 < K (before [] s r) (s r)) → ∀ t ∈ A,
      leastCredit K g A s t ≤ greatestCredit K g A s t ∧
      (∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f →
          actionCredit μ f g A s t ∈ Icc (leastCredit K g A s t) (greatestCredit K g A s t)) ∧
      ∀ c ∈ Icc (leastCredit K g A s t) (greatestCredit K g A s t),
        ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧ actionCredit μ f g A s t = c

/-- **The credits add up.** Let the run `s` have positive probability. Under every sampler the
credits of all actions add up to the outcome of the run minus the mean outcome when all actions are
drawn anew and the world answers with the noise of the run. -/
def ActionCreditTotal : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (A : Finset (Fin T)) {s : Fin T → V},
      (∀ r, 0 < K (before [] s r) (s r)) →
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f →
        ∑ t ∈ A, actionCredit μ f g A s t =
          g (List.ofFn s) - coalitionValue μ f g A s ∅

end WhichStep.Replay
