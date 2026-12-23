module

public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: remarks on the blame of one step

`StepBlameStatement` finds the interval of all blames that agree with the reruns of an agent, and
`WideIntervalStatement` says how wide this interval is. The statements here answer questions that
come up next.

When do plain reruns give the blame itself?

* `IndependentAnswersGiveReruns`, `OwnNoiseGivesIndependence`: if the answers of the sampler to
  different histories are independent, and this holds if every history reads random numbers of its
  own.
* `SharedNumberDepends`: with one number for all histories of a step the answers are dependent.
* `GainOfARule`: on average over all runs, plain reruns give the gain of every rule that picks the
  new token from the run up to the changed step.
* `OneNoiseLawIsEnough`: steps that read noises of different kinds are covered by `IsSampler`.

How far can the blame be from reruns?

* `QuickBoundBothEnds`: the bounds from the success chance of reruns and the probability of the
  later tokens, and that both of them are best possible.
* `FlatStepsDoNotCount`: a step at which no token changes the expected outcome may be left out when
  one counts how likely the later tokens were.

What about two changes, or two runs, at once?

* `OppositeEndsAtOnce`, `TwoFixes`: one sampler can be far from reruns in opposite directions for
  two changes of one run, and when every sampler ranks two changes alike.
* `SeparateRuns`: for the same change in two runs the blames cannot be chosen one by one.
* `NoShortInterval`: if outcomes are scores, a list of the possible differences says more than an
  interval for the difference.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sampling (IsCalibrated MeasurableFibres inverseCDF uniformRank)
open Basic.Sequence (TokenKernel before rollout tapeLaw traceMass)

universe u v

section Definitions

variable {V : Type u} {U : Type v}

/-- The answers of a sampler to different histories are independent: at every step `r < T` the
answers to all histories of length `r` are independent random variables. Answers at different steps
read different noises, so they are independent for every sampler. -/
def HasIndependentAnswers [MeasurableSpace U] (μ : Measure U) (f : List V → U → V) (T : ℕ) :
    Prop :=
  ∀ r < T, ProbabilityTheory.iIndepFun (m := fun _ => ⊤)
    (fun (h : List.Vector V r) (z : U) => f h.1 z) μ

variable [Fintype V]

/-- With `n` tokens left after `h`, at every history that has positive probability after `h`
either the run took a token of probability at most `β` at this step, or the expected outcome is the
same after every possible next token. -/
def SmallOrFlat (K : TokenKernel V) (α : ℕ → ℝ) (β : ℝ) (g : List V → ℝ) (n : ℕ) (h : List V) :
    Prop :=
  ∀ (k : ℕ) (y : Fin k → V), k < n → 0 < traceMass K h k y →
    α (h.length + k) ≤ β ∨
      ∀ b b', 0 < K (h ++ List.ofFn y) b → 0 < K (h ++ List.ofFn y) b' →
        value K g (n - (k + 1)) (h ++ List.ofFn y ++ [b]) =
          value K g (n - (k + 1)) (h ++ List.ofFn y ++ [b'])

end Definitions

/-! ### When reruns give the blame -/

/-- **Independent answers.** If the answers of a sampler to different histories are independent,
then a run says nothing about the answers that a replay asks for. The blame of every step against
every other token is the expected outcome of plain reruns. -/
def IndependentAnswersGiveReruns : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}, IsSampler K T μ f →
    HasIndependentAnswers μ f T →
    ∀ (g : List V → ℝ) (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t : Fin T) (a : V), a ≠ s t → blame μ f g s t a = rerunBlame K g s t a

/-- **Own noise for every history.** Take any sampler, and let every history read its own
independent copy of the noise. This is a sampler for the same kernel, and its answers to different
histories are independent. -/
def OwnNoiseGivesIndependence : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}, IsSampler K T μ f →
    IsSampler K T (Measure.infinitePi fun _ : List V => μ) (fun h u => f h (u h)) ∧
      HasIndependentAnswers (Measure.infinitePi fun _ : List V => μ) (fun h u => f h (u h)) T

/-- **One number for all histories of a step.** The inverse CDF reads one uniform number at every
history of a step. It is a sampler for every kernel. If after two different histories of the same
length the first token of its list is neither certain nor impossible, then its answers to
different histories are not independent. -/
def SharedNumberDepends : Prop :=
  ∀ {n : ℕ} {K : TokenKernel (Fin (n + 1))}, IsRowStochastic K → ∀ T : ℕ,
    IsSampler K T uniformRank (fun h => inverseCDF (K h)) ∧
      ∀ h h' : List (Fin (n + 1)), h.length < T → h'.length = h.length → h ≠ h' →
        K h 0 ∈ Ioo (0 : ℝ) 1 → K h' 0 ∈ Ioo (0 : ℝ) 1 →
        ¬ HasIndependentAnswers uniformRank (fun h => inverseCDF (K h)) T

/-- **The mean gain of a rule.** A rule reads the run up to step `t` and picks the token that the
replay has at this step. The mean of the outcome of the replay minus the outcome of the run is a
difference of two expected outcomes that the kernel determines. So it is the same for every
sampler. -/
def GainOfARule : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V} {T : ℕ} {U : Type v} [MeasurableSpace U]
    {μ : Measure U} [IsProbabilityMeasure μ] {f : List V → U → V}, IsSampler K T μ f →
    ∀ (g : List V → ℝ) (t : Fin T) (rule : List V → V),
      ∫ u, (g (List.ofFn (rollout
            (changed f t (rule ((List.ofFn (rollout f [] T u)).take (t + 1)))) [] T u)) -
          g (List.ofFn (rollout f [] T u))) ∂tapeLaw μ T =
        ∑ w : Fin (t + 1) → V, traceMass K [] (t + 1) w *
            value K g (T - (t + 1)) ((List.ofFn w).take t ++ [rule (List.ofFn w)]) -
          value K g T []

/-- **One law for the noises is enough.** Let step `r` read a noise of the law `ν r` from its own
space `Ω r`, let the noises of different steps be independent, and let `F r h` be the answer of
step `r` to the history `h`. Give every step a copy of all noises, of which it reads its own. This
is a sampler in the sense of `IsSampler`, and it has the same blames as the agent. -/
def OneNoiseLawIsEnough : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] {K : TokenKernel V} {T : ℕ} {Ω : Fin T → Type v}
    [∀ r, MeasurableSpace (Ω r)] {ν : ∀ r, Measure (Ω r)} [∀ r, IsProbabilityMeasure (ν r)]
    {F : (r : Fin T) → List V → Ω r → V}, (∀ r h, MeasurableFibres (F r h)) →
    (∀ (r : Fin T) (h : List V), h.length = r → IsCalibrated (ν r) (F r h) (K h)) →
    ∃ f : List V → (∀ r, Ω r) → V, IsSampler K T (Measure.pi ν) f ∧
      ∀ (g : List V → ℝ) (s : Fin T → V) (t : Fin T) (a : V),
        blame (Measure.pi ν) f g s t a =
          ∫ u, g (List.ofFn (rollout (changed (fun h z => F z.1 h z.2) t a) [] T
              fun r => (⟨r, u r⟩ : (r : Fin T) × Ω r)))
            ∂ProbabilityTheory.cond (Measure.pi ν)
              {u | rollout (fun h (z : (r : Fin T) × Ω r) => F z.1 h z.2) [] T
                (fun r => ⟨r, u r⟩) = s}

/-! ### How far the blame can be from reruns -/

/-- **The quick bound and both of its ends.** Let `Π` be the product of the probabilities that a
run gave to its tokens after step `t`, and let `v` be the expected outcome of plain reruns after
the change. For an outcome in `[0, 1]` every sampler has a blame between `1 - (1 - v) / Π` and
`v / Π`, and at distance at most `1 - Π` from `v`. For all probabilities `α` of the later tokens (at
least one) and all `v` in `[0, 1]`, one agent with two tokens has the upper end `min 1 (v / Π)`, and
another one has the lower end `max 0 (1 - (1 - v) / Π)`. -/
def QuickBoundBothEnds : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f → ∀ (t : Fin T) (a : V), a ≠ s t →
      blame μ f g s t a ∈ Icc
          (1 - (1 - rerunBlame K g s t a) / ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r)
          (rerunBlame K g s t a / ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r) ∧
        |blame μ f g s t a - rerunBlame K g s t a| ≤
          1 - ∏ r ∈ Finset.Ico (t.val + 1) T, taken K s r) ∧
  ∀ (n : ℕ) (α : Fin (n + 1) → ℝ), (∀ r, α r ∈ Ioc (0 : ℝ) 1) → ∀ v ∈ Icc (0 : ℝ) 1,
    ∀ upper : Bool,
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 2) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r : Fin (n + 1), K (before [] s r.succ) (s r.succ) = α r) ∧
      rerunBlame K g s 0 (!s 0) = v ∧
      if upper then bestBlame K g s 0 (!s 0) = min 1 (v / ∏ r, α r)
      else worstBlame K g s 0 (!s 0) = max 0 (1 - (1 - v) / ∏ r, α r)

/-- **Flat steps may be left out.** Suppose that every token that the run took after step `t` had
probability at most `1 / k`, except at steps where no possible token changes the expected outcome
after the change. If reruns after the change succeed with probability `v`, then the lower end of
the interval for the blame is at most `v ^ k` and the upper end is at least `1 - (1 - v) ^ k`. -/
def FlatStepsDoNotCount : Prop :=
  ∀ {V : Type u} [Fintype V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) → ∀ (t : Fin T) (a : V),
    ∀ k : ℕ, 0 < k → SmallOrFlat K (taken K s) (1 / k) g (T - (t + 1)) (before [] s t ++ [a]) →
      worstBlame K g s t a ≤ rerunBlame K g s t a ^ k ∧
        1 - (1 - rerunBlame K g s t a) ^ k ≤ bestBlame K g s t a

/-! ### Two changes and two runs -/

/-- **Opposite ends at once.** Take two different changes in one run. Reruns after the first
succeed with probability `v`, and every token that the run took after it had probability at most
`1 / k`. For the second change let `v'` and `k'` be these numbers. One sampler gives the first
change a blame of at most `v ^ k` and at the same time the second change a blame of at least
`1 - (1 - v') ^ k'`. -/
def OppositeEndsAtOnce : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {t t' : Fin T} {a a' : V}, a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') →
    ∀ {k k' : ℕ}, 0 < k → 0 < k' → (∀ r, t < r → K (before [] s r) (s r) ≤ 1 / k) →
      (∀ r, t' < r → K (before [] s r) (s r) ≤ 1 / k') →
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          blame μ f g s t a ≤ rerunBlame K g s t a ^ k ∧
          1 - (1 - rerunBlame K g s t' a') ^ k' ≤ blame μ f g s t' a'

/-- **Two fixes.** A failed run is fixed at step `t` with the token `a` or at step `t'` with the
token `a'`. No token that the run took after either step had a probability above one half. Reruns
after the second fix succeed with probability `1/2`.

* If reruns after the first fix succeed with probability `4/5`, then one sampler gives the first
  fix a blame of at most `16/25` and at the same time the second one a blame of at least `3/4`.
* If every sampler blames the first fix at least as much as the second one, then the square of the
  success chance after the first fix is at least `3/4`. So this chance is at least `866/1000`.
* Between this value and one it depends on the agent. There are an agent for which every sampler
  blames the first fix more, and an agent with one step after the later fix for which some sampler
  blames the second fix more. At `87/100` the first agent needs no more than 24 such steps. -/
def TwoFixes : Prop :=
  (∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {t t' : Fin T} {a a' : V}, a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') →
      (∀ r, t < r ∨ t' < r → K (before [] s r) (s r) ≤ 1 / 2) →
      rerunBlame K g s t' a' = 1 / 2 →
      (rerunBlame K g s t a = 4 / 5 →
        ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
            blame μ f g s t a ≤ 16 / 25 ∧ 3 / 4 ≤ blame μ f g s t' a') ∧
      ((∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
          blame μ f g s t' a' ≤ blame μ f g s t a) →
        3 / 4 ≤ rerunBlame K g s t a ^ 2 ∧ 866 / 1000 ≤ rerunBlame K g s t a)) ∧
  ∀ v ∈ Ioo (0 : ℝ) 1, 3 / 4 < v ^ 2 → ∀ ranked : Bool,
    ∃ (n : ℕ) (K : TokenKernel Bool) (g : List Bool → ℝ) (s : Fin (n + 2) → Bool),
    (if ranked then v = 87 / 100 → n = 24 else n = 1) ∧
    IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
    g (List.ofFn s) = 0 ∧ (∀ r, 0 < r → K (before [] s r) (s r) ≤ 1 / 2) ∧
    rerunBlame K g s 0 (!s 0) = v ∧ rerunBlame K g s 1 (!s 1) = 1 / 2 ∧
    if ranked then
      ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List Bool → U → Bool}, IsSampler K (n + 2) μ f →
        blame μ f g s 1 (!s 1) < blame μ f g s 0 (!s 0)
    else
      ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
        IsProbabilityMeasure μ ∧ IsSampler K (n + 2) μ f ∧
          blame μ f g s 0 (!s 0) < blame μ f g s 1 (!s 1)

/-- **Separate runs share parts of their trees.** An agent with two bits has two failed runs that
begin with the same bit. The same change of the first bit has the interval `[0, 1]` in each of
them. But under every sampler the two blames add up to one. So one sampler cannot have the blame
`0` in both runs. -/
def SeparateRuns : Prop :=
  ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (s s' : Fin 2 → Bool),
    IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ s 0 = false ∧ s' 0 = false ∧
    (∀ r, 0 < K (before [] s r) (s r)) ∧ (∀ r, 0 < K (before [] s' r) (s' r)) ∧
    g (List.ofFn s) = 0 ∧ g (List.ofFn s') = 0 ∧
    worstBlame K g s 0 true = 0 ∧ bestBlame K g s 0 true = 1 ∧
    worstBlame K g s' 0 true = 0 ∧ bestBlame K g s' 0 true = 1 ∧
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List Bool → U → Bool}, IsSampler K 2 μ f →
      blame μ f g s 0 true + blame μ f g s' 0 true = 1

/-- **Name the possible values, not an interval.** After each of two histories an agent draws one
more token, and its score is then `0` or `3`, each with probability `1/2`. So the difference of the
two scores is `-3`, `0` or `3`. But for every interval that is shorter than `6`, some sampler has a
difference in this interval with probability at most `1/2`. -/
def NoShortInterval : Prop :=
  ∃ (K : TokenKernel Bool) (g : List Bool → ℝ),
    IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 3) ∧
    value K g 1 [false] = 3 / 2 ∧ value K g 1 [true] = 3 / 2 ∧
    ∀ lo hi : ℝ, hi - lo < 6 →
      ∃ (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f : List Bool → U → Bool),
        IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧
          pairMean μ f (fun h h' => (Icc lo hi).indicator (fun _ => 1) (g h' - g h)) 1
            [false] [true] ≤ 1 / 2

end WhichStep.Replay
