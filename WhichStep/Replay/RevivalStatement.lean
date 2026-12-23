module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: how to bring back a run whose random numbers are lost, and what it costs

A replay reads the random numbers of the failed run. Suppose that they are lost, but that the same
sampler can still be called with fresh noise and with any history. Then the run can be brought back
step by step. For every later step draw noises until the answer to the recorded history is the
recorded token, and keep that noise. The replays on the kept noises have the law of the lost
replays, so their mean outcome is the blame. If step `r` gave the probability `α r` to its token,
this takes `1 / α r` draws on average, and no method needs fewer in general, up to a constant.

* `KeptNoiseLaw`, `RevivedBlame`: the kept noises have the law of the lost noises given the run, so
  every blame is the mean outcome of a replay on kept noises. Only the steps after the change have
  to be brought back.
* `ManyChanges`: some questions about `j - 1` changes of one run need one noise shown to `j`
  histories. Laws of at most `j - 1` answers to one noise do not settle them.
* `RevivalPrice`: a lower bound for the mean number of draws of every adaptive method, of the same
  form as the price of the first method.
* `PartlyMeasuredRange`, `PartlyMeasuredError`: what the blame can be if the joint laws of the
  answers are known at some of the later steps only.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before rollout tapeLaw)
open scoped ENNReal

universe u v w

section Definitions

variable {V : Type u} {U : Type v}

/-! ### Bringing a run back -/

/-- The law of an endless supply of independent fresh noises. -/
noncomputable abbrev freshNoise [MeasurableSpace U] (μ : Measure U) : Measure (ℕ → U) :=
  Measure.infinitePi fun _ => μ

/-- For step `r` the noises `ω r 0, ω r 1, …` are drawn. This is the number of the first one for
which the answer to the history of the run `s` is the token of the run, and `0` if there is none. -/
noncomputable def firstFit (f : List V → U → V) {T : ℕ} (s : Fin T → V) (ω : Fin T → ℕ → U)
    (r : Fin T) : ℕ :=
  sInf {n | f (before [] s r) (ω r n) = s r}

/-- The kept noises: at every step the first one that gives the run `s` its token. -/
noncomputable def kept (f : List V → U → V) {T : ℕ} (s : Fin T → V) (ω : Fin T → ℕ → U) :
    Fin T → U :=
  fun r => ω r (firstFit f s ω r)

/-- The outcome `g` of the replay that starts after the change: first the tokens of `s` before step
`t`, then the token `a`, then the answers to the noises `u` of the later steps. The noises of the
steps up to `t` are not read. -/
def lateReplay (f : List V → U → V) (g : List V → ℝ) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V)
    (u : Fin T → U) : ℝ :=
  g (before [] s t ++ [a] ++ List.ofFn (rollout f (before [] s t ++ [a]) (T - (t + 1))
    fun i => u ⟨t + 1 + i, by omega⟩))

/-! ### Methods that ask for draws -/

/-- What one noise of step `r` can show at most: the answers to all histories of length `r`.
Histories of other lengths have no answer here, because the noise belongs to step `r`. -/
def answersAt (f : List V → U → V) (r : ℕ) (z : U) : List V → Option V :=
  fun h => if h.length = r then some (f h z) else none

/-- A method that estimates a number from draws. It looks at the answers of all its draws so far,
the newest first. Then it takes a fresh noise of a step `r` (`Sum.inl r`), or it stops and names a
number `x` (`Sum.inr x`). Nothing forces it to stop. -/
abbrev DrawMethod (V : Type u) (T : ℕ) := List (List V → Option V) → Fin T ⊕ ℝ

/-- What the method `M` has seen after at most `n` more draws, if it has already seen `past`. The
draws take the noises `w 0, w 1, …` in this order. -/
def shownBy (f : List V → U → V) {T : ℕ} (M : DrawMethod V T) :
    List (List V → Option V) → (ℕ → U) → ℕ → List (List V → Option V)
  | past, _, 0 => past
  | past, w, n + 1 =>
    match M past with
    | .inl r => shownBy f M (answersAt f r (w 0) :: past) (fun i => w (i + 1)) n
    | .inr _ => past

/-- The method stops, and the number that it names is within less than `ε` of `b`. -/
def NamesWithin (f : List V → U → V) {T : ℕ} (M : DrawMethod V T) (b ε : ℝ) (w : ℕ → U) : Prop :=
  ∃ n x, M (shownBy f M [] w n) = .inr x ∧ |x - b| < ε

/-- The number of draws that the method takes. It is `∞` if the method never stops. -/
noncomputable def drawCount (f : List V → U → V) {T : ℕ} (M : DrawMethod V T) (w : ℕ → U) : ℝ≥0∞ :=
  ⨆ n, ((shownBy f M [] w n).length : ℝ≥0∞)

/-! ### Runs that are brought back in part -/

/-- The laws that are known once the draws at the steps in `M` have been measured under the sampler
`f`. After a history `h` at such a step it is the law of the answer to `h`, given that the same
noise gives the run `s` its token. At the other steps it is the kernel `K`. -/
noncomputable def measuredKernel [MeasurableSpace U] (K : TokenKernel V) (μ : Measure U)
    (f : List V → U → V) {T : ℕ} (s : Fin T → V) (M : Finset ℕ) : TokenKernel V :=
  fun h b => if hr : h.length ∈ M ∧ h.length < T then
      μ.real {z | f (before [] s ⟨h.length, hr.2⟩) z = s ⟨h.length, hr.2⟩ ∧ f h z = b} /
        taken K s h.length
    else K h b

/-- The mass of the part of its law from which step `r` may draw in the backward pass: all of it if
the step has been measured, and otherwise the probability of the token of the run. -/
noncomputable def openMass (K : TokenKernel V) {T : ℕ} (s : Fin T → V) (M : Finset ℕ) (r : ℕ) : ℝ :=
  if r ∈ M then 1 else taken K s r

end Definitions

/-! ### The method and its price -/

/-- **The kept noises replace the lost ones.** If the run has positive probability, the kept noises
have exactly the law of the noises of the run, given that the run was `s`. -/
def KeptNoiseLaw : Prop :=
  ∀ {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
      (tapeLaw (freshNoise μ) T).map (kept f s) =
        ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}

/-- **Every blame comes back.** For every step `t` and every token `a`, the blame is the mean
outcome of the replay on the kept noises. Only the steps after `t` have to be brought back: with any
other noises at the steps up to `t`, the replay that starts after the change has the same mean
outcome. -/
def RevivedBlame : Prop :=
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f → ∀ (g : List V → ℝ) (t : Fin T) (a : V),
      ∫ ω, g (List.ofFn (rollout (changed f t a) [] T (kept f s ω))) ∂tapeLaw (freshNoise μ) T =
          blame μ f g s t a ∧
        ∀ u : (Fin T → ℕ → U) → Fin T → U, (∀ ω r, t < r → u ω r = kept f s ω r) →
          ∫ ω, lateReplay f g s t a (u ω) ∂tapeLaw (freshNoise μ) T = blame μ f g s t a

/-- **The price of one copy.** To bring back the noises of the steps in `S` takes `∑ r ∈ S, 1 / α r`
draws on average, where `α r` is the probability that step `r` gave to the token of the run. For the
blame of step `t` the set `S` of the steps after `t` is enough. -/
def MeanDraws : Prop :=
  ∀ {V : Type u} {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f → ∀ S : Finset (Fin T),
      ∫ ω, ∑ r ∈ S, ((firstFit f s ω r : ℝ) + 1) ∂tapeLaw (freshNoise μ) T =
        ∑ r ∈ S, 1 / K (before [] s r) (s r)

/-- **The error of `N` copies.** For an outcome in `[0, 1]`, the mean outcome of the replays on `N`
independent copies of the kept noises differs from the blame by `ε` or more with probability at most
`2 * exp (-2 * N * ε ^ 2)`. -/
def RevivalError : Prop :=
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) → ∀ (t : Fin T) (a : V) (N : ℕ) {ε : ℝ}, 0 ≤ ε →
      (tapeLaw (tapeLaw (freshNoise μ) T) N).real
          {ω | ε ≤ |(∑ i, g (List.ofFn (rollout (changed f t a) [] T (kept f s (ω i))))) / N -
            blame μ f g s t a|} ≤
        2 * Real.exp (-2 * N * ε ^ 2)

/-! ### What the draws have to show -/

/-- **Many changes need many histories.** For every `j ≥ 2` there are an agent with `j` tokens and
two steps, a failed run and two samplers `f` and `f'` with the same kernel on the same noise. If a
noise is shown to fewer than `j` histories, the joint law of the answers is the same under both. Now
change the first token of the run in all `j - 1` ways. Given the run, it is certain under `f` that
an odd number of these changes would have saved it, and it is impossible under `f'`. -/
def ManyChanges : Prop :=
  ∀ j : ℕ, 2 ≤ j →
    ∃ (K : TokenKernel (Fin j)) (g : List (Fin j) → ℝ) (s : Fin 2 → Fin j)
      (U : Type) (_ : MeasurableSpace U) (μ : Measure U) (f f' : List (Fin j) → U → Fin j),
      IsRowStochastic K ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧ (∀ h, g h = 0 ∨ g h = 1) ∧
      g (List.ofFn s) = 0 ∧ IsProbabilityMeasure μ ∧ IsSampler K 2 μ f ∧ IsSampler K 2 μ f' ∧
      (∀ H : Finset (List (Fin j)), H.card < j → ∀ y : List (Fin j) → Fin j,
        μ.real {z | ∀ h ∈ H, f h z = y h} = μ.real {z | ∀ h ∈ H, f' h z = y h}) ∧
      (ProbabilityTheory.cond (tapeLaw μ 2) {u | rollout f [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f 0 a) [] 2 u)) = 1}.ncard} = 1 ∧
      (ProbabilityTheory.cond (tapeLaw μ 2) {u | rollout f' [] 2 u = s}).real
        {u | Odd {a | a ≠ s 0 ∧ g (List.ofFn (rollout (changed f' 0 a) [] 2 u)) = 1}.ncard} = 0

/-- **No method is cheaper in general.** Take any numbers `α r` strictly between `0` and `1`. Let
`W` be the sum of the `1 / α r`, and let `g` be the smaller one of `1 / 6` and
`W / 2 * min (1 - α r)`. There are an agent with two tokens, both of which are always possible, and
a failed run whose later tokens have the probabilities `α r`. For every `ε ≤ g / 3` there are two
samplers with this kernel, which answer by the same rule `f` and differ in the law of the noise, `μ`
or `ν`. Let a method name a number within less than `ε` of the blame of the first step with
probability at least `1 - δ`, whichever of the two samplers it draws from. Then under each of them
it takes at least `g / 21 * (1 - 2 * δ) * log ((1 - δ) / δ) * W / ε ^ 2` draws on average.

Each draw shows the answers to all histories of a step. The method may be made for this agent and
these two samplers, it may choose each draw after it has seen the earlier ones, it may stop when it
likes or never, and it may toss coins `c` of its own. -/
def RevivalPrice : Prop :=
  ∀ {m : ℕ} {α : Fin m → ℝ}, (∀ r, α r ∈ Ioo (0 : ℝ) 1) →
    ∀ {W g : ℝ}, W = ∑ r, 1 / α r → g = min (1 / 6) (W / 2 * ⨅ r, (1 - α r)) →
    ∃ (K : TokenKernel Bool) (win : List Bool → ℝ) (s : Fin (m + 1) → Bool) (a : Bool),
      IsRowStochastic K ∧ (∀ h b, 0 < K h b) ∧
      (∀ r : Fin m, K (before [] s r.succ) (s r.succ) = α r) ∧
      (∀ h, win h = 0 ∨ win h = 1) ∧ win (List.ofFn s) = 0 ∧ a ≠ s 0 ∧
      ∀ {ε : ℝ}, 0 < ε → ε ≤ g / 3 →
        ∃ (U : Type) (_ : MeasurableSpace U) (μ ν : Measure U) (f : List Bool → U → Bool),
          IsProbabilityMeasure μ ∧ IsProbabilityMeasure ν ∧
          IsSampler K (m + 1) μ f ∧ IsSampler K (m + 1) ν f ∧
          ∀ {δ : ℝ}, δ ∈ Ioo (0 : ℝ) (1 / 2) →
          ∀ {C : Type w} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
            {M : C → DrawMethod Bool (m + 1)},
            1 - δ ≤ ∫ c, (freshNoise μ).real
              {w | NamesWithin f (M c) (blame μ f win s 0 a) ε w} ∂κ →
            1 - δ ≤ ∫ c, (freshNoise ν).real
              {w | NamesWithin f (M c) (blame ν f win s 0 a) ε w} ∂κ →
            ENNReal.ofReal (g / 21 * (1 - 2 * δ) * Real.log ((1 - δ) / δ) * W / ε ^ 2) ≤
                ∫⁻ c, ∫⁻ w, drawCount f (M c) w ∂freshNoise μ ∂κ ∧
              ENNReal.ofReal (g / 21 * (1 - 2 * δ) * Real.log ((1 - δ) / δ) * W / ε ^ 2) ≤
                ∫⁻ c, ∫⁻ w, drawCount f (M c) w ∂freshNoise ν ∂κ

/-! ### Runs that are brought back in part -/

/-- **The range that is left.** Suppose that the sampler `f₀` has been measured at the steps in `M`:
the joint laws of the answers to one noise of these steps are known. The blame of step `t` against
`a` lies between the two ends of the backward pass that uses the measured laws at the steps in `M`.
For this only the pairs of the history of the run and one history after the change matter. Every
number in this interval is the blame of a sampler that agrees with `f₀` on everything that the
noises of the steps in `M` can show. -/
def PartlyMeasuredRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (g : List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U₀ : Type v} [MeasurableSpace U₀] {μ₀ : Measure U₀} [IsProbabilityMeasure μ₀]
      {f₀ : List V → U₀ → V}, IsSampler K T μ₀ f₀ →
    ∀ (M : Finset ℕ) (t : Fin T) (a : V), a ≠ s t →
      (∀ {U : Type w} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
          {f : List V → U → V}, IsSampler K T μ f →
        (∀ r : Fin T, r.val ∈ M → ∀ h : List V, h.length = r → before [] s t ++ [a] <+: h →
          ∀ b b', μ.real {z | f (before [] s r) z = b ∧ f h z = b'} =
            μ₀.real {z | f₀ (before [] s r) z = b ∧ f₀ h z = b'}) →
        blame μ f g s t a ∈
          Icc (worst (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
              (before [] s t ++ [a]))
            (best (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
              (before [] s t ++ [a]))) ∧
      ∀ v ∈ Icc (worst (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
              (before [] s t ++ [a]))
            (best (measuredKernel K μ₀ f₀ s M) (openMass K s M) g (T - (t + 1))
              (before [] s t ++ [a])),
        ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
          IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          (∀ r : Fin T, r.val ∈ M → ∀ P : (List V → Option V) → Prop,
            μ.real {z | P (answersAt f r z)} = μ₀.real {z | P (answersAt f₀ r z)}) ∧
          blame μ f g s t a = v

/-- **What a step that is not brought back costs.** For an outcome in `[0, 1]`, use the measured
laws at the steps in `M` and plain reruns at the other steps. The mean outcome differs from the
blame by at most `1 - Π`, where `Π` is the product of the probabilities that the run gave to its
later tokens at the steps outside `M`. -/
def PartlyMeasuredError : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ (M : Finset ℕ) (t : Fin T) (a : V), a ≠ s t →
      |blame μ f g s t a -
          value (measuredKernel K μ f s M) g (T - (t + 1)) (before [] s t ++ [a])| ≤
        1 - ∏ r ∈ Finset.Ico (t.val + 1) T \ M, taken K s r

end WhichStep.Replay
