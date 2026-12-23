module

public import WhichStep.Replay.StepBlameStatement

/-! # Statements: two worlds on one noise

How many failed runs would a change have saved? Is this step the earliest one whose correction
saves the run? Both questions compare two runs of the agent on the same noise. The first compares
the run with its replay, over many runs. The second compares two replays of one run.

A recursion over pairs of histories bounds the answers for every sampler with the given kernel
(`pairLow`, `pairHigh`). At every pair of histories it lets the two next tokens have any joint law
with the right marginals. A sampler has less freedom, because one noise per step serves all pairs
of histories at once.

* `PairRange`, `RescueRangeAttained`: for the first question the recursion is exact when at most
  four tokens are drawn after the change. For an arbitrary question about the two transcripts it
  is exact for at most two (`PairRangeAttained`).
* `TwoChangesRange`, `TwoChangesRangeAttained`: for the second question the recursion is exact
  when at most three tokens are drawn after the earlier change.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory ProbabilityTheory Set
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsRowStochastic IsCoupling)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe u v

section Definitions

variable {V : Type u} {U : Type v}

/-- The mean of `c` on the pair of complete runs when the histories `h` and `h'` are both
continued for `m` steps on the same noise. -/
noncomputable def pairMean [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) : ℝ :=
  ∫ u, c (h ++ List.ofFn (rollout f h m u)) (h' ++ List.ofFn (rollout f h' m u)) ∂tapeLaw μ m

/-- The mean of `c` on the pair of replays with `a` at step `t` and with `a'` at step `t'`, given
that the run was `s`. -/
noncomputable def pairBlame [MeasurableSpace U] (μ : Measure U) (f : List V → U → V)
    (c : List V → List V → ℝ) {T : ℕ} (s : Fin T → V) (t : Fin T) (a : V) (t' : Fin T) (a' : V) :
    ℝ :=
  ∫ u, c (List.ofFn (rollout (changed f t a) [] T u))
      (List.ofFn (rollout (changed f t' a') [] T u))
    ∂ProbabilityTheory.cond (tapeLaw μ T) {u | rollout f [] T u = s}

/-- `1` if the first run fails and the second succeeds, and `0` otherwise. Success means that the
outcome `g` is `1`. -/
noncomputable def rescues (g : List V → ℝ) (h h' : List V) : ℝ := (1 - g h) * g h'

variable [Fintype V]

/-- The least mean of `c` with `n` tokens left after the histories `h` and `h'`, when at every
pair of histories the two next tokens may have any joint law with one marginal from `Q h` and the
other from `Q' h'`. -/
noncomputable def pairLow (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) :
    ℕ → List V → List V → ℝ
  | 0, h, h' => c h h'
  | n + 1, h, h' => sInf {r | ∃ p ∈ Q h, ∃ q ∈ Q' h', ∃ J, IsCoupling p q J ∧
      r = ∑ b, ∑ b', J b b' * pairLow Q Q' c n (h ++ [b]) (h' ++ [b'])}

/-- The greatest mean of `c`, with the same freedom as in `pairLow`. -/
noncomputable def pairHigh (Q Q' : List V → Set (V → ℝ)) (c : List V → List V → ℝ) :
    ℕ → List V → List V → ℝ
  | 0, h, h' => c h h'
  | n + 1, h, h' => sSup {r | ∃ p ∈ Q h, ∃ q ∈ Q' h', ∃ J, IsCoupling p q J ∧
      r = ∑ b, ∑ b', J b b' * pairHigh Q Q' c n (h ++ [b]) (h' ++ [b'])}

/-- The laws that the steps of the replay with `a` at step `t` can have, given that the run was
`s`. Before step `t` the replay repeats the run, at step `t` it has the token `a`, and at a later
step `r` it may draw from any part of its law of mass `taken K s r`. -/
noncomputable def replayRows [DecidableEq V] (K : TokenKernel V) {T : ℕ} (s : Fin T → V)
    (t : Fin T) (a : V) (h : List V) : Set (V → ℝ) :=
  if hr : h.length < t then {Pi.single (s ⟨h.length, hr.trans t.isLt⟩) 1}
  else if h.length = t then {Pi.single a 1}
  else rowEnvelope (K h) (taken K s h.length)

end Definitions

/-- **The recursion bounds every sampler.** For every question `c` about the pair of complete
runs from two histories of equal length. -/
def PairRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (c : List V → List V → ℝ) (m : ℕ) {h h' : List V}, h.length = h'.length →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K (h.length + m) μ f →
      pairMean μ f c m h h' ∈
        Icc (pairLow (fun g => {K g}) (fun g => {K g}) c m h h')
          (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h')

/-- **Any question, at most two steps.** All values between the two ends occur. -/
def PairRangeAttained : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (c : List V → List V → ℝ) {m : ℕ}, m ≤ 2 → ∀ {h h' : List V}, h.length = h'.length →
    h ≠ h' →
    ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) c m h h')
        (pairHigh (fun g => {K g}) (fun g => {K g}) c m h h'),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧ pairMean μ f c m h h' = r

/-- **How often, at most four steps.** For the chance that the run fails and its replay succeeds,
all values between the two ends occur. -/
def RescueRangeAttained : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {m : ℕ}, m ≤ 4 → ∀ {h h' : List V}, h.length = h'.length → h ≠ h' →
    ∀ r ∈ Icc (pairLow (fun g => {K g}) (fun g => {K g}) (rescues g) m h h')
        (pairHigh (fun g => {K g}) (fun g => {K g}) (rescues g) m h h'),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K (h.length + m) μ f ∧
          pairMean μ f (rescues g) m h h' = r

/-- **Two changes in one run.** For every question `c` about the two replays of a run of positive
probability, the recursion bounds every sampler. -/
def TwoChangesRange : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ (c : List V → List V → ℝ) {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' →
      pairBlame μ f c s t a t' a' ∈
        Icc (pairLow (replayRows K s t a) (replayRows K s t' a') c T [] [])
          (pairHigh (replayRows K s t a) (replayRows K s t' a') c T [] [])

/-- **Two changes in one run, at most three steps.** For the chance that the replay of the earlier
change fails and the replay of the later one succeeds, all values between the two ends occur when
at most three tokens are drawn after the earlier change. -/
def TwoChangesRangeAttained : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {K : TokenKernel V}, IsRowStochastic K →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) →
    ∀ {T : ℕ} (s : Fin T → V), (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ (t t' : Fin T) (a a' : V), a ≠ s t → a' ≠ s t' → (t, a) ≠ (t', a') → t ≤ t' →
      T ≤ t.val + 4 →
    ∀ r ∈ Icc (pairLow (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] [])
        (pairHigh (replayRows K s t a) (replayRows K s t' a') (rescues g) T [] []),
      ∃ (U : Type u) (_ : MeasurableSpace U) (μ : Measure U) (f : List V → U → V),
        IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
          pairBlame μ f (rescues g) s t a t' a' = r

end WhichStep.Replay
