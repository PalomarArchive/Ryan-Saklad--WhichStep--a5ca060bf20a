module

public import WhichStep.Replay.RevivalStatement
public import WhichStep.Replay.TwoWorldsStatement

/-! # Statements: how many copies and how many runs are enough

The blame of a step is the mean outcome of the replays on independent copies of the lost noises.
The share of the failed runs that a change rescues is a mean over independent failed runs. For both
the same number of trials is enough: with `N ≥ log (2 / δ) / (2 * ε ^ 2)` trials the mean is within
less than `ε` of the right number with probability at least `1 - δ`.

* `EnoughCopies`: the count for the blame of a step.
* `CopyNumbers`: with probability 95 percent, `738` copies give the blame up to `0.05`, and `185`
  copies give it up to `0.1`. These are the least numbers that the rule allows.
* `EnoughRuns`: the count for the fraction of failures that a change rescues, and for the chance
  that a run fails and the changed run succeeds.
* `RunNumbers`: `738` failures, or `738` unselected runs with their changed runs, are enough for
  `0.05` and 95 percent.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sampling (MeasurableFibres)
open Basic.Sequence (TokenKernel before rollout tapeLaw)

universe u v

/-- **Enough copies.** The outcome lies in `[0, 1]` and the run has positive probability. Take at
least `log (2 / δ) / (2 * ε ^ 2)` independent copies of the kept noises. With probability at least
`1 - δ` the mean outcome of the replays on them is within less than `ε` of the blame. -/
def EnoughCopies : Prop :=
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) → ∀ (t : Fin T) (a : V) {N : ℕ} {ε δ : ℝ},
      0 < ε → 0 < δ → Real.log (2 / δ) / (2 * ε ^ 2) ≤ N →
      1 - δ ≤ (tapeLaw (tapeLaw (freshNoise μ) T) N).real
        {ω | |(∑ i, g (List.ofFn (rollout (changed f t a) [] T (kept f s (ω i))))) / N -
          blame μ f g s t a| < ε}

/-- **738 copies and 185 copies.** For the probability `0.95` the least whole number that
`EnoughCopies` allows is `738` if the error is `0.05`, and `185` if the error is `0.1`. So the mean
outcome of `738` replays is within less than `0.05` of the blame with probability at least `0.95`,
and the mean outcome of `185` replays is within less than `0.1` of it. -/
def CopyNumbers : Prop :=
  ⌈Real.log (2 / 0.05) / (2 * 0.05 ^ 2)⌉₊ = 738 ∧ ⌈Real.log (2 / 0.05) / (2 * 0.1 ^ 2)⌉₊ = 185 ∧
  ∀ {V : Type u} [Countable V] {K : TokenKernel V} {T : ℕ} {s : Fin T → V},
    (∀ r, 0 < K (before [] s r) (s r)) →
    ∀ {U : Type v} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
      {f : List V → U → V}, IsSampler K T μ f →
    ∀ {g : List V → ℝ}, (∀ h, g h ∈ Icc (0 : ℝ) 1) → ∀ (t : Fin T) (a : V),
      0.95 ≤ (tapeLaw (tapeLaw (freshNoise μ) T) 738).real
        {ω | |(∑ i, g (List.ofFn (rollout (changed f t a) [] T (kept f s (ω i))))) / 738 -
          blame μ f g s t a| < 0.05} ∧
      0.95 ≤ (tapeLaw (tapeLaw (freshNoise μ) T) 185).real
        {ω | |(∑ i, g (List.ofFn (rollout (changed f t a) [] T (kept f s (ω i))))) / 185 -
          blame μ f g s t a| < 0.1}

/-- **Enough runs.** The outcome is `0` or `1`. A run continues the history `h` for `m` steps, and
the changed run continues `h'` on the same noises. Let `R` be the chance that the run fails and the
changed run succeeds. Take `N ≥ log (2 / δ) / (2 * ε ^ 2)`.

Draw the noises of `N` independent failed runs, that is, noises given that the run from `h` fails.
With probability at least `1 - δ`, the fraction of them for which the changed run succeeds is within
less than `ε` of `R` divided by the chance of failure. This is the chance of a rescue given a
failure.

Draw the noises of `N` independent runs without selection. With probability at least `1 - δ`, the
fraction of them that fail and that the change rescues is within less than `ε` of `R`. -/
def EnoughRuns : Prop :=
  ∀ {V : Type u} [Countable V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V}, (∀ h, MeasurableFibres (f h)) →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) → ∀ (m : ℕ) (h h' : List V) {N : ℕ} {ε δ : ℝ},
      0 < ε → 0 < δ → Real.log (2 / δ) / (2 * ε ^ 2) ≤ N →
      let fails := {u : Fin m → U | g (h ++ List.ofFn (rollout f h m u)) = 0}
      let saved := {u : Fin m → U | g (h' ++ List.ofFn (rollout f h' m u)) = 1}
      (0 < (tapeLaw μ m).real fails →
        1 - δ ≤ (tapeLaw (ProbabilityTheory.cond (tapeLaw μ m) fails) N).real
          {w | |(({i | w i ∈ saved} : Set (Fin N)).ncard : ℝ) / N -
            pairMean μ f (rescues g) m h h' / (tapeLaw μ m).real fails| < ε}) ∧
      1 - δ ≤ (tapeLaw (tapeLaw μ m) N).real
        {w | |(({i | w i ∈ fails ∩ saved} : Set (Fin N)).ncard : ℝ) / N -
          pairMean μ f (rescues g) m h h'| < ε}

/-- **738 runs.** In the setting of `EnoughRuns`, the fraction of `738` independent failures that
the change rescues is within less than `0.05` of the chance of a rescue given a failure, with
probability at least `0.95`. Among `738` independent runs that are not selected, the fraction with
a failure and a rescue is within less than `0.05` of its chance, again with probability at least
`0.95`. -/
def RunNumbers : Prop :=
  ∀ {V : Type u} [Countable V] {U : Type v} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V}, (∀ h, MeasurableFibres (f h)) →
    ∀ {g : List V → ℝ}, (∀ h, g h = 0 ∨ g h = 1) → ∀ (m : ℕ) (h h' : List V),
      let fails := {u : Fin m → U | g (h ++ List.ofFn (rollout f h m u)) = 0}
      let saved := {u : Fin m → U | g (h' ++ List.ofFn (rollout f h' m u)) = 1}
      (0 < (tapeLaw μ m).real fails →
        0.95 ≤ (tapeLaw (ProbabilityTheory.cond (tapeLaw μ m) fails) 738).real
          {w | |(({i | w i ∈ saved} : Set (Fin 738)).ncard : ℝ) / 738 -
            pairMean μ f (rescues g) m h h' / (tapeLaw μ m).real fails| < 0.05}) ∧
      0.95 ≤ (tapeLaw (tapeLaw μ m) 738).real
        {w | |(({i | w i ∈ fails ∩ saved} : Set (Fin 738)).ncard : ℝ) / 738 -
          pairMean μ f (rescues g) m h h'| < 0.05}

end WhichStep.Replay
