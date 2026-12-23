module

public import WhichStep.Joint.RowLawStatement

/-! # The frequency bound can be far below the smallest probability

All tokens are bits, every recorded token is zero, and only the first step may be edited. The first
bit opens a choice among `2 ^ k` labels. The next `k` bits are the label. After an initial one their
natural answers are ones, and holding some of them at the recorded zero gives any label. Then there
is one trial for each label. The trial of the chosen label returns a one with chance `p`, provided
that all earlier trials returned zeros. The run succeeds if some trial returns a one.

The bound `passBound` looks at one history at a time. It finds the best single label and returns
`p`. The trials of different labels are answers of different steps. They are independent for every
sampler with independent steps, and the edit works as soon as one of them is a one.

* `blameChances`: the probabilities that some member of a group is blamed, over all samplers with
  independent steps and all refinements.
* `labelKernel`: the kernel of the example. Every deterministic answer has the error probability
  `η`.
* `FrequencyGap`: the bound and the smallest probability, without and with errors.
* `FrequencyGapLimit`: for many labels and suitable `p` and `η` the bound tends to zero and the
  smallest probability tends to one.
* `LargeGap`: for one step and a strictly positive kernel the smallest probability can exceed the
  bound by almost one.
-/

@[expose] public section

namespace WhichStep.Joint

open Filter MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

/-- The conditional probabilities given the run `s` that some member of `D` is blamed under the
definition `v`. The sampler ranges over all samplers with independent steps, and the model over all
refinements. -/
def blameChances {V : Type} [Inhabited V] {T : ℕ} (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (v : Version) : Set ℝ :=
  {p | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V)
      (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
    IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
    Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
    onRun μ f s (fun u => ∃ i ∈ D, i ∈ members N v u) = p}

variable {k : ℕ}

/-- The number of steps: the first bit, `k` bits of a label, and one trial for each label. -/
abbrev labelSteps (k : ℕ) : ℕ := k + 1 + 2 ^ k

/-- The step that may be edited. -/
def firstStep (k : ℕ) : Fin (labelSteps k) := ⟨0, Nat.add_pos_left k.succ_pos _⟩

/-- The recorded run consists of zeros. -/
def zeroRun (k : ℕ) : Fin (labelSteps k) → Bool := fun _ => false

/-- The history just before the trial of the label `b`: a one, the bits of the label, and a zero for
each earlier trial. The bijection `e` gives the order of the trials. -/
def trialStart (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (b : Fin k → Bool) : List Bool :=
  true :: (List.ofFn b ++ List.replicate (e b) false)

open Classical in
/-- The chance of a one after the history `h`. It is `p` just before a trial. The label bits after
an initial one are ones, and all other answers are zeros, up to the error probability `η`. -/
noncomputable def chanceOfOne (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (p η : ℝ) (h : List Bool) : ℝ :=
  if ∃ b, h = trialStart e b then p
  else if h.head? = some true ∧ h.length ≤ k then 1 - η
  else η

/-- The kernel of the example. -/
noncomputable def labelKernel (e : (Fin k → Bool) ≃ Fin (2 ^ k)) (p η : ℝ) : TokenKernel Bool :=
  fun h => bernoulliVec (chanceOfOne e p η h)

/-- A run succeeds if one of its trials returns a one. -/
def someTrial (k : ℕ) (h : List Bool) : Bool := (h.drop (k + 1)).any id

/-- **A gap between the bound and the smallest probability.** Let `m = 2 ^ k` be the number of
labels.

* The recorded run fails.
* Without errors the bound is `p`. For every sampler with independent steps the edit of the first
  step works with conditional probability `1 - (1 - p) ^ m`. This is also the smallest probability
  that the first step is blamed, over all samplers with independent steps and all refinements,
  under each of the three definitions.
* Let every deterministic answer have an error probability `η` with `0 < η < min p (1 / 2)`, and let
  `p < 1`. Then every token has positive probability after every history. The bound is
  `(p - η) / (1 - η)`, which is at most `p`. For every sampler with independent steps, and in every
  refinement, the probability is at least the product shown. -/
def FrequencyGap : Prop :=
  ∀ {k : ℕ} (e : (Fin k → Bool) ≃ Fin (2 ^ k)),
    someTrial k (List.ofFn (zeroRun k)) = false ∧
    (∀ {p : ℝ}, 0 ≤ p → p ≤ 1 →
      IsRowStochastic (labelKernel e p 0) ∧ Observed (labelKernel e p 0) (zeroRun k) ∧
      passBound (labelKernel e p 0) (zeroRun k) (someTrial k) {firstStep k} (labelSteps k) [] = p ∧
      attainable (labelKernel e p 0) (zeroRun k) (Pass (someTrial k) {firstStep k}) =
        {1 - (1 - p) ^ 2 ^ k} ∧
      ∀ v : Version,
        IsLeast (blameChances (labelKernel e p 0) (zeroRun k) (someTrial k) {firstStep k} v)
          (1 - (1 - p) ^ 2 ^ k)) ∧
    ∀ {p η : ℝ}, 0 < η → η < p → η < 1 / 2 → p < 1 →
      IsRowStochastic (labelKernel e p η) ∧ (∀ h a, 0 < labelKernel e p η h a) ∧
      passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} (labelSteps k) [] =
        (p - η) / (1 - η) ∧
      (p - η) / (1 - η) ≤ p ∧
      (∀ c ∈ attainable (labelKernel e p η) (zeroRun k) (Pass (someTrial k) {firstStep k}),
        (1 - (2 ^ k - 1) * η / (1 - η)) * (1 - ((1 - p) / (1 - η)) ^ 2 ^ k) ≤ c) ∧
      ∀ v : Version,
        ∀ c ∈ blameChances (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} v,
          (1 - (2 ^ k - 1) * η / (1 - η)) * (1 - ((1 - p) / (1 - η)) ^ 2 ^ k) ≤ c

/-- **Many labels.** With `m = 2 ^ k` labels take `p = m ^ (-1 / 2)` and
`η = m ^ (-4)`. For every positive `ε` and all large `k`, every token has positive probability after
every history, the bound for the first step is below `ε`, and the first step is blamed with
probability above `1 - ε` for every sampler with independent steps, in every refinement and under
each of the three definitions. -/
def FrequencyGapLimit : Prop :=
  ∀ ε > 0, ∀ᶠ k : ℕ in atTop, ∀ e : (Fin k → Bool) ≃ Fin (2 ^ k), ∀ p η : ℝ,
    p = ((2 : ℝ) ^ k) ^ (-(1 / 2) : ℝ) → η = ((2 : ℝ) ^ k) ^ (-4 : ℝ) →
      IsRowStochastic (labelKernel e p η) ∧ (∀ h a, 0 < labelKernel e p η h a) ∧
      passBound (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} (labelSteps k) [] < ε ∧
      ∀ v : Version,
        ∀ c ∈ blameChances (labelKernel e p η) (zeroRun k) (someTrial k) {firstStep k} v, 1 - ε < c

/-- **The gap can be arbitrarily close to one.** For every positive `ε` there are a kernel for bits
that gives every bit a positive probability after every history, a run that fails and one of its
steps, such that the bound for this step is below `ε`, while the step is blamed with probability
above `1 - ε` for every sampler with independent steps, in every refinement and under each of the
three definitions. -/
def LargeGap : Prop :=
  ∀ ε > 0, ∃ (T : ℕ) (K : TokenKernel Bool) (s : Fin T → Bool) (g : List Bool → Bool) (i : Fin T),
    IsRowStochastic K ∧ (∀ h a, 0 < K h a) ∧ g (List.ofFn s) = false ∧
    passBound K s g {i} T [] < ε ∧
    ∀ v : Version, ∀ c ∈ blameChances K s g {i} v, 1 - ε < c

end WhichStep.Joint
