module

public import WhichStep.Joint.NessStatement

/-! # The largest probability of a complete NESS list

Every step must reproduce its factual token at the factual history.
A listed step must also reproduce it on every history agreeing with the
earlier listed steps. The smallest probability of the requested answer
at each step determines the largest possible posterior probability.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ}

/-- Histories at which `s i` is requested for the list to be attainable. -/
def Requested (s : Fin T → V) (S : Finset (Fin T)) (i : Fin T) (h : List V) : Prop :=
  h = before [] s i ∨
    i ∈ S ∧ ∃ x : Fin T → V, (∀ j ∈ S, x j = s j) ∧ h = before [] x i

/-- At each step the minimum is attained at some requested history. -/
def RowMinima (K : TokenKernel V) (s : Fin T → V) (S : Finset (Fin T)) (b : Fin T → ℝ) : Prop :=
  ∀ i, ∃ h, Requested s S i h ∧ K h (s i) = b i ∧ ∀ h', Requested s S i h' → b i ≤ K h' (s i)

/-- The list alone fixes the failure, regardless of the equations of other steps. -/
def FixesFailure (s : Fin T → V) (g : List V → Bool) (S : Finset (Fin T)) : Prop :=
  ∀ x : Fin T → V, (∀ i ∈ S, x i = s i) → g (List.ofFn x) = false

/-- Product of minimum masses divided by the probability of the observed run.
The value is zero if the unlisted steps alone can force success. -/
noncomputable def nessCeiling (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (S : Finset (Fin T)) (b : Fin T → ℝ) : ℝ := by
  classical
  exact if FixesFailure s g S then (∏ i, b i) / (∏ i, K (before [] s i) (s i)) else 0

/-- Posterior probability of a table property given the factual run. -/
noncomputable def onRun [Inhabited V] {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (f : List V → Ω → V) (s : Fin T → V) (P : (List V → V) → Prop) : ℝ :=
  (ProbabilityTheory.cond (tapeLaw μ T) {w | rollout f [] T w = s}).real {w | P (response f w)}

/-- Sharp quantitative NESS list bound. The maximizing sampler is common to
all lists, takes one uniform real at each step, and needs no knowledge of the
outcome function. The refinement may depend on the list. Wherever it gives the
NESS list, it gives the same list under all three Halpern-Pearl definitions,
with each listed step a cause on its own. -/
def NessMaximum : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V},
  IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∃ f : List V → ℝ → V, IsSampler K T Basic.Sampling.uniformRank f ∧
    ∀ {g : List V → Bool}, g (List.ofFn s) = false → ∀ S : Finset (Fin T),
    (∃ b, RowMinima K s S b) ∧
      ∀ b, RowMinima K s S b →
      (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {d : List V → Ω → V}, IsSampler K T μ d →
        ∀ {ν : Type} {W : ν → Type}
          {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)},
          Refines (Sum.inl (α := Option (Fin T))) N (model T g) →
          (∀ u, FiniteReasons N u) →
          onRun μ d s (NessList N S) ≤ nessCeiling K s g S b) ∧
      ∃ (ν : Type) (W : ν → Type)
        (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
        (∀ u, FiniteReasons N u) ∧
        onRun Basic.Sampling.uniformRank f s (NessList N S) =
          nessCeiling K s g S b ∧
        ∀ u, NessList N S u → AllLists N S u

end WhichStep.Joint
