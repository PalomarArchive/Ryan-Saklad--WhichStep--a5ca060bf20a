module

public import WhichStep.Replay.LooksStatement

/-! # The price of estimating blame when later steps interact

A replay can give different conditional probabilities from a rerun at some steps. The
cost of learning how a further step pairs its answers can depend on those probabilities.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Sequence (TokenKernel)
open Basic.Feasibility (leastPrice)
open Basic.Testing (asked testingCost)
open scoped ENNReal

universe u w z

variable {T : ℕ} {V : Type u} [Fintype V]

/-- The most trials of step `r` on any branch of a look. -/
def Look.maxTrials : Look T → Fin T → ℕ
  | .done, _ => 0
  | .trial i next, r =>
    (if i = r then 1 else 0) + max ((next true).maxTrials r) ((next false).maxTrials r)

/-- The need at each step where the conditional rows in the replay are unchanged.
Compute the movement with the other rows of the replay, including their changes. -/
noncomputable def replayNeed (J : TokenKernel V) (β : ℕ → ℝ) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) (r : Fin T) : ℝ :=
  if β r = 0 then moveNeed J g s t a r else 0

/-- There is a sampler of `K` with the blame of a rerun under `J`. For any method accurate for
every sampler of `K`, this sampler forces a lower bound on the trials of every step that moves
enough. When the accuracy suffices for all steps with positive demand, the cheapest mix
covering `replayNeed` gives a price bound. The method may know all off-record answers
in advance. A look is credited with the most trials of each step on any branch. This is
exact for draws, batches and sweeps. -/
def ReplayPrice [DecidableEq V] (K J : TokenKernel V) (β : ℕ → ℝ) (g : List V → ℝ)
    (s : Fin T → V) (t : Fin T) (a : V) : Prop :=
  ∃ (U₀ : Type u) (_ : MeasurableSpace U₀) (μ₀ : Measure U₀) (f₀ : List V → U₀ → V),
    IsProbabilityMeasure μ₀ ∧ IsSampler K T μ₀ f₀ ∧
    blame μ₀ f₀ g s t a = rerunBlame J g s t a ∧
    ∀ {ι : Type w} [Fintype ι] {menu : ι → Look T} {c : ι → ℝ}, (∀ w, 0 < c w) →
    ∀ {ε δ : ℝ}, 0 < ε → δ ∈ Ioo (0 : ℝ) (1 / 2) →
    ∀ {C : Type z} [MeasurableSpace C] {κ : Measure C} [IsProbabilityMeasure κ]
      {M : C → OffRecord s → LookMethod V T ι}, (∀ x, IsMeasurableMethod (M x)) →
      (∀ {U : Type u} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
        {f : List V → U → V}, IsSampler K T μ f →
        IsRight menu f s μ κ M (blame μ f g s t a) ε δ) →
      (∀ r, 0 < replayNeed J β g s t a r →
        16 * ε < meanMove J g s t a r * min 1 ((1 - taken K s r) / taken K s r) →
        ENNReal.ofReal (testingCost δ / (10 * ε ^ 2) * replayNeed J β g s t a r) ≤
          ∫⁻ x, ∫⁻ ω, ∑ w, ENNReal.ofReal ((menu w).maxTrials r) *
            asked (carryOut menu f₀ s) (M x (offRecord f₀ s ω)) (.inl w) ω ∂supply μ₀ T ∂κ) ∧
      ((∀ r, 0 < replayNeed J β g s t a r →
        16 * ε < meanMove J g s t a r * min 1 ((1 - taken K s r) / taken K s r)) →
        leastPrice c (fun w r => (menu w).maxTrials r) (replayNeed J β g s t a) ≠ ∞ ∧
        ENNReal.ofReal (testingCost δ / (10 * ε ^ 2)) *
            leastPrice c (fun w r => (menu w).maxTrials r) (replayNeed J β g s t a) ≤
          meanPrice menu c f₀ s μ₀ κ M)

end WhichStep.Replay
