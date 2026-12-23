module

public import WhichStep.Basic.Sensitivity
public import WhichStep.Replay.StepBlameStatement

/-! # Statement: the only fair split of an outcome among the steps of a run

A credit rule splits the surprise of a run, its outcome minus the expected outcome, among the
steps. It may read everything: the kernel, the sampler, the noise and the outcome. Five
properties are asked of it.

* `CreditRule.Total`: the credits add up to the surprise.
* `CreditRule.Linear`: the credits are linear in the outcome.
* `CreditRule.Null`: a step whose noise the outcome does not depend on gets no credit.
* `CreditRule.PairingFree`: the credits do not depend on the choice of the sampler.
* `CreditRule.Copies`: no credit changes when tokens are split into copies.

`UniqueFairSplit` says that exactly one rule has all five on kernels with rational probabilities:
step `t` gets the change of the expected outcome at step `t`, `V(s_≤t) - V(s_<t)`
(`Luck.proposerChronologicalCredit`). `FairSplitNeedsEveryProperty` says that none of the five
can be dropped.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before rollout)
open Basic.Sensitivity.Luck (proposerChronologicalCredit)

/-- A credit rule gives one number to each of the `T` steps of a run. It may read the tokens,
the kernel, the noise law, the sampler, the outcome and the noise of the run. -/
def CreditRule (T : ℕ) : Type 1 :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {U : Type} [MeasurableSpace U]
    (_K : TokenKernel V) (_μ : Measure U) (_f : List V → U → V)
    (_g : List V → ℝ) (_u : Fin T → U), Fin T → ℝ

/-- The cases in which a credit rule is asked: a kernel with rational probabilities, a sampler
for it, and noise that draws a run of positive probability. -/
structure IsCase {V : Type} [Fintype V] {U : Type} [MeasurableSpace U] {T : ℕ}
    (K : TokenKernel V) (μ : Measure U) (f : List V → U → V) (u : Fin T → U) : Prop where
  prob : IsProbabilityMeasure μ
  rows : IsRowStochastic K
  rational : ∀ h : List V, h.length < T → ∀ a, ∃ q : ℚ, K h a = q
  sampler : IsSampler K T μ f
  possible : ∀ r, 0 < K (before [] (rollout f [] T u) r) (rollout f [] T u r)

namespace CreditRule

variable {T : ℕ} (Φ : CreditRule T)

/-- **Total.** The credits add up to the outcome of the run minus its expected value. -/
def Total : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U : Type} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} {u : Fin T → U}, IsCase K μ f u →
    ∀ g : List V → ℝ, ∑ t, Φ K μ f g u t = g (List.ofFn (rollout f [] T u)) - value K g T []

/-- **Linear.** The credits are linear in the outcome. -/
def Linear : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U : Type} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} {u : Fin T → U}, IsCase K μ f u →
    ∀ (c : ℝ) (g g' : List V → ℝ) (t : Fin T),
      Φ K μ f (fun h => c * g h + g' h) u t = c * Φ K μ f g u t + Φ K μ f g' u t

/-- **Null.** A step gets no credit if, under the sampler, the outcome does not depend on the
noise of this step. -/
def Null : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U : Type} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} {u : Fin T → U}, IsCase K μ f u →
    ∀ (g : List V → ℝ) (t : Fin T),
      (∀ (w : Fin T → U) (z : U), g (List.ofFn (rollout f [] T (Function.update w t z))) =
        g (List.ofFn (rollout f [] T w))) →
      Φ K μ f g u t = 0

/-- **Pairing-free.** The credits depend only on the kernel, the outcome and the run. The sampler
and the noise do not matter beyond the run they produce. -/
def PairingFree : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U U' : Type}
    [MeasurableSpace U] [MeasurableSpace U'] {μ : Measure U} {μ' : Measure U'}
    {f : List V → U → V} {f' : List V → U' → V} {u : Fin T → U} {u' : Fin T → U'},
    IsCase K μ f u → IsCase K μ' f' u' → rollout f [] T u = rollout f' [] T u' →
    ∀ (g : List V → ℝ) (t : Fin T), Φ K μ f g u t = Φ K μ' f' g u' t

/-- **Copies.** No credit changes when tokens are split into copies. Here `π` sends each copy to
its token, the copies of a token share its probability, and what follows a copy depends only on
the token it is a copy of. -/
def Copies : Prop :=
  ∀ {V W : Type} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (π : W → V) {K : TokenKernel V} {P : List V → W → ℝ} {U : Type} [MeasurableSpace U]
    {μ : Measure U} {f : List V → U → V} {f' : List W → U → W} {u : Fin T → U},
    (∀ h : List V, h.length < T → ∀ a, ∑ b with π b = a, P h b = K h a) →
    (∀ h : List W, h.length < T → ∀ z, π (f' h z) = f (h.map π) z) →
    IsCase K μ f u → IsCase (fun h => P (h.map π)) μ f' u →
    ∀ (g : List V → ℝ) (t : Fin T),
      Φ (fun h => P (h.map π)) μ f' (fun h => g (h.map π)) u t = Φ K μ f g u t

end CreditRule

/-- A credit rule with the five properties. -/
structure IsFairSplit {T : ℕ} (Φ : CreditRule T) : Prop where
  total : Φ.Total
  linear : Φ.Linear
  null : Φ.Null
  pairingFree : Φ.PairingFree
  copies : Φ.Copies

/-- The rule that credits step `t` with the change of the expected outcome at step `t`. -/
noncomputable def advantageCredit (T : ℕ) : CreditRule T :=
  fun K _ f g u t => proposerChronologicalCredit K g (rollout f [] T u) t

/-- **Which split.** The change of the expected outcome has the five properties, and every credit
rule with the five properties agrees with it on every kernel with rational probabilities. -/
def UniqueFairSplit : Prop :=
  ∀ T : ℕ, IsFairSplit (advantageCredit T) ∧
    ∀ Φ : CreditRule T, IsFairSplit Φ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] {K : TokenKernel V} {U : Type}
        [MeasurableSpace U] {μ : Measure U} {f : List V → U → V} {u : Fin T → U},
        IsCase K μ f u → ∀ (g : List V → ℝ) (t : Fin T),
          Φ K μ f g u t = proposerChronologicalCredit K g (rollout f [] T u) t

/-- **No property can be dropped.** For runs of two steps, each of the five properties fails for
some credit rule that has the other four. -/
def FairSplitNeedsEveryProperty : Prop :=
  (∃ Φ : CreditRule 2, ¬ Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies) ∧
  (∃ Φ : CreditRule 2, Φ.Total ∧ ¬ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies) ∧
  (∃ Φ : CreditRule 2, Φ.Total ∧ Φ.Linear ∧ ¬ Φ.Null ∧ Φ.PairingFree ∧ Φ.Copies) ∧
  (∃ Φ : CreditRule 2, Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ ¬ Φ.PairingFree ∧ Φ.Copies) ∧
  ∃ Φ : CreditRule 2, Φ.Total ∧ Φ.Linear ∧ Φ.Null ∧ Φ.PairingFree ∧ ¬ Φ.Copies

end WhichStep.Replay
