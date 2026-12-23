module

public import WhichStep.Joint.CountableStatement

/-! # A continuum of edits even with deterministic rows

There are two steps. Every row puts mass one on zero. The record is two zeros and success
requires a nonzero second token. All edits to the first token are allowed, including real values
that the first step never produces naturally.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence
open Replay Basic.Sampling

namespace RealEdits

/-- Every natural response is zero with probability one. -/
noncomputable def kernel : TokenKernel ℝ := fun _ a => if a = 0 then 1 else 0

/-- Both recorded tokens are zero. -/
def zeros : Fin 2 → ℝ := fun _ => 0

/-- A nonzero second token saves the run. -/
noncomputable def success : List ℝ → Bool
  | [_, b] => decide (b ≠ 0)
  | _ => false

end RealEdits

open RealEdits

/-- The support test finds no passing subset of the first step. Nevertheless, for each
probability in the unit interval there is a sampler giving that posterior probability both
to a passing subset and to the first step being a modified cause. This holds with independent
uniform draws and a jointly measurable second response. The failed record occurs on every
tape and each fixed history gives zero almost surely. -/
def RealEditRange : Prop :=
  CountableRows kernel ∧ Observed kernel zeros ∧ success (List.ofFn zeros) = false ∧
  ¬ Can kernel zeros success {0} 2 [] 1 ∧
  ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
    ∃ f : List ℝ → ℝ → ℝ, IsSampler kernel 2 uniformRank f ∧
      Measurable (fun x : ℝ × ℝ => f [x.1] x.2) ∧
      (∀ h, ∀ᵐ z ∂uniformRank, f h z = 0) ∧
      (∀ w, rollout f [] 2 w = zeros) ∧
      onRun uniformRank f zeros (Within success {(0 : Fin 2)} 1) = p ∧
      onRun uniformRank f zeros (SingleCause success (0 : Fin 2)) = p

/-- In the same model the first step is almost surely no modified cause if, for almost every
noise, the set of edits giving a nonzero response is open. This includes responses continuous
in the edited token. -/
def OpenEditsFail : Prop :=
  ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : List ℝ → Ω → ℝ}, IsSampler kernel 2 μ f →
    (∀ᵐ z ∂μ, IsOpen {a : ℝ | f [a] z ≠ 0}) →
    ∀ᵐ w ∂ProbabilityTheory.cond (tapeLaw μ 2) {w | rollout f [] 2 w = zeros},
      ¬ SingleCause success (0 : Fin 2) (response f w)

open ProbabilityTheory in
/-- Suppose the rollout and a Boolean verdict on the tape are measurable. The verdict can
represent any event on the response table. At a positive-mass record every regular conditional
law of the verdict given the rollout gives the probability `onRun`. At a null record every
probability is possible by changing the conditional law at just that record. This concerns
versions of the conditional law for one fixed joint distribution of the record and verdict. -/
def VerdictAtRecord : Prop :=
  ∀ {V Ω : Type} [Inhabited V] [MeasurableSpace V] [MeasurableSingletonClass V]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {T : ℕ}
    {f : List V → Ω → V} {Y : (Fin T → Ω) → Bool},
    Measurable (rollout f [] T) → Measurable Y →
    ∀ (E : (List V → V) → Prop), (∀ w, Y w = true ↔ E (response f w)) →
    ∀ s : Fin T → V,
      let P := tapeLaw μ T
      let ρ := P.map (fun w => (rollout f [] T w, Y w))
      (P {w | rollout f [] T w = s} ≠ 0 →
        ∀ κ : Kernel (Fin T → V) Bool, ρ.IsCondKernel κ →
          (κ s).real {true} = onRun μ f s E) ∧
      (P {w | rollout f [] T w = s} = 0 →
        ∀ p : unitInterval, ∃ κ : Kernel (Fin T → V) Bool,
          IsMarkovKernel κ ∧ ρ.IsCondKernel κ ∧ (κ s).real {true} = p ∧
            ∀ t ≠ s, κ t = ρ.condKernel t)

end WhichStep.Joint
