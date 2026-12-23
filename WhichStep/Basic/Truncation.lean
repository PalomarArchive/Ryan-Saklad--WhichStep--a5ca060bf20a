module

public import WhichStep.Basic.Choice

/-! Ordered logit preprocessing with a finite active menu. -/

@[expose] public section

namespace WhichStep.Basic.Truncation

open Choice (maskedSoftmax)

variable {V : Type*}

/-- The active tokens and the real scores used by the next preprocessing stage. -/
@[ext] structure LogitState (V : Type*) where
  logits : V → ℝ
  menu : Finset V

/-- A preprocessing row distinguishes the input prompt from already generated tokens. -/
structure LogitHistory (V : Type*) where
  prompt : List V
  output : List V

/-- A preprocessing stage reads one fixed history and updates scores and the active menu. -/
abbrev LogitStage (V : Type*) := LogitHistory V → LogitState V → LogitState V

namespace LogitState

/-- Softmax on the final menu. This is a probability law when the menu is nonempty. -/
noncomputable def law [DecidableEq V] (s : LogitState V) : V → ℝ :=
  maskedSoftmax s.menu s.logits

end LogitState

/-- Evaluate the stages in list order before the sampler reads its noise. -/
def runLogitPipeline (stages : List (LogitStage V)) (h : LogitHistory V) (s : LogitState V) :
    LogitState V :=
  stages.foldl (fun state stage => stage h state) s

end WhichStep.Basic.Truncation
