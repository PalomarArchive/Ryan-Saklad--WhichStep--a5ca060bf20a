module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.LinearAlgebra.Center
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.Distributions.Exponential
public import WhichStep.Basic.Architecture

/-! # Attention and feedforward sublayers -/

@[expose] public section

section

/-! ## Hidden activations of a feedforward sublayer -/

noncomputable section

namespace WhichStep.Basic.Attention.Analytic

variable {T E I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

def mlpHidden {J : Type*} [Fintype J] (gated : Bool) (act : ℝ → ℝ)
    (norm : E → E) (up gate : E →L[ℝ] (J → ℝ)) (bu bg : J → ℝ)
    (x : E) : J → ℝ :=
  let u := up (norm x) + bu
  let g := gate (norm x) + bg
  if gated then fun j => u j * act (g j) else fun j => act (u j)

end WhichStep.Basic.Attention.Analytic

end

end

section

/-! The masked attention and MLP stages act on the common pre-norm transformer
stream. A parameter is passed to every stage, so projections can be tied.
-/

noncomputable section

namespace WhichStep.Basic.Attention.Analytic

open Architecture

variable {T E I : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I]

section Layer

variable {H K J : Type*} [Fintype H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  [Fintype J] [DecidableEq I]

/-- A shared pre-norm layer with projected head inputs and a pointwise map
of the combined head write. The output map can apply a single attention bias. -/
def preNormProjectedAttentionMLPLayer
    (mask : I → Finset I) (scale : ℝ) (attnNorm ffNorm : E → E)
    (Q Kproj : H → I → E → K) (V : H → I → E → E) (output : E → E)
    (gated : Bool) (act : ℝ → ℝ) (up gate : E →L[ℝ] (J → ℝ))
    (bu bg : J → ℝ) (down : (J → ℝ) →L[ℝ] E) (bias : E) :
    TransformerLayer (I → E) where
  attentionNorm := fun x i => attnNorm (x i)
  attentionWrite := fun x i => output (multiHeadAttention mask scale
    (fun h j => Q h j (x j)) (fun h j => Kproj h j (x j)) (fun h j => V h j (x j)) i)
  feedForwardNorm := fun x i => ffNorm (x i)
  feedForwardWrite := fun x i => down (mlpHidden gated act id up gate bu bg (x i)) + bias

/-- A pre-norm transformer layer with masked dot-product heads and a positionwise
dense or gated MLP. Each value map includes its head's output projection. -/
def preNormAttentionMLPLayer
    (mask : I → Finset I) (scale : ℝ) (attnNorm ffNorm : E → E)
    (Q Kproj : H → I → E →L[ℝ] K) (V : H → I → E →L[ℝ] E)
    (gated : Bool) (act : ℝ → ℝ) (up gate : E →L[ℝ] (J → ℝ))
    (bu bg : J → ℝ) (down : (J → ℝ) →L[ℝ] E) (bias : E) :
    TransformerLayer (I → E) :=
  preNormProjectedAttentionMLPLayer mask scale attnNorm ffNorm
    (fun h i => Q h i) (fun h i => Kproj h i) (fun h i => V h i) id
    gated act up gate bu bg down bias

end Layer

end WhichStep.Basic.Attention.Analytic

end

end
