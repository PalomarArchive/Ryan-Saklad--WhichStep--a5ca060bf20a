module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Monotone.Union
public import Mathlib.Probability.CDF
public import WhichStep.Basic.Choice

/-! # Transformer layers, the hyperbolic tangent and the logistic function -/

@[expose] public section

section

/-! ## SiLU

The gate of SwiGLU multiplies its input by its logistic sigmoid.
-/

namespace WhichStep.Basic.Architecture

open Real Set

noncomputable section

/-- SiLU (swish): `x * sigmoid x`. -/
def silu (x : ℝ) : ℝ := x * sigmoid x

end

end WhichStep.Basic.Architecture

end

section

/-! ## Softmax attention

Each head scores keys against a query and averages the values over its mask.
Multi-head attention sums the outputs of the heads.
-/

namespace WhichStep.Basic.Architecture

open Finset Choice
open scoped RealInnerProductSpace

noncomputable section

variable {I H E F K : Type*}

section WeightedSum

variable [Fintype I] {R : Type*}

section Semiring

variable [Semiring R] [AddCommMonoid E] [Module R E] [AddCommMonoid F] [Module R F]

/-- The sum of the values `v` weighted by `p` in a module over a semiring. -/
def weightedSum (p : I → R) (v : I → E) : E := ∑ i, p i • v i

end Semiring

end WeightedSum

section Heads

variable [Fintype I] [AddCommGroup E] [Module ℝ E]

/-- Scaled dot-product scores `⟪q, k j⟫ / τ` of a query against keys. -/
def dotScores [NormedAddCommGroup K] [InnerProductSpace ℝ K] (τ : ℝ) (q : K) (k : I → K)
    (j : I) : ℝ := ⟪q, k j⟫ / τ

variable [DecidableEq I]

/-- A head that attends only to the positions in `S`. -/
def maskedHead (S : Finset I) (s : I → ℝ) (v : I → E) : E := weightedSum (maskedSoftmax S s) v

/-- The causal mask: position `t` sees the positions `≤ t`. -/
def causalMask {P : Type*} [Preorder P] [LocallyFiniteOrderBot P] (t : P) : Finset P :=
  Finset.Iic t

/-- Multi-head masked dot-product attention at position `t`: head `h` scores the query
`q h t` against the keys `k h` with temperature `τ`, attends to `mask t` and reads the
values `v h` (output projections folded in); the heads are summed. -/
def multiHeadAttention [Fintype H] [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (mask : I → Finset I) (τ : ℝ) (q k : H → I → K) (v : H → I → E) (t : I) : E :=
  ∑ h, maskedHead (mask t) (dotScores τ (q h t) (k h)) (v h)

end Heads

end

end WhichStep.Basic.Architecture

end

section

/-! ## A pre-norm residual block

The sublayer reads the normalized stream and adds its output to the original stream.
-/

namespace WhichStep.Basic.Architecture

open Finset
open scoped RealInnerProductSpace

noncomputable section

variable {I E F X Y : Type*}

section Residual

variable [AddCommGroup X]

/-- A pre-norm residual block: `x + f (norm x)`. -/
def preNormResidual (norm : X → Y) (f : Y → X) (x : X) : X := x + f (norm x)

end Residual

end

end WhichStep.Basic.Architecture

end

section

/-! ## RMS normalization without gain

The smoothed root mean square at width `d` is `√(‖x‖² / d + ε)`.
RMS normalization scales the vector by its reciprocal.
-/

namespace WhichStep.Basic.Architecture

open Module
open scoped RealInnerProductSpace

noncomputable section

section Scale

variable {E : Type*} [NormedAddCommGroup E]

/-- The smoothed root mean square `√(‖x‖² / d + ε)`. -/
def rmsScale (d ε : ℝ) (x : E) : ℝ := √(‖x‖ ^ 2 / d + ε)

end Scale

section Norm

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- RMSNorm without gain: `x / √(‖x‖² / d + ε)`. -/
def rmsNorm (d ε : ℝ) (x : E) : E := (rmsScale d ε x)⁻¹ • x

end Norm

end

end WhichStep.Basic.Architecture

end

section

/-! ## The hyperbolic tangent is increasing -/

namespace WhichStep.Basic.Architecture

open Real

/-- `tanh` is strictly increasing. -/
theorem tanh_strictMono : StrictMono tanh := by
  intro a b hab
  rw [tanh_eq,tanh_eq,div_lt_div_iff₀ (by positivity) (by positivity)]
  have h := Real.exp_lt_exp.mpr (show a+ -b < b+ -a by linarith)
  rw [Real.exp_add,Real.exp_add] at h
  nlinarith only [h, Real.exp_pos a, Real.exp_pos b, Real.exp_pos (-a), Real.exp_pos (-b)]

theorem tanh_monotone : Monotone tanh := tanh_strictMono.monotone

end WhichStep.Basic.Architecture

end

section

/-! ## Slope, size and smoothness of `tanh`

All statements are exact real arithmetic.
-/

namespace WhichStep.Basic.Architecture

open Real Set

/-- `tanh` is the logistic function rescaled to `(-1, 1)`: `tanh x = 2 σ(2x) - 1`. -/
theorem tanh_eq_two_mul_sigmoid_sub_one (x : ℝ) : tanh x = 2 * sigmoid (2 * x) - 1 := by
  have ha := exp_pos x
  have h1 : exp x + (exp x)⁻¹ ≠ 0 := by positivity
  have h2 : 1 + (exp x)⁻¹ * (exp x)⁻¹ ≠ 0 := by positivity
  rw [tanh_eq, sigmoid_def, show -(2 * x) = -x + -x by ring, exp_add, exp_neg]
  field_simp
  ring

/-- The half-argument form `tanh (x/2) = 2 σ(x) - 1`. -/
theorem tanh_half_eq_two_mul_sigmoid_sub_one (x : ℝ) : tanh (x / 2) = 2 * sigmoid x - 1 := by
  rw [tanh_eq_two_mul_sigmoid_sub_one, mul_div_cancel₀ x two_ne_zero]

/-- The logistic excursion between opposite arguments: `σ(x) - σ(-x) = tanh (x/2)`. -/
theorem sigmoid_sub_sigmoid_neg (x : ℝ) : sigmoid x - sigmoid (-x) = tanh (x / 2) := by
  rw [tanh_half_eq_two_mul_sigmoid_sub_one, sigmoid_neg]; ring

/-- `tanh' = 1 - tanh²`. -/
theorem hasDerivAt_tanh (x : ℝ) : HasDerivAt tanh (1 - tanh x ^ 2) x := by
  have hfun : tanh = fun y => 2 * sigmoid (2 * y) - 1 :=
    funext tanh_eq_two_mul_sigmoid_sub_one
  have h := (((hasDerivAt_sigmoid (2 * x)).comp x
    ((hasDerivAt_id x).const_mul 2)).const_mul 2).sub_const 1
  rw [hfun]
  convert h using 1
  · simp only [Function.comp_def]
  · show 1 - (2 * sigmoid (2 * x) - 1) ^ 2 = _
    ring

theorem differentiable_tanh : Differentiable ℝ tanh := fun x => (hasDerivAt_tanh x).differentiableAt

theorem continuous_tanh : Continuous tanh := differentiable_tanh.continuous

theorem tanh_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ tanh x := by
  simpa [tanh_zero] using tanh_monotone hx

/-- `x - tanh x` is strictly increasing: `tanh` has slope below `1` away from `0`. -/
theorem strictMono_sub_tanh : StrictMono fun x : ℝ => x - tanh x := by
  have hd (x : ℝ) : HasDerivAt (fun x : ℝ => x - tanh x) (tanh x ^ 2) x := by
    convert (hasDerivAt_id x).sub (hasDerivAt_tanh x) using 1 <;> first | rfl | ring
  have hc : Continuous fun x : ℝ => x - tanh x := continuous_id.sub continuous_tanh
  apply StrictMonoOn.Iic_union_Ici (a := (0 : ℝ))
  · apply strictMonoOn_of_deriv_pos (convex_Iic 0) hc.continuousOn
    intro x hx
    rw [interior_Iic] at hx
    rw [(hd x).deriv]
    exact sq_pos_of_ne_zero (fun h => (ne_of_lt hx) (tanh_strictMono.injective (h.trans tanh_zero.symm)))
  · apply strictMonoOn_of_deriv_pos (convex_Ici 0) hc.continuousOn
    intro x hx
    rw [interior_Ici] at hx
    rw [(hd x).deriv]
    exact sq_pos_of_ne_zero (fun h => (ne_of_gt hx) (tanh_strictMono.injective (h.trans tanh_zero.symm)))

/-- For `x < y`, the increase `tanh y - tanh x` is strictly less than `y - x`. -/
theorem tanh_sub_tanh_lt {x y : ℝ} (hxy : x < y) : tanh y - tanh x < y - x := by
  have h := strictMono_sub_tanh hxy
  simp only at h
  linarith

/-- `tanh x ≤ x` for `x ≥ 0`. -/
theorem tanh_le_self {x : ℝ} (hx : 0 ≤ x) : tanh x ≤ x := by
  rcases hx.eq_or_lt with rfl | h
  · simp
  · have := tanh_sub_tanh_lt h
    simp [tanh_zero] at this
    linarith

end WhichStep.Basic.Architecture

end

section

/-! ## The slope of the logistic function

All statements are exact real arithmetic.
-/

namespace WhichStep.Basic.Architecture

open Real Set

private theorem sigmoid_center_defect (c r : ℝ) :
    (sigmoid r - sigmoid (-r)) - (sigmoid (c + r) - sigmoid (c - r)) =
    let a := exp (-c)
    let b := exp r
    (b - 1) * b * (a - 1) ^ 2 / ((b + 1) * (b + a) * (1 + a * b)) := by
  have h₁ : -(c + r) = -c - r := by ring
  have h₂ : -(c - r) = -c + r := by ring
  simp only [sigmoid_def, h₁, h₂, exp_add, exp_sub, exp_neg, neg_neg]
  let a := (exp c)⁻¹
  let b := exp r
  change (1 + b⁻¹)⁻¹ - (1 + b)⁻¹ - ((1 + a / b)⁻¹ - (1 + a * b)⁻¹) =
    (b - 1) * b * (a - 1) ^ 2 / ((b + 1) * (b + a) * (1 + a * b))
  have ha : 0 < a := inv_pos.mpr (exp_pos _)
  have hb : 0 < b := exp_pos _
  have hb1 : 0 < b + 1 := by positivity
  have hba : 0 < b + a := by positivity
  have hab : 0 < 1 + a * b := by positivity
  field_simp [hb.ne', hb1.ne', hba.ne', hab.ne']
  ring

/-- Among intervals of half-width `r ≥ 0`, the centred one has the largest logistic increment:
`σ(c + r) - σ(c - r) ≤ tanh (r/2)`. -/
theorem sigmoid_add_sub_sigmoid_sub_le (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    sigmoid (c + r) - sigmoid (c - r) ≤ tanh (r / 2) := by
  rw [← sigmoid_sub_sigmoid_neg, ← sub_nonneg, sigmoid_center_defect]
  have hb : 1 ≤ exp r := by simpa using exp_le_exp.mpr hr
  exact div_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hb) (exp_pos r).le)
    (sq_nonneg _)) (by positivity)

private theorem abs_sigmoid_sub_eq_center (x y : ℝ) :
    |sigmoid x - sigmoid y| =
      sigmoid ((x + y) / 2 + |x - y| / 2) - sigmoid ((x + y) / 2 - |x - y| / 2) := by
  rcases le_total x y with h | h
  · rw [abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr h),
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (sigmoid_le h))]
    congr 2 <;> ring
  · rw [abs_of_nonneg (sub_nonneg.mpr h), abs_of_nonneg (sub_nonneg.mpr (sigmoid_le h))]
    congr 2 <;> ring

/-- The sharp modulus of continuity of the logistic function:
`|σ x - σ y| ≤ tanh (|x - y| / 4)`. -/
theorem abs_sigmoid_sub_le_tanh (x y : ℝ) : |sigmoid x - sigmoid y| ≤ tanh (|x - y| / 4) := by
  rw [abs_sigmoid_sub_eq_center, show |x - y| / 4 = |x - y| / 2 / 2 by ring]
  exact sigmoid_add_sub_sigmoid_sub_le _ (by positivity)

/-- `σ` is `1/4`-Lipschitz: `|σ x - σ y| ≤ |x - y| / 4`. -/
theorem abs_sigmoid_sub_le (x y : ℝ) : |sigmoid x - sigmoid y| ≤ |x - y| / 4 :=
  (abs_sigmoid_sub_le_tanh x y).trans (tanh_le_self (by positivity))

/-- For `x ≤ y`, the increase `σ y - σ x` is at most `(y - x) / 4`. -/
theorem sigmoid_sub_le_of_le {x y : ℝ} (hxy : x ≤ y) : sigmoid y - sigmoid x ≤ (y - x) / 4 := by
  have := abs_sigmoid_sub_le y x
  rwa [abs_of_nonneg (sub_nonneg.mpr (sigmoid_le hxy)), abs_of_nonneg (sub_nonneg.mpr hxy)] at this

end WhichStep.Basic.Architecture

end

section

/-! ## Evaluation of pre-normalized transformer layers

A layer acts on the entire residual stream, typically `X = P → E` for
positions `P` and row state `E`. The attention and feed-forward writes
consume their own normalized inputs. Position maps, masks, grouped channels
and cache reads belong to concrete realizations of the attention write. The
evaluation exposes the stream between the two updates. The final map allows
a positionwise post-map or an intervention after the residual writes.
-/

namespace WhichStep.Basic.Architecture

/-- The two pre-norm residual phases of a transformer layer on the full stream. -/
structure TransformerLayer (X : Type*) where
  attentionNorm : X → X
  attentionWrite : X → X
  feedForwardNorm : X → X
  feedForwardWrite : X → X
  after : X → X := id

namespace TransformerLayer

variable {X Y : Type*} [AddCommGroup X]

/-- The residual stream after the attention write. -/
def middle (layer : TransformerLayer X) (x : X) : X :=
  preNormResidual layer.attentionNorm layer.attentionWrite x

/-- Evaluate attention first and the feed-forward residual write second. -/
def forward (layer : TransformerLayer X) (x : X) : X :=
  layer.after (preNormResidual layer.feedForwardNorm layer.feedForwardWrite (layer.middle x))

end TransformerLayer

variable {X : Type*} [AddCommGroup X]

/-- Run a finite list of transformer layers in input-to-output order. -/
def transformerForward (layers : List (TransformerLayer X)) (input : X) : X :=
  layers.foldl (fun x layer => layer.forward x) input

end WhichStep.Basic.Architecture

end
