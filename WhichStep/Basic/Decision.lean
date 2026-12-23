module

public import Mathlib.Order.SaddlePoint
public import WhichStep.Basic.Sampling

/-! # Means under finite laws -/

@[expose] public section

section

/-! ## Finite expectation, variance and covariance over a weight vector

For weights `w : α → ℝ` on a finite type and a real function `f`:

* `expectation w f = ∑ a, w a * f a`: the expectation of `f`.
* `centered w f a = f a - expectation w f`: `f` minus its mean.
* `variance w f = expectation w (centered w f ^ 2)` and
  `covariance w f g = expectation w (centered w f * centered w g)`.
-/

namespace WhichStep.Basic.Decision

open Finset Probability MeasureTheory

section Vector

variable {α : Type*} [Fintype α]

/-- The expectation of `f` under the weights `w`: `∑ a, w a * f a`. -/
def expectation (w f : α → ℝ) : ℝ := ∑ a, w a * f a

/-- `f` minus its expectation under `w`. -/
def centered (w f : α → ℝ) (a : α) : ℝ := f a - expectation w f

/-- The variance of `f` under `w`: the expectation of the squared centred function. -/
def variance (w f : α → ℝ) : ℝ := expectation w fun a => centered w f a ^ 2

/-- The covariance of `f` and `g` under `w`. -/
def covariance (w f g : α → ℝ) : ℝ := expectation w fun a => centered w f a * centered w g a

variable {w f g : α → ℝ}

theorem expectation_add (w f g : α → ℝ) :
    expectation w (fun a => f a + g a) = expectation w f + expectation w g := by
  simp [expectation, mul_add, sum_add_distrib]

theorem expectation_sub (w f g : α → ℝ) :
    expectation w (fun a => f a - g a) = expectation w f - expectation w g := by
  simp [expectation, mul_sub, sum_sub_distrib]

theorem expectation_const_mul (w f : α → ℝ) (r : ℝ) :
    expectation w (fun a => r * f a) = r * expectation w f := by
  simp only [expectation, mul_sum, mul_left_comm r]

theorem expectation_mul_const (w f : α → ℝ) (r : ℝ) :
    expectation w (fun a => f a * r) = expectation w f * r := by
  simp only [expectation, sum_mul, mul_assoc]

theorem expectation_sum {ι : Type*} (s : Finset ι) (w : α → ℝ) (f : ι → α → ℝ) :
    expectation w (fun a => ∑ i ∈ s, f i a) = ∑ i ∈ s, expectation w (f i) := by
  simp only [expectation, mul_sum]
  exact sum_comm

/-- The expectation of a constant is the constant times the total weight. -/
theorem expectation_const (w : α → ℝ) (c : ℝ) : expectation w (fun _ => c) = c * ∑ a, w a := by
  simp only [expectation, mul_sum, mul_comm]

theorem expectation_const_of_sum (hw : ∑ a, w a = 1) (c : ℝ) : expectation w (fun _ => c) = c := by
  rw [expectation_const, hw, mul_one]

theorem expectation_mono (hw : ∀ a, 0 ≤ w a) (h : ∀ a, f a ≤ g a) : expectation w f ≤ expectation w g :=
  sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hw a)

/-- On a probability vector, the expectation is the integral against `toMeasure`. -/
theorem expectation_eq_integral [MeasurableSpace α] [MeasurableSingletonClass α]
    (hw : IsProbVec w) (f : α → ℝ) : expectation w f = ∫ a, f a ∂toMeasure w hw := by
  rw [integral_fintype (.of_finite)]
  simp only [toMeasure_real_singleton hw, smul_eq_mul, expectation]

theorem covariance_self (w f : α → ℝ) : covariance w f f = variance w f := by
  simp only [covariance, variance, sq]

/-- Covariance is the mean of the product minus the product of the means. -/
theorem covariance_eq_sub (hw : ∑ a, w a = 1) (f g : α → ℝ) :
    covariance w f g = expectation w (fun a => f a * g a) - expectation w f * expectation w g := by
  have e (a : α) : centered w f a * centered w g a =
      f a * g a - expectation w g * f a - expectation w f * g a + expectation w f * expectation w g := by
    simp only [centered]; ring
  simp only [covariance, e, expectation_add, expectation_sub, expectation_const_mul, expectation_const_of_sum hw]
  ring

/-- Variance is the mean of the square minus the square of the mean. -/
theorem variance_eq_sub (hw : ∑ a, w a = 1) (f : α → ℝ) :
    variance w f = expectation w (fun a => f a ^ 2) - expectation w f ^ 2 := by
  rw [← covariance_self, covariance_eq_sub hw]
  simp only [sq]

end Vector

end WhichStep.Basic.Decision

end

section

/-! ## Expectations of bounded outcomes

Under a probability vector the expectation of an outcome with values in
`[lo, hi]` lies in `[lo, hi]` (`expectation_mem_Icc_of_mem_Icc`).
-/

namespace WhichStep.Basic.Decision

open Finset Probability

variable {α : Type*} [Fintype α] {w f : α → ℝ}

/-- The expectation of an outcome with values in `[lo, hi]` under a probability vector
lies in `[lo, hi]`. -/
theorem expectation_mem_Icc_of_mem_Icc (hw : IsProbVec w) {lo hi : ℝ}
    (hf : ∀ a, f a ∈ Set.Icc lo hi) : expectation w f ∈ Set.Icc lo hi := by
  constructor
  · calc lo = expectation w (fun _ => lo) := (expectation_const_of_sum hw.sum_eq_one lo).symm
      _ ≤ expectation w f := expectation_mono hw.nonneg fun a => (hf a).1
  · calc expectation w f ≤ expectation w (fun _ => hi) := expectation_mono hw.nonneg fun a => (hf a).2
      _ = hi := expectation_const_of_sum hw.sum_eq_one hi

end WhichStep.Basic.Decision

end

section

/-! ## Integrals of functions of a finitely valued map

For a finite measure `μ` and a map `X : Ω → A` into a finite type whose fibres `{x | X x = a}`
are measurable (`MeasurableFibres X`), every `f : A → ℝ` gives an integrable `f ∘ X`
(`integrable_comp_of_measurableFibres`) with

`∫ f (X x) ∂μ = ∑ a, μ{X = a} · f a`  (`integral_comp_eq_sum_fibres`).

No measurable structure on `A` is needed. A measurable `X` into a type with measurable
singletons has measurable fibres (`measurableFibres_of_measurable`).
-/

namespace WhichStep.Basic.Decision

open MeasureTheory
open Sampling (MeasurableFibres)

variable {Ω A : Type*} [MeasurableSpace Ω] [Fintype A] {μ : Measure Ω} [IsFiniteMeasure μ]
  {X : Ω → A}

private theorem comp_eq_sum_indicator (f : A → ℝ) :
    (fun x => f (X x)) = fun x => ∑ a, ({x | X x = a} : Set Ω).indicator (fun _ => f a) x := by
  classical
  funext x
  simp [Set.indicator_apply]

/-- A function of a map with measurable fibres into a finite type is integrable. -/
theorem integrable_comp_of_measurableFibres (hX : MeasurableFibres X) (f : A → ℝ) :
    Integrable (fun x => f (X x)) μ := by
  rw [comp_eq_sum_indicator f]
  exact integrable_finsetSum _ fun a _ => (integrable_const _).indicator (hX a)

/-- `∫ f (X x) ∂μ = ∑ a, μ{X = a} · f a` for a map with measurable fibres into a finite type. -/
theorem integral_comp_eq_sum_fibres (hX : MeasurableFibres X) (f : A → ℝ) :
    (∫ x, f (X x) ∂μ) = ∑ a, μ.real {x | X x = a} * f a := by
  rw [comp_eq_sum_indicator f,
    integral_finsetSum _ fun a _ => (integrable_const _).indicator (hX a)]
  exact Finset.sum_congr rfl fun a _ => integral_indicator_const (f a) (hX a)

end WhichStep.Basic.Decision

end

section

/-! ## Compactness of the set of probability vectors -/

namespace WhichStep.Basic.Decision

open Finset Probability

section ProbVecSet

variable {I : Type*} [Fintype I]

theorem isClosed_setOf_isProbVec : IsClosed {p : I → ℝ | IsProbVec p} := by
  have h₀ : IsClosed (⋂ i : I, {p : I → ℝ | 0 ≤ p i}) :=
    isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
  have h₁ : IsClosed {p : I → ℝ | ∑ i, p i = 1} :=
    isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  convert h₀.inter h₁ using 1
  ext p
  simp [IsProbVec]

/-- The probability vectors on a finite type form a compact set. -/
theorem isCompact_setOf_isProbVec : IsCompact {p : I → ℝ | IsProbVec p} :=
  isCompact_Icc.of_isClosed_subset isClosed_setOf_isProbVec fun _ h => ⟨h.nonneg, h.le_one⟩

theorem isProbVec_single [DecidableEq I] (i : I) : IsProbVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun b => ?_, by simp⟩
  by_cases h : b = i
  · subst h; simp
  · simp [h]

end ProbVecSet

end WhichStep.Basic.Decision

end

section

/-! ## Averages as expectations

The average `(∑ a, f a) / |α|` of a function on a finite set is its expectation under the uniform
vector `uniformVec α`.
-/

namespace WhichStep.Basic.Decision

open Finset Probability

variable {α : Type*} [Fintype α]

/-- The uniform expectation is the plain average. -/
theorem expectation_uniformVec (f : α → ℝ) :
    expectation (uniformVec α) f = (∑ a, f a) / (Fintype.card α : ℝ) := by
  simp only [expectation, uniformVec, ← mul_sum]
  ring

end WhichStep.Basic.Decision

end
