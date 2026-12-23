module

public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.Probability.Decision.Risk.Basic
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Tactic

/-! # Finite laws, couplings and tail bounds -/

@[expose] public section

section

/-! ## The binomial law -/

namespace WhichStep.Basic.Probability

open Finset Polynomial
open scoped fwdDiff

noncomputable section

/-- The binomial mass of `k` successes in `n` independent trials with success
probability `p`: the value at `p` of the Bernstein polynomial `C(n, k) Xᵏ (1 - X)ⁿ⁻ᵏ`. -/
def binomialMass (n k : ℕ) (p : ℝ) : ℝ := (bernsteinPolynomial ℝ n k).eval p

theorem binomialMass_eq (n k : ℕ) (p : ℝ) :
    binomialMass n k p = n.choose k * p ^ k * (1 - p) ^ (n - k) := by
  simp [binomialMass, bernsteinPolynomial]

theorem binomialMass_of_lt {n k : ℕ} (h : n < k) (p : ℝ) : binomialMass n k p = 0 := by
  simp [binomialMass_eq, Nat.choose_eq_zero_of_lt h]

theorem binomialMass_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (n k : ℕ) :
    0 ≤ binomialMass n k p := by
  rw [binomialMass_eq]
  have : 0 ≤ 1 - p := by linarith
  positivity

theorem binomialMass_half (n k : ℕ) : binomialMass n k (1 / 2) = n.choose k / 2 ^ n := by
  rcases le_or_gt k n with hk | hk
  · rw [binomialMass_eq, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, mul_assoc, ← pow_add,
      Nat.add_sub_cancel' hk, one_div, inv_pow, div_eq_mul_inv]
  · rw [binomialMass_of_lt hk, Nat.choose_eq_zero_of_lt hk]; simp

/-- The binomial masses sum to one at every real `p`. -/
theorem sum_binomialMass (n : ℕ) (p : ℝ) : ∑ k ∈ range (n + 1), binomialMass n k p = 1 := by
  simpa [binomialMass, Polynomial.eval_finsetSum] using
    congrArg (Polynomial.eval p) (bernsteinPolynomial.sum ℝ n)

/-- The sum of `k` times its binomial mass over the possible counts `k` is `n p`. This
identity of polynomials holds at every real `p`. -/
theorem sum_binomialMass_mul (n : ℕ) (p : ℝ) :
    ∑ k ∈ range (n + 1), binomialMass n k p * k = n * p := by
  have h := congrArg (Polynomial.eval p) (bernsteinPolynomial.sum_smul ℝ n)
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_smul, nsmul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_natCast, Polynomial.eval_X, smul_eq_mul] at h
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => by rw [binomialMass, mul_comm]

end

end WhichStep.Basic.Probability

end

section

/-! ## Collision mass -/

namespace WhichStep.Basic.Probability

open Finset

variable {α : Type*} [Fintype α]

/-- The collision mass `∑ a, p a * q a`: the probability that independent draws
from `p` and `q` coincide. -/
def collisionMass (p q : α → ℝ) : ℝ := ∑ a, p a * q a

theorem collisionMass_self (p : α → ℝ) : collisionMass p p = ∑ a, p a ^ 2 := by
  simp only [collisionMass, sq]

section Independent

variable [DecidableEq α]

omit [DecidableEq α] in
/-- The Gini–Simpson index of a probability vector, the probability that two
independent draws differ, is one minus its collision mass. -/
theorem sum_mul_one_sub_eq {p : α → ℝ} (hp : ∑ a, p a = 1) :
    ∑ a, p a * (1 - p a) = 1 - collisionMass p p := by
  simp only [collisionMass, mul_sub, mul_one, Finset.sum_sub_distrib, hp]

end Independent

end WhichStep.Basic.Probability

end

section

/-! ## Real conditional masses

The real mass of an event under `ProbabilityTheory.cond μ F` is the joint mass
divided by the mass of the conditioning event, with the zero convention of
`cond` on a null event.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory

/-- Real conditional mass is the joint event mass divided by the evidence mass.
On a null event this identity uses the zero convention of `cond`. -/
theorem measureReal_cond_eq_div {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {F : Set Ω}
    (hF : MeasurableSet F) (C : Set Ω) :
    (cond μ F).real C = μ.real (F ∩ C) / μ.real F := by
  rw [measureReal_def, cond_apply hF, ENNReal.toReal_mul, ENNReal.toReal_inv]
  exact (div_eq_inv_mul _ _).symm

end WhichStep.Basic.Probability

end

section

/-! ## Mean absolute value of a centered normal variable -/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

/-- The mean of `|g|` for a normal variable `g` with mean zero and variance `v` is
`√(2 / π) * √v`. -/
theorem integral_abs_gaussianReal_zero (v : ℝ≥0) :
    ∫ x, |x| ∂gaussianReal 0 v = √(2 / π) * √(v : ℝ) := by
  by_cases hv : v = 0
  · simp [hv]
  have pos : (0 : ℝ) < v := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hv)
  have key := integral_comp_abs
    (f := fun x => (√(2 * π * v))⁻¹ * (x ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * x ^ (2 : ℝ))))
  rw [integral_const_mul (√(2 * π * v))⁻¹ fun x : ℝ =>
      x ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * x ^ (2 : ℝ)),
    integral_rpow_mul_exp_neg_mul_rpow two_pos (by norm_num) (by positivity)] at key
  rw [integral_gaussianReal_eq_integral_smul hv]
  calc ∫ x, gaussianPDFReal 0 v x • |x|
      = ∫ x : ℝ, (√(2 * π * v))⁻¹ *
          (|x| ^ (1 : ℝ) * rexp (-(2 * v : ℝ)⁻¹ * |x| ^ (2 : ℝ))) := by
        congr 1
        funext x
        rw [gaussianPDFReal, sub_zero, smul_eq_mul, rpow_one, rpow_two, sq_abs]
        ring_nf
    _ = √(2 / π) * √(v : ℝ) := by
        rw [key, show -((1 : ℝ) + 1) / 2 = -1 by norm_num, show ((1 : ℝ) + 1) / 2 = 1 by norm_num,
          Gamma_one, rpow_neg_one, inv_inv, ← sqrt_mul (by positivity)]
        have split : √(2 * π * v) * √(2 / π * v) = 2 * v := by
          rw [← sqrt_mul (by positivity), show 2 * π * v * (2 / π * v) = (2 * v : ℝ) ^ 2 by
            field_simp, sqrt_sq (by positivity)]
        have ne : √(2 * π * v) ≠ 0 := (sqrt_pos.2 (by positivity)).ne'
        rw [← mul_right_inj' ne, split]
        field_simp

end WhichStep.Basic.Probability

end

section

/-! ## Hoeffding's inequality for independent bounded coordinates

For independent real variables `X i` with `X i ∈ [a i, b i]` almost surely,
indexed by a finite set `s`, and `t ≥ 0`,

`P(t ≤ ∑ i ∈ s, (X i - E X i)) ≤ exp(-2 t² / ∑ i ∈ s, (b i - a i)²)`

All statements are about exact real arithmetic and exact independence.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory Finset Real

noncomputable section

section Measure

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : ι → Ω → ℝ} {a b : ι → ℝ} {s : Finset ι} {t : ℝ}

/-- **Hoeffding's inequality**, upper tail: independent variables with values
almost surely in `[a i, b i]` have a centered sum at least `t` with probability
at most `exp(-2 t² / ∑ (b i - a i)²)`. -/
theorem measureReal_sum_sub_integral_ge_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)} ≤
      exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  let Y : ι → Ω → ℝ := fun i ω => X i ω - ∫ x, X i x ∂μ
  have indY : iIndepFun Y μ :=
    ind.comp (fun i z => z - ∫ x, X i x ∂μ) (fun _ => measurable_id.sub_const _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun (s := s)
    (c := fun i => (‖b i - a i‖₊ / 2) ^ 2) indY
    (fun i hi => hasSubgaussianMGF_of_mem_Icc (meas i) (range i hi)) ht
  refine h.trans_eq (congrArg exp ?_)
  have coe (i : ι) : (((‖b i - a i‖₊ / 2) ^ 2 : NNReal) : ℝ) = (b i - a i) ^ 2 / 4 := by
    simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnNorm, Real.norm_eq_abs, NNReal.coe_ofNat,
      div_pow, sq_abs]
    norm_num
  rw [NNReal.coe_sum]
  simp only [coe, ← Finset.sum_div]
  rw [show 2 * ((∑ i ∈ s, (b i - a i) ^ 2) / 4) = (∑ i ∈ s, (b i - a i) ^ 2) / 2 by ring,
    div_div_eq_mul_div]
  ring

/-- Hoeffding's inequality, lower tail. -/
theorem measureReal_sum_sub_integral_le_neg_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) ≤ -t} ≤
      exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have indN : iIndepFun (fun i ω => -X i ω) μ := ind.comp (fun _ z => -z) (fun _ => measurable_neg)
  have rangeN (i : ι) (hi : i ∈ s) : ∀ᵐ ω ∂μ, -X i ω ∈ Set.Icc (-b i) (-a i) := by
    filter_upwards [range i hi] with ω hω using ⟨neg_le_neg hω.2, neg_le_neg hω.1⟩
  have h := measureReal_sum_sub_integral_ge_le indN (fun i => (meas i).neg) rangeN ht
  have same : ∑ i ∈ s, (-a i - -b i) ^ 2 = ∑ i ∈ s, (b i - a i) ^ 2 :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [same] at h
  refine (le_of_eq (congrArg μ.real ?_)).trans h
  ext ω
  simp only [Set.mem_ofPred_eq, integral_neg]
  constructor <;> intro hω
  · have : ∑ i ∈ s, (-X i ω - -∫ x, X i x ∂μ) = -∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this]; linarith
  · have : ∑ i ∈ s, (-X i ω - -∫ x, X i x ∂μ) = -∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) := by
      rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this] at hω; linarith

/-- Hoeffding's inequality, two-sided. -/
theorem measureReal_abs_sum_sub_integral_ge_le (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) (range : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i))
    (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * exp (-2 * t ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  have cover : {ω | t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ⊆
      {ω | t ≤ ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)} ∪
        {ω | ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) ≤ -t} := by
    intro ω hω
    have hω' : t ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)| := hω
    rcases le_abs'.mp hω' with h | h
    · exact Or.inr h
    · exact Or.inl h
  refine (measureReal_mono cover).trans ((measureReal_union_le _ _).trans ?_)
  rw [two_mul]
  exact add_le_add (measureReal_sum_sub_integral_ge_le ind meas range ht)
    (measureReal_sum_sub_integral_le_neg_le ind meas range ht)

/-- The exponent `-2 (n t)² / (n w)` of a sum of `n` coordinates with common
squared range `w` is the mean exponent `-2 n t² / w`; both sides read `0` when
`n = 0` or `w = 0`. -/
private theorem mean_exponent (n t w : ℝ) (hn : n ≠ 0) :
    -2 * (n * t) ^ 2 / (n * w) = -2 * n * t ^ 2 / w := by
  rw [show -2 * (n * t) ^ 2 = n * (-2 * n * t ^ 2) by ring, mul_div_mul_left _ _ hn]

/-- Two-sided Hoeffding for the mean of the coordinates of a finite family with
a common range: `P(t ≤ |mean X - mean E X|) ≤ 2 exp(-2 n t² / (b - a)²)`, where
`n` is the number of coordinates. -/
theorem measureReal_abs_mean_sub_ge_le [Fintype ι] (ind : iIndepFun X μ)
    (meas : ∀ i, AEMeasurable (X i) μ) {lo hi : ℝ}
    (range : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc lo hi) (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |(∑ i, X i ω) / Fintype.card ι - (∑ i, ∫ x, X i x ∂μ) / Fintype.card ι|} ≤
      2 * exp (-2 * Fintype.card ι * t ^ 2 / (hi - lo) ^ 2) := by
  set n := (Fintype.card ι : ℝ)
  rcases eq_or_ne n 0 with hn | hn
  · calc _ ≤ 1 := measureReal_le_one
      _ ≤ 2 * exp (-2 * n * t ^ 2 / (hi - lo) ^ 2) := by
        rw [hn]; norm_num
  have npos : 0 < n := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hn)
  have h := measureReal_abs_sum_sub_integral_ge_le (s := univ) (a := fun _ => lo)
    (b := fun _ => hi) ind meas (fun i _ => range i) (mul_nonneg npos.le ht)
  simp only [sum_const, card_univ, nsmul_eq_mul] at h
  rw [mean_exponent _ _ _ hn] at h
  refine (le_of_eq (congrArg μ.real ?_)).trans h
  ext ω
  simp only [Set.mem_ofPred_eq, Finset.sum_sub_distrib]
  rw [← sub_div, abs_div, abs_of_pos npos, le_div_iff₀ npos, mul_comm]

end Measure

end

end WhichStep.Basic.Probability

end

section

/-! ## Conditioning a product measure on a rectangle

For finite measures `μ i` on the coordinates of a finite product, conditioning the product
measure on a measurable rectangle `∏ i, s i` gives the product of the coordinatewise
conditioned measures (`cond_pi_univ_pi`). In particular the coordinates stay independent
after conditioning on a rectangle. A null coordinate event makes both sides zero.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory Set

/-- The normalized restriction of a product of finite measures to a measurable rectangle is
the product of the normalized one-coordinate restrictions. -/
theorem cond_pi_univ_pi {ι : Type*} [Fintype ι] {U : ι → Type*} [∀ i, MeasurableSpace (U i)]
    (μ : (i : ι) → Measure (U i)) [∀ i, IsFiniteMeasure (μ i)] (s : (i : ι) → Set (U i))
    (hs : ∀ i, MeasurableSet (s i)) :
    cond (Measure.pi μ) (univ.pi s) = Measure.pi (fun i => cond (μ i) (s i)) := by
  symm
  apply Measure.pi_eq
  intro t ht
  rw [cond_apply (MeasurableSet.univ_pi hs), ← Set.pi_inter_distrib, Measure.pi_pi,
    Measure.pi_pi, ENNReal.prod_inv_distrib]
  · rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (cond_apply (hs i) _ _).symm
  · exact fun _ _ j _ _ => .inr (measure_ne_top _ _)

end WhichStep.Basic.Probability

end

section

/-! ## Tables supported on a relation

A table `M : A → B → R` is supported on a relation `R : A → B → Prop` when every
entry off the relation vanishes: `∀ a b, ¬ R a b → M a b = 0`. This is the
admissibility condition of a relation-constrained edit (a release row may only
move mass along permitted edges) and the support condition of a coupling
concentrated on a relation, as in Strassen's theorem.
-/

namespace WhichStep.Basic.Probability

variable {A B R : Type*} [Zero R]

/-- Every entry of the table `M` off the relation `Rel` is zero. -/
def IsSupportedOnRel (Rel : A → B → Prop) (M : A → B → R) : Prop :=
  ∀ a b, ¬ Rel a b → M a b = 0

end WhichStep.Basic.Probability

end

section

/-! ## Tables whose rows sum to one

`IsRowNormalized K` says that every row of the table `K` sums to one. The entries may have any sign.
-/

namespace WhichStep.Basic.Probability

open Finset

variable {β R : Type*} {α : β → Type*} [∀ b, Fintype (α b)] [AddCommMonoid R] [One R]

/-- Every row `K b` of the table `K : (b : β) → α b → R` sums to one. -/
def IsRowNormalized (K : (b : β) → α b → R) : Prop := ∀ b, ∑ a, K b a = 1

/-- The row-sum projection. -/
theorem IsRowNormalized.sum_eq_one {K : (b : β) → α b → R} (h : IsRowNormalized K) (b : β) :
    ∑ a, K b a = 1 :=
  h b

end WhichStep.Basic.Probability

end

section

/-! ## Uniform probability mass functions -/

namespace WhichStep.Basic.Probability

open MeasureTheory
open scoped ENNReal Finset

variable {α : Type*}

section OfFinset

variable {s : Finset α} (hs : s.Nonempty)

/-- The uniform `PMF` on a nonempty finset: mass `1 / |s|` on each point of `s`. -/
noncomputable def uniformPMFOfFinset (s : Finset α) (hs : s.Nonempty) : PMF α := by
  classical
  refine PMF.ofFinset (fun a => if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0) s ?_ ?_
  · simp only [Finset.sum_ite_mem, Finset.inter_self, Finset.sum_const, nsmul_eq_mul]
    have : (s.card : ℝ≥0∞) ≠ 0 := by
      simpa only [Ne, Nat.cast_eq_zero, Finset.card_eq_zero] using
        Finset.nonempty_iff_ne_empty.1 hs
    exact ENNReal.mul_inv_cancel this <| ENNReal.natCast_ne_top s.card
  · exact fun x hx => by simp only [hx, ite_false]

open scoped Classical in
@[simp]
theorem uniformPMFOfFinset_apply (a : α) :
    uniformPMFOfFinset s hs a = if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0 := by
  unfold uniformPMFOfFinset
  simp only [PMF.ofFinset_apply]

open scoped Classical in
theorem toOuterMeasure_uniformPMFOfFinset_apply (t : Set α) :
    (uniformPMFOfFinset s hs).toOuterMeasure t = #{x ∈ s | x ∈ t} / #s := by
  classical
  calc
    (uniformPMFOfFinset s hs).toOuterMeasure t
        = ∑' x, if x ∈ t then uniformPMFOfFinset s hs x else 0 :=
      PMF.toOuterMeasure_apply (uniformPMFOfFinset s hs) t
    _ = ∑' x, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_congr fun x => by simp_rw [uniformPMFOfFinset_apply, ← ite_and, and_comm]
    _ = ∑ x ∈ s with x ∈ t, if x ∈ s ∧ x ∈ t then (#s : ℝ≥0∞)⁻¹ else 0 :=
      tsum_eq_sum fun _ hx => ite_eq_right fun h => hx (Finset.mem_filter.2 h)
    _ = ∑ x ∈ s with x ∈ t, (#s : ℝ≥0∞)⁻¹ :=
      Finset.sum_congr rfl fun x hx => by
        have : x ∈ s ∧ x ∈ t := by simpa using hx
        simp only [this, and_self_iff, ite_true]
    _ = #{x ∈ s | x ∈ t} / #s := by
      simp only [div_eq_mul_inv, Finset.sum_const, nsmul_eq_mul]

end OfFinset

section OfFintype

variable (α) [Fintype α] [Nonempty α]

/-- The uniform `PMF` on a nonempty finite type: mass `1 / |α|` at every point. -/
noncomputable def uniformPMF : PMF α :=
  uniformPMFOfFinset Finset.univ Finset.univ_nonempty

variable {α}

@[simp]
theorem uniformPMF_apply (a : α) : uniformPMF α a = (Fintype.card α : ℝ≥0∞)⁻¹ := by
  simp [uniformPMF, Finset.mem_univ, uniformPMFOfFinset_apply]

theorem toOuterMeasure_uniformPMF_apply (s : Set α) [Fintype s] :
    (uniformPMF α).toOuterMeasure s = Fintype.card s / Fintype.card α := by
  classical
  rw [uniformPMF, toOuterMeasure_uniformPMFOfFinset_apply, Fintype.card_subtype,
    Finset.card_univ]

theorem toMeasure_uniformPMF_apply [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
    [Fintype s] :
    (uniformPMF α).toMeasure s = Fintype.card s / Fintype.card α := by
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hs, toOuterMeasure_uniformPMF_apply]

end OfFintype

end WhichStep.Basic.Probability

end

section

/-! ## Probability vectors, row-stochastic tables and full support

* `IsProbVec p`: a vector on a finite type has nonnegative entries that sum to one.
* `IsRowStochastic K`: every row `K b` of a table `K : β → α → ℝ` is a probability vector.
* `IsFullSupport p`: every entry of `p` is strictly positive.
-/

namespace WhichStep.Basic.Probability

open Finset

variable {α β : Type*}

section ProbVec

variable [Fintype α]

section Coefficients

variable {R : Type*} [AddCommMonoid R] [One R] [LE R]

/-- `p` is a probability vector: its entries are nonnegative and sum to one.
This is membership in the standard simplex of `α → R`. -/
def IsProbVec (p : α → R) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

namespace IsProbVec

variable {p : α → R}

theorem mk (nonneg : ∀ a, 0 ≤ p a) (sum_eq_one : ∑ a, p a = 1) : IsProbVec p :=
  ⟨nonneg, sum_eq_one⟩

theorem nonneg (h : IsProbVec p) (a : α) : 0 ≤ p a := h.1 a

theorem sum_eq_one (h : IsProbVec p) : ∑ a, p a = 1 := h.2

/-- Relabelling the entries along a bijection keeps a probability vector. -/
theorem comp_equiv [Fintype β] (h : IsProbVec p) (e : β ≃ α) : IsProbVec (p ∘ e) :=
  ⟨fun b => h.nonneg (e b), by rw [← h.sum_eq_one]; exact Fintype.sum_equiv e _ _ fun _ => rfl⟩

end IsProbVec

end Coefficients

namespace IsProbVec

variable {p q : α → ℝ}

/-- Each entry of a probability vector is at most one. -/
theorem le_one (h : IsProbVec p) (a : α) : p a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.single_le_sum (fun b _ => h.nonneg b) (Finset.mem_univ a)

/-- The mass of any finite set of entries is at most one. -/
theorem sum_le_one (h : IsProbVec p) (s : Finset α) : ∑ a ∈ s, p a ≤ 1 := by
  rw [← h.sum_eq_one]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun a _ _ => h.nonneg a

theorem exists_pos (h : IsProbVec p) : ∃ a, 0 < p a := by
  by_contra! hle
  have : ∑ a, p a ≤ 0 := Finset.sum_nonpos fun a _ => hle a
  linarith [h.sum_eq_one]

theorem nonempty (h : IsProbVec p) : Nonempty α :=
  let ⟨a, _⟩ := h.exists_pos; ⟨a⟩

/-- Probability vectors are closed under convex combinations. -/
theorem mix (hp : IsProbVec p) (hq : IsProbVec q) {t : ℝ} (t0 : 0 ≤ t) (t1 : t ≤ 1) :
    IsProbVec (fun a => t * p a + (1 - t) * q a) :=
  ⟨fun a => add_nonneg (mul_nonneg t0 (hp.nonneg a)) (mul_nonneg (by linarith) (hq.nonneg a)), by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hp.sum_eq_one,
      hq.sum_eq_one]; ring⟩

end IsProbVec

/-- The point mass at `a`. -/
theorem isProbVec_dirac [DecidableEq α] (a : α) :
    IsProbVec (fun b => if b = a then (1 : ℝ) else 0) :=
  ⟨fun b => by dsimp only; split <;> norm_num, by simp⟩

/-- The uniform vector on a nonempty finite type. -/
theorem isProbVec_uniform [Nonempty α] : IsProbVec (fun _ : α => 1 / (Fintype.card α : ℝ)) :=
  ⟨fun _ => by positivity, by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp⟩

end ProbVec

/-! ### Row-stochastic tables -/

section RowStochastic

variable [Fintype α]

/-- Every row `K b` of the table `K : β → α → ℝ` is a probability vector:
a Markov kernel from `β` to the finite type `α`, written as a real table. -/
def IsRowStochastic (K : β → α → ℝ) : Prop := ∀ b, IsProbVec (K b)

namespace IsRowStochastic

variable {K : β → α → ℝ}

theorem mk (nonneg : ∀ b a, 0 ≤ K b a) (sum_eq_one : ∀ b, ∑ a, K b a = 1) : IsRowStochastic K :=
  fun b => ⟨nonneg b, sum_eq_one b⟩

theorem row (h : IsRowStochastic K) (b : β) : IsProbVec (K b) := h b

theorem nonneg (h : IsRowStochastic K) (b : β) (a : α) : 0 ≤ K b a := (h b).nonneg a

theorem sum_eq_one (h : IsRowStochastic K) (b : β) : ∑ a, K b a = 1 := (h b).sum_eq_one

/-- Averaging the rows against a probability vector gives a probability vector. -/
theorem mix [Fintype β] (h : IsRowStochastic K) {q : β → ℝ} (hq : IsProbVec q) :
    IsProbVec (fun a => ∑ b, q b * K b a) := by
  refine ⟨fun a => Finset.sum_nonneg fun b _ => mul_nonneg (hq.nonneg b) (h.nonneg b a), ?_⟩
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h.sum_eq_one, hq.sum_eq_one]

end IsRowStochastic

end RowStochastic

/-! ### Full support -/

/-- Every entry of `p` is strictly positive. For a probability vector this says
that every point of the finite type has positive probability. -/
def IsFullSupport (p : α → ℝ) : Prop := ∀ a, 0 < p a

theorem IsFullSupport.pos {p : α → ℝ} (h : IsFullSupport p) (a : α) : 0 < p a := h a

end WhichStep.Basic.Probability

end

section

/-! ## The Bernoulli law on `Bool`

`bernoulliVec p : Bool → ℝ` puts mass `p` on `true` and `1 - p` on `false`. For `0 ≤ p ≤ 1` it is a
probability vector.
-/

namespace WhichStep.Basic.Probability

noncomputable section

/-- The Bernoulli law with success probability `p`, as a vector on `Bool`. -/
def bernoulliVec (p : ℝ) : Bool → ℝ := fun b => if b then p else 1 - p

theorem bernoulliVec_apply_true (p : ℝ) : bernoulliVec p true = p := rfl

theorem bernoulliVec_apply_false (p : ℝ) : bernoulliVec p false = 1 - p := rfl

theorem isProbVec_bernoulliVec {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    IsProbVec (bernoulliVec p) :=
  ⟨fun b => by cases b <;> simp [bernoulliVec, h0, h1], by simp [bernoulliVec]⟩

end

end WhichStep.Basic.Probability

end

section

/-! ## A common lower bound is preserved under averaging -/

noncomputable section

namespace WhichStep.Basic.Probability

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A common cell floor is preserved under averaging. -/
theorem IsProbVec.le_average {p f : X → ℝ} (hp : IsProbVec p) {c : ℝ}
    (h : ∀ i, c ≤ f i) : c ≤ ∑ i, p i * f i := by
  calc
    _ = ∑ i, p i * c := by rw [← sum_mul, hp.sum_eq_one, one_mul]
    _ ≤ _ := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hp.nonneg i)

end WhichStep.Basic.Probability

end

end

section

/-! ## Output law and joint table of a finite kernel

For an input law `p : X → ℝ` and a table `K : X → Y → ℝ`:

* `mixRows p K y = ∑ x, p x * K x y` is the output law, the average of the
  rows of `K` against `p`;
* `jointMass p K x y = p x * K x y` is the joint table of the input and the
  output.
-/

namespace WhichStep.Basic.Probability

open Finset

noncomputable section

variable {X Y Z : Type*}

/-- The output law of the table `K` on the input law `p`: the rows of `K`
averaged against `p`. -/
def mixRows [Fintype X] (p : X → ℝ) (K : X → Y → ℝ) (y : Y) : ℝ := ∑ x, p x * K x y

/-- The joint table of an input law `p` and the table `K`: mass `p x * K x y`
at the input `x` and output `y`. -/
def jointMass (p : X → ℝ) (K : X → Y → ℝ) (x : X) (y : Y) : ℝ := p x * K x y

section Basic

variable [Fintype X]

/-- A row-stochastic table maps probability vectors to probability vectors. -/
theorem isProbVec_mixRows [Fintype Y] {p : X → ℝ} {K : X → Y → ℝ} (hK : IsRowStochastic K)
    (hp : IsProbVec p) : IsProbVec (mixRows p K) :=
  hK.mix hp

end Basic

end

end WhichStep.Basic.Probability

end

section

/-! ## The self-collision mass against the support size -/

namespace WhichStep.Basic.Probability

open Finset

variable {α : Type*} [Fintype α] {p : α → ℝ}

private theorem sum_support_eq (hp : IsProbVec p) (f : ℝ → ℝ) (zero : f 0 = 0) :
    ∑ a ∈ univ.filter (fun a => 0 < p a), f (p a) = ∑ a, f (p a) :=
  sum_subset (filter_subset _ _) fun a _ h => by
    have z : p a = 0 := le_antisymm (not_lt.mp fun pos => h (mem_filter.mpr ⟨mem_univ a, pos⟩))
      (hp.nonneg a)
    rw [z, zero]

private theorem card_support_pos (hp : IsProbVec p) :
    (0 : ℝ) < (univ.filter fun a => 0 < p a).card := by
  rw [Nat.cast_pos, card_pos]
  by_contra empty
  have total := sum_support_eq hp id rfl
  rw [not_nonempty_iff_eq_empty.mp empty, sum_empty] at total
  exact zero_ne_one (total.trans hp.sum_eq_one)

/-- The excess of the self-collision mass over `1 / s` is a sum of squares: with `s` atoms of
positive mass, `s * ∑ a, p a ^ 2 - 1 = s * ∑ a, (p a - 1 / s) ^ 2` over the support. -/
theorem card_support_mul_collisionMass_self_sub_one (hp : IsProbVec p) :
    ((univ.filter fun a => 0 < p a).card : ℝ) * collisionMass p p - 1 =
      (univ.filter fun a => 0 < p a).card *
        ∑ a ∈ univ.filter (fun a => 0 < p a),
          (p a - 1 / ((univ.filter fun a => 0 < p a).card : ℝ)) ^ 2 := by
  have pos := card_support_pos hp
  have linear : ∑ a ∈ univ.filter (fun a => 0 < p a), p a = 1 :=
    (sum_support_eq hp id rfl).trans hp.sum_eq_one
  have square : ∑ a ∈ univ.filter (fun a => 0 < p a), p a ^ 2 = collisionMass p p :=
    (sum_support_eq hp (· ^ 2) (by norm_num)).trans (collisionMass_self p).symm
  set S := univ.filter fun a => 0 < p a
  have expand : ∑ a ∈ S, (p a - 1 / (S.card : ℝ)) ^ 2 =
      ∑ a ∈ S, p a ^ 2 - 2 / (S.card : ℝ) * ∑ a ∈ S, p a + 1 / (S.card : ℝ) := by
    have term (a : α) : (p a - 1 / (S.card : ℝ)) ^ 2 =
        p a ^ 2 - 2 / (S.card : ℝ) * p a + (1 / (S.card : ℝ)) ^ 2 := by ring
    simp only [term, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    field_simp
  rw [expand, linear, square]
  field_simp
  ring

/-- With `s` atoms of positive mass, `1 ≤ s * ∑ a, p a ^ 2`. -/
theorem one_le_card_support_mul_collisionMass_self (hp : IsProbVec p) :
    1 ≤ ((univ.filter fun a => 0 < p a).card : ℝ) * collisionMass p p := by
  have excess := card_support_mul_collisionMass_self_sub_one hp
  have : 0 ≤ ((univ.filter fun a => 0 < p a).card : ℝ) *
      ∑ a ∈ univ.filter (fun a => 0 < p a),
        (p a - 1 / ((univ.filter fun a => 0 < p a).card : ℝ)) ^ 2 :=
    mul_nonneg (card_support_pos hp).le (sum_nonneg fun a _ => sq_nonneg _)
  linarith

/-- The Gini–Simpson index of a law with `s` atoms of positive mass is at most `(s - 1) / s`. -/
theorem card_support_mul_one_sub_collisionMass_self_le (hp : IsProbVec p) :
    ((univ.filter fun a => 0 < p a).card : ℝ) * (1 - collisionMass p p) ≤
      (univ.filter fun a => 0 < p a).card - 1 := by
  linarith [one_le_card_support_mul_collisionMass_self hp]

end WhichStep.Basic.Probability

end

section

/-! ## Finite couplings, total variation and pushforward of masses

The shared base for coupling arguments on finite types. Laws are real vectors
`X → ℝ`; nothing here requires them to sum to one, so the same statements apply
inside a block of mass smaller than one.

* `IsCoupling p q J`: `J` is a nonnegative table on `X × Y` whose row sums are
  `p` and whose column sums are `q`.
* `totalVariation p q`: half the ℓ¹ distance `(∑ y, |p y - q y|) / 2`.
* `disagreement J`: the mass of `J` off the diagonal.
* `pushMass f p`: the image of the masses `p` under a map `f`,
  `pushMass f p a = ∑ x with f x = a, p x`.
* `eventMass p s`: the mass `∑ x ∈ s, p x` of an event.

Bridges to `PMF` and `Measure` are in `WhichStep.Basic.Probability`.
-/

namespace WhichStep.Basic.Probability

open Finset

section Coupling

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- A coupling of finite masses `p` on `X` and `q` on `Y`: a nonnegative table
`J` on `X × Y` with row sums `p` and column sums `q`. The masses need not be
normalised, so `p` and `q` only have to have the same total. -/
structure IsCoupling (p : X → ℝ) (q : Y → ℝ) (J : X → Y → ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ J x y
  row : ∀ x, ∑ y, J x y = p x
  col : ∀ y, ∑ x, J x y = q y

namespace IsCoupling

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Swapping the two coordinates of a coupling of `p` and `q` gives a coupling of `q` and `p`. -/
theorem transpose (hJ : IsCoupling p q J) : IsCoupling q p (fun y x => J x y) :=
  ⟨fun y x => hJ.nonneg x y, hJ.col, hJ.row⟩

/-- The two marginals of a coupling have the same total mass. -/
theorem sum_eq (hJ : IsCoupling p q J) : ∑ x, p x = ∑ y, q y := by
  simp only [← hJ.row, ← hJ.col]
  exact Finset.sum_comm

/-- The total mass of a coupling is the total mass of its first marginal. -/
theorem total (hJ : IsCoupling p q J) : ∑ x, ∑ y, J x y = ∑ x, p x := by
  simp only [hJ.row]

theorem left_nonneg (hJ : IsCoupling p q J) (x : X) : 0 ≤ p x := by
  rw [← hJ.row x]; exact Finset.sum_nonneg fun y _ => hJ.nonneg x y

theorem right_nonneg (hJ : IsCoupling p q J) (y : Y) : 0 ≤ q y := by
  rw [← hJ.col y]; exact Finset.sum_nonneg fun x _ => hJ.nonneg x y

/-- Every cell is at most the mass of its row. -/
theorem le_left (hJ : IsCoupling p q J) (x : X) (y : Y) : J x y ≤ p x := by
  rw [← hJ.row x]
  exact Finset.single_le_sum (fun j _ => hJ.nonneg x j) (Finset.mem_univ y)

/-- Every cell is at most the mass of its column. -/
theorem le_right (hJ : IsCoupling p q J) (x : X) (y : Y) : J x y ≤ q y := by
  rw [← hJ.col y]
  exact Finset.single_le_sum (fun i _ => hJ.nonneg i y) (Finset.mem_univ x)

end IsCoupling

/-- The independent coupling of two nonnegative masses with total one. -/
theorem isCoupling_mul {p : X → ℝ} {q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    IsCoupling p q (fun x y => p x * q y) := by
  obtain ⟨hp, hp1⟩ := hp
  obtain ⟨hq, hq1⟩ := hq
  exact ⟨fun x y => mul_nonneg (hp x) (hq y), fun x => by rw [← Finset.mul_sum, hq1, mul_one],
    fun y => by rw [← Finset.sum_mul, hp1, one_mul]⟩

end Coupling

section TotalVariation

variable {Y : Type*} [Fintype Y]

/-- Total variation between finite masses: half the ℓ¹ distance,
`(∑ y, |p y - q y|) / 2`. -/
noncomputable def totalVariation (p q : Y → ℝ) : ℝ := (∑ y, |p y - q y|) / 2

theorem totalVariation_comm (p q : Y → ℝ) : totalVariation p q = totalVariation q p := by
  simp only [totalVariation, abs_sub_comm]

theorem totalVariation_nonneg (p q : Y → ℝ) : 0 ≤ totalVariation p q :=
  div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) zero_le_two

@[simp] theorem totalVariation_self (p : Y → ℝ) : totalVariation p p = 0 := by
  simp [totalVariation]

/-- When the two masses have the same total, total variation is that total
minus the common mass `∑ min (p i) (q i)`. -/
theorem totalVariation_eq {p q : Y → ℝ} (mass : ∑ i, p i = ∑ i, q i) :
    totalVariation p q = (∑ i, p i) - ∑ i, min (p i) (q i) := by
  have eq (i : Y) : |p i - q i| = p i + q i - 2 * min (p i) (q i) := by
    by_cases h : p i ≤ q i
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [min_eq_right (le_of_not_ge h), abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]; ring
  simp only [totalVariation, eq, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    ← mass]
  ring

variable [DecidableEq Y]

/-- Total mass off the diagonal of a joint table. -/
def disagreement (J : Y → Y → ℝ) : ℝ := ∑ i, ∑ j, if i = j then 0 else J i j

/-- The off-diagonal mass of a coupling is the total mass minus the diagonal. -/
theorem disagreement_eq {p q : Y → ℝ} {J : Y → Y → ℝ} (hJ : IsCoupling p q J) :
    disagreement J = (∑ i, p i) - ∑ i, J i i := by
  rw [disagreement, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have split (j : Y) : (if i = j then 0 else J i j) = J i j - (if i = j then J i j else 0) := by
    by_cases h : i = j <;> simp [h]
  simp [split, Finset.sum_sub_distrib, hJ.row]

end TotalVariation

section Push

variable {X A B : Type*} [Fintype X]

/-- The image of finite masses `p` on `X` under `f : X → A`:
`pushMass f p a = ∑ x with f x = a, p x`. -/
def pushMass [DecidableEq A] (f : X → A) (p : X → ℝ) (a : A) : ℝ :=
  ∑ i, if f i = a then p i else 0

theorem pushMass_sum [Fintype A] [DecidableEq A] (f : X → A) (p : X → ℝ) :
    ∑ a, pushMass f p a = ∑ i, p i := by
  unfold pushMass
  rw [Finset.sum_comm]; simp

theorem pushMass_nonneg [DecidableEq A] (f : X → A) {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (a : A) :
    0 ≤ pushMass f p a :=
  Finset.sum_nonneg fun i _ => by split <;> simp [hp]

/-- The finite change-of-variables identity for a map. -/
theorem pushMass_integral [Fintype A] [DecidableEq A] (f : X → A) (p : X → ℝ) (w : A → ℝ) :
    ∑ a, pushMass f p a * w a = ∑ x, p x * w (f x) := by
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

theorem pushMass_id [DecidableEq X] (q : X → ℝ) : pushMass id q = q := by
  funext y
  simp [pushMass]

/-- Pushing forward along `f` and then `g` is pushing forward along `g ∘ f`. -/
theorem pushMass_comp [Fintype A] [DecidableEq A] [DecidableEq B] (f : X → A) (g : A → B)
    (p : X → ℝ) : pushMass g (pushMass f p) = pushMass (g ∘ f) p := by
  funext b
  have h := pushMass_integral f p (fun a => if g a = b then (1 : ℝ) else 0)
  simpa [pushMass, mul_ite] using h

end Push

section Event

variable {X : Type*} [Fintype X]

/-- The mass `∑ x ∈ s, p x` of an event `s` under finite masses `p`. -/
noncomputable def eventMass (p : X → ℝ) (s : Set X) : ℝ := by
  classical exact ∑ x, if x ∈ s then p x else 0

/-- `eventMass` with any decidability instance for membership. -/
theorem eventMass_def (p : X → ℝ) (s : Set X) [DecidablePred (· ∈ s)] :
    eventMass p s = ∑ x, if x ∈ s then p x else 0 := by
  unfold eventMass
  congr 1; funext x; congr 1

theorem eventMass_eq_sum_filter (p : X → ℝ) (s : Set X) [DecidablePred (· ∈ s)] :
    eventMass p s = ∑ x ∈ Finset.univ.filter (· ∈ s), p x := by
  rw [eventMass_def, Finset.sum_filter]

theorem eventMass_nonneg {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Set X) : 0 ≤ eventMass p s := by
  classical
  rw [eventMass_def]
  exact Finset.sum_nonneg fun x _ => by split <;> simp [hp]

@[simp] theorem eventMass_univ (p : X → ℝ) : eventMass p Set.univ = ∑ x, p x := by
  classical
  simp [eventMass_def]

@[simp] theorem eventMass_empty (p : X → ℝ) : eventMass p ∅ = 0 := by
  classical
  simp [eventMass_def]

theorem eventMass_mono {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) {s t : Set X} (st : s ⊆ t) :
    eventMass p s ≤ eventMass p t := by
  classical
  rw [eventMass_def, eventMass_def]
  exact Finset.sum_le_sum fun x _ => by
    by_cases hs : x ∈ s
    · simp [hs, st hs]
    · by_cases ht : x ∈ t <;> simp [hs, ht, hp]

/-- The mass of an event plus the mass of its complement is the total mass. -/
theorem eventMass_add_compl (p : X → ℝ) (s : Set X) :
    eventMass p s + eventMass p sᶜ = ∑ x, p x := by
  classical
  rw [eventMass_def, eventMass_def, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by by_cases h : x ∈ s <;> simp [h]

/-- Under nonnegative masses an event carries at most the total mass. -/
theorem eventMass_le_sum {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (s : Set X) :
    eventMass p s ≤ ∑ x, p x :=
  (eventMass_mono hp (Set.subset_univ s)).trans_eq (eventMass_univ p)

/-- Under a probability vector an event has mass at most one. -/
theorem eventMass_le_one {p : X → ℝ} (hp : IsProbVec p) (s : Set X) : eventMass p s ≤ 1 :=
  (eventMass_le_sum hp.nonneg s).trans_eq hp.sum_eq_one

/-- Under a probability vector the complement of an event has the remaining mass. -/
theorem eventMass_compl_eq {p : X → ℝ} (hp : IsProbVec p) (s : Set X) :
    eventMass p sᶜ = 1 - eventMass p s := by
  have h := eventMass_add_compl p s
  rw [hp.sum_eq_one] at h
  linarith

end Event

end WhichStep.Basic.Probability

end

section

/-! ## Vectors, PMFs and measures on a finite type

* `toPMF p hp` and `toMeasure p hp` turn a probability vector into a `PMF` and a
  probability measure; `toMeasure_real_singleton` and `toMeasure_real` read the
  masses back.
* `ofPMF μ` is the vector of atom masses `(μ a).toReal` of a `PMF`; it is a
  probability vector on a finite type, and `ofPMF_toPMF`, `toPMF_ofPMF` are the
  round trips. `ofPMF_map` turns `PMF.map` into `pushMass`.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ENNReal Finset

variable {α β : Type*}

section ToPMF

variable [Fintype α]

/-- The `PMF` with atom masses given by a probability vector. -/
noncomputable def toPMF (p : α → ℝ) (hp : IsProbVec p) : PMF α :=
  PMF.ofFintype (fun a => ENNReal.ofReal (p a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => hp.nonneg a), hp.sum_eq_one, ENNReal.ofReal_one])

variable {p : α → ℝ} (hp : IsProbVec p)

@[simp] theorem toPMF_apply (a : α) : toPMF p hp a = ENNReal.ofReal (p a) := rfl

@[simp] theorem toPMF_apply_toReal (a : α) : (toPMF p hp a).toReal = p a :=
  ENNReal.toReal_ofReal (hp.nonneg a)

/-- The probability measure with atom masses given by a probability vector. -/
noncomputable def toMeasure [MeasurableSpace α] (p : α → ℝ) (hp : IsProbVec p) : Measure α :=
  (toPMF p hp).toMeasure

instance isProbabilityMeasure_toMeasure [MeasurableSpace α] : IsProbabilityMeasure (toMeasure p hp) :=
  PMF.toMeasure.isProbabilityMeasure _

variable [MeasurableSpace α] [MeasurableSingletonClass α]

theorem toMeasure_apply_singleton (a : α) : toMeasure p hp {a} = ENNReal.ofReal (p a) := by
  rw [toMeasure, PMF.toMeasure_apply_singleton _ a (measurableSet_singleton a), toPMF_apply]

@[simp] theorem toMeasure_real_singleton (a : α) : (toMeasure p hp).real {a} = p a := by
  rw [measureReal_def, toMeasure_apply_singleton, ENNReal.toReal_ofReal (hp.nonneg a)]

/-- The measure of any event is its `eventMass`. -/
theorem toMeasure_real (s : Set α) : (toMeasure p hp).real s = eventMass p s := by
  classical
  rw [measureReal_def, toMeasure, PMF.toMeasure_apply_fintype, eventMass_def,
    ENNReal.toReal_sum (fun a _ => by simp [Set.indicator]; split <;> simp)]
  exact Finset.sum_congr rfl fun a _ => by
    by_cases h : a ∈ s <;> simp [h, Set.indicator, hp.nonneg a]

theorem toMeasure_real_setOf (P : α → Prop) [DecidablePred P] :
    (toMeasure p hp).real {a | P a} = ∑ a, if P a then p a else 0 := by
  rw [toMeasure_real, eventMass_def]
  rfl

end ToPMF

section OfPMF

/-- The real vector of atom masses of a `PMF`. -/
noncomputable def ofPMF (μ : PMF α) (a : α) : ℝ := (μ a).toReal

theorem ofPMF_nonneg (μ : PMF α) (a : α) : 0 ≤ ofPMF μ a := ENNReal.toReal_nonneg

theorem sum_ofPMF [Fintype α] (μ : PMF α) : ∑ a, ofPMF μ a = 1 := by
  have norm : ∑ a, μ a = 1 := by simpa only [tsum_fintype] using μ.tsum_coe
  unfold ofPMF
  rw [← ENNReal.toReal_sum (fun a _ => μ.apply_ne_top a), norm, ENNReal.toReal_one]

theorem isProbVec_ofPMF [Fintype α] (μ : PMF α) : IsProbVec (ofPMF μ) :=
  ⟨ofPMF_nonneg μ, sum_ofPMF μ⟩

theorem ofPMF_injective : Function.Injective (ofPMF : PMF α → α → ℝ) := by
  intro p q eq
  ext a
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top a) (q.apply_ne_top a)).mp (congrFun eq a)

@[simp] theorem ofPMF_toPMF [Fintype α] {p : α → ℝ} (hp : IsProbVec p) :
    ofPMF (toPMF p hp) = p :=
  funext fun a => toPMF_apply_toReal hp a

@[simp] theorem toPMF_ofPMF [Fintype α] (μ : PMF α) : toPMF (ofPMF μ) (isProbVec_ofPMF μ) = μ :=
  ofPMF_injective (ofPMF_toPMF _)

/-- `PMF.map` is `pushMass` on the atom masses. -/
theorem ofPMF_map [Fintype α] [DecidableEq β] (μ : PMF α) (f : α → β) :
    ofPMF (μ.map f) = pushMass f (ofPMF μ) := by
  classical
  funext b
  unfold ofPMF pushMass
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro a _
    by_cases eq : f a = b
    · subst b; simp
    · simp [eq, Ne.symm eq]
  · intro a _
    split <;> simp [μ.apply_ne_top]

end OfPMF

section Measures

variable [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]

/-- The atom masses of a probability measure on a finite type form a probability vector. -/
theorem isProbVec_measureReal (μ : Measure α) [IsProbabilityMeasure μ] :
    IsProbVec (fun a => μ.real {a}) := by
  refine ⟨fun a => measureReal_nonneg, ?_⟩
  simp

/-- Rebuilding a probability measure on a finite type from its atom masses gives it back. -/
theorem toMeasure_measureReal (μ : Measure α) [IsProbabilityMeasure μ] :
    toMeasure (fun a => μ.real {a}) (isProbVec_measureReal μ) = μ := by
  refine Measure.ext_of_singleton fun a => ?_
  rw [toMeasure_apply_singleton, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {a})]

end Measures

section Couplings

variable [Fintype α] [Fintype β]

/-- The table of a coupling of masses summing to one is a probability vector on pairs. -/
theorem IsCoupling.isProbVec_uncurry {p : α → ℝ} {q : β → ℝ} {J : α → β → ℝ}
    (hJ : IsCoupling p q J) (hp : ∑ a, p a = 1) : IsProbVec (fun z : α × β => J z.1 z.2) :=
  ⟨fun z => hJ.nonneg z.1 z.2, by rw [Fintype.sum_prod_type]; simp only [hJ.row, hp]⟩

end Couplings

end WhichStep.Basic.Probability

end

section

/-! ## Two statistics of one finite law are coupled by their joint table -/

namespace WhichStep.Basic.Probability

open Finset

variable {W A B : Type*} [Fintype W] [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

/-- The joint table of two statistics of one finite law couples their laws. -/
theorem isCoupling_pushMass_pair {w : W → ℝ} (hw : ∀ x, 0 ≤ w x) (f : W → A) (g : W → B) :
    IsCoupling (pushMass f w) (pushMass g w)
      (fun a b => pushMass (fun x => (f x, g x)) w (a, b)) where
  nonneg a b := pushMass_nonneg _ hw _
  row a := by
    simp only [pushMass]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hf : f x = a <;> simp [hf]
  col b := by
    simp only [pushMass]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    by_cases hg : g x = b <;> simp [hg]

end WhichStep.Basic.Probability

end

section

/-! ## The mass of a rectangle over the couplings of two finite laws

For nonnegative finite masses `p` on `X` and `q` on `Y` of equal total `T`, and events
`A ⊆ X`, `B ⊆ Y`, a coupling `J` puts on the rectangle `A ×ˢ B` the mass
`eventMass (Function.uncurry J) (A ×ˢ B)`. Every coupling satisfies the Fréchet bounds

  `max 0 (p(A) + q(B) - T) ≤ J(A ×ˢ B) ≤ min (p(A)) (q(B))`

(`IsCoupling.eventMass_prod_mem_Icc`), and every value of that closed interval is the
rectangle mass of some coupling (`exists_coupling_eventMass_prod_eq`), so the interval is
exactly the set of values (`coupling_eventMass_prod_range`). The coupling that attains a
value `t` is independent inside each of the four blocks `A × B`, `A × Bᶜ`, `Aᶜ × B`,
`Aᶜ × Bᶜ`, with block masses `t`, `p(A) - t`, `q(B) - t` and `T - p(A) - q(B) + t`.

Conditionally on the first event, for probability vectors with `p(A) > 0`, the ratio
`J(A ×ˢ B) / p(A)` takes exactly the values of
`[max 0 ((p(A) + q(B) - 1) / p(A)), min 1 (q(B) / p(A))]`
(`coupling_eventMass_prod_div_range`).
-/

namespace WhichStep.Basic.Probability

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Rectangle

variable {p : X → ℝ} {q : Y → ℝ}

/-- An atom inside an event carries at most the mass of the event. -/
theorem le_eventMass_of_mem (hp : ∀ x, 0 ≤ p x) {A : Set X} {x : X} (hx : x ∈ A) :
    p x ≤ eventMass p A := by
  classical
  rw [eventMass_def]
  have := Finset.single_le_sum (f := fun z => if z ∈ A then p z else 0)
    (fun z _ => by by_cases hz : z ∈ A <;> simp [hz, hp z]) (Finset.mem_univ x)
  simpa [hx] using this

/-- Summing a two-valued function of membership in `B` against masses `q` gives the two
event masses. -/
theorem sum_mul_ite_mem (q : Y → ℝ) (B : Set Y) [DecidablePred (· ∈ B)] (c c' : ℝ) :
    ∑ y, q y * (if y ∈ B then c else c') = eventMass q B * c + eventMass q Bᶜ * c' := by
  rw [eventMass_def, eventMass_def, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : y ∈ B <;> simp [hy]

/-- The mass of a rectangle under a table is its double sum. -/
theorem eventMass_uncurry_prod (J : X → Y → ℝ) (A : Set X) (B : Set Y) [DecidablePred (· ∈ A)]
    [DecidablePred (· ∈ B)] :
    eventMass (Function.uncurry J) (A ×ˢ B) =
      ∑ x, ∑ y, if x ∈ A then (if y ∈ B then J x y else 0) else 0 := by
  classical
  rw [eventMass_def, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy]

/-- The rectangle mass of a coupling is at most the mass of its second side. -/
theorem IsCoupling.eventMass_prod_le_right {J : X → Y → ℝ} (hJ : IsCoupling p q J) (A : Set X)
    (B : Set Y) : eventMass (Function.uncurry J) (A ×ˢ B) ≤ eventMass q B := by
  classical
  rw [eventMass_uncurry_prod, eventMass_def]
  calc ∑ x, ∑ y, (if x ∈ A then (if y ∈ B then J x y else 0) else 0)
      ≤ ∑ x, ∑ y, (if y ∈ B then J x y else 0) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
          by_cases hx : x ∈ A <;> by_cases hy : y ∈ B <;> simp [hx, hy, hJ.nonneg x y]
    _ = ∑ y, if y ∈ B then q y else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ B <;> simp [hy, hJ.col y]

/-- The rectangle mass of a coupling is at most the mass of its first side. -/
theorem IsCoupling.eventMass_prod_le_left {J : X → Y → ℝ} (hJ : IsCoupling p q J) (A : Set X)
    (B : Set Y) : eventMass (Function.uncurry J) (A ×ˢ B) ≤ eventMass p A := by
  classical
  rw [eventMass_uncurry_prod, eventMass_def]
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hx : x ∈ A
  · simp only [hx, ite_true]
    rw [← hJ.row x]
    exact Finset.sum_le_sum fun y _ => by by_cases hy : y ∈ B <;> simp [hy, hJ.nonneg x y]
  · simp [hx]

/-- A coupling splits the mass of `A` between `A ×ˢ B` and `A ×ˢ Bᶜ`. -/
theorem IsCoupling.eventMass_prod_add_compl {J : X → Y → ℝ} (hJ : IsCoupling p q J) (A : Set X)
    (B : Set Y) :
    eventMass (Function.uncurry J) (A ×ˢ B) + eventMass (Function.uncurry J) (A ×ˢ Bᶜ) =
      eventMass p A := by
  classical
  rw [eventMass_uncurry_prod, eventMass_uncurry_prod, eventMass_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  by_cases hx : x ∈ A
  · simp only [hx, ite_true, ← hJ.row x]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ B <;> simp [hy]
  · simp [hx]

/-- **Fréchet bounds for a rectangle.** Every coupling of `p` and `q` puts on `A ×ˢ B` a
mass between `max 0 (p(A) + q(B) - T)` and `min (p(A)) (q(B))`, `T` the total mass. -/
theorem IsCoupling.eventMass_prod_mem_Icc {J : X → Y → ℝ} (hJ : IsCoupling p q J) (A : Set X)
    (B : Set Y) :
    eventMass (Function.uncurry J) (A ×ˢ B) ∈
      Set.Icc (max 0 (eventMass p A + eventMass q B - ∑ x, p x))
        (min (eventMass p A) (eventMass q B)) := by
  have split := hJ.eventMass_prod_add_compl A B
  have out := hJ.eventMass_prod_le_right A Bᶜ
  have compl := eventMass_add_compl q B
  have total := hJ.sum_eq
  have nonneg : 0 ≤ eventMass (Function.uncurry J) (A ×ˢ B) :=
    eventMass_nonneg (fun z : X × Y => hJ.nonneg z.1 z.2) _
  exact ⟨max_le nonneg (by linarith),
    le_min (hJ.eventMass_prod_le_left A B) (hJ.eventMass_prod_le_right A B)⟩

private theorem cancel_left {c d e : ℝ} (h : d = 0 → c = 0) : d * (c / (e * d)) = c / e := by
  by_cases hd : d = 0
  · simp [hd, h hd]
  · by_cases he : e = 0
    · simp [he]
    · field_simp

private theorem cancel_right {c d e : ℝ} (h : d = 0 → c = 0) : d * (c / (d * e)) = c / e := by
  rw [mul_comm d e]; exact cancel_left h

/-- **Every Fréchet value of a rectangle is attained.** For nonnegative masses of equal total
`T` and every `t` with `max 0 (p(A) + q(B) - T) ≤ t ≤ min (p(A)) (q(B))`, some coupling puts
mass exactly `t` on `A ×ˢ B`. -/
theorem exists_coupling_eventMass_prod_eq (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (mass : ∑ x, p x = ∑ y, q y) (A : Set X) (B : Set Y) {t : ℝ}
    (ht : t ∈ Set.Icc (max 0 (eventMass p A + eventMass q B - ∑ x, p x))
      (min (eventMass p A) (eventMass q B))) :
    ∃ J, IsCoupling p q J ∧ eventMass (Function.uncurry J) (A ×ˢ B) = t := by
  classical
  set a := eventMass p A
  set a' := eventMass p Aᶜ
  set b := eventMass q B
  set b' := eventMass q Bᶜ
  have ha : 0 ≤ a := eventMass_nonneg hp A
  have ha' : 0 ≤ a' := eventMass_nonneg hp Aᶜ
  have hb : 0 ≤ b := eventMass_nonneg hq B
  have hb' : 0 ≤ b' := eventMass_nonneg hq Bᶜ
  have hpA : a + a' = ∑ x, p x := eventMass_add_compl p A
  have hqB : b + b' = ∑ y, q y := eventMass_add_compl q B
  obtain ⟨lo, hi⟩ := ht
  have t0 : 0 ≤ t := (le_max_left _ _).trans lo
  have tf : a + b - ∑ x, p x ≤ t := (le_max_right _ _).trans lo
  have ta : t ≤ a := hi.trans (min_le_left _ _)
  have tb : t ≤ b := hi.trans (min_le_right _ _)
  let w11 := t / (a * b)
  let w10 := (a - t) / (a * b')
  let w01 := (b - t) / (a' * b)
  let w00 := (a' - b + t) / (a' * b')
  let J : X → Y → ℝ := fun x y => p x * q y *
    (if x ∈ A then (if y ∈ B then w11 else w10) else (if y ∈ B then w01 else w00))
  have w11n : 0 ≤ w11 := div_nonneg t0 (mul_nonneg ha hb)
  have w10n : 0 ≤ w10 := div_nonneg (by linarith) (mul_nonneg ha hb')
  have w01n : 0 ≤ w01 := div_nonneg (by linarith) (mul_nonneg ha' hb)
  have w00n : 0 ≤ w00 := div_nonneg (by linarith) (mul_nonneg ha' hb')
  have row : ∀ x, ∑ y, J x y = p x := by
    intro x
    have e : ∀ c c' : ℝ, ∑ y, p x * q y * (if y ∈ B then c else c') =
        p x * (b * c + b' * c') := by
      intro c c'
      show _ = p x * (eventMass q B * c + eventMass q Bᶜ * c')
      rw [← sum_mul_ite_mem q B c c', Finset.mul_sum]
      exact Finset.sum_congr rfl fun y _ => by ring
    by_cases hx : x ∈ A
    · simp only [J, hx, ite_true, e]
      rw [cancel_left (c := t) (fun h => le_antisymm (h ▸ tb) t0),
        cancel_left (c := a - t) (fun h => by linarith)]
      by_cases px : p x = 0
      · simp [px]
      · have apos : a ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hp x) (Ne.symm px))
          (le_eventMass_of_mem hp hx)).ne'
        field_simp
        ring
    · simp only [J, hx, ite_false, e]
      rw [cancel_left (c := b - t) (fun h => by linarith),
        cancel_left (c := a' - b + t) (fun h => by linarith)]
      by_cases px : p x = 0
      · simp [px]
      · have apos : a' ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hp x) (Ne.symm px))
          (le_eventMass_of_mem hp (show x ∈ Aᶜ from hx))).ne'
        field_simp
        ring
  have col : ∀ y, ∑ x, J x y = q y := by
    intro y
    have e : ∀ c c' : ℝ, ∑ x, p x * q y * (if x ∈ A then c else c') =
        q y * (a * c + a' * c') := by
      intro c c'
      show _ = q y * (eventMass p A * c + eventMass p Aᶜ * c')
      rw [← sum_mul_ite_mem p A c c', Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    by_cases hy : y ∈ B
    · have e' : ∀ x, J x y = p x * q y * (if x ∈ A then w11 else w01) := fun x => by
        by_cases hx : x ∈ A <;> simp [J, hx, hy]
      simp only [e', e]
      rw [cancel_right (c := t) (fun h => le_antisymm (h ▸ ta) t0),
        cancel_right (c := b - t) (fun h => by linarith)]
      by_cases qy : q y = 0
      · simp [qy]
      · have bpos : b ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hq y) (Ne.symm qy))
          (le_eventMass_of_mem hq hy)).ne'
        field_simp
        ring
    · have e' : ∀ x, J x y = p x * q y * (if x ∈ A then w10 else w00) := fun x => by
        by_cases hx : x ∈ A <;> simp [J, hx, hy]
      simp only [e', e]
      rw [cancel_right (c := a - t) (fun h => by linarith),
        cancel_right (c := a' - b + t) (fun h => by linarith)]
      by_cases qy : q y = 0
      · simp [qy]
      · have bpos : b' ≠ 0 := (lt_of_lt_of_le (lt_of_le_of_ne (hq y) (Ne.symm qy))
          (le_eventMass_of_mem hq (show y ∈ Bᶜ from hy))).ne'
        field_simp
        linarith
  refine ⟨J, ⟨fun x y => ?_, row, col⟩, ?_⟩
  · refine mul_nonneg (mul_nonneg (hp x) (hq y)) ?_
    split_ifs <;> assumption
  · rw [eventMass_uncurry_prod]
    have inner : ∀ x, ∑ y, (if x ∈ A then (if y ∈ B then J x y else 0) else 0) =
        (if x ∈ A then p x else 0) * (b * w11) := by
      intro x
      by_cases hx : x ∈ A
      · simp only [hx, ite_true]
        rw [show b * w11 = ∑ y, q y * (if y ∈ B then w11 else 0) by
          rw [sum_mul_ite_mem]; ring, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : y ∈ B <;> simp [J, hx, hy, mul_assoc]
      · simp [hx]
    simp_rw [inner]
    rw [← Finset.sum_mul, ← eventMass_def, cancel_left (c := t) (fun h => le_antisymm (h ▸ tb) t0)]
    change a * (t / a) = t
    by_cases ha0 : a = 0
    · rw [ha0, zero_mul]; exact (le_antisymm (ha0 ▸ ta) t0).symm
    · field_simp

/-- **The rectangle masses of all couplings form the Fréchet interval.** For nonnegative
masses of equal total `T`, the set of values `J(A ×ˢ B)` over the couplings `J` of `p` and
`q` is exactly `[max 0 (p(A) + q(B) - T), min (p(A)) (q(B))]`. -/
theorem coupling_eventMass_prod_range (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (mass : ∑ x, p x = ∑ y, q y) (A : Set X) (B : Set Y) :
    {t | ∃ J, IsCoupling p q J ∧ eventMass (Function.uncurry J) (A ×ˢ B) = t} =
      Set.Icc (max 0 (eventMass p A + eventMass q B - ∑ x, p x))
        (min (eventMass p A) (eventMass q B)) := by
  ext t
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact hJ.eventMass_prod_mem_Icc A B
  · intro ht
    exact exists_coupling_eventMass_prod_eq hp hq mass A B ht

/-- Dividing an interval by a positive mass: `v * α` lies in `[max 0 s, min α b]` exactly
when `v` lies in `[max 0 (s / α), min 1 (b / α)]`. -/
theorem mul_mem_Icc_iff_mem_div {α s b v : ℝ} (pos : 0 < α) :
    v * α ∈ Set.Icc (max 0 s) (min α b) ↔ v ∈ Set.Icc (max 0 (s / α)) (min 1 (b / α)) := by
  simp only [Set.mem_Icc, max_le_iff, le_min_iff, div_le_iff₀ pos, le_div_iff₀ pos,
    mul_nonneg_iff_of_pos_right pos, mul_le_iff_le_one_left pos]

/-- **The conditional Fréchet interval of a rectangle.** For probability vectors `p`, `q` and
`p(A) > 0`, the conditional mass `J(A ×ˢ B) / p(A)` over the couplings `J` of `p` and `q`
takes exactly the values of `[max 0 ((p(A) + q(B) - 1) / p(A)), min 1 (q(B) / p(A))]`. -/
theorem coupling_eventMass_prod_div_range (hp : IsProbVec p) (hq : IsProbVec q) (A : Set X)
    (B : Set Y) (pos : 0 < eventMass p A) :
    {v | ∃ J, IsCoupling p q J ∧ eventMass (Function.uncurry J) (A ×ˢ B) / eventMass p A = v} =
      Set.Icc (max 0 ((eventMass p A + eventMass q B - 1) / eventMass p A))
        (min 1 (eventMass q B / eventMass p A)) := by
  have range := coupling_eventMass_prod_range hp.nonneg hq.nonneg
    (hp.sum_eq_one.trans hq.sum_eq_one.symm) A B
  rw [hp.sum_eq_one] at range
  ext v
  rw [← mul_mem_Icc_iff_mem_div pos, ← range]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (div_mul_cancel₀ _ pos.ne').symm⟩
  · rintro ⟨J, hJ, e⟩
    exact ⟨J, hJ, by rw [e, mul_div_cancel_right₀ _ pos.ne']⟩

end Rectangle

end WhichStep.Basic.Probability

end

section

/-! ## The set of couplings of two finite laws

`isProbVec_pushMass`: the image of a probability vector under a map is a
probability vector. Read as a law on `X × Y`, a coupling has coordinate laws `p` and
`q` (`IsCoupling.pushMass_fst`, `IsCoupling.pushMass_snd`), and it vanishes on every
row or column of zero marginal mass (`IsCoupling.eq_zero_of_left_eq_zero`,
`IsCoupling.eq_zero_of_right_eq_zero`).
-/

namespace WhichStep.Basic.Probability

open Finset

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Cone

namespace IsCoupling

variable {p p' : X → ℝ} {q q' : Y → ℝ} {J K : X → Y → ℝ}

/-- The sum of two couplings couples the sums of the marginals. -/
theorem add (hJ : IsCoupling p q J) (hK : IsCoupling p' q' K) :
    IsCoupling (p + p') (q + q') (J + K) where
  nonneg x y := add_nonneg (hJ.nonneg x y) (hK.nonneg x y)
  row x := by simp only [Pi.add_apply, Finset.sum_add_distrib, hJ.row, hK.row]
  col y := by simp only [Pi.add_apply, Finset.sum_add_distrib, hJ.col, hK.col]

/-- A nonnegative multiple of a coupling couples the multiples of the marginals. -/
theorem smul (hJ : IsCoupling p q J) {c : ℝ} (hc : 0 ≤ c) :
    IsCoupling (c • p) (c • q) (c • J) where
  nonneg x y := by simpa only [Pi.smul_apply, smul_eq_mul] using mul_nonneg hc (hJ.nonneg x y)
  row x := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hJ.row]
  col y := by simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hJ.col]

/-- A two-point convex combination of couplings of `p` and `q` is a coupling. -/
theorem mix (hJ : IsCoupling p q J) (hK : IsCoupling p q K) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : IsCoupling p q (fun x y => a * J x y + b * K x y) where
  nonneg x y := add_nonneg (mul_nonneg ha (hJ.nonneg x y)) (mul_nonneg hb (hK.nonneg x y))
  row x := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ.row, hK.row, ← add_mul,
      hab, one_mul]
  col y := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ.col, hK.col, ← add_mul,
      hab, one_mul]

/-- The first marginal of a coupling with total one is a probability vector. -/
theorem isProbVec_left (hJ : IsCoupling p q J) (h1 : ∑ x, p x = 1) : IsProbVec p :=
  ⟨hJ.left_nonneg, h1⟩

end IsCoupling

end Cone

section Topology

/-- The couplings of `p` and `q` form a convex set. -/
theorem convex_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    Convex ℝ {J : X → Y → ℝ | IsCoupling p q J} := by
  intro J hJ K hK a b ha hb hab
  show IsCoupling p q (a • J + b • K)
  have h := IsCoupling.mix hJ hK ha hb hab
  convert h using 1

/-- The couplings of `p` and `q` form a closed set. -/
theorem isClosed_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    IsClosed {J : X → Y → ℝ | IsCoupling p q J} := by
  have eq : {J : X → Y → ℝ | IsCoupling p q J} =
      (⋂ x, ⋂ y, {J : X → Y → ℝ | 0 ≤ J x y}) ∩ (⋂ x, {J : X → Y → ℝ | ∑ y, J x y = p x}) ∩
        (⋂ y, {J : X → Y → ℝ | ∑ x, J x y = q y}) := by
    ext J
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.nonneg, h.row⟩, h.col⟩, fun h => ⟨h.1.1, h.1.2, h.2⟩⟩
  rw [eq]
  exact ((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_le continuous_const (by fun_prop)).inter
    (isClosed_iInter fun x => isClosed_eq (by fun_prop) continuous_const)).inter
    (isClosed_iInter fun y => isClosed_eq (by fun_prop) continuous_const)

/-- Every coupling of `p` and `q` lies in the box `0 ≤ J x y ≤ p x`. -/
theorem setOf_isCoupling_subset_Icc (p : X → ℝ) (q : Y → ℝ) :
    {J : X → Y → ℝ | IsCoupling p q J} ⊆ Set.Icc (fun _ _ => 0) (fun x _ => p x) :=
  fun _ h => ⟨h.nonneg, fun x y => h.le_left x y⟩

/-- The couplings of `p` and `q` form a compact set. -/
theorem isCompact_setOf_isCoupling (p : X → ℝ) (q : Y → ℝ) :
    IsCompact {J : X → Y → ℝ | IsCoupling p q J} :=
  isCompact_Icc.of_isClosed_subset (isClosed_setOf_isCoupling p q)
    (setOf_isCoupling_subset_Icc p q)

end Topology

section Tables

variable [DecidableEq X]

/-- The diagonal table of a nonnegative mass couples it with itself. -/
theorem isCoupling_diag {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) :
    IsCoupling p p (fun x y => if x = y then p x else 0) where
  nonneg x y := by split <;> simp [hp]
  row x := by simp
  col y := by simp

end Tables

section Disintegration

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Every coupling with first marginal `p` is the joint table of `p` with a
row-stochastic kernel, and its second marginal is the output law of that kernel.
Rows of positive mass are the conditional laws `J x · / p x`; a row of zero mass is
the point mass at `fill x`. -/
theorem IsCoupling.exists_isRowStochastic_jointMass_of_fill (hJ : IsCoupling p q J)
    (fill : X → Y) :
    ∃ K : X → Y → ℝ, IsRowStochastic K ∧ J = jointMass p K ∧ q = mixRows p K ∧
      ∀ x, p x ≠ 0 → ∀ y, K x y = J x y / p x := by
  classical
  let K : X → Y → ℝ := fun x y =>
    if p x = 0 then (if y = fill x then 1 else 0) else J x y / p x
  have hK : IsRowStochastic K := by
    refine IsRowStochastic.mk (fun x y => ?_) (fun x => ?_)
    · by_cases h : p x = 0
      · simp only [K, h, ite_true]; split <;> norm_num
      · simp only [K, h, ite_false]; exact div_nonneg (hJ.nonneg x y) (hJ.left_nonneg x)
    · by_cases h : p x = 0
      · simp [K, h]
      · simp only [K, h, ite_false]; rw [← Finset.sum_div, hJ.row, div_self h]
  have hJK : J = jointMass p K := by
    funext x y
    by_cases h : p x = 0
    · have hle := hJ.le_left x y
      rw [h] at hle
      simp only [jointMass, h, zero_mul]
      exact le_antisymm hle (hJ.nonneg x y)
    · simp only [jointMass, K, h, ite_false]
      field_simp
  refine ⟨K, hK, hJK, ?_, fun x hx y => by simp only [K, hx, ite_false]⟩
  funext y
  rw [← hJ.col y, hJK]
  rfl

/-- Every coupling with first marginal `p` is the joint table of `p` with a
row-stochastic kernel, and its second marginal is the output law of that kernel. -/
theorem IsCoupling.exists_isRowStochastic_jointMass [Nonempty Y] (hJ : IsCoupling p q J) :
    ∃ K : X → Y → ℝ, IsRowStochastic K ∧ J = jointMass p K ∧ q = mixRows p K := by
  obtain ⟨K, hK, hJK, hq, -⟩ := hJ.exists_isRowStochastic_jointMass_of_fill
    (fun _ => Classical.arbitrary Y)
  exact ⟨K, hK, hJK, hq⟩

end Disintegration

section Push

/-- The image of a probability vector under any map is a probability vector. -/
theorem isProbVec_pushMass {A : Type*} [Fintype A] [DecidableEq A] (f : X → A) {p : X → ℝ}
    (hp : IsProbVec p) : IsProbVec (pushMass f p) :=
  ⟨pushMass_nonneg f hp.nonneg, (pushMass_sum f p).trans hp.sum_eq_one⟩

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

/-- Read as a law on `X × Y`, a coupling has first coordinate law `p`. -/
theorem IsCoupling.pushMass_fst [DecidableEq X] (hJ : IsCoupling p q J) :
    pushMass Prod.fst (Function.uncurry J) = p := by
  funext a
  simp only [pushMass, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [Finset.sum_eq_single a (fun x _ hx => by simp [hx]) (by simp)]
  simp [hJ.row]

/-- Read as a law on `X × Y`, a coupling has second coordinate law `q`. -/
theorem IsCoupling.pushMass_snd [DecidableEq Y] (hJ : IsCoupling p q J) :
    pushMass Prod.snd (Function.uncurry J) = q := by
  funext b
  simp only [pushMass, Fintype.sum_prod_type, Function.uncurry_apply_pair]
  rw [Finset.sum_comm, Finset.sum_eq_single b (fun y _ hy => by simp [hy]) (by simp)]
  simp [hJ.col]

/-- A coupling puts no mass in a row whose marginal mass is zero. -/
theorem IsCoupling.eq_zero_of_left_eq_zero (hJ : IsCoupling p q J) {x : X} (hx : p x = 0)
    (y : Y) : J x y = 0 :=
  le_antisymm (hx ▸ hJ.le_left x y) (hJ.nonneg x y)

/-- A coupling puts no mass in a column whose marginal mass is zero. -/
theorem IsCoupling.eq_zero_of_right_eq_zero (hJ : IsCoupling p q J) {y : Y} (hy : q y = 0)
    (x : X) : J x y = 0 :=
  le_antisymm (hy ▸ hJ.le_right x y) (hJ.nonneg x y)

end Push

end WhichStep.Basic.Probability

end

section

/-! ## The law of some of the variables

Finitely many variables have finitely many values each, and `P` gives every assignment of values a
weight. `lawOn P S x` is the total weight of the assignments that agree with `x` on the variables in
`S`. If `P` is the law of the variables, this is the probability that the variables in `S` have
their values from `x`.

* It is the image of `P` under the restriction to `S` (`lawOn_eq_pushMass`), written as a function
  of a whole assignment. So laws of different sets of variables have the same type and can be
  compared without casts.
-/

namespace WhichStep.Basic.Probability

open Finset

universe u w

variable {ι : Type u} {A : ι → Type w}
variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {P : (∀ i, A i) → ℝ} {S : Finset ι}

/-! ### The law of some of the variables -/

/-- The total weight under `P` of the assignments that agree with `x` on the variables in `S`. If `P`
is the law of the variables, this is the probability that the variables in `S` have their values from
`x`. -/
def lawOn (P : (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) : ℝ :=
  ∑ v with ∀ i ∈ S, v i = x i, P v

/-- The law of the variables in `S` is the image of `P` under the restriction to `S`. -/
theorem lawOn_eq_pushMass (P : (∀ i, A i) → ℝ) (S : Finset ι) (x : ∀ i, A i) :
    lawOn P S x = pushMass S.restrict P (S.restrict x) := by
  rw [lawOn, sum_filter, pushMass]
  exact sum_congr rfl fun v _ => if_congr (by simp [funext_iff]) rfl rfl

end WhichStep.Basic.Probability

end

section

/-! ## The finite coupling inequality and maximal couplings

Finite nonnegative weights of equal total mass admit a coupling. On a common
alphabet, the least off-diagonal mass is their total variation, attained by
putting the common part on the diagonal.
-/

namespace WhichStep.Basic.Probability

section Existence

variable {X Y : Type*} [Fintype X] [Fintype Y]

private theorem weight_le_total {p : X → ℝ} (hp : ∀ i, 0 ≤ p i) (i : X) :
    p i ≤ ∑ j, p j := Finset.single_le_sum (f := p) (fun j _ => hp j) (Finset.mem_univ i)

/-- Equal finite nonnegative masses can always be coupled by normalized outer product;
the zero-total case yields the zero table. -/
theorem exists_coupling {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x)
    (hq : ∀ y, 0 ≤ q y) (mass : ∑ x, p x = ∑ y, q y) :
    ∃ J, IsCoupling p q J := by
  by_cases hz : ∑ x, p x = 0
  · refine ⟨fun _ _ => 0, fun _ _ => le_rfl, ?_, ?_⟩
    · intro x; simp only [Finset.sum_const_zero]
      exact le_antisymm (hp x) (hz ▸ weight_le_total hp x)
    · intro y; simp only [Finset.sum_const_zero]
      exact le_antisymm (hq y) ((mass.symm.trans hz) ▸ weight_le_total hq y)
  refine ⟨fun x y => p x * q y / (∑ i, p i),
    fun x y => div_nonneg (mul_nonneg (hp x) (hq y)) (Finset.sum_nonneg fun i _ => hp i), ?_, ?_⟩
  · intro x; rw [← Finset.sum_div, ← Finset.mul_sum, ← mass, mul_div_cancel_right₀ _ hz]
  · intro y; rw [← Finset.sum_div, ← Finset.sum_mul, mul_div_cancel_left₀ _ hz]

end Existence

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

/-- A coupling's off-diagonal mass is bounded below by the total variation
between its outcome marginals. -/
theorem disagreement_ge_tv {p q : Y → ℝ} {J : Y → Y → ℝ} (hJ : IsCoupling p q J) :
    totalVariation p q ≤ disagreement J := by
  have mass : ∑ i, p i = ∑ i, q i := by
    simp only [← hJ.row, ← hJ.col]
    exact Finset.sum_comm
  rw [disagreement_eq hJ, totalVariation_eq mass]
  apply sub_le_sub_left
  apply Finset.sum_le_sum
  intro i _
  apply le_min
  · rw [← hJ.row]; exact Finset.single_le_sum (fun j _ => hJ.nonneg i j) (Finset.mem_univ i)
  · rw [← hJ.col]; exact Finset.single_le_sum (fun j _ => hJ.nonneg j i) (Finset.mem_univ i)

/-- Place the common part on the diagonal; the two residual marginals have
disjoint supports, so every coupling of the residuals attains the TV floor.
The proof allows arbitrary equal finite total mass, including zero. -/
theorem maximal_coupling {p q : Y → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (mass : ∑ i, p i = ∑ i, q i) :
    ∃ J, IsCoupling p q J ∧ (∀ i, J i i = min (p i) (q i)) ∧ disagreement J = totalVariation p q := by
  let d := fun i => min (p i) (q i)
  have balance : ∑ i, (p i - d i) = ∑ i, (q i - d i) := by simp [Finset.sum_sub_distrib, mass]
  obtain ⟨K, hK⟩ := exists_coupling (fun i => sub_nonneg.mpr (min_le_left (p i) (q i)))
    (fun i => sub_nonneg.mpr (min_le_right (p i) (q i))) balance
  have diag (i : Y) : K i i = 0 := by
    apply le_antisymm _ (hK.nonneg i i)
    by_cases h : p i ≤ q i
    · have bound := Finset.single_le_sum (f := K i) (fun j _ => hK.nonneg i j) (Finset.mem_univ i)
      simpa [hK.row, min_eq_left h] using bound
    · have bound := Finset.single_le_sum (f := fun j => K j i) (fun j _ => hK.nonneg j i) (Finset.mem_univ i)
      simpa [hK.col, min_eq_right (le_of_not_ge h)] using bound
  let J := fun i j => K i j + if i = j then d i else 0
  have hJ : IsCoupling p q J := by
    refine ⟨fun i j => add_nonneg (hK.nonneg i j) ?_, ?_, ?_⟩
    · split <;> simp_all [d]
    · intro i; simp [J, Finset.sum_add_distrib, hK.row, d]
    · intro j; simp [J, Finset.sum_add_distrib, hK.col, d]
  have exactDiag (i : Y) : J i i = d i := by simp [J, diag]
  exact ⟨J, hJ, exactDiag, by simp only [disagreement_eq hJ, exactDiag, totalVariation_eq mass, d]⟩

end WhichStep.Basic.Probability

end

section

/-! ## Products of finite laws -/

namespace WhichStep.Basic.Probability

noncomputable section

/-- The product law of independent coordinates with laws `p i`. -/
def tensor {I : Type*} {V : I → Type*} [Fintype I] (p : (i : I) → V i → ℝ) (r : ∀ i, V i) :
    ℝ :=
  ∏ i, p i (r i)

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I]
  [∀ i, Fintype (V i)]

theorem tensor_sum (p : (i : I) → V i → ℝ) :
    ∑ r, tensor p r = ∏ i, ∑ a, p i a := by
  rw [Fintype.prod_sum]
  rfl

omit [DecidableEq I] [∀ i, Fintype (V i)] in
theorem tensor_nonneg (p : (i : I) → V i → ℝ) (nonneg : ∀ i a, 0 ≤ p i a) :
    ∀ r, 0 ≤ tensor p r :=
  fun r => Finset.prod_nonneg fun i _ => nonneg i (r i)

theorem tensor_normalized (p : (i : I) → V i → ℝ) (norm : IsRowNormalized p) :
    ∑ r, tensor p r = 1 := by rw [tensor_sum]; simp [norm.sum_eq_one]

/-- A product of probability vectors is a probability vector. -/
theorem isProbVec_tensor {p : (i : I) → V i → ℝ} (h : ∀ i, IsProbVec (p i)) :
    IsProbVec (tensor p) :=
  ⟨tensor_nonneg p fun i => (h i).nonneg, tensor_normalized p fun i => (h i).sum_eq_one⟩

omit [∀ i, Fintype (V i)] in
private theorem tensor_split (p : (i : I) → V i → ℝ) (r : ∀ i, V i) (i : I) :
    tensor p r = p i (r i) * ∏ j ∈ Finset.univ.erase i, p j (r j) :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm

/-- The coordinate marginal of a product: the mass of `r i = a` under `tensor p` is
`p i a` times the total masses of the other coordinates. -/
theorem pushMass_eval_tensor_eq_mul_prod [∀ i, DecidableEq (V i)] (p : (i : I) → V i → ℝ)
    (i : I) (a : V i) :
    pushMass (fun r : (∀ j, V j) => r i) (tensor p) a =
      p i a * ∏ j ∈ Finset.univ.erase i, ∑ b, p j b := by
  let q := Function.update p i (fun b => if b = a then p i b else 0)
  have atom (r : ∀ j, V j) : tensor q r = if r i = a then tensor p r else 0 := by
    rw [tensor_split q r i, tensor_split p r i]
    have same : (∏ j ∈ Finset.univ.erase i, q j (r j)) = ∏ j ∈ Finset.univ.erase i, p j (r j) :=
      Finset.prod_congr rfl fun j hj => by
        simp [q, Function.update_of_ne (Finset.mem_erase.mp hj).1]
    rw [same]
    by_cases h : r i = a <;> simp [q, h]
  unfold pushMass
  simp_rw [← atom]
  rw [tensor_sum, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  · simp [q]
  · exact Finset.prod_congr rfl fun j hj => by
      simp [q, Function.update_of_ne (Finset.mem_erase.mp hj).1]

/-- The coordinate marginal of a product of normalized coordinate laws is that
coordinate's law. Only the normalization of the other coordinates is used; no sign
condition is needed. -/
theorem pushMass_eval_tensor_of_normalized [∀ i, DecidableEq (V i)] (p : (i : I) → V i → ℝ)
    (i : I) (norm : ∀ j, j ≠ i → ∑ b, p j b = 1) :
    pushMass (fun r : (∀ j, V j) => r i) (tensor p) = p i := by
  funext a
  rw [pushMass_eval_tensor_eq_mul_prod,
    Finset.prod_eq_one fun j hj => norm j (Finset.mem_erase.mp hj).1, mul_one]

section CommonFactor

variable {X Y : Type*} [Fintype X] [Fintype Y]

/-- The product of two probability vectors is a probability vector on the product type. -/
theorem isProbVec_mul_prod {p : X → ℝ} {q : Y → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    IsProbVec (fun z : X × Y => p z.1 * q z.2) := by
  refine ⟨fun z => mul_nonneg (hp.nonneg z.1) (hq.nonneg z.2), ?_⟩
  simp [Fintype.sum_prod_type, ← Finset.mul_sum, hq.sum_eq_one, hp.sum_eq_one]

/-- Pushing an independent pair forward along `Prod.map f g` gives the independent pair
of the two images. -/
theorem pushMass_prodMap_mul {A B : Type*} [DecidableEq A] [DecidableEq B] (f : X → A)
    (g : Y → B) (p : X → ℝ) (q : Y → ℝ) (a : A × B) :
    pushMass (Prod.map f g) (fun z : X × Y => p z.1 * q z.2) a =
      pushMass f p a.1 * pushMass g q a.2 := by
  obtain ⟨a, b⟩ := a
  unfold pushMass
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hx : f x = a <;> by_cases hy : g y = b <;> simp [hx, hy]

end CommonFactor

section Rectangles

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- A product law gives a rectangle the product of the coordinate masses of
its sides. -/
theorem eventMass_tensor_pi (p : (i : I) → V i → ℝ) (S : (i : I) → Set (V i)) :
    eventMass (tensor p) {r | ∀ i, r i ∈ S i} = ∏ i, eventMass (p i) (S i) := by
  classical
  simp only [eventMass_def]
  calc
    _ = ∑ r, tensor (fun i a => if a ∈ S i then p i a else 0) r := by
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases h : ∀ i, r i ∈ S i
      · rw [ite_eq_left (show r ∈ {r : ∀ i, V i | ∀ i, r i ∈ S i} from h)]
        exact Finset.prod_congr rfl fun i _ => (ite_eq_left (h i)).symm
      · obtain ⟨i, hi⟩ := not_forall.mp h
        rw [ite_eq_right (show r ∉ {r : ∀ i, V i | ∀ i, r i ∈ S i} from h)]
        exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
    _ = _ := tensor_sum _

/-- Under an iid product, the chance that every coordinate lies in `S` is the
`n`-th power of the mass of `S`. -/
theorem eventMass_tensor_iid_all {A : Type*} [Fintype A] (n : ℕ) (r : A → ℝ) (S : Set A) :
    eventMass (tensor fun _ : Fin n => r) {w | ∀ i, w i ∈ S} = eventMass r S ^ n := by
  rw [eventMass_tensor_pi (fun _ : Fin n => r) (fun _ => S)]
  simp

end Rectangles

end

end WhichStep.Basic.Probability

end

section

/-! ## The mean of a product of functions of single coordinates

Under a product of probability vectors, the mean of a product with one function for each coordinate
is the product of the means (`sum_tensor_mul_prod`).
-/

namespace WhichStep.Basic.Probability

open Finset Real

noncomputable section

section Product

variable {I : Type*} [Fintype I] [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)]
  {p : (i : I) → V i → ℝ}

/-- Expectations of products of coordinate functions factorize under the product law. -/
theorem sum_tensor_mul_prod (p g : (i : I) → V i → ℝ) :
    ∑ r, tensor p r * ∏ i, g i (r i) = ∏ i, ∑ x, p i x * g i x := by
  rw [Finset.prod_univ_sum]
  refine Fintype.sum_congr _ _ fun r => ?_
  rw [tensor, ← Finset.prod_mul_distrib]

end Product

end

end WhichStep.Basic.Probability

end

section

/-! ## Product vectors and product measures -/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory

noncomputable section

section Pi

variable {I : Type*} [Fintype I] {V : I → Type*} [∀ i, MeasurableSpace (V i)]

/-- The atoms of a finite product measure are the products of the coordinate
atoms. -/
theorem measureReal_pi_singleton (μ : ∀ i, Measure (V i)) [∀ i, SigmaFinite (μ i)]
    (x : ∀ i, V i) :
    (Measure.pi μ).real {x} = tensor (fun i a => (μ i).real {a}) x := by
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, tensor]

/-- The measure of a product of probability vectors is the product of their
measures. -/
theorem toMeasure_tensor [DecidableEq I] [∀ i, Fintype (V i)]
    [∀ i, MeasurableSingletonClass (V i)] {p : (i : I) → V i → ℝ}
    (hp : ∀ i, IsProbVec (p i)) :
    toMeasure (tensor p) (isProbVec_tensor hp) = Measure.pi fun i => toMeasure (p i) (hp i) := by
  refine Measure.ext_of_singleton fun x => ?_
  rw [toMeasure_apply_singleton, Measure.pi_singleton, tensor,
    ENNReal.ofReal_prod_of_nonneg fun i _ => (hp i).nonneg (x i)]
  exact Finset.prod_congr rfl fun i _ => (toMeasure_apply_singleton (hp i) (x i)).symm

end Pi

end

end WhichStep.Basic.Probability

end

section

/-! ## Resampling a coordinate in a product law -/

namespace WhichStep.Basic.Probability

variable {I : Type*} {V : I → Type*} [Fintype I] [DecidableEq I] [∀ i, Fintype (V i)]

/-- To compute the mass of an event, one may first draw one coordinate separately and
then overwrite that coordinate of an independent draw. Only the row resampled has to sum to one. -/
theorem eventMass_tensor_update_row (p : (i : I) → V i → ℝ) (i : I) (q : V i → ℝ)
    (one : ∑ a, p i a = 1)
    (s : Set (∀ i, V i)) :
    eventMass (tensor (Function.update p i q)) s =
      ∑ a, q a * eventMass (tensor p) {v | Function.update v i a ∈ s} := by
  classical
  conv_lhs => rw [← one_mul (eventMass _ _), ← one, Finset.sum_mul]
  simp only [eventMass_def, Set.mem_ofPred_eq, Finset.mul_sum, ← Fintype.sum_prod_type']
  let swap : (V i × (∀ i, V i)) → (V i × (∀ i, V i)) :=
    fun z => (z.2 i, Function.update z.2 i z.1)
  have flip : Function.Involutive swap := by rintro ⟨a, v⟩; simp [swap]
  refine Fintype.sum_equiv flip.toPerm _ _ ?_
  rintro ⟨a, v⟩
  change p i a * (if v ∈ s then tensor (Function.update p i q) v else 0) =
    q (v i) * (if Function.update (Function.update v i a) i (v i) ∈ s then
      tensor p (Function.update v i a) else 0)
  have rest : ∏ j ∈ Finset.univ.erase i, p j (Function.update v i a j) =
      ∏ j ∈ Finset.univ.erase i, p j (v j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  have others : ∏ j ∈ Finset.univ.erase i, Function.update p i q j (v j) =
      ∏ j ∈ Finset.univ.erase i, p j (v j) :=
    Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  simp only [Function.update_idem, Function.update_eq_self, tensor,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), rest, others, Function.update_self]
  split <;> simp [mul_left_comm]

/-- Condition on one coordinate of a product. -/
theorem eventMass_tensor_update (p : (i : I) → V i → ℝ) (i : I) (one : ∑ a, p i a = 1)
    (s : Set (∀ i, V i)) :
    eventMass (tensor p) s =
      ∑ a, p i a * eventMass (tensor p) {v | Function.update v i a ∈ s} := by
  simpa only [Function.update_eq_self] using eventMass_tensor_update_row p i (p i) one s

end WhichStep.Basic.Probability

end

section

/-! ## Event mass of a pushed-forward law

The mass that `pushMass f p` gives an event `S` is the mass that `p` gives its
preimage `f ⁻¹' S` (`eventMass_pushMass`). This is the finite change of variables
for events; `pushMass_integral` is the same identity for an arbitrary test function.
-/

namespace WhichStep.Basic.Probability

variable {X A : Type*} [Fintype X] [Fintype A] [DecidableEq A]

/-- The event mass of a pushforward is the event mass of the preimage. -/
theorem eventMass_pushMass (f : X → A) (p : X → ℝ) (S : Set A) :
    eventMass (pushMass f p) S = eventMass p (f ⁻¹' S) := by
  classical
  simpa only [eventMass_def, Set.mem_preimage, mul_ite, mul_one, mul_zero] using
    pushMass_integral f p (fun a => if a ∈ S then (1 : ℝ) else 0)

omit [Fintype A] in
/-- The event `{x | f x = a}` has the mass of the atom `a` of the pushforward. -/
theorem eventMass_fiber (f : X → A) (p : X → ℝ) (a : A) :
    eventMass p {x | f x = a} = pushMass f p a := by
  rw [eventMass_def, pushMass]
  rfl

end WhichStep.Basic.Probability

end

section

/-! ## Support of a pushed-forward mass -/

namespace WhichStep.Basic.Probability

open Finset

variable {X A : Type*} [Fintype X] [DecidableEq A]

/-- Every point mass is at most the pushed mass of its image cell. -/
theorem le_pushMass_apply {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → A) (x : X) :
    p x ≤ pushMass f p (f x) := by
  simpa [pushMass] using
    (single_le_sum (s := (univ : Finset X)) (f := fun i => if f i = f x then p i else 0)
      (fun i _ => by split <;> simp [hp i]) (mem_univ x))

/-- A cell has positive pushed mass exactly when a point of positive mass maps into it. -/
theorem pushMass_apply_pos_iff {p : X → ℝ} (hp : ∀ x, 0 ≤ p x) (f : X → A) (a : A) :
    0 < pushMass f p a ↔ ∃ x, 0 < p x ∧ f x = a := by
  constructor
  · intro pos
    by_contra! no
    have eq (x : X) : (if f x = a then p x else 0) = 0 := by
      split
      next he => exact le_antisymm (not_lt.mp fun hx => no x hx he) (hp x)
      next => rfl
    simp [pushMass, eq] at pos
  · rintro ⟨x, hx, rfl⟩
    exact hx.trans_le (le_pushMass_apply hp f x)

end WhichStep.Basic.Probability

end

section

/-! ## A law restricted to some of its outcomes

For a vector `p : V → ℝ` and a finite set `S` of kept outcomes, `restrictLaw p S` is `p` conditioned
on `S`: it divides the mass of the kept outcomes by their total mass and is zero elsewhere.

* `isProbVec_restrictLaw`: a nonnegative vector restricted to a set of positive mass is a probability
  vector.
* `restrictLaw_restrictLaw`: restricting to `T` and then to `S ⊆ T` is restricting to `S`, when the
  mass kept by `T` is nonzero.
* `positiveSupport p`: the finite set of outcomes with positive mass.
-/

namespace WhichStep.Basic.Probability

open Finset

noncomputable section

variable {V : Type*} [DecidableEq V]

/-- The law `p` conditioned on the kept set `S`: `p i / ∑ j ∈ S, p j` for `i ∈ S`,
zero otherwise. -/
def restrictLaw (p : V → ℝ) (S : Finset V) (i : V) : ℝ :=
  if i ∈ S then p i / ∑ j ∈ S, p j else 0

theorem restrictLaw_of_mem (p : V → ℝ) {S : Finset V} {i : V} (hi : i ∈ S) :
    restrictLaw p S i = p i / ∑ j ∈ S, p j :=
  ite_eq_left hi

theorem restrictLaw_of_not_mem (p : V → ℝ) {S : Finset V} {i : V} (hi : i ∉ S) :
    restrictLaw p S i = 0 :=
  ite_eq_right hi

/-- A restriction of a nonnegative vector is nonnegative. -/
theorem restrictLaw_nonneg {p : V → ℝ} (hp : ∀ a, 0 ≤ p a) (S : Finset V) (i : V) :
    0 ≤ restrictLaw p S i := by
  unfold restrictLaw
  split
  · exact div_nonneg (hp i) (sum_nonneg fun j _ => hp j)
  · exact le_rfl

/-- The total mass of a restriction is one when the kept mass is nonzero. -/
theorem sum_restrictLaw [Fintype V] (p : V → ℝ) (S : Finset V) (h : ∑ j ∈ S, p j ≠ 0) :
    ∑ i, restrictLaw p S i = 1 := by
  simp only [restrictLaw, sum_ite_mem, univ_inter, ← sum_div, div_self h]

/-- A nonnegative vector restricted to a kept set of positive mass is a probability
vector. -/
theorem isProbVec_restrictLaw [Fintype V] {p : V → ℝ} (hp : ∀ a, 0 ≤ p a) {S : Finset V}
    (mass : 0 < ∑ j ∈ S, p j) : IsProbVec (restrictLaw p S) :=
  ⟨restrictLaw_nonneg hp S, sum_restrictLaw p S mass.ne'⟩

/-- Restricting to `T` and then to `S ⊆ T` is restricting to `S`, when the mass kept by
`T` is nonzero. -/
theorem restrictLaw_restrictLaw (p : V → ℝ) {S T : Finset V} (hST : S ⊆ T)
    (hT : ∑ j ∈ T, p j ≠ 0) : restrictLaw (restrictLaw p T) S = restrictLaw p S := by
  funext i
  by_cases hi : i ∈ S
  · have mass : ∑ j ∈ S, restrictLaw p T j = (∑ j ∈ S, p j) / ∑ j ∈ T, p j := by
      rw [sum_div]
      exact sum_congr rfl fun j hj => restrictLaw_of_mem p (hST hj)
    rw [restrictLaw_of_mem _ hi, restrictLaw_of_mem _ hi, mass,
      restrictLaw_of_mem p (hST hi), div_div_div_cancel_right₀ hT]
  · rw [restrictLaw_of_not_mem _ hi, restrictLaw_of_not_mem _ hi]

/-- Restricting a probability vector to every outcome returns it. -/
theorem restrictLaw_univ [Fintype V] {p : V → ℝ} (hp : IsProbVec p) :
    restrictLaw p univ = p := by
  funext i
  rw [restrictLaw_of_mem p (mem_univ i), hp.2, div_one]

omit [DecidableEq V] in
/-- The outcomes to which `p` gives positive mass. -/
def positiveSupport [Fintype V] (p : V → ℝ) : Finset V := by
  classical exact univ.filter fun a => 0 < p a

omit [DecidableEq V] in
@[simp] theorem mem_positiveSupport [Fintype V] (p : V → ℝ) (a : V) :
    a ∈ positiveSupport p ↔ 0 < p a := by
  classical simp [positiveSupport]

end

end WhichStep.Basic.Probability

end

section

/-! ## Exchanging some coordinates of two vectors -/

namespace WhichStep.Basic.Probability

variable {I : Type*} [DecidableEq I] {W : I → Type*}

/-- Exchange the coordinates outside `S` of two vectors. -/
def exchangeOutside (S : Finset I) : Equiv.Perm ((∀ i, W i) × ∀ i, W i) :=
  Function.Involutive.toPerm (fun z => (S.piecewise z.1 z.2, S.piecewise z.2 z.1)) fun z =>
    Prod.ext (funext fun i => by by_cases h : i ∈ S <;> simp [h])
      (funext fun i => by by_cases h : i ∈ S <;> simp [h])

theorem exchangeOutside_apply (S : Finset I) (z : (∀ i, W i) × ∀ i, W i) :
    exchangeOutside S z = (S.piecewise z.1 z.2, S.piecewise z.2 z.1) := rfl

variable [Fintype I] [∀ i, Fintype (W i)] {p q : ∀ i, W i → ℝ} {f g : (∀ i, W i) → ℝ}
  {S T : Finset I}

/-- **Separate coordinates are independent.** Let two functions of a random vector with independent
coordinates look at different coordinates. Then the mean of their product is the product of their
means. -/
theorem sum_tensor_mul_mul (hp : IsRowNormalized p) (disj : Disjoint S T) (hf : DependsOn f S)
    (hg : DependsOn g T) : ∑ w, tensor p w * (f w * g w) =
      (∑ w, tensor p w * f w) * ∑ w, tensor p w * g w := by
  have one : ∑ w, tensor p w = 1 := tensor_normalized p hp
  calc ∑ w, tensor p w * (f w * g w)
      = ∑ z : (∀ i, W i) × ∀ i, W i, tensor p z.1 * tensor p z.2 * (f z.1 * g z.1) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun w _ => ?_
        simp only [mul_right_comm _ _ (f w * g w)]
        rw [← Finset.mul_sum, one, mul_one]
    _ = ∑ z : (∀ i, W i) × ∀ i, W i, tensor p z.1 * tensor p z.2 * (f z.1 * g z.2) := by
        rw [← Equiv.sum_comp (exchangeOutside S)]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [exchangeOutside_apply, hf (y := z.1) fun i hi => S.piecewise_eq_of_mem _ _ hi,
          hg (x := S.piecewise z.1 z.2) (y := z.2) fun i hi => S.piecewise_eq_of_notMem _ _ fun h =>
            Finset.disjoint_left.1 disj h hi]
        simp only [tensor, ← Finset.prod_mul_distrib]
        refine congrArg (· * _) (Finset.prod_congr rfl fun i _ => ?_)
        by_cases hi : i ∈ S <;> simp [hi, mul_comm]
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
        ring

end WhichStep.Basic.Probability

end

section

/-! ## Applying a map to a mixture of finite laws -/

namespace WhichStep.Basic.Probability

open Finset

noncomputable section

variable {I W : Type*} [Fintype I]
variable [Fintype W]

/-- Pushing an output law forward is the output law of the pushed rows. -/
theorem pushMass_mixRows {A : Type*} [DecidableEq A] (w : I → ℝ) (K : I → W → ℝ)
    (f : W → A) : pushMass f (mixRows w K) = mixRows w (fun i => pushMass f (K i)) := by
  funext a
  simp only [pushMass, mixRows, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  split_ifs <;> simp

end

end WhichStep.Basic.Probability

end

section

/-! ## Finite transport duality

* `IsCoupling.reward_le_potentials`: weak duality.
* `exists_coupling_reward_ge_iff`: the threshold form; a coupling reaches a
  threshold exactly when every dominating pair is worth at least the threshold.
  `exists_coupling_reward_ge_iff_column_prices` eliminates the row potentials by
  taking the best net reward in each row.

The statements allow unnormalised masses, including zero mass and empty types.
-/

namespace WhichStep.Basic.Probability

open scoped BigOperators
open Set

variable {X Y : Type*} [Fintype X] [Fintype Y]

section Weak

variable {p : X → ℝ} {q : Y → ℝ} {J : X → Y → ℝ}

private theorem weighted_columns (J : X → Y → ℝ) (v : Y → ℝ) :
    (∑ y, (∑ x, J x y) * v y) = ∑ x, ∑ y, J x y * v y := by
  simp_rw [Finset.sum_mul]
  exact Finset.sum_comm

/-- The expected value of `u x + v y` under a coupling depends only on the
marginals. -/
theorem IsCoupling.sum_potentials (hJ : IsCoupling p q J) (u : X → ℝ) (v : Y → ℝ) :
    ∑ x, ∑ y, J x y * (u x + v y) = ∑ x, p x * u x + ∑ y, q y * v y := by
  simp only [mul_add, Finset.sum_add_distrib]
  rw [← weighted_columns]
  simp_rw [← Finset.sum_mul, hJ.row, hJ.col]

/-- Weak duality: a dominating pair of potentials bounds the expected reward of
every coupling. -/
theorem IsCoupling.reward_le_potentials (hJ : IsCoupling p q J) (reward : X → Y → ℝ)
    {u : X → ℝ} {v : Y → ℝ} (dominates : ∀ x y, reward x y ≤ u x + v y) :
    ∑ x, ∑ y, J x y * reward x y ≤ ∑ x, p x * u x + ∑ y, q y * v y := by
  rw [← hJ.sum_potentials u v]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (dominates x y) (hJ.nonneg x y)

/-- Weak duality for lower potentials. -/
theorem IsCoupling.potentials_le_reward (hJ : IsCoupling p q J) (reward : X → Y → ℝ)
    {u : X → ℝ} {v : Y → ℝ} (below : ∀ x y, u x + v y ≤ reward x y) :
    ∑ x, p x * u x + ∑ y, q y * v y ≤ ∑ x, ∑ y, J x y * reward x y := by
  rw [← hJ.sum_potentials u v]
  exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (below x y) (hJ.nonneg x y)

end Weak

section Threshold

private def rowTables (p : X → ℝ) : Set (X → Y → ℝ) :=
  {J | (∀ x y, 0 ≤ J x y) ∧ ∀ x, ∑ y, J x y = p x}

omit [Fintype X] in
private theorem rowTables_compact (p : X → ℝ) :
    IsCompact (rowTables (Y := Y) p) := by
  let box := Set.pi (Set.univ : Set X) (fun x =>
    Set.pi (Set.univ : Set Y) (fun _ => Set.Icc 0 (p x)))
  have compactBox : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have closedRows : IsClosed (rowTables (Y := Y) p) := by
    rw [show rowTables (Y := Y) p =
      (⋂ x : X, ⋂ y : Y, {J : X → Y → ℝ | 0 ≤ J x y}) ∩
        (⋂ x : X, {J : X → Y → ℝ | ∑ y, J x y = p x}) from by
          ext J
          simp [rowTables]]
    refine (isClosed_iInter fun x => isClosed_iInter fun y => ?_).inter
      (isClosed_iInter fun x => ?_)
    · apply isClosed_le continuous_const
      fun_prop
    · apply isClosed_eq _ continuous_const
      fun_prop
  refine compactBox.of_isClosed_subset closedRows ?_
  intro J hJ
  change (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = p x) at hJ
  simp only [box, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro x y
  exact ⟨hJ.1 x y, (hJ.2 x) ▸ Finset.single_le_sum
    (fun z _ => hJ.1 x z) (Finset.mem_univ y)⟩

omit [Fintype X] in
private theorem rowTables_convex (p : X → ℝ) :
    Convex ℝ (rowTables (Y := Y) p) := by
  intro J hJ K hK a b ha hb hab
  change (∀ x y, 0 ≤ J x y) ∧ (∀ x, ∑ y, J x y = p x) at hJ
  change (∀ x y, 0 ≤ K x y) ∧ (∀ x, ∑ y, K x y = p x) at hK
  refine ⟨fun x y => add_nonneg (mul_nonneg ha (hJ.1 x y)) (mul_nonneg hb (hK.1 x y)),
    fun x => ?_⟩
  change (∑ y, (a * J x y + b * K x y)) = p x
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hJ.2 x, hK.2 x,
    ← add_mul, hab, one_mul]

private def transportProfile (reward : X → Y → ℝ) :
    (X → Y → ℝ) →ₗ[ℝ] (Y → ℝ) × ℝ where
  toFun J := (fun y => ∑ x, J x y, ∑ x, ∑ y, J x y * reward x y)
  map_add' J K := by
    apply Prod.ext
    · funext y
      change (∑ x, (J x y + K x y)) = (∑ x, J x y) + ∑ x, K x y
      rw [Finset.sum_add_distrib]
    · change (∑ x, ∑ y, (J x y + K x y) * reward x y) =
        (∑ x, ∑ y, J x y * reward x y) + ∑ x, ∑ y, K x y * reward x y
      simp only [add_mul, Finset.sum_add_distrib]
  map_smul' a J := by
    apply Prod.ext
    · funext y
      change (∑ x, a * J x y) = a * ∑ x, J x y
      rw [Finset.mul_sum]
    · change (∑ x, ∑ y, (a * J x y) * reward x y) = a * ∑ x, ∑ y, J x y * reward x y
      simp only [mul_assoc, Finset.mul_sum]

omit [Fintype X] in
private theorem profile_dual_coords [DecidableEq Y]
    (f : StrongDual ℝ ((Y → ℝ) × ℝ)) (z : Y → ℝ) (s : ℝ) :
    f (z, s) = (∑ y, z y * f (Pi.single y 1, 0)) + s * f (0, 1) := by
  have hz : (∑ y, z y • ((Pi.single y 1, 0) : (Y → ℝ) × ℝ)) = (z, 0) := by
    apply Prod.ext
    · funext y
      change LinearMap.fst ℝ (Y → ℝ) ℝ (∑ i, z i • (Pi.single i 1, 0)) y = z y
      rw [map_sum]
      simp [Pi.single_apply, Finset.sum_apply, mul_ite]
    · change LinearMap.snd ℝ (Y → ℝ) ℝ (∑ i, z i • (Pi.single i 1, 0)) = 0
      simp [map_sum]
  have hs : s • ((0, 1) : (Y → ℝ) × ℝ) = (0, s) := by simp
  calc
    f (z, s) = f ((z, 0) + (0, s)) := by simp
    _ = (∑ y, f (z y • ((Pi.single y 1, 0) : (Y → ℝ) × ℝ))) +
        f (s • ((0, 1) : (Y → ℝ) × ℝ)) := by rw [map_add, ← hz, ← hs, map_sum]
    _ = _ := by simp only [map_smul, smul_eq_mul]

/-- Threshold form of finite transport duality: a coupling reaches the reward
threshold exactly when every dominating pair of row and column potentials has
value at least the threshold. -/
theorem exists_coupling_reward_ge_iff {p : X → ℝ} {q : Y → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y) (hmass : ∑ x, p x = ∑ y, q y)
    (reward : X → Y → ℝ) (target : ℝ) :
    (∃ J, IsCoupling p q J ∧ target ≤ ∑ x, ∑ y, J x y * reward x y) ↔
      ∀ (u : X → ℝ) (v : Y → ℝ), (∀ x y, reward x y ≤ u x + v y) →
        target ≤ (∑ x, p x * u x) + ∑ y, q y * v y := by
  classical
  constructor
  · rintro ⟨J, hJ, hreward⟩ u v dominates
    exact hreward.trans (hJ.reward_le_potentials reward dominates)
  · intro dual
    obtain ⟨J₀, hJ₀⟩ := exists_coupling hp hq hmass
    by_cases hY : IsEmpty Y
    · have ht := dual 0 0 (fun _ y => isEmptyElim y)
      exact ⟨J₀, hJ₀, by simpa using ht⟩
    have : Nonempty Y := not_isEmpty_iff.mp hY
    by_contra infeasible
    let L := transportProfile reward
    let image := L '' rowTables p
    have compactImage : IsCompact image :=
      (rowTables_compact p).image L.continuous_of_finiteDimensional
    have convexImage : Convex ℝ image := (rowTables_convex p).linear_image L
    have outside : (q, target) ∉ image := by
      rintro ⟨J, ⟨nonneg, rows⟩, eq⟩
      exact infeasible ⟨J, ⟨nonneg, rows, congrFun (congrArg Prod.fst eq)⟩,
        (congrArg Prod.snd eq).ge⟩
    obtain ⟨f, bound, below, above⟩ :=
      geometric_hahn_banach_closed_point convexImage compactImage.isClosed outside
    let c := f (0, 1)
    let score (J : X → Y → ℝ) := ∑ x, ∑ y, J x y * reward x y
    have score₀ : score J₀ < target := lt_of_not_ge fun h => infeasible ⟨J₀, hJ₀, h⟩
    have eq₀ : L J₀ = (q, score J₀) := Prod.ext (funext hJ₀.col) rfl
    have sep₀ := (below _ ⟨J₀, ⟨hJ₀.nonneg, hJ₀.row⟩, rfl⟩).trans above
    rw [eq₀, profile_dual_coords f q (score J₀), profile_dual_coords f q target] at sep₀
    have hc : 0 < c := by
      have hm : 0 < (target - score J₀) * c := by
        rw [sub_mul]
        dsimp only [c]
        linarith
      exact pos_of_mul_pos_right hm (sub_nonneg.mpr score₀.le)
    let v (y : Y) := -f (Pi.single y 1, 0) / c
    have coeff (y : Y) : f (Pi.single y 1, 0) = -(c * v y) := by
      dsimp [v]
      field_simp
    have linear (z : Y → ℝ) (s : ℝ) : f (z, s) = c * (s - ∑ y, z y * v y) := by
      have hsum : (∑ y, z y * f (Pi.single y 1, 0)) = -(c * ∑ y, z y * v y) := by
        rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro y _
        rw [coeff y]
        ring
      rw [profile_dual_coords, hsum]
      change -(c * ∑ y, z y * v y) + s * c = c * (s - ∑ y, z y * v y)
      ring
    choose win hwin using fun x : X =>
      Finset.exists_max_image Finset.univ (fun y => reward x y - v y) Finset.univ_nonempty
    let u (x : X) := reward x (win x) - v (win x)
    have dominates (x : X) (y : Y) : reward x y ≤ u x + v y :=
      sub_le_iff_le_add.mp ((hwin x).2 y (Finset.mem_univ y))
    let J (x : X) (y : Y) := if y = win x then p x else 0
    have rowsJ : J ∈ rowTables p := by
      refine ⟨fun x y => ?_, fun x => ?_⟩
      · dsimp [J]
        split <;> simp [hp]
      · simp [J]
    have sep := (below _ ⟨J, rowsJ, rfl⟩).trans above
    change f ((fun y => ∑ x, J x y), score J) < f (q, target) at sep
    rw [linear _ (score J), linear q target, weighted_columns] at sep
    have gap := (mul_lt_mul_iff_right₀ hc).mp sep
    have net : score J - (∑ x, ∑ y, J x y * v y) = ∑ x, p x * u x := by
      dsimp [score]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_sub_distrib]
      simp [← mul_sub, J, ite_mul, u]
    rw [net] at gap
    linarith [dual u v dominates]

/-- With a nonempty column type, the least admissible row potential is the
largest net reward over columns after subtracting their prices. -/
theorem exists_coupling_reward_ge_iff_column_prices [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (hmass : ∑ x, p x = ∑ y, q y) (reward : X → Y → ℝ) (target : ℝ) :
    (∃ J, IsCoupling p q J ∧ target ≤ ∑ x, ∑ y, J x y * reward x y) ↔
      ∀ v : Y → ℝ, target ≤
        (∑ x, p x * Finset.univ.sup' Finset.univ_nonempty (fun y => reward x y - v y)) +
          ∑ y, q y * v y := by
  rw [exists_coupling_reward_ge_iff hp hq hmass]
  constructor
  · intro dual v
    exact dual _ v fun x y => sub_le_iff_le_add.mp
      (Finset.le_sup' (fun z => reward x z - v z) (Finset.mem_univ y))
  · intro dual u v dominates
    refine (dual v).trans (add_le_add (Finset.sum_le_sum fun x _ => ?_) le_rfl)
    exact mul_le_mul_of_nonneg_left ((Finset.sup'_le_iff _ _).mpr fun y _ =>
      sub_le_iff_le_add.mpr (dominates x y)) (hp x)

end Threshold

end WhichStep.Basic.Probability

end

section

/-! ## The uniform vector and the fair coin

`uniformVec α` puts mass `1 / |α|` on every point of a finite type. On a
nonempty type it is a probability vector, and its images under `toPMF` and
`toMeasure` are `uniformPMF α` and its measure.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory

variable (α : Type*) [Fintype α]

/-- The uniform vector on a finite type: mass `1 / |α|` at every point. -/
noncomputable def uniformVec : α → ℝ := fun _ => 1 / (Fintype.card α : ℝ)

variable {α}

@[simp] theorem uniformVec_apply (a : α) : uniformVec α a = 1 / (Fintype.card α : ℝ) := rfl

theorem isProbVec_uniformVec [Nonempty α] : IsProbVec (uniformVec α) := isProbVec_uniform

theorem uniformVec_pos [Nonempty α] (a : α) : 0 < uniformVec α a := by
  simp [Fintype.card_pos]

/-- The uniform vector read as a `PMF` is the uniform law. -/
theorem toPMF_uniformVec [Nonempty α] :
    toPMF (uniformVec α) isProbVec_uniformVec = uniformPMF α := by
  ext a
  rw [toPMF_apply, uniformPMF_apply, uniformVec_apply, one_div,
    ENNReal.ofReal_inv_of_pos (by exact_mod_cast Fintype.card_pos), ENNReal.ofReal_natCast]

/-- The atom masses of the uniform law are the uniform vector. -/
theorem ofPMF_uniformPMF [Nonempty α] : ofPMF (uniformPMF α) = uniformVec α := by
  rw [← toPMF_uniformVec, ofPMF_toPMF]

/-- The fair coin as a real vector on `Bool`. -/
noncomputable def fairCoin (_ : Bool) : ℝ := 1 / 2

@[simp] theorem fairCoin_apply (b : Bool) : fairCoin b = 1 / 2 := rfl

/-- The fair coin is the uniform vector on `Bool`. -/
theorem fairCoin_eq_uniformVec : fairCoin = uniformVec Bool := by
  funext b; simp

theorem isProbVec_fairCoin : IsProbVec fairCoin :=
  fairCoin_eq_uniformVec ▸ isProbVec_uniformVec

end WhichStep.Basic.Probability

end

section

/-! ## Bernoulli vectors, the fair coin and Mathlib's Bernoulli measure

* `bernoulliVec_half`: the fair coin is the Bernoulli law with parameter `1/2`.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory

noncomputable section

/-- The fair coin is the Bernoulli law with parameter `1/2`. -/
theorem bernoulliVec_half : bernoulliVec (1 / 2) = fairCoin := by
  funext b
  cases b <;> norm_num [bernoulliVec]

/-- The atom masses of Mathlib's Bernoulli measure on `Bool` are the entries
of `bernoulliVec`. -/
theorem measureReal_bernoulliMeasure_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = bernoulliVec p b := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton false)
      (by simp) (by simp)
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton true)
      (by simp) (by simp)

end

end WhichStep.Basic.Probability

end

section

/-! ## Algebra of uniform laws

Facts about the uniform vector `uniformVec` and the uniform `PMF` `uniformPMF` on
finite types.

* Pushing forward. A map whose fibres all have the same positive size carries the
  uniform law to the uniform law (`pushMass_uniformVec_of_card_fiber`); in general
  the image mass of `b` is the fibre size over `|α|` (`pushMass_uniformVec_apply`).
  Instances: an equivalence (`pushMass_uniformVec_equiv`), `Bool.not`, the two
  projections of a product (`pushMass_fst_uniformVec`, `pushMass_snd_uniformVec`)
  and the restriction of a dependent function to the coordinates satisfying a
  predicate (`pushMass_restrict_uniformVec`).
-/

namespace WhichStep.Basic.Probability

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

section Vector

omit [Fintype β] in
/-- The image mass of the uniform vector at `b` is the fibre size over `|α|`. -/
theorem pushMass_uniformVec_apply [DecidableEq β] (f : α → β) (b : β) :
    pushMass f (uniformVec α) b = (univ.filter (fun a => f a = b)).card / (Fintype.card α : ℝ) := by
  rw [pushMass, ← Finset.sum_filter]
  simp only [uniformVec_apply, Finset.sum_const, nsmul_eq_mul]
  ring

/-- A map whose fibres all have the same positive size carries the uniform law to
the uniform law. -/
theorem pushMass_uniformVec_of_card_fiber [DecidableEq β] (f : α → β) {c : ℕ} (hc : 0 < c)
    (fiber : ∀ b, (univ.filter (fun a => f a = b)).card = c) :
    pushMass f (uniformVec α) = uniformVec β := by
  have card : Fintype.card α = c * Fintype.card β := by
    rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := f) (t := univ)
      (fun _ _ => Finset.mem_univ _), Finset.sum_congr rfl (fun b _ => fiber b),
      Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
  have hc' : (c : ℝ) ≠ 0 := by exact_mod_cast hc.ne'
  funext b
  rw [pushMass_uniformVec_apply, fiber, uniformVec_apply, card, Nat.cast_mul, ← div_div,
    div_self hc']

/-- An equivalence carries the uniform vector to the uniform vector. -/
theorem pushMass_uniformVec_equiv [DecidableEq β] (e : α ≃ β) :
    pushMass e (uniformVec α) = uniformVec β :=
  pushMass_uniformVec_of_card_fiber e one_pos fun b =>
    Finset.card_eq_one.2 ⟨e.symm b, by ext a; simp [Equiv.eq_symm_apply]⟩

/-- The uniform vector on a product is the product of the uniform vectors. -/
theorem uniformVec_prod_apply (z : α × β) :
    uniformVec (α × β) z = uniformVec α z.1 * uniformVec β z.2 := by
  simp only [uniformVec_apply, Fintype.card_prod, Nat.cast_mul, one_div, mul_inv]

/-- The first marginal of the uniform vector on a product is uniform. -/
theorem pushMass_fst_uniformVec [DecidableEq α] [Nonempty β] :
    pushMass Prod.fst (uniformVec (α × β)) = uniformVec α := by
  funext a
  rw [pushMass_uniformVec_apply]
  have fiber : (univ.filter (fun z : α × β => z.1 = a)).card = Fintype.card β := by
    rw [show univ.filter (fun z : α × β => z.1 = a) = ({a} : Finset α) ×ˢ (univ : Finset β) by
      ext ⟨x, y⟩; simp [eq_comm]]
    simp
  have hβ : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [fiber, Fintype.card_prod, uniformVec_apply, Nat.cast_mul, mul_comm, ← div_div,
    div_self hβ]

/-- The second marginal of the uniform vector on a product is uniform. -/
theorem pushMass_snd_uniformVec [DecidableEq β] [Nonempty α] :
    pushMass Prod.snd (uniformVec (α × β)) = uniformVec β := by
  classical
  have h : (Prod.snd : α × β → β) = Prod.fst ∘ Equiv.prodComm α β := rfl
  rw [h, ← pushMass_comp, pushMass_uniformVec_equiv, pushMass_fst_uniformVec]

/-- The uniform law on a finite product of finite types is the product of the
coordinate uniform laws. -/
theorem tensor_uniformVec {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] : tensor (fun i => uniformVec (V i)) = uniformVec (∀ i, V i) := by
  funext r
  simp only [tensor, uniformVec_apply, Fintype.card_pi, Nat.cast_prod, one_div,
    Finset.prod_inv_distrib]

/-- Restricting a uniformly drawn dependent function to the coordinates satisfying
a predicate gives a uniformly drawn function on those coordinates. -/
theorem pushMass_restrict_uniformVec {ι : Type*} [Fintype ι] [DecidableEq ι] {V : ι → Type*}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)] (P : ι → Prop)
    [DecidablePred P] :
    pushMass (fun (w : ∀ i, V i) (i : {i // P i}) => w i) (uniformVec (∀ i, V i)) =
      uniformVec (∀ i : {i // P i}, V i) := by
  let e := Equiv.piEquivPiSubtypeProd P V
  have hcomp : (fun (w : ∀ i, V i) (i : {i // P i}) => w i) = Prod.fst ∘ e := rfl
  rw [hcomp, ← pushMass_comp, pushMass_uniformVec_equiv, pushMass_fst_uniformVec]

end Vector

section PMF

variable [Nonempty α] [Nonempty β]

private theorem uniformPMF_ext_ofPMF {γ : Type*} [Fintype γ] [Nonempty γ] {μ : PMF γ}
    (h : ofPMF μ = uniformVec γ) : μ = uniformPMF γ :=
  ofPMF_injective (h.trans ofPMF_uniformPMF.symm)

/-- An equivalence carries the uniform `PMF` to the uniform `PMF`. -/
theorem uniformPMF_map_equiv (e : α ≃ β) : (uniformPMF α).map e = uniformPMF β := by
  classical
  exact uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_uniformVec_equiv])

/-- The uniform `PMF` gives a finite set its size over `|α|`. -/
theorem toMeasure_real_uniformPMF_apply [MeasurableSpace α] (s : Set α) (hs : MeasurableSet s)
    [Fintype s] :
    (uniformPMF α).toMeasure.real s = Fintype.card s / Fintype.card α := by
  rw [MeasureTheory.measureReal_def, toMeasure_uniformPMF_apply s hs, ENNReal.toReal_div,
    ENNReal.toReal_natCast, ENNReal.toReal_natCast]

/-- A fibre of size at most `m` has uniform mass at most `m / |α|`. -/
theorem toMeasure_real_uniformPMF_fiber_le [MeasurableSpace α] [DiscreteMeasurableSpace α]
    {B : Type*} (f : α → B) (b : B) (m : ℕ) [Fintype {u : α // f u = b}]
    (size : Fintype.card {u : α // f u = b} ≤ m) :
    (uniformPMF α).toMeasure.real (f ⁻¹' {b}) ≤ (m : ℝ) / Fintype.card α := by
  let _ : Fintype ↑(f ⁻¹' {b} : Set α) := ‹Fintype {u : α // f u = b}›
  rw [toMeasure_real_uniformPMF_apply _ MeasurableSet.of_discrete]
  exact div_le_div_of_nonneg_right (by exact_mod_cast size) (by positivity)

/-- The first marginal of the uniform `PMF` on a product is uniform. -/
theorem uniformPMF_map_fst : (uniformPMF (α × β)).map Prod.fst = uniformPMF α := by
  classical
  exact uniformPMF_ext_ofPMF (by rw [ofPMF_map, ofPMF_uniformPMF, pushMass_fst_uniformVec])

end PMF

end WhichStep.Basic.Probability

end

section

/-! ## Wald's identity for stopped costs

A run pays a cost `x i` in round `i` only on the event `A i` that round `i` happens. The expected
total cost is the sum over the rounds of the cost paid on that event (`wald_lintegral_eq`), in
`ℝ≥0∞`, with no integrability and no independence.

* `lintegral_retryCost_eq`: **retry loops.** Attempts are independent with law `ν`; attempt `i` runs
  when every earlier attempt missed the acceptance event `C`, and costs `ℓ`. Then the expected total
  cost is exactly `(∫ ℓ dν) / ν(C)`: the mean number of attempts `1/ν(C)` times the mean cost of one
  attempt, although an attempt's cost and its acceptance may be dependent.

Wald's identity is from A. Wald, *Sequential Analysis* (1947), and *On cumulative sums of random
variables*, Annals of Mathematical Statistics 15 (1944).
-/

namespace WhichStep.Basic.Probability

open MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

/-! ### The identity -/

/-- **Wald's identity, general form.** For measurable round events `A i` and costs `x i`
measurable on them, the expected total cost is the sum over rounds of the cost paid on the
round's event. -/
theorem wald_lintegral_eq {ι : Type*} [Countable ι] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {x : ι → Ω → ℝ≥0∞}
    (hx : ∀ i, AEMeasurable (x i) (μ.restrict (A i))) :
    ∫⁻ ω, ∑' i, (A i).indicator (x i) ω ∂μ = ∑' i, ∫⁻ ω in A i, x i ω ∂μ := by
  rw [lintegral_tsum fun i => (aemeasurable_indicator_iff (hA i)).2 (hx i)]
  exact tsum_congr fun i => lintegral_indicator (hA i) _

/-! ### Retry loops -/

/-- The event that every attempt before attempt `i` missed `C`: attempt `i` is run. -/
def retryRuns {X : Type*} (C : Set X) (i : ℕ) : Set (ℕ → X) :=
  {ω | ∀ j < i, ω j ∉ C}

theorem retryRuns_eq_pi {X : Type*} (C : Set X) (i : ℕ) :
    retryRuns C i = Set.pi (↑(Finset.range i)) fun _ => Cᶜ := by
  ext ω
  simp [retryRuns]

theorem measurableSet_retryRuns {X : Type*} [MeasurableSpace X] {C : Set X}
    (hC : MeasurableSet C) (i : ℕ) : MeasurableSet (retryRuns C i) := by
  rw [retryRuns_eq_pi]
  exact MeasurableSet.pi (Finset.range i).countable_toSet fun _ _ => hC.compl

/-- Under iid attempts, all of the first `i` attempts miss `C` with probability `ν(Cᶜ)^i`. -/
theorem infinitePi_retryRuns {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {C : Set X} (hC : MeasurableSet C) (i : ℕ) :
    Measure.infinitePi (fun _ : ℕ => ν) (retryRuns C i) = ν Cᶜ ^ i := by
  rw [retryRuns_eq_pi]
  exact (Measure.infinitePi_pi (μ := fun _ : ℕ => ν) (s := Finset.range i)
    (t := fun _ => Cᶜ) fun _ _ => hC.compl).trans (by simp)

/-- The cost of attempt `i` is independent of whether attempt `i` is run. -/
theorem lintegral_retryRuns_mul {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {C : Set X} (hC : MeasurableSet C) {ℓ : X → ℝ≥0∞}
    (hℓ : Measurable ℓ) (i : ℕ) :
    ∫⁻ ω in retryRuns C i, ℓ (ω i) ∂Measure.infinitePi (fun _ : ℕ => ν) =
      ν Cᶜ ^ i * ∫⁻ x, ℓ x ∂ν := by
  classical
  have indep := (iIndepFun_infinitePi (P := fun _ : ℕ => ν) (X := fun _ x => x)
    (fun _ => measurable_id)).indepFun_finset (Finset.range i) {i}
    (Finset.disjoint_singleton_right.mpr (by simp)) (fun j => measurable_pi_apply j)
  let φ : (Finset.range i → X) → ℝ≥0∞ :=
    (Set.univ.pi fun _ => Cᶜ).indicator 1
  let ψ : (({i} : Finset ℕ) → X) → ℝ≥0∞ := fun y => ℓ (y ⟨i, Finset.mem_singleton_self i⟩)
  have hφ : Measurable φ :=
    measurable_one.indicator (MeasurableSet.univ_pi fun _ => hC.compl)
  have hψ : Measurable ψ := hℓ.comp (measurable_pi_apply _)
  have ind := indep.comp hφ hψ
  have split : ∀ ω : ℕ → X, (retryRuns C i).indicator (fun ω => ℓ (ω i)) ω =
      (φ ∘ fun ω (j : Finset.range i) => ω j) ω * (ψ ∘ fun ω (j : ({i} : Finset ℕ)) => ω j) ω := by
    intro ω
    by_cases h : ω ∈ retryRuns C i
    · have h' : (fun j : Finset.range i => ω j) ∈ Set.univ.pi fun _ => Cᶜ :=
        fun j _ => h j (Finset.mem_range.mp j.2)
      simp [φ, ψ, Set.indicator_of_mem h, Set.indicator_of_mem h']
    · have h' : (fun j : Finset.range i => ω j) ∉ Set.univ.pi fun _ => Cᶜ := by
        intro hm
        exact h fun j hj => hm ⟨j, Finset.mem_range.mpr hj⟩ (Set.mem_univ _)
      simp [φ, ψ, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
  have mul := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun
      (hφ.comp (by fun_prop)) (hψ.comp (by fun_prop)) ind
  simp only [Pi.mul_apply] at mul
  rw [← lintegral_indicator (measurableSet_retryRuns hC i), lintegral_congr split, mul]
  congr 1
  · have hφ' : ∀ ω : ℕ → X, (φ ∘ fun ω (j : Finset.range i) => ω j) ω =
        (retryRuns C i).indicator 1 ω := by
      intro ω
      by_cases h : ω ∈ retryRuns C i
      · have h' : (fun j : Finset.range i => ω j) ∈ Set.univ.pi fun _ => Cᶜ :=
          fun j _ => h j (Finset.mem_range.mp j.2)
        simp [φ, Set.indicator_of_mem h, Set.indicator_of_mem h']
      · have h' : (fun j : Finset.range i => ω j) ∉ Set.univ.pi fun _ => Cᶜ := by
          intro hm
          exact h fun j hj => hm ⟨j, Finset.mem_range.mpr hj⟩ (Set.mem_univ _)
        simp [φ, Set.indicator_of_notMem h, Set.indicator_of_notMem h']
    rw [lintegral_congr hφ', lintegral_indicator_one (measurableSet_retryRuns hC i),
      infinitePi_retryRuns ν hC i]
  · change ∫⁻ ω, ℓ (ω i) ∂(Measure.infinitePi fun _ : ℕ => ν) = _
    rw [← lintegral_map hℓ (measurable_pi_apply i), Measure.infinitePi_map_eval]

/-- **Wald's identity for a retry loop.** Attempts `ω 0, ω 1, …` are iid with law `ν`;
attempt `i` is run when every earlier attempt missed the acceptance event `C`, and costs
`ℓ (ω i)`. The expected total cost is `(∫ ℓ dν) / ν(C)`: the mean number of attempts
`1 / ν(C)` times the mean cost of one attempt. The cost of an attempt may depend on whether
it is accepted. When `ν(C) = 0` both sides are `∞` unless `ℓ = 0` almost everywhere. -/
theorem lintegral_retryCost_eq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {C : Set X} (hC : MeasurableSet C) {ℓ : X → ℝ≥0∞}
    (hℓ : Measurable ℓ) :
    ∫⁻ ω, ∑' i, (retryRuns C i).indicator (fun ω => ℓ (ω i)) ω
        ∂Measure.infinitePi (fun _ : ℕ => ν) = (∫⁻ x, ℓ x ∂ν) / ν C := by
  rw [wald_lintegral_eq (x := fun i ω => ℓ (ω i)) (measurableSet_retryRuns hC) fun i =>
      ((hℓ.comp (measurable_pi_apply i)).aemeasurable)]
  simp_rw [lintegral_retryRuns_mul ν hC hℓ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, prob_compl_eq_one_sub hC,
    ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one, div_eq_mul_inv, mul_comm]

/-- **Expected number of attempts.** With iid attempts, the number of attempts up to and
including the first one in `C` has mean `1 / ν(C)`. -/
theorem lintegral_retryCount_eq {X : Type*} [MeasurableSpace X] (ν : Measure X)
    [IsProbabilityMeasure ν] {C : Set X} (hC : MeasurableSet C) :
    ∫⁻ ω, ∑' i, (retryRuns C i).indicator (1 : (ℕ → X) → ℝ≥0∞) ω
        ∂Measure.infinitePi (fun _ : ℕ => ν) = (ν C)⁻¹ := by
  have h := lintegral_retryCost_eq ν hC (ℓ := fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_div] at h
  rw [← h]
  rfl

end WhichStep.Basic.Probability

end
