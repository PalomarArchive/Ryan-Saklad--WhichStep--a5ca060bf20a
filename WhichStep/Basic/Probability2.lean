module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.NumberTheory.ZetaValues
public import WhichStep.Basic.Choice
public import WhichStep.Basic.Combinatorics
public import WhichStep.Basic.Decision
public import WhichStep.Basic.Sequence
public import WhichStep.Basic.Symmetry

/-! # Finite laws, couplings and tail bounds, part 2 -/

@[expose] public section

section

/-! ## The mean over the value of one variable

A random vector has independent coordinates with the laws `π i`. `meanOver` takes the mean of a
function over the value of one coordinate and leaves the other ones as they are.
-/

namespace WhichStep.Basic.Probability

open Finset Function
open Decision

variable {I : Type*} [DecidableEq I] {V : I → Type*} [∀ i, Fintype (V i)] {π : ∀ i, V i → ℝ}
  {f g : (∀ i, V i) → ℝ} {S : Set I} {i : I}

/-! ### The mean over the value of one variable -/

/-- The mean of `f` over the value of the variable `i`, which is drawn with the law `π i`. All other
variables keep their values from `x`. -/
def meanOver (π : ∀ i, V i → ℝ) (i : I) (f : (∀ i, V i) → ℝ) (x : ∀ i, V i) : ℝ :=
  expectation (π i) fun c => f (update x i c)

/-! ### Means over all variables -/

section Tensor

variable [Fintype I]

omit [∀ i, Fintype (V i)] in
/-- The weight of an assignment in which the variable `i` has got the value `c`. -/
theorem tensor_update (π : ∀ i, V i → ℝ) (x : ∀ i, V i) (i : I) (c : V i) :
    tensor π (update x i c) = π i c * ∏ j ∈ univ \ {i}, π j (x j) := by
  simp only [tensor, apply_update (fun j => π j) x i c]
  exact prod_update_of_mem (mem_univ i) _ _

/-- To take the mean of `f`, one can first take the mean over the value of one variable. -/
theorem expectation_meanOver (one : ∑ c, π i c = 1) (f : (∀ i, V i) → ℝ) :
    expectation (tensor π) (meanOver π i f) = expectation (tensor π) f := by
  -- exchange the value of `i` in `x` with a new value
  let swap (z : V i × ∀ j, V j) : V i × ∀ j, V j := (z.2 i, update z.2 i z.1)
  have twice : Involutive swap := fun z => by simp [swap]
  let F (z : V i × ∀ j, V j) : ℝ := π i z.1 * (tensor π z.2 * f z.2)
  have new (c : V i) (x : ∀ j, V j) :
      F (swap (c, x)) = tensor π x * (π i c * f (update x i c)) := by
    have old := tensor_update π x i (x i)
    rw [update_eq_self] at old
    simp only [F, swap, tensor_update, old]
    ring
  calc expectation (tensor π) (meanOver π i f) = ∑ c, ∑ x, F (swap (c, x)) := by
        rw [sum_comm]
        simp only [new, ← mul_sum]
        rfl
    _ = ∑ z, F z := by
        rw [← Fintype.sum_prod_type (fun z => F (swap z))]
        exact Equiv.sum_comp twice.toPerm F
    _ = expectation (tensor π) f := by
        rw [Fintype.sum_prod_type]
        simp only [F, ← mul_sum, ← sum_mul, one, one_mul]
        rfl

/-- If `g` does not depend on the variable `i`, and `f` has mean zero over the value of `i`, their
product has mean zero. -/
theorem expectation_mul_eq_zero (one : ∑ c, π i c = 1) (hg : DependsOn g S) (hi : i ∉ S)
    (hf : ∀ x, meanOver π i f x = 0) : expectation (tensor π) (fun x => g x * f x) = 0 := by
  have same (x : ∀ i, V i) (c : V i) : g (update x i c) = g x :=
    hg fun j hj => update_of_ne (ne_of_mem_of_not_mem hj hi) _ _
  have zero (x : ∀ i, V i) : meanOver π i (fun x => g x * f x) x = 0 := by
    have := hf x
    simp only [meanOver] at this
    simp only [meanOver, same, expectation_const_mul, this, mul_zero]
  rw [← expectation_meanOver one]
  simp [expectation, zero]

end Tensor

end WhichStep.Basic.Probability

end

section

/-! ## Variables that are drawn one after the other -/

namespace WhichStep.Basic.Probability

open Finset Function
open Decision

variable {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)]

/-- A function of one of several independent variables has the mean that it has under the law of
this variable. -/
theorem expectation_eval_tensor {π : ∀ i, A i → ℝ} (one : IsRowNormalized π) (i : ι)
    (g : A i → ℝ) : expectation (tensor π) (fun v => g (v i)) = expectation (π i) g := by
  rw [← expectation_meanOver (one i)]
  have : meanOver π i (fun v => g (v i)) = fun _ => expectation (π i) g := by
    funext v
    simp only [meanOver, update_self]
  rw [this, expectation_const_of_sum (tensor_normalized _ one)]

end WhichStep.Basic.Probability

end

section

/-! ## Sums of fixed numbers with random signs

Finitely many fixed numbers `c i` get fair and independent signs. The sum with these signs is
`∑ i, c i * boolSign (u i)`, where `u` is uniform on `ι → Bool`.

* `expectation_uniformVec_sign_sum_sq`: the mean square of the sum is `∑ i, c i ^ 2`.
* `expectation_uniformVec_cos_sign_sum`: the mean of the cosine of the sum is `∏ i, cos (c i)`.
* `expectation_uniformVec_abs_sign_sum_le`: the mean absolute value of the sum is at most
  `√(2 / π)` times the root of `∑ i, c i ^ 2`, plus the largest `|c i|`.

For a normal variable with mean zero and the same variance, the mean absolute value is the first
term of this bound. The second term cannot be dropped. A sum with a single number `c` has the mean
absolute value `|c|`, and this is more than `√(2 / π) * |c|` unless `c` is zero.

The proof of the bound uses cosines. For `|y| ≤ 2 * π` the value `|y| - y ^ 2 / (2 * π)` is the sum
of `2 / π * (1 - cos (k * y)) / k ^ 2` over all `k ≥ 1`. Here `y` is a small multiple of the sum
with random signs. Its square has a small mean, and the means of the cosines are products of
cosines. These products are close to the values for a normal variable.
-/

namespace WhichStep.Basic.Probability

open Finset MeasureTheory ProbabilityTheory Real
open Choice Decision

/-! ### The absolute value as a sum of cosines -/

/-- One term of the sum of cosines for the absolute value. -/
private noncomputable def cosTerm (k : ℕ) (y : ℝ) : ℝ :=
  (1 - cos ((k + 1 : ℕ) * y)) / ((k + 1 : ℕ) : ℝ) ^ 2

/-- The first `K` terms of the sum of cosines for the absolute value. -/
private noncomputable def cosSum (K : ℕ) (y : ℝ) : ℝ := 2 / π * ∑ k ∈ range K, cosTerm k y

private theorem hasSum_cosTerm {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 2 * π) :
    HasSum (fun k => cosTerm k y) (π * y / 2 - y ^ 2 / 4) := by
  have two_pi : 0 < 2 * π := by positivity
  have hx : y / (2 * π) ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, (div_le_one two_pi).2 h1⟩
  have value : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli 2)).eval (y / (2 * π)) =
      (y / (2 * π)) ^ 2 - y / (2 * π) + 1 / 6 := by
    simp only [Polynomial.bernoulli, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      Polynomial.map_add, Polynomial.map_monomial, Polynomial.eval_add, Polynomial.eval_monomial,
      _root_.bernoulli_one, bernoulli_eq_bernoulli'_of_ne_one zero_ne_one, bernoulli'_zero,
      bernoulli_eq_bernoulli'_of_ne_one (by decide : 2 ≠ 1), bernoulli'_two]
    norm_num
    ring
  have shifted := (hasSum_nat_add_iff' 1).2
    (hasSum_zeta_two.sub (hasSum_one_div_nat_pow_mul_cos one_ne_zero hx))
  convert shifted using 1
  · funext k
    have : 2 * π * ((k + 1 : ℕ) : ℝ) * (y / (2 * π)) = ((k + 1 : ℕ) : ℝ) * y := by field_simp
    rw [cosTerm, mul_one, this]
    ring
  · rw [mul_one, value]
    simp only [Finset.sum_range_one, Nat.cast_zero, Nat.factorial]
    norm_num
    field_simp
    ring

private theorem cosTerm_nonneg (k : ℕ) (y : ℝ) : 0 ≤ cosTerm k y :=
  div_nonneg (sub_nonneg.2 (cos_le_one _)) (sq_nonneg _)

private theorem cosTerm_le (k : ℕ) (y : ℝ) : cosTerm k y ≤ 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
  div_le_div_of_nonneg_right (by linarith [neg_one_le_cos ((k + 1 : ℕ) * y)]) (sq_nonneg _)

private theorem cosSum_abs (K : ℕ) (y : ℝ) : cosSum K |y| = cosSum K y := by
  have same (k : ℕ) : cos ((k + 1 : ℕ) * |y|) = cos ((k + 1 : ℕ) * y) := by
    rw [← cos_abs ((k + 1 : ℕ) * y), abs_mul, Nat.abs_cast]
  simp only [cosSum, cosTerm, same]

private theorem cosSum_nonneg (K : ℕ) (y : ℝ) : 0 ≤ cosSum K y :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => cosTerm_nonneg k y)

private theorem cosSum_le_abs (K : ℕ) (y : ℝ) : cosSum K y ≤ |y| := by
  rw [← cosSum_abs]
  generalize |y| = z, abs_nonneg y = hz
  have pos := pi_pos
  rcases le_or_gt z (2 * π) with small | large
  · have h := sum_le_hasSum (range K) (fun k _ => cosTerm_nonneg k z) (hasSum_cosTerm hz small)
    calc cosSum K z ≤ 2 / π * (π * z / 2) :=
          mul_le_mul_of_nonneg_left (h.trans (by nlinarith [sq_nonneg z])) (by positivity)
      _ = z := by field_simp
  · have zeta := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
    have h := sum_le_hasSum (range K) (fun k _ => by positivity) zeta
    calc cosSum K z ≤ 2 / π * ∑ k ∈ range K, 2 / ((k + 1 : ℕ) : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => cosTerm_le k z) (by positivity)
      _ = 4 / π * ∑ k ∈ range K, 1 / ((k + 1 : ℕ) : ℝ) ^ 2 := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
      _ ≤ 4 / π * (π ^ 2 / 6) := by
          refine mul_le_mul_of_nonneg_left (h.trans (le_of_eq ?_)) (by positivity)
          simp
      _ = 2 / 3 * π := by field_simp; ring
      _ ≤ z := by linarith

private theorem sum_cosTerm_le {K : ℕ} (hK : 0 < K) (y : ℝ) {M : ℕ} (hM : K ≤ M) :
    ∑ k ∈ range M, cosTerm k y ≤
      ∑ k ∈ range K, cosTerm k y + 2 / (K : ℝ) - 2 / (M : ℝ) := by
  induction M, hM using Nat.le_induction with
  | base => linarith
  | succ M hM ih =>
    have pos : (0 : ℝ) < M := by exact_mod_cast hK.trans_le hM
    have step : 2 / ((M + 1 : ℕ) : ℝ) ^ 2 ≤ 2 / (M : ℝ) - 2 / ((M + 1 : ℕ) : ℝ) := by
      push_cast
      rw [div_sub_div _ _ pos.ne' (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [Finset.sum_range_succ]
    linarith [cosTerm_le M y]

private theorem abs_le_cosSum {K : ℕ} (hK : 0 < K) (y : ℝ) :
    |y| ≤ cosSum K y + 4 / (π * K) + y ^ 2 / (2 * π) := by
  rw [← cosSum_abs, ← sq_abs y]
  generalize |y| = z, abs_nonneg y = hz
  have pos := pi_pos
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  rcases le_or_gt z (2 * π) with small | large
  · have h : π * z / 2 - z ^ 2 / 4 ≤ ∑ k ∈ range K, cosTerm k z + 2 / (K : ℝ) := by
      refine le_of_tendsto (hasSum_cosTerm hz small).tendsto_sum_nat
        (Filter.eventually_atTop.2 ⟨K, fun M hM => (sum_cosTerm_le hK z hM).trans ?_⟩)
      have : (0 : ℝ) ≤ 2 / (M : ℝ) := by positivity
      linarith
    have scaled := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2 / π)
    have left : 2 / π * (π * z / 2 - z ^ 2 / 4) = z - z ^ 2 / (2 * π) := by field_simp; ring
    have right : 2 / π * (∑ k ∈ range K, cosTerm k z + 2 / (K : ℝ)) =
        cosSum K z + 4 / (π * K) := by
      rw [cosSum]
      field_simp
      ring
    linarith
  · have h1 := cosSum_nonneg K z
    have h2 : 0 ≤ 4 / (π * K) := by positivity
    have h3 : z ≤ z ^ 2 / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith

/-! ### Means for a normal variable -/

private theorem integral_cos_gaussianReal (s : ℝ) :
    ∫ x, cos (s * x) ∂gaussianReal 0 1 = exp (-(s ^ 2 / 2)) := by
  have bounded : Integrable (fun x : ℝ => Complex.exp (s * x * Complex.I)) (gaussianReal 0 1) := by
    refine Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := integral_re bounded
  rw [← charFun_apply_real, charFun_gaussianReal] at h
  have left (x : ℝ) : RCLike.re (Complex.exp (s * x * Complex.I)) = cos (s * x) := by
    rw [← Complex.ofReal_mul]
    exact Complex.exp_ofReal_mul_I_re _
  have right : (s : ℂ) * ((0 : ℝ) : ℂ) * Complex.I - ((1 : NNReal) : ℂ) * (s : ℂ) ^ 2 / 2 =
      ((-(s ^ 2 / 2) : ℝ) : ℂ) := by
    push_cast
    ring
  simp only [left] at h
  rw [h, right, ← Complex.ofReal_exp]
  exact Complex.ofReal_re _

private theorem sum_one_sub_exp_le (K : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    2 / π * ∑ k ∈ range K, (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤
      h * √(2 / π) := by
  have cosines (s : ℝ) : Integrable (fun x : ℝ => cos (s * x)) (gaussianReal 0 1) :=
    Integrable.of_bound (by fun_prop) 1 (Filter.Eventually.of_forall fun x => abs_cos_le_one _)
  have terms (k : ℕ) : Integrable (fun x : ℝ => cosTerm k (h * x)) (gaussianReal 0 1) := by
    simp only [cosTerm, ← mul_assoc]
    exact ((integrable_const _).sub (cosines _)).div_const _
  have mean (k : ℕ) : ∫ x, cosTerm k (h * x) ∂gaussianReal 0 1 =
      (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 := by
    simp only [cosTerm, ← mul_assoc]
    rw [integral_div, integral_sub (integrable_const _) (cosines _), integral_cos_gaussianReal]
    simp
  have size : ∫ x, |h * x| ∂gaussianReal 0 1 = h * √(2 / π) := by
    have (x : ℝ) : |h * x| = h * |x| := by rw [abs_mul, abs_of_nonneg hh]
    simp only [this]
    rw [integral_const_mul, integral_abs_gaussianReal_zero]
    simp
  have linear : Integrable (fun x : ℝ => |h * x|) (gaussianReal 0 1) :=
    ((memLp_id_gaussianReal 1).integrable le_rfl |>.const_mul h).abs
  calc _ = ∫ x, cosSum K (h * x) ∂gaussianReal 0 1 := by
        simp only [cosSum]
        rw [integral_const_mul, integral_finsetSum _ fun k _ => terms k]
        simp only [mean]
    _ ≤ ∫ x, |h * x| ∂gaussianReal 0 1 :=
        integral_mono ((integrable_finsetSum _ fun k _ => terms k).const_mul _) linear
          fun x => cosSum_le_abs K (h * x)
    _ = h * √(2 / π) := size

/-! ### Means over the signs -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The mean of the cosine of a sum with random signs is the product of the cosines. -/
theorem expectation_uniformVec_cos_sign_sum (c : ι → ℝ) :
    expectation (uniformVec (ι → Bool)) (fun u => cos (∑ i, c i * boolSign (u i))) =
      ∏ i, cos (c i) := by
  have product : ∏ i, (2 * Complex.cos (c i)) = ∑ u : ι → Bool,
      Complex.exp (((∑ i, c i * boolSign (u i) : ℝ) : ℂ) * Complex.I) := by
    have two (i : ι) : 2 * Complex.cos (c i) =
        ∑ b : Bool, Complex.exp (((c i * boolSign b : ℝ) : ℂ) * Complex.I) := by
      rw [Fintype.sum_bool, Complex.two_cos]
      simp
    simp only [two]
    rw [Fintype.prod_sum]
    refine Fintype.sum_congr _ _ fun u => ?_
    rw [← Complex.exp_sum, Complex.ofReal_sum, Finset.sum_mul]
  have left : ∏ i, (2 * Complex.cos (c i)) =
      ((2 ^ Fintype.card ι * ∏ i, cos (c i) : ℝ) : ℂ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    push_cast
    rfl
  have real := congrArg Complex.re product
  rw [left, Complex.ofReal_re, Complex.re_sum] at real
  simp only [Complex.exp_ofReal_mul_I_re] at real
  rw [expectation_uniformVec, ← real, Fintype.card_fun, Fintype.card_bool]
  push_cast
  field_simp

/-- The mean square of a sum with random signs is the sum of the squares. -/
theorem expectation_uniformVec_sign_sum_sq (c : ι → ℝ) :
    expectation (uniformVec (ι → Bool)) (fun u => (∑ i, c i * boolSign (u i)) ^ 2) =
      ∑ i, c i ^ 2 := by
  have cross (i j : ι) : expectation (uniformVec (ι → Bool))
      (fun u => (boolSign (u i) : ℝ) * boolSign (u j)) = if i = j then 1 else 0 := by
    split_ifs with h
    · subst h
      simp only [boolSign_mul_self]
      exact expectation_const_of_sum isProbVec_uniformVec.sum_eq_one 1
    · rw [← tensor_uniformVec]
      refine expectation_mul_eq_zero (i := j) (S := {i}) isProbVec_uniformVec.sum_eq_one
        (fun x y same => by rw [same i rfl]) (fun h' => h (Set.mem_singleton_iff.1 h').symm)
        fun x => ?_
      simp only [meanOver, Function.update_self]
      rw [expectation_uniformVec]
      simp
  calc _ = ∑ i, ∑ j, c i * c j * expectation (uniformVec (ι → Bool))
        (fun u => (boolSign (u i) : ℝ) * boolSign (u j)) := by
        simp only [sq, Finset.sum_mul_sum]
        rw [expectation_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [expectation_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← expectation_const_mul]
        exact congrArg _ (funext fun u => by ring)
    _ = ∑ i, c i ^ 2 := by simp [cross, sq]

/-! ### The mean absolute value -/

omit [Fintype ι] [DecidableEq ι] in
private theorem one_sub_sum_le_prod (s : Finset ι) {a : ι → ℝ}
    (h : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1) : 1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    have h1 := h i (Finset.mem_insert_self _ _)
    have h2 := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    have h3 : ∏ j ∈ s, (1 - a j) ≤ 1 := Finset.prod_le_one₀
      (fun j hj => sub_nonneg.2 (h j (Finset.mem_insert_of_mem hj)).2)
      fun j hj => by linarith [(h j (Finset.mem_insert_of_mem hj)).1]
    nlinarith [h1.1, h1.2]

omit [DecidableEq ι] in
private theorem exp_mul_le_prod_cos {c : ι → ℝ} (hc : ∀ i, |c i| ≤ π / 2) :
    exp (-((∑ i, c i ^ 2) / 2)) * (1 - (∑ i, c i ^ 4) / 4) ≤ ∏ i, cos (c i) := by
  by_cases all : ∀ i, c i ^ 2 ≤ 2
  · have small (i : ι) : c i ^ 4 / 4 ≤ 1 := by nlinarith [all i, sq_nonneg (c i)]
    have one (i : ι) : exp (-(c i ^ 2 / 2)) * (1 - c i ^ 4 / 4) ≤ cos (c i) := by
      have h1 : 1 - c i ^ 2 / 2 ≤ cos (c i) := one_sub_sq_div_two_le_cos
      have h2 : exp (-(c i ^ 2 / 2)) * (1 + c i ^ 2 / 2) ≤ 1 := by
        rw [exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one, add_comm]
        exact add_one_le_exp _
      calc _ = exp (-(c i ^ 2 / 2)) * (1 + c i ^ 2 / 2) * (1 - c i ^ 2 / 2) := by ring
        _ ≤ 1 * (1 - c i ^ 2 / 2) := mul_le_mul_of_nonneg_right h2 (by linarith [all i])
        _ ≤ cos (c i) := by linarith
    calc _ = (∏ i, exp (-(c i ^ 2 / 2))) * (1 - ∑ i, c i ^ 4 / 4) := by
          rw [← exp_sum, Finset.sum_neg_distrib, Finset.sum_div, Finset.sum_div]
      _ ≤ (∏ i, exp (-(c i ^ 2 / 2))) * ∏ i, (1 - c i ^ 4 / 4) :=
          mul_le_mul_of_nonneg_left
            (one_sub_sum_le_prod univ fun i _ => ⟨by positivity, small i⟩)
            (Finset.prod_nonneg fun i _ => (exp_pos _).le)
      _ = ∏ i, exp (-(c i ^ 2 / 2)) * (1 - c i ^ 4 / 4) := Finset.prod_mul_distrib.symm
      _ ≤ ∏ i, cos (c i) := Finset.prod_le_prod₀
          (fun i _ => mul_nonneg (exp_pos _).le (sub_nonneg.2 (small i))) fun i _ => one i
  · push Not at all
    obtain ⟨i, hi⟩ := all
    have big : c i ^ 4 ≤ ∑ i, c i ^ 4 :=
      Finset.single_le_sum (f := fun i => c i ^ 4) (fun j _ => by positivity) (Finset.mem_univ i)
    have : 4 < c i ^ 4 := by nlinarith
    exact (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (by linarith)).trans
      (Finset.prod_nonneg fun j _ => cos_nonneg_of_mem_Icc (abs_le.1 (hc j)))

private theorem abs_sign_sum_le_of_unit {c : ι → ℝ} (one : ∑ i, c i ^ 2 = 1) {η : ℝ} (hη : 0 < η)
    (hc : ∀ i, |c i| ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => |∑ i, c i * boolSign (u i)|) ≤
      √(2 / π) + η := by
  have pos := pi_pos
  obtain ⟨K, hK⟩ := exists_nat_ge (100 / η ^ 2)
  have K_pos : (0 : ℝ) < K := (by positivity : 0 < 100 / η ^ 2).trans_le hK
  have K_pos' : 0 < K := by exact_mod_cast K_pos
  obtain ⟨h, hh⟩ : ∃ h, h = π / (2 * η * K) := ⟨_, rfl⟩
  have h_pos : 0 < h := by rw [hh]; positivity
  have length : K * h * η = π / 2 := by rw [hh]; field_simp
  let S (u : ι → Bool) : ℝ := ∑ i, c i * boolSign (u i)
  let p := uniformVec (ι → Bool)
  have law : IsProbVec p := isProbVec_uniformVec
  -- the mean of one term
  have term (k : ℕ) (hk : k ∈ range K) : expectation p (fun u => cosTerm k (h * S u)) ≤
      (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) / ((k + 1 : ℕ) : ℝ) ^ 2 +
        exp (-1) * h ^ 2 * η ^ 2 / 2 := by
    obtain ⟨n, hn⟩ : ∃ n : ℝ, n = ((k + 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    have n_pos : 0 < n := by rw [hn]; positivity
    have n_le : n ≤ K := by rw [hn]; exact_mod_cast Finset.mem_range.1 hk
    have cosine : expectation p (fun u => cos (n * (h * S u))) = ∏ i, cos (n * h * c i) := by
      rw [← expectation_uniformVec_cos_sign_sum]
      refine congrArg _ (funext fun u => congrArg cos ?_)
      rw [← mul_assoc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    have mean : expectation p (fun u => cosTerm k (h * S u)) =
        (1 - ∏ i, cos (n * h * c i)) / n ^ 2 := by
      simp only [cosTerm, ← hn, div_eq_mul_inv]
      rw [expectation_mul_const, expectation_sub, cosine,
        expectation_const_of_sum law.sum_eq_one]
    have bound := exp_mul_le_prod_cos (c := fun i => n * h * c i) fun i => by
      rw [abs_mul, abs_of_pos (by positivity : 0 < n * h), ← length]
      exact mul_le_mul (mul_le_mul_of_nonneg_right n_le h_pos.le) (hc i) (abs_nonneg _)
        (by positivity)
    have squares : ∑ i, (n * h * c i) ^ 2 = (n * h) ^ 2 := by
      simp only [mul_pow _ (c _), ← Finset.mul_sum, one, mul_one]
    have fourth : ∑ i, (n * h * c i) ^ 4 ≤ (n * h) ^ 4 * η ^ 2 := by
      calc _ = (n * h) ^ 4 * ∑ i, c i ^ 2 * c i ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun i _ => by ring
        _ ≤ (n * h) ^ 4 * ∑ i, η ^ 2 * c i ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_right (sq_le_sq' (abs_le.1 (hc i)).1 (abs_le.1 (hc i)).2)
              (sq_nonneg _)
        _ = (n * h) ^ 4 * η ^ 2 := by rw [← Finset.mul_sum, one, mul_one]
    rw [squares] at bound
    have decay : (n * h) ^ 2 / 2 * exp (-((n * h) ^ 2 / 2)) ≤ exp (-1) := by
      have := add_one_le_exp ((n * h) ^ 2 / 2 - 1)
      rw [sub_add_cancel] at this
      calc _ ≤ exp ((n * h) ^ 2 / 2 - 1) * exp (-((n * h) ^ 2 / 2)) :=
            mul_le_mul_of_nonneg_right this (exp_pos _).le
        _ = exp (-1) := by rw [← exp_add]; ring_nf
    rw [mean, ← hn, div_add' _ _ _ (by positivity), div_le_div_iff_of_pos_right (by positivity)]
    have e_pos := exp_pos (-((n * h) ^ 2 / 2))
    have h1 : exp (-((n * h) ^ 2 / 2)) * ((∑ i, (n * h * c i) ^ 4) / 4) ≤
        exp (-1) * ((n * h) ^ 2 * η ^ 2 / 2) := by
      calc _ ≤ exp (-((n * h) ^ 2 / 2)) * ((n * h) ^ 4 * η ^ 2 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith) e_pos.le
        _ = (n * h) ^ 2 / 2 * exp (-((n * h) ^ 2 / 2)) * ((n * h) ^ 2 * η ^ 2 / 2) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right decay (by positivity)
    have h2 : exp (-1) * h ^ 2 * η ^ 2 / 2 * n ^ 2 = exp (-1) * ((n * h) ^ 2 * η ^ 2 / 2) := by
      ring
    linarith
  -- the mean of all terms
  have cosines : expectation p (fun u => cosSum K (h * S u)) ≤
      h * √(2 / π) + h * (exp (-1) * η / 2) := by
    calc _ = 2 / π * ∑ k ∈ range K, expectation p (fun u => cosTerm k (h * S u)) := by
          simp only [cosSum]
          rw [expectation_const_mul, expectation_sum]
      _ ≤ 2 / π * ∑ k ∈ range K, ((1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) /
            ((k + 1 : ℕ) : ℝ) ^ 2 + exp (-1) * h ^ 2 * η ^ 2 / 2) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum term) (by positivity)
      _ = 2 / π * ∑ k ∈ range K, (1 - exp (-(((k + 1 : ℕ) * h) ^ 2 / 2))) /
            ((k + 1 : ℕ) : ℝ) ^ 2 + 2 / π * (K * h * η) * (h * (exp (-1) * η / 2)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring
      _ ≤ _ := by
          have : 2 / π * (K * h * η) = 1 := by rw [length]; field_simp
          rw [this, one_mul]
          exact add_le_add_left (sum_one_sub_exp_le K h_pos.le) _
  have square : expectation p (fun u => S u ^ 2) = 1 := by
    rw [← one]
    exact expectation_uniformVec_sign_sum_sq c
  have scaled : h * expectation p (fun u => |S u|) ≤
      h * √(2 / π) + h * (exp (-1) * η / 2) + 4 / (π * K) + h ^ 2 / (2 * π) := by
    calc _ = expectation p (fun u => |h * S u|) := by
          rw [← expectation_const_mul]
          exact congrArg _ (funext fun u => by rw [abs_mul, abs_of_pos h_pos])
      _ ≤ expectation p (fun u => cosSum K (h * S u) + 4 / (π * K) + h ^ 2 / (2 * π) * S u ^ 2) :=
          expectation_mono law.nonneg fun u => (abs_le_cosSum K_pos' _).trans (le_of_eq (by ring))
      _ = expectation p (fun u => cosSum K (h * S u)) + 4 / (π * K) + h ^ 2 / (2 * π) := by
          rw [expectation_add, expectation_add, expectation_const_mul, square,
            expectation_const_of_sum law.sum_eq_one, mul_one]
      _ ≤ _ := by linarith
  -- the remaining terms are small multiples of `h * η`
  have tail : 4 / (π * K) = h * (8 / π ^ 2 * η) := by rw [hh]; field_simp; ring
  have rest : h ^ 2 / (2 * π) ≤ h * (η / 400) := by
    have : 100 ≤ K * η ^ 2 := (div_le_iff₀ (by positivity)).1 hK
    have : h / (2 * π) ≤ η / 400 := by
      rw [hh, div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc h ^ 2 / (2 * π) = h * (h / (2 * π)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left this h_pos.le
  have e_small : exp (-1) ≤ 0.368 := by
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by norm_num)]
    have := exp_one_gt_d9
    norm_num at this ⊢
    linarith
  have pi_large : 8 / π ^ 2 ≤ 0.812 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pi_gt_d2]
  have total : h * expectation p (fun u => |S u|) ≤ h * (√(2 / π) + η) := by
    have : exp (-1) * η / 2 + 8 / π ^ 2 * η + η / 400 ≤ η := by nlinarith
    calc _ ≤ h * (√(2 / π) + (exp (-1) * η / 2 + 8 / π ^ 2 * η + η / 400)) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h_pos.le
  exact le_of_mul_le_mul_left total h_pos

/-- The mean absolute value of a sum with independent fair signs is at most the corresponding
mean for a centered normal variable with the same variance, plus any nonnegative bound on the
absolute values of the coefficients. -/
theorem expectation_uniformVec_abs_sign_sum_le (c : ι → ℝ) {η : ℝ} (h0 : 0 ≤ η)
    (hc : ∀ i, |c i| ≤ η) :
    expectation (uniformVec (ι → Bool)) (fun u => |∑ i, c i * boolSign (u i)|) ≤
      √(2 / π) * √(∑ i, c i ^ 2) + η := by
  have nonneg : 0 ≤ ∑ i, c i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  rcases nonneg.eq_or_lt with zero | pos
  · have all (i : ι) : c i = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg (c i)).1 zero.symm i
        (Finset.mem_univ i)
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    simp [all, expectation, h0]
  · obtain ⟨n, hn⟩ : ∃ n, n = √(∑ i, c i ^ 2) := ⟨_, rfl⟩
    have n_pos : 0 < n := by rw [hn]; exact sqrt_pos.2 pos
    have n_sq : n ^ 2 = ∑ i, c i ^ 2 := by rw [hn]; exact sq_sqrt nonneg
    have η_pos : 0 < η := by
      refine h0.lt_of_ne fun zero => pos.ne' ?_
      refine Finset.sum_eq_zero fun i _ => ?_
      have := hc i
      rw [← zero, abs_nonpos_iff] at this
      simp [this]
    have unit : ∑ i, (c i / n) ^ 2 = 1 := by
      simp only [div_pow, ← Finset.sum_div]
      rw [n_sq, div_self pos.ne']
    have h := abs_sign_sum_le_of_unit unit (η := η / n) (by positivity) fun i => by
      rw [abs_div, abs_of_pos n_pos]
      exact div_le_div_of_nonneg_right (hc i) n_pos.le
    have same (u : ι → Bool) : |∑ i, c i * boolSign (u i)| =
        n * |∑ i, c i / n * boolSign (u i)| := by
      rw [← abs_of_pos n_pos, ← abs_mul, abs_of_pos n_pos, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ => by field_simp)
    simp only [same]
    rw [expectation_const_mul, ← hn]
    calc _ ≤ n * (√(2 / π) + η / n) := mul_le_mul_of_nonneg_left h n_pos.le
      _ = _ := by field_simp

end WhichStep.Basic.Probability

end

section

/-! ## Sums with random signs are not small on average

Finitely many fixed numbers `c i` get fair and independent signs. The mean absolute value of the sum
is at least `1 / √2` times the root of `∑ i, c i ^ 2`. This is the best constant: two equal numbers
give equality. The theorem is due to Szarek (1976). The proof here is that of Latała and
Oleszkiewicz (1994).

* `sqrt_half_le_expectation_abs_sign_sum`: the lower bound.

The proof compares two quantities for a function `f` on the cube `Fin n → Bool`: its variance, and
the mean square of the changes of `f` if one sign is turned around. For every function the variance
is at most the second quantity. For an even function it is at most half of it. The absolute value of
the sum is even, and turning around one sign after the other lowers it by at most twice its value
in total.
-/

namespace WhichStep.Basic.Probability

open Choice (boolSign boolSign_not)
open Decision (expectation expectation_uniformVec)

/-! ### Functions on the cube -/

section Cube

variable {n : ℕ}

/-- Turn around the sign number `i`. -/
private def turn (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

private theorem turn_turn (i : Fin n) (x : Fin n → Bool) : turn i (turn i x) = x := by
  simp [turn]

private theorem turn_zero (b : Bool) (y : Fin n → Bool) :
    turn 0 (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons (!b) y := by
  simp [turn, Fin.update_cons_zero]

private theorem turn_succ (b : Bool) (y : Fin n → Bool) (i : Fin n) :
    turn i.succ (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons b (turn i y) := by
  simp [turn, Fin.cons_update]

/-- A sum over the cube, split by the first sign. -/
private theorem sum_split (F : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, F x = ∑ y : Fin n → Bool, (F (Fin.cons true y) + F (Fin.cons false y)) := by
  rw [← (Fin.consEquiv fun _ => Bool).sum_comp F, Fintype.sum_prod_type, Fintype.sum_bool,
    Finset.sum_add_distrib]
  rfl

/-- The sum of the squared changes of `f` if one sign is turned around. -/
private def changes (f : (Fin n → Bool) → ℝ) : ℝ := ∑ x, ∑ i, (f x - f (turn i x)) ^ 2

private theorem changes_nonneg (f : (Fin n → Bool) → ℝ) : 0 ≤ changes f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem changes_succ (f : (Fin (n + 1) → Bool) → ℝ) :
    changes f = 2 * ∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2 +
      (changes (fun y : Fin n → Bool => f (Fin.cons true y) + f (Fin.cons false y)) +
        changes fun y : Fin n → Bool => f (Fin.cons true y) - f (Fin.cons false y)) / 2 := by
  unfold changes
  rw [sum_split, ← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [Fin.sum_univ_succ, turn_zero, turn_succ, Bool.not_true, Bool.not_false]
  have inner : (∑ i, (f (Fin.cons true y) + f (Fin.cons false y) -
        (f (Fin.cons true (turn i y)) + f (Fin.cons false (turn i y)))) ^ 2 +
      ∑ i, (f (Fin.cons true y) - f (Fin.cons false y) -
        (f (Fin.cons true (turn i y)) - f (Fin.cons false (turn i y)))) ^ 2) / 2 =
      ∑ i, (f (Fin.cons true y) - f (Fin.cons true (turn i y))) ^ 2 +
        ∑ i, (f (Fin.cons false y) - f (Fin.cons false (turn i y))) ^ 2 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [inner]
  ring

private theorem sum_sq_succ (f : (Fin (n + 1) → Bool) → ℝ) :
    ∑ x, f x ^ 2 = (∑ y : Fin n → Bool, (f (Fin.cons true y) + f (Fin.cons false y)) ^ 2 +
      ∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2) / 2 := by
  rw [sum_split, ← Finset.sum_add_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- The variance is at most the mean square of the changes, up to the factor `1 / 4`. -/
private theorem variance_le_changes (f : (Fin n → Bool) → ℝ) :
    4 * (2 ^ n * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2) ≤ 2 ^ n * changes f := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have h := ih fun y => f (Fin.cons true y) + f (Fin.cons false y)
    have pos := mul_nonneg (pow_nonneg (zero_le_two (α := ℝ)) n)
      (changes_nonneg fun y : Fin n → Bool => f (Fin.cons true y) - f (Fin.cons false y))
    rw [changes_succ, sum_sq_succ, sum_split, pow_succ]
    linarith

/-- The stronger bound. The last term is the part of the variance that comes from the linear
functions of the signs. It is zero for an even function. -/
private theorem two_mul_variance_le_changes (f : (Fin n → Bool) → ℝ) :
    8 * (2 ^ n * ∑ x, f x ^ 2 - (∑ x, f x) ^ 2) ≤
      2 ^ n * changes f + 4 * ∑ i, (∑ x, boolSign (x i) * f x) ^ 2 := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have h := ih fun y => f (Fin.cons true y) + f (Fin.cons false y)
    have h' := variance_le_changes fun y : Fin n → Bool =>
      f (Fin.cons true y) - f (Fin.cons false y)
    have first : ∑ x : Fin (n + 1) → Bool, boolSign (x 0) * f x =
        ∑ y : Fin n → Bool, (f (Fin.cons true y) - f (Fin.cons false y)) := by
      rw [sum_split]
      exact Finset.sum_congr rfl fun y _ => by simp; ring
    have later (i : Fin n) : ∑ x : Fin (n + 1) → Bool, boolSign (x i.succ) * f x =
        ∑ y : Fin n → Bool, boolSign (y i) * (f (Fin.cons true y) + f (Fin.cons false y)) := by
      rw [sum_split]
      exact Finset.sum_congr rfl fun y _ => by simp only [Fin.cons_succ]; ring
    rw [changes_succ, sum_sq_succ, sum_split f, pow_succ, Fin.sum_univ_succ, first]
    simp only [later]
    linarith

variable (c : Fin n → ℝ)

/-- The sum with the signs `x`. -/
private def signSum (x : Fin n → Bool) : ℝ := ∑ i, c i * boolSign (x i)

private theorem signSum_turn (i : Fin n) (x : Fin n → Bool) :
    signSum c (turn i x) = signSum c x - 2 * (c i * boolSign (x i)) := by
  unfold signSum
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ (fun j => c j * boolSign (x j)) (Finset.mem_univ i)]
  have same : ∑ j ∈ Finset.univ.erase i, c j * boolSign (turn i x j) =
      ∑ j ∈ Finset.univ.erase i, c j * boolSign (x j) :=
    Finset.sum_congr rfl fun j hj => by
      rw [turn, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [same, turn, Function.update_self, boolSign_not]
  ring

private theorem signSum_not (x : Fin n → Bool) : signSum c (fun i => !x i) = -signSum c x := by
  simp only [signSum, boolSign_not, mul_neg, Finset.sum_neg_distrib]

/-- Turning around one sign after the other lowers the absolute value of the sum by at most twice
its value in total. -/
private theorem sum_abs_sub_le (x : Fin n → Bool) :
    ∑ i, (|signSum c x| - |signSum c (turn i x)|) ≤ 2 * |signSum c x| := by
  have total : ∑ i, signSum c (turn i x) = (n - 2) * signSum c x := by
    simp only [signSum_turn, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    rw [← signSum]
    ring
  have low : (n - 2) * |signSum c x| ≤ ∑ i, |signSum c (turn i x)| :=
    calc _ ≤ |((n : ℝ) - 2) * signSum c x| := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _)
      _ = |∑ i, signSum c (turn i x)| := by rw [total]
      _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  linarith

private theorem changes_abs_le :
    changes (fun x => |signSum c x|) ≤ 4 * ∑ x, |signSum c x| ^ 2 := by
  have turned (i : Fin n) : ∑ x, |signSum c (turn i x)| ^ 2 = ∑ x, |signSum c x| ^ 2 :=
    Equiv.sum_comp (Function.Involutive.toPerm (turn i) (turn_turn i)) fun x => |signSum c x| ^ 2
  calc changes (fun x => |signSum c x|)
      = ∑ i, ∑ x, (|signSum c x| - |signSum c (turn i x)|) ^ 2 := Finset.sum_comm
    _ = ∑ i, ∑ x, 2 * |signSum c x| * (|signSum c x| - |signSum c (turn i x)|) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have h := turned i
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h ⊢
        rw [← h]
        exact Finset.sum_congr rfl fun x _ => by ring
    _ = ∑ x, 2 * |signSum c x| * ∑ i, (|signSum c x| - |signSum c (turn i x)|) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ x, 2 * |signSum c x| * (2 * |signSum c x|) :=
        Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (sum_abs_sub_le c x) (by positivity)
    _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun x _ => by ring

private theorem linear_part_abs (i : Fin n) : ∑ x, boolSign (x i) * |signSum c x| = 0 := by
  have h : ∑ x : Fin n → Bool, boolSign (!x i) * |signSum c fun j => !x j| =
      ∑ x, boolSign (x i) * |signSum c x| :=
    Equiv.sum_comp (Function.Involutive.toPerm (fun (x : Fin n → Bool) j => !x j)
      fun x => by simp) fun x => boolSign (x i) * |signSum c x|
  simp only [signSum_not, abs_neg, boolSign_not, neg_mul, Finset.sum_neg_distrib] at h
  linarith

private theorem sum_sq_le_sq_sum_abs :
    2 ^ n * ∑ x, |signSum c x| ^ 2 ≤ 2 * (∑ x, |signSum c x|) ^ 2 := by
  have h := two_mul_variance_le_changes fun x => |signSum c x|
  have h' := mul_le_mul_of_nonneg_left (changes_abs_le c) (pow_nonneg (zero_le_two (α := ℝ)) n)
  simp only [linear_part_abs, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero, mul_zero, add_zero] at h
  linarith

end Cube

/-! ### The lower bound -/

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Sums with random signs are not small on average.** Fixed numbers `c i` get fair and
independent signs. The mean absolute value of the sum is at least `1 / √2` times the root of
`∑ i, c i ^ 2`. -/
theorem sqrt_half_le_expectation_abs_sign_sum (c : ι → ℝ) :
    √((∑ i, c i ^ 2) / 2) ≤
      expectation (uniformVec (ι → Bool)) fun u => |∑ i, c i * boolSign (u i)| := by
  let e := Fintype.equivFin ι
  let n := Fintype.card ι
  let c' : Fin n → ℝ := c ∘ e.symm
  have card : (Fintype.card (ι → Bool) : ℝ) = 2 ^ n := by simp [n]
  have read (u : Fin n → Bool) : ∑ i, c i * boolSign (u (e i)) = signSum c' u := by
    rw [signSum, ← e.sum_comp]
    simp [c']
  have move (G : ℝ → ℝ) :
      ∑ u : ι → Bool, G (∑ i, c i * boolSign (u i)) = ∑ x, G (signSum c' x) := by
    rw [← (Equiv.arrowCongr e.symm (Equiv.refl Bool)).sum_comp]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← read]
    rfl
  have square := expectation_uniformVec_sign_sum_sq c
  have pos : (0 : ℝ) < 2 ^ n := by positivity
  rw [expectation_uniformVec, card, move fun y => y ^ 2, div_eq_iff pos.ne'] at square
  rw [expectation_uniformVec, card, move fun y => |y|]
  refine Real.sqrt_le_iff.mpr ⟨div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) pos.le, ?_⟩
  have h := sum_sq_le_sq_sum_abs c'
  simp only [sq_abs] at h
  rw [square] at h
  rw [div_pow, div_le_div_iff₀ two_pos (pow_pos pos 2)]
  linarith

end WhichStep.Basic.Probability

end

section

/-! ## Comonotone pairs maximize the expectation of every supermodular function

Let `α` and `β` be linear orders. A function `φ` on `α × β` is supermodular exactly when its
increments in the first variable grow with the second variable:
`φ (x, y') + φ (x', y) ≤ φ (x, y) + φ (x', y')` for `x ≤ x'` and `y ≤ y'`
(`isSupermodularFun_prod_iff`).

A finite family of pairs `(f i, g i)` with weights `w i` is compared with a second family
`(f' i, g' i)` with weights `w' i` in which the first coordinates have the same law and the second
coordinates have the same law. If the weights `w` are nonnegative and the second family is comonotone
on its support, it has the largest expectation of every supermodular function
(`expectation_comp_le_of_monovaryOn`).

The proof writes a function on a product of two finite chains as a sum over upper rectangles
(`exists_supermodular_expansion`). The inequality for a product is Hardy, Littlewood and Pólya,
*Inequalities*, Theorem 368; for supermodular functions see Lorentz, *An inequality for
rearrangements*, American Mathematical Monthly 60, 1953, and Cambanis, Simons and Stout,
*Inequalities for `E k(X, Y)` when the marginals are fixed*, Zeitschrift für
Wahrscheinlichkeitstheorie und verwandte Gebiete 36, 1976.
-/

namespace WhichStep.Basic.Probability

open Finset
open Combinatorics (IsSupermodularFun)
open Decision (expectation)

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

section Supermodular

/-- **Supermodular on a product of two linear orders.** `φ` is supermodular exactly when its
increments in the first variable grow with the second:
`φ (x, y') + φ (x', y) ≤ φ (x, y) + φ (x', y')` for `x ≤ x'` and `y ≤ y'`. -/
theorem isSupermodularFun_prod_iff {φ : α × β → ℝ} :
    IsSupermodularFun φ ↔ ∀ ⦃x x' : α⦄, x ≤ x' → ∀ ⦃y y' : β⦄, y ≤ y' →
      φ (x, y') + φ (x', y) ≤ φ (x, y) + φ (x', y') := by
  constructor
  · intro h x x' hx y y' hy
    have := h (x, y') (x', y)
    rwa [Prod.mk_inf_mk, Prod.mk_sup_mk, inf_eq_left.mpr hx, inf_eq_right.mpr hy,
      sup_eq_right.mpr hx, sup_eq_left.mpr hy] at this
  · rintro h ⟨x, y⟩ ⟨x', y'⟩
    rw [Prod.mk_inf_mk, Prod.mk_sup_mk]
    rcases le_total x x' with hx | hx <;> rcases le_total y y' with hy | hy
    · rw [inf_eq_left.mpr hx, inf_eq_left.mpr hy, sup_eq_right.mpr hx, sup_eq_right.mpr hy]
    · rw [inf_eq_left.mpr hx, inf_eq_right.mpr hy, sup_eq_right.mpr hx, sup_eq_left.mpr hy]
      exact h hx hy
    · rw [inf_eq_right.mpr hx, inf_eq_left.mpr hy, sup_eq_left.mpr hx, sup_eq_right.mpr hy,
        add_comm]
      exact h hx hy
    · rw [inf_eq_right.mpr hx, inf_eq_right.mpr hy, sup_eq_left.mpr hx, sup_eq_left.mpr hy,
        add_comm]

end Supermodular

section Expansion

/-- On a finite set `G` of a linear order every function is a sum over upper events,
`f i = ∑ r ∈ G with r ≤ i, e r`. At a point of `G` other than the least one, the coefficient is an
increment `f r - f r'` with `r' < r`. -/
private theorem exists_upper_expansion {E : Type*} [AddCommGroup E] (f : α → E) (G : Finset α) :
    ∃ e : α → E, (∀ i ∈ G, f i = ∑ r ∈ G with r ≤ i, e r) ∧
      ∀ r ∈ G, (∀ i ∈ G, r ≤ i) ∨ ∃ r' < r, e r = f r - f r' := by
  classical
  induction G using Finset.induction_on_max with
  | empty => exact ⟨0, by simp, by simp⟩
  | insert a s lt ih =>
    obtain ⟨e, total, step⟩ := ih
    have out : a ∉ s := fun h => lt_irrefl a (lt a h)
    rcases s.eq_empty_or_nonempty with rfl | ne
    · exact ⟨fun _ => f a, by simp [Finset.filter_singleton], by simp⟩
    · have hb : s.max' ne ∈ s := s.max'_mem ne
      have old : ∀ r ∈ s, Function.update e a (f a - f (s.max' ne)) r = e r := fun r hr =>
        Function.update_of_ne (fun h : r = a => out (h ▸ hr)) _ _
      refine ⟨Function.update e a (f a - f (s.max' ne)), fun i hi => ?_, fun r hr => ?_⟩
      · rcases Finset.mem_insert.mp hi with rfl | hi
        · have all : (insert i s).filter (· ≤ i) = insert i s :=
            Finset.filter_true_of_mem fun r hr => by
              rcases Finset.mem_insert.mp hr with rfl | hr
              exacts [le_rfl, (lt r hr).le]
          have top := total _ hb
          rw [Finset.filter_true_of_mem fun r hr => s.le_max' r hr] at top
          rw [all, Finset.sum_insert out, Function.update_self, Finset.sum_congr rfl old, ← top,
            sub_add_cancel]
        · have flt : (insert a s).filter (· ≤ i) = s.filter (· ≤ i) := by
            rw [Finset.filter_insert, ite_eq_right (not_le.mpr (lt i hi))]
          rw [flt, total i hi]
          exact Finset.sum_congr rfl fun r hr => (old r (Finset.mem_of_mem_filter r hr)).symm
      · rcases Finset.mem_insert.mp hr with rfl | hr
        · exact Or.inr ⟨_, lt _ hb, Function.update_self ..⟩
        · rcases step r hr with least | ⟨r', hr', e'⟩
          · exact Or.inl fun i hi =>
              (Finset.mem_insert.mp hi).elim (fun h => h ▸ (lt r hr).le) (least i)
          · exact Or.inr ⟨r', hr', (old r hr).trans e'⟩

/-- **Upper-rectangle expansion.** On finite sets `G`, `H` of two linear orders a supermodular
function is a sum over upper rectangles, `φ (i, j) = ∑ r ≤ i, ∑ s ≤ j, d r s`. The coefficient
`d r s` is nonnegative unless `r` is the least point of `G` or `s` is the least point of `H`. -/
theorem exists_supermodular_expansion {φ : α × β → ℝ} (hφ : IsSupermodularFun φ)
    (G : Finset α) (H : Finset β) :
    ∃ d : α → β → ℝ,
      (∀ i ∈ G, ∀ j ∈ H, φ (i, j) = ∑ r ∈ G with r ≤ i, ∑ s ∈ H with s ≤ j, d r s) ∧
      ∀ r ∈ G, ∀ s ∈ H, (∀ i ∈ G, r ≤ i) ∨ (∀ j ∈ H, s ≤ j) ∨ 0 ≤ d r s := by
  obtain ⟨e, he, step⟩ := exists_upper_expansion (fun i j => φ (i, j)) G
  choose d hd step' using fun r => exists_upper_expansion (e r) H
  refine ⟨d, fun i hi j hj => ?_, fun r hr s hs => ?_⟩
  · have split := congrFun (he i hi) j
    rw [Finset.sum_apply] at split
    exact split.trans (Finset.sum_congr rfl fun r _ => hd r j hj)
  · rcases step r hr with least | ⟨r', hr', er⟩
    · exact Or.inl least
    rcases step' r s hs with least | ⟨s', hs', ds⟩
    · exact Or.inr (Or.inl least)
    refine Or.inr (Or.inr ?_)
    have mixed := isSupermodularFun_prod_iff.mp hφ hr'.le hs'.le
    rw [ds, er]
    simp only [Pi.sub_apply]
    linarith

end Expansion

section Law

variable {κ A : Type*} [Fintype κ] [DecidableEq A]

private theorem expectation_comp_eq_sum_pushMass (v : κ → ℝ) (F : κ → A) (h : A → ℝ)
    {G : Finset A} (mem : ∀ k, F k ∈ G) :
    expectation v (fun k => h (F k)) = ∑ a ∈ G, pushMass F v a * h a := by
  simp only [expectation, pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [ite_mul, mem k]

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {w : ι → ℝ} {w' : ι' → ℝ} {f : ι → A}
  {f' : ι' → A}

/-- Two weighted finite families with one law have the same expectation of every function. The
codomain need not be finite. -/
theorem expectation_comp_eq_of_pushMass_eq (law : pushMass f w = pushMass f' w') (h : A → ℝ) :
    expectation w (fun i => h (f i)) = expectation w' (fun i => h (f' i)) := by
  rw [expectation_comp_eq_sum_pushMass w f h (G := univ.image f ∪ univ.image f') (by simp),
    expectation_comp_eq_sum_pushMass w' f' h (G := univ.image f ∪ univ.image f') (by simp), law]

private theorem expectation_ite_mem (v : κ → ℝ) (s : Set κ) [DecidablePred (· ∈ s)] :
    expectation v (fun k => if k ∈ s then 1 else 0) = eventMass v s := by
  rw [eventMass_def]
  exact Finset.sum_congr rfl fun k _ => by by_cases h : k ∈ s <;> simp [h]

/-- Two weighted finite families with one law give every event of the codomain the same mass. -/
theorem eventMass_preimage_eq_of_pushMass_eq (law : pushMass f w = pushMass f' w') (s : Set A) :
    eventMass w (f ⁻¹' s) = eventMass w' (f' ⁻¹' s) := by
  classical
  rw [← expectation_ite_mem, ← expectation_ite_mem]
  exact expectation_comp_eq_of_pushMass_eq law fun a => if a ∈ s then 1 else 0

end Law

section Families

variable {ι ι' : Type*} [Fintype ι] [Fintype ι'] {w : ι → ℝ} {w' : ι' → ℝ}
  {f : ι → α} {g : ι → β} {f' : ι' → α} {g' : ι' → β}

/-- An upper-rectangle expansion of `φ` reads its expectation as a combination of the masses of
upper rectangles. -/
private theorem expectation_comp_eq_sum_eventMass {κ : Type*} [Fintype κ] (v : κ → ℝ)
    (F : κ → α) (K : κ → β) {G : Finset α} {H : Finset β} (memF : ∀ k, F k ∈ G)
    (memK : ∀ k, K k ∈ H) {φ : α × β → ℝ} {d : α → β → ℝ}
    (hd : ∀ i ∈ G, ∀ j ∈ H, φ (i, j) = ∑ r ∈ G with r ≤ i, ∑ s ∈ H with s ≤ j, d r s) :
    expectation v (fun k => φ (F k, K k)) =
      ∑ r ∈ G, ∑ s ∈ H, d r s * eventMass v {k | r ≤ F k ∧ s ≤ K k} := by
  classical
  have cell (k : κ) : v k * φ (F k, K k) =
      ∑ r ∈ G, ∑ s ∈ H, d r s * (if r ≤ F k ∧ s ≤ K k then v k else 0) := by
    rw [hd _ (memF k) _ (memK k), Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : r ≤ F k
    · rw [ite_eq_left hr, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : s ≤ K k <;> simp [hr, hs, mul_comm]
    · simp [hr]
  simp only [expectation, cell, eventMass_def, Set.mem_ofPred_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_comm

/-- **More mass on every upper rectangle gives more expectation of every supermodular
function.** Two weighted finite families `(f, g)` and `(f', g')` have the same laws of the two
coordinates, and every upper rectangle `{r ≤ x, s ≤ y}` has at most as much mass in the first
family as in the second. Then `∑ i, w i * φ (f i, g i) ≤ ∑ i, w' i * φ (f' i, g' i)` for every
supermodular `φ`. The weights may have any sign. -/
theorem expectation_comp_le_of_upper_le (lawf : pushMass f w = pushMass f' w')
    (lawg : pushMass g w = pushMass g' w')
    (upper : ∀ r s, eventMass w {i | r ≤ f i ∧ s ≤ g i} ≤ eventMass w' {i | r ≤ f' i ∧ s ≤ g' i})
    {φ : α × β → ℝ} (hφ : IsSupermodularFun φ) :
    expectation w (fun i => φ (f i, g i)) ≤ expectation w' (fun i => φ (f' i, g' i)) := by
  classical
  obtain ⟨d, hd, sign⟩ := exists_supermodular_expansion hφ (univ.image f ∪ univ.image f')
    (univ.image g ∪ univ.image g')
  rw [expectation_comp_eq_sum_eventMass w f g (by simp) (by simp) hd,
    expectation_comp_eq_sum_eventMass w' f' g' (by simp) (by simp) hd]
  refine Finset.sum_le_sum fun r hr => Finset.sum_le_sum fun s hs => ?_
  rcases sign r hr s hs with least | least | pos
  · have e : {i | r ≤ f i ∧ s ≤ g i} = g ⁻¹' Set.Ici s := by
      ext i; simp [least (f i) (by simp)]
    have e' : {i | r ≤ f' i ∧ s ≤ g' i} = g' ⁻¹' Set.Ici s := by
      ext i; simp [least (f' i) (by simp)]
    rw [e, e', eventMass_preimage_eq_of_pushMass_eq lawg]
  · have e : {i | r ≤ f i ∧ s ≤ g i} = f ⁻¹' Set.Ici r := by
      ext i; simp [least (g i) (by simp)]
    have e' : {i | r ≤ f' i ∧ s ≤ g' i} = f' ⁻¹' Set.Ici r := by
      ext i; simp [least (g' i) (by simp)]
    rw [e, e', eventMass_preimage_eq_of_pushMass_eq lawf]
  · exact mul_le_mul_of_nonneg_left (upper r s) pos

/-- Two events that agree on the support of the weights have the same mass. -/
private theorem eventMass_congr_support {κ : Type*} [Fintype κ] {v : κ → ℝ} {s t : Set κ}
    (h : ∀ k, v k ≠ 0 → (k ∈ s ↔ k ∈ t)) : eventMass v s = eventMass v t := by
  classical
  rw [eventMass_def, eventMass_def]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : v k = 0
  · simp [hk]
  · by_cases hs : k ∈ s
    · simp [hs, (h k hk).mp hs]
    · simp [hs, mt (h k hk).mpr hs]

/-- **Rearrangement inequality for supermodular functions.** A weighted finite family `(f, g)`
with nonnegative weights and a family `(f', g')` have the same laws of the two coordinates. If the
second is comonotone on its support, then
`∑ i, w i * φ (f i, g i) ≤ ∑ i, w' i * φ (f' i, g' i)` for every supermodular `φ`. -/
theorem expectation_comp_le_of_monovaryOn (hw : ∀ i, 0 ≤ w i)
    (lawf : pushMass f w = pushMass f' w') (lawg : pushMass g w = pushMass g' w')
    (co : MonovaryOn f' g' (Function.support w')) {φ : α × β → ℝ} (hφ : IsSupermodularFun φ) :
    expectation w (fun i => φ (f i, g i)) ≤ expectation w' (fun i => φ (f' i, g' i)) := by
  refine expectation_comp_le_of_upper_le lawf lawg (fun r s => ?_) hφ
  have left := eventMass_preimage_eq_of_pushMass_eq lawf (Set.Ici r)
  have right := eventMass_preimage_eq_of_pushMass_eq lawg (Set.Ici s)
  by_cases crossing : ∃ i, w' i ≠ 0 ∧ r ≤ f' i ∧ ¬s ≤ g' i
  · obtain ⟨i, hi, ri, si⟩ := crossing
    have e : eventMass w' {i | r ≤ f' i ∧ s ≤ g' i} = eventMass w' (g' ⁻¹' Set.Ici s) :=
      eventMass_congr_support fun j hj => ⟨fun h => h.2, fun h =>
        ⟨ri.trans (co hi hj (lt_of_lt_of_le (not_le.mp si) h)), h⟩⟩
    rw [e, ← right]
    exact eventMass_mono hw fun i h => h.2
  · push Not at crossing
    have e : eventMass w' {i | r ≤ f' i ∧ s ≤ g' i} = eventMass w' (f' ⁻¹' Set.Ici r) :=
      eventMass_congr_support fun j hj => ⟨fun h => h.1, fun h => ⟨h, crossing j hj h⟩⟩
    rw [e, ← left]
    exact eventMass_mono hw fun i h => h.1

end Families

end WhichStep.Basic.Probability

end

noncomputable section

/-! ## Test supermartingales

A test supermartingale is a nonnegative supermartingale whose initial value is at most one.
`IsTokenTestSupermartingale p h₀ M` has a value `M t` for every continuation `t` of the history `h₀`,
with the supermartingale inequality under the next-token rows `p (h₀ ++ t)` of a token kernel.

* `likelihoodRatio`: the likelihood ratio of a continuation under two token kernels.
* `hoeffdingProcess_isTokenTestSupermartingale`: for a response with values in `[0, 1]`, the
  exponential process of Hoeffding is a test supermartingale.
-/

namespace WhichStep.Basic.Probability

open MeasureTheory Finset
open Decision Sequence

/-! ### Token kernels -/

variable {V : Type*} [Fintype V]

/-- A nonnegative supermartingale on the continuations `t` of the history `h₀`
under the token kernel `p`: its expected next value under the row
`p (h₀ ++ t)` is at most its current value. -/
def IsTokenSupermartingale (p : TokenKernel V) (h₀ : List V) (M : List V → ℝ) : Prop :=
  (∀ t, 0 ≤ M t) ∧ ∀ t, expectation (p (h₀ ++ t)) (fun v => M (t ++ [v])) ≤ M t

/-- A token supermartingale whose value at the empty continuation is at most one. -/
def IsTokenTestSupermartingale (p : TokenKernel V) (h₀ : List V) (M : List V → ℝ) : Prop :=
  IsTokenSupermartingale p h₀ M ∧ M [] ≤ 1

/-- After one observed token the remaining process is again a token supermartingale. -/
theorem IsTokenSupermartingale.shift {p : TokenKernel V} {h₀ : List V} {M : List V → ℝ}
    (hM : IsTokenSupermartingale p h₀ M) (v : V) :
    IsTokenSupermartingale p (h₀ ++ [v]) (fun t => M (v :: t)) := by
  refine ⟨fun t => hM.1 (v :: t), fun t => ?_⟩
  have := hM.2 (v :: t)
  simpa [List.append_assoc] using this

/-! ### Likelihood ratios -/

/-- The likelihood ratio of a continuation `t` of the history `h` under the
alternative kernel `q` against the null kernel `p`, as a product of the
next-token ratios. A zero null mass makes the ratio zero. -/
def likelihoodRatio (q p : TokenKernel V) : List V → List V → ℝ
  | _, [] => 1
  | h, v :: t => q h v / p h v * likelihoodRatio q p (h ++ [v]) t

/-! ### Exponential supermartingales of bounded increments -/

/-- The running sum of a history-dependent score `f h v` along a continuation
`t` of the history `h`. -/
def pathSum (f : List V → V → ℝ) : List V → List V → ℝ
  | _, [] => 0
  | h, v :: t => f h v + pathSum f (h ++ [v]) t

omit [Fintype V] in
theorem pathSum_snoc (f : List V → V → ℝ) (h t : List V) (v : V) :
    pathSum f h (t ++ [v]) = pathSum f h t + f (h ++ t) v := by
  induction t generalizing h with
  | nil => simp [pathSum]
  | cons u t ih =>
    simp only [List.cons_append, pathSum, ih, List.append_assoc, List.singleton_append,
      List.nil_append]
    ring

omit [Fintype V] in
/-- On a path `x` of length `N`, the running sum is the sum over positions of the
increment at the history before each position. -/
theorem pathSum_eq_sum_before (f : List V → V → ℝ) (h₀ : List V) {N : ℕ}
    (x : Fin N → V) : pathSum f h₀ (List.ofFn x) = ∑ i, f (before h₀ x i) (x i) := by
  induction N generalizing h₀ with
  | zero => simp [pathSum]
  | succ n ih =>
    rw [List.ofFn_succ, pathSum, ih, Fin.sum_univ_succ, before_zero]
    simp only [before_succ]
    rfl

/-! ### Hoeffding's exponential process -/

/-- **Hoeffding's lemma** for a probability vector: a score with values in
`[0, 1]` has centred exponential moment at most `exp (θ² / 8)`. -/
theorem expectation_exp_mul_centered_le {w : V → ℝ} (hw : IsProbVec w) {f : V → ℝ}
    (hf : ∀ v, f v ∈ Set.Icc 0 1) (θ : ℝ) :
    expectation w (fun v => Real.exp (θ * centered w f v)) ≤ Real.exp (θ ^ 2 / 8) := by
  let _ : MeasurableSpace V := ⊤
  let _ : DiscreteMeasurableSpace V := ⟨fun _ => trivial⟩
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := toMeasure w hw)
    (measurable_of_finite f).aemeasurable (Filter.Eventually.of_forall hf)).mgf_le θ
  simp only [ProbabilityTheory.mgf, ← expectation_eq_integral hw] at h
  change expectation w (fun v => Real.exp (θ * (f v - expectation w f))) ≤ _
  refine h.trans_eq (congrArg Real.exp ?_)
  norm_num [NNReal.coe_div, NNReal.coe_pow, coe_nnNorm]
  ring

/-- The Hoeffding exponential process of a response `g` with previsible weights
`a`: `exp (θ Sₜ - θ²/8 · Aₜ)`, where `Sₜ` sums the weighted centred responses
`a h · (g h v - E_{p h} g h)` and `Aₜ` sums the weights along the continuation `t`. -/
def hoeffdingProcess (p : TokenKernel V) (g : List V → V → ℝ) (a : List V → ℝ) (θ : ℝ)
    (h₀ t : List V) : ℝ :=
  Real.exp (θ * pathSum (fun h v => a h * centered (p h) (g h) v) h₀ t -
    θ ^ 2 / 8 * pathSum (fun h _ => a h) h₀ t)

/-- **Hoeffding's supermartingale for token kernels.** For a response with values
in `[0, 1]` and previsible weights in `[0, 1]` (a previsible slice when the weights
are indicators), the Hoeffding exponential process is a token test
supermartingale for every real `θ`. The weight enters the compensator linearly
because `a² ≤ a` on `[0, 1]`. See
[Hoeffding (1963)](https://doi.org/10.1080/01621459.1963.10500830) and
[Azuma (1967)](https://doi.org/10.2748/tmj/1178243286). -/
theorem hoeffdingProcess_isTokenTestSupermartingale {p : TokenKernel V}
    (rows : IsRowStochastic p) {g : List V → V → ℝ} (hg : ∀ h v, g h v ∈ Set.Icc 0 1)
    {a : List V → ℝ} (ha : ∀ h, a h ∈ Set.Icc 0 1) (h₀ : List V) (θ : ℝ) :
    IsTokenTestSupermartingale p h₀ (hoeffdingProcess p g a θ h₀) := by
  let M := hoeffdingProcess p g a θ h₀
  refine ⟨⟨fun t => (Real.exp_pos _).le, fun t => ?_⟩, by
    simp [hoeffdingProcess, pathSum]⟩
  change expectation (p (h₀ ++ t)) (fun v => M (t ++ [v])) ≤ M t
  let h := h₀ ++ t
  have step (v : V) : M (t ++ [v]) = (M t * Real.exp (-(θ ^ 2 / 8 * a h))) *
      Real.exp (θ * a h * centered (p h) (g h) v) := by
    simp only [M, h, hoeffdingProcess, pathSum_snoc, ← Real.exp_add]
    congr 1
    ring
  simp only [step, expectation_const_mul]
  have mgf : expectation (p h) (fun v => Real.exp (θ * a h * centered (p h) (g h) v)) ≤
      Real.exp (θ ^ 2 / 8 * a h) := by
    refine (expectation_exp_mul_centered_le (rows h) (hg h) (θ * a h)).trans ?_
    rw [Real.exp_le_exp]
    have sq : a h ^ 2 ≤ a h := by nlinarith [(ha h).1, (ha h).2]
    calc (θ * a h) ^ 2 / 8 = θ ^ 2 / 8 * a h ^ 2 := by ring
      _ ≤ θ ^ 2 / 8 * a h := mul_le_mul_of_nonneg_left sq (by positivity)
  calc M t * Real.exp (-(θ ^ 2 / 8 * a h)) *
      expectation (p h) (fun v => Real.exp (θ * a h * centered (p h) (g h) v))
      ≤ M t * Real.exp (-(θ ^ 2 / 8 * a h)) * Real.exp (θ ^ 2 / 8 * a h) :=
        mul_le_mul_of_nonneg_left mgf (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
    _ = M t := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

end WhichStep.Basic.Probability

end

section

/-! ## Total variation, tests and events for finite masses

For finite real vectors `p q : α → ℝ` the shared total variation is
`totalVariation p q = (∑ a, |p a - q a|) / 2`. This section proves the facts that read it as the power
of a test: a test or an event separates two laws of equal total by at most their total variation, and
a map cannot increase it. Most statements need only that `p` and `q` have the same total; none needs
normalization unless it says so.
-/

namespace WhichStep.Basic.Probability

open Finset
open Decision (expectation)

variable {α : Type*} [Fintype α]

section PositivePart

/-- The positive parts of `p - q` sum to the total variation plus half the
difference of the totals. -/
theorem sum_max_sub_zero_eq (p q : α → ℝ) :
    ∑ a, max (p a - q a) 0 = totalVariation p q + ((∑ a, p a) - ∑ a, q a) / 2 := by
  have h (a : α) : max (p a - q a) 0 = (|p a - q a| + (p a - q a)) / 2 := by
    rcases le_total 0 (p a - q a) with h | h
    · rw [max_eq_left h, abs_of_nonneg h]; ring
    · rw [max_eq_right h, abs_of_nonpos h]; ring
  simp only [h, totalVariation, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- For equal totals, total variation is the positive mass of `p - q`. -/
theorem totalVariation_eq_sum_max_sub {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    totalVariation p q = ∑ a, max (p a - q a) 0 := by
  rw [sum_max_sub_zero_eq, mass, sub_self, zero_div, add_zero]

/-- For equal totals, total variation is the sum of `p - q` over the cells where
`p` exceeds `q`. -/
theorem totalVariation_eq_sum_filter {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) :
    totalVariation p q = ∑ a ∈ univ.filter (fun a => q a < p a), (p a - q a) := by
  rw [totalVariation_eq_sum_max_sub mass, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs with h
  · exact max_eq_left (sub_nonneg.mpr h.le)
  · exact max_eq_right (sub_nonpos.mpr (not_lt.mp h))

/-- For nonnegative vectors, total variation is at most the average total. -/
theorem totalVariation_le_half_sum_add {p q : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    totalVariation p q ≤ ((∑ a, p a) + ∑ a, q a) / 2 := by
  unfold totalVariation
  rw [← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun a _ =>
    abs_sub_le_iff.mpr ⟨by linarith [hq a], by linarith [hp a]⟩

/-- Probability vectors are at total variation at most one. -/
theorem totalVariation_le_one {p q : α → ℝ} (hp : IsProbVec p) (hq : IsProbVec q) :
    totalVariation p q ≤ 1 := by
  have h := totalVariation_le_half_sum_add hp.nonneg hq.nonneg
  rw [hp.sum_eq_one, hq.sum_eq_one] at h
  linarith

end PositivePart

section Tests

/-- A test with values in `[0, c]` separates `p` from `q` by at most `c` times
the positive mass of `p - q`. -/
theorem expectation_sub_le_mul_sum_max {p q g : α → ℝ} {c : ℝ}
    (hg : ∀ a, g a ∈ Set.Icc 0 c) :
    expectation p g - expectation q g ≤ c * ∑ a, max (p a - q a) 0 := by
  simp only [expectation, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  obtain ⟨g0, gc⟩ := hg a
  rcases le_total 0 (p a - q a) with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h]
    nlinarith

/-- A `[0, 1]`-valued test has advantage at most the positive mass of `p - q`. -/
theorem expectation_sub_le_sum_max {p q t : α → ℝ} (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ ∑ a, max (p a - q a) 0 := by
  simpa using expectation_sub_le_mul_sum_max (p := p) (q := q) ht

/-- A `[0, 1]`-valued test has advantage at most the total variation plus half
the difference of the totals. -/
theorem expectation_sub_le_totalVariation_add {p q t : α → ℝ} (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ totalVariation p q + ((∑ a, p a) - ∑ a, q a) / 2 :=
  (expectation_sub_le_sum_max ht).trans_eq (sum_max_sub_zero_eq p q)

/-- For equal totals, a `[0, 1]`-valued test has advantage at most the total
variation. -/
theorem expectation_sub_le_totalVariation {p q t : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    expectation p t - expectation q t ≤ totalVariation p q := by
  have h := expectation_sub_le_totalVariation_add (p := p) (q := q) ht
  rwa [mass, sub_self, zero_div, add_zero] at h

/-- For equal totals, a `[0, 1]`-valued test separates the two laws by at most
their total variation, in either direction. -/
theorem abs_expectation_sub_le_totalVariation {p q t : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (ht : ∀ a, t a ∈ Set.Icc 0 1) :
    |expectation p t - expectation q t| ≤ totalVariation p q := by
  rw [abs_le]
  constructor
  · have h := expectation_sub_le_totalVariation (p := q) (q := p) mass.symm ht
    rw [totalVariation_comm] at h
    linarith
  · exact expectation_sub_le_totalVariation mass ht

end Tests

section Events

/-- The expectation of an event's indicator is the event's mass. -/
theorem expectation_indicator (p : α → ℝ) (s : Set α) :
    expectation p (s.indicator fun _ => 1) = eventMass p s := by
  classical
  rw [expectation, eventMass_def]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h : a ∈ s <;> simp [h]

theorem eventMass_singleton (p : α → ℝ) (a : α) : eventMass p {a} = p a := by
  classical
  rw [eventMass_def]
  simp

theorem eventMass_coe_finset (p : α → ℝ) (s : Finset α) :
    eventMass p (s : Set α) = ∑ a ∈ s, p a := by
  classical
  rw [eventMass_def, ← Finset.sum_filter]
  congr 1
  ext a
  simp

omit [Fintype α] in
private theorem indicator_mem_Icc (s : Set α) (a : α) :
    s.indicator (fun _ => (1 : ℝ)) a ∈ Set.Icc 0 1 := by
  by_cases h : a ∈ s <;> simp [h]

/-- For equal totals, every event moves by at most the total variation. -/
theorem eventMass_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Set α) : eventMass p s - eventMass q s ≤ totalVariation p q := by
  rw [← expectation_indicator, ← expectation_indicator]
  exact expectation_sub_le_totalVariation mass (indicator_mem_Icc s)

/-- For equal totals, every event moves by at most the total variation, in
absolute value. -/
theorem abs_eventMass_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Set α) : |eventMass p s - eventMass q s| ≤ totalVariation p q := by
  rw [← expectation_indicator, ← expectation_indicator]
  exact abs_expectation_sub_le_totalVariation mass (indicator_mem_Icc s)

/-- For equal totals, the mass of a finite set of cells moves by at most the
total variation. -/
theorem sum_sub_sum_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a)
    (s : Finset α) : ∑ a ∈ s, p a - ∑ a ∈ s, q a ≤ totalVariation p q := by
  rw [← eventMass_coe_finset, ← eventMass_coe_finset]
  exact eventMass_sub_le_totalVariation mass _

/-- For equal totals, each cell moves by at most the total variation. -/
theorem abs_sub_le_totalVariation {p q : α → ℝ} (mass : ∑ a, p a = ∑ a, q a) (a : α) :
    |p a - q a| ≤ totalVariation p q := by
  rw [← eventMass_singleton p, ← eventMass_singleton q]
  exact abs_eventMass_sub_le_totalVariation mass _

/-- Inclusion–exclusion for two events, for any masses. -/
theorem eventMass_union_add_inter (p : α → ℝ) (s t : Set α) :
    eventMass p (s ∪ t) + eventMass p (s ∩ t) = eventMass p s + eventMass p t := by
  classical
  simp only [eventMass_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases hs : a ∈ s <;> by_cases ht : a ∈ t <;> simp [hs, ht]

/-- The union bound for two events under nonnegative masses. -/
theorem eventMass_union_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (s t : Set α) :
    eventMass p (s ∪ t) ≤ eventMass p s + eventMass p t := by
  have h := eventMass_union_add_inter p s t
  have h0 := eventMass_nonneg hp (s ∩ t)
  linarith

/-- The union bound over a finite family of events under nonnegative masses. -/
theorem eventMass_biUnion_le {ι : Type*} {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (I : Finset ι)
    (s : ι → Set α) : eventMass p (⋃ i ∈ I, s i) ≤ ∑ i ∈ I, eventMass p (s i) := by
  classical
  refine Finset.induction_on I (by simp) ?_
  intro i I hi ih
  rw [Finset.set_biUnion_insert, Finset.sum_insert hi]
  exact (eventMass_union_le hp _ _).trans (add_le_add le_rfl ih)

/-- The union bound over a finite index type under nonnegative masses. -/
theorem eventMass_iUnion_le {ι : Type*} [Fintype ι] {p : α → ℝ} (hp : ∀ a, 0 ≤ p a)
    (s : ι → Set α) : eventMass p (⋃ i, s i) ≤ ∑ i, eventMass p (s i) := by
  simpa using eventMass_biUnion_le hp Finset.univ s

end Events

section Push

variable {β : Type*} [Fintype β] [DecidableEq β]

omit [Fintype β] in
private theorem pushMass_sub (f : α → β) (p q : α → ℝ) (b : β) :
    pushMass f p b - pushMass f q b = pushMass f (fun a => p a - q a) b := by
  simp only [pushMass, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun a _ => by split_ifs <;> simp

omit [Fintype β] in
private theorem abs_pushMass_le (f : α → β) (d : α → ℝ) (b : β) :
    |pushMass f d b| ≤ pushMass f (fun a => |d a|) b := by
  unfold pushMass
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq (Finset.sum_congr rfl fun a _ => ?_))
  split_ifs <;> simp

/-- Total variation does not increase under a map. No hypothesis on the masses. -/
theorem totalVariation_pushMass_le (f : α → β) (p q : α → ℝ) :
    totalVariation (pushMass f p) (pushMass f q) ≤ totalVariation p q := by
  unfold totalVariation
  apply div_le_div_of_nonneg_right _ (by norm_num)
  calc ∑ b, |pushMass f p b - pushMass f q b|
      ≤ ∑ b, pushMass f (fun a => |p a - q a|) b :=
        Finset.sum_le_sum fun b _ => by rw [pushMass_sub]; exact abs_pushMass_le f _ b
    _ = ∑ a, |p a - q a| := pushMass_sum f _

end Push

end WhichStep.Basic.Probability

end

section

/-! ## Applying a uniform permutation

One permutation supplies uniform images of all points and all ordered pairs of distinct points.
The common counting argument uses bijections carrying one fibre onto another.
-/

namespace WhichStep.Basic.Probability

open scoped Finset

/-- A function of a uniform part of a uniform noise has the law of this function of a uniform
draw. -/
theorem pushMass_part {A B C : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    [DecidableEq C] {π : A → B} {F : B → C} {p : C → ℝ}
    (part : pushMass π (uniformVec A) = uniformVec B) (law : pushMass F (uniformVec B) = p) :
    pushMass (fun a => F (π a)) (uniformVec A) = p := by
  rw [← law, ← part, pushMass_comp]
  rfl

/-- If permutations of the arguments move the fibres of `F` onto each other, then `F` carries the
uniform law to the uniform law. -/
theorem pushMass_uniformVec_of_moves {A B : Type*} [Fintype A] [Nonempty A] [Fintype B]
    [DecidableEq B] {F : A → B}
    (move : ∀ b b', ∃ σ : Equiv.Perm A, ∀ a, F (σ a) = b' ↔ F a = b) :
    pushMass F (uniformVec A) = uniformVec B := by
  obtain ⟨a₀⟩ := ‹Nonempty A›
  refine pushMass_uniformVec_of_card_fiber F (c := #{a | F a = F a₀})
    (Finset.card_pos.mpr ⟨a₀, by simp⟩) fun b => ?_
  obtain ⟨σ, hσ⟩ := move b (F a₀)
  exact Finset.card_equiv σ fun a => by simp [hσ]

/-- **A uniform element of a transitive group** carries every point to a uniform point. -/
theorem pushMass_smul_uniformVec {G X : Type*} [Group G] [Fintype G] [Fintype X] [DecidableEq X]
    [MulAction G X] [MulAction.IsPretransitive G X] (i : X) :
    pushMass (fun τ : G => τ • i) (uniformVec G) = uniformVec X := by
  funext j
  have one := (isProbVec_uniformVec (α := G)).sum_eq_one
  simp only [uniformVec_apply] at one
  have key := Symmetry.uniform_group_images (G := G) (X := X) i j
  rw [one] at key
  exact key

/-- A permutation can send one embedding of a finite set to any other. -/
theorem isPretransitive_embeddings (I X : Type*) [Finite I] :
    MulAction.IsPretransitive (Equiv.Perm X) (I ↪ X) := by
  refine ⟨fun y y' => ?_⟩
  obtain ⟨τ, hτ⟩ := Equiv.Perm.exists_extending_pair y y' y.injective y'.injective
  exact ⟨τ, Function.Embedding.ext hτ⟩

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- A uniform permutation sends a point to a uniform point. -/
theorem pushMass_perm (x : A) :
    pushMass (fun τ : Equiv.Perm A => τ x) (uniformVec _) = uniformVec A :=
  pushMass_smul_uniformVec (G := Equiv.Perm A) x

omit [Fintype A] [DecidableEq A] in
/-- The images of two distinct points under a permutation. -/
def permuteDistinctPair (y : {y : A × A // y.1 ≠ y.2}) (τ : Equiv.Perm A) :
    {y : A × A // y.1 ≠ y.2} :=
  ⟨(τ y.1.1, τ y.1.2), τ.injective.ne y.2⟩

/-- A uniform permutation sends two distinct points to a uniform pair of distinct points. -/
theorem pushMass_perm_pair (y : {y : A × A // y.1 ≠ y.2}) :
    pushMass (permuteDistinctPair y) (uniformVec _) = uniformVec {y : A × A // y.1 ≠ y.2} := by
  refine pushMass_uniformVec_of_moves fun b b' => ?_
  have inj (b : {y : A × A // y.1 ≠ y.2}) :
      Function.Injective fun i : Bool => if i then b.1.1 else b.1.2 := by
    intro i j
    cases i <;> cases j <;> simp [b.2, b.2.symm]
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair _ _ (inj b) (inj b')
  have h₁ : σ b.1.1 = b'.1.1 := hσ true
  have h₂ : σ b.1.2 = b'.1.2 := hσ false
  refine ⟨Equiv.mulLeft σ, fun τ => ?_⟩
  simp [permuteDistinctPair, Subtype.ext_iff, Prod.ext_iff, ← h₁, ← h₂]

end WhichStep.Basic.Probability

end
