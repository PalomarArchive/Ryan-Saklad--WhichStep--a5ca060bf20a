module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Complex.HasPrimitives
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.Sigmoid
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.LinearAlgebra.Center
public import Mathlib.Order.Monotone.Union
public import Mathlib.Probability.CondVar
public import WhichStep.Basic.Decision
public import WhichStep.Basic.Patching
public import WhichStep.Basic.Processes

/-! # Luck, credit and Shapley values -/

@[expose] public section

section

/-! ## Two inputs put together along the coordinates that were read -/

namespace WhichStep.Basic.Sensitivity.AdaptiveTrees

open Set MeasureTheory

universe u v

variable {I : Type*} {A : I → Type*}

/-- Paste the read coordinates of the first input onto all other coordinates
of the second input. -/
def refresh [DecidableEq I] (s : Finset I) (x y : ∀ i, A i) (i : I) :=
  if i ∈ s then x i else y i

end WhichStep.Basic.Sensitivity.AdaptiveTrees

end

section

/-! ## Chronological luck and baseline-corrected policy evaluation

A finite decision tree may stop at different times across branches. Each
node carries its actual action probabilities and a freely chosen baseline
for each action. Expectations weight complete paths by these probabilities.
-/

namespace WhichStep.Basic.Sensitivity.Luck

universe u
variable {A : Type u} [Fintype A]

inductive ChanceTree (A : Type*) [Fintype A] where
  | leaf (outcome : ℝ)
  | draw (p : A → ℝ) (nonneg : ∀ a, 0 ≤ p a) (total : ∑ a, p a = 1)
      (baseline : A → ℝ) (next : A → ChanceTree A)

namespace ChanceTree

/-- A realized path remembers the sampled action at each visited node. -/
def Path : ChanceTree A → Type u
  | .leaf _ => PUnit.{u+1}
  | .draw _ _ _ _ next => (a : A) × (next a).Path

def expect : (t : ChanceTree A) → (t.Path → ℝ) → ℝ
  | .leaf _, f => f ⟨⟩
  | .draw p _ _ _ next, f => ∑ a, p a * (next a).expect (fun path ↦ f ⟨a,path⟩)

def outcome : (t : ChanceTree A) → t.Path → ℝ
  | .leaf y, _ => y
  | .draw _ _ _ _ next, ⟨a,path⟩ => (next a).outcome path

def value (t : ChanceTree A) : ℝ := t.expect t.outcome

def credit (p b : A → ℝ) (a : A) : ℝ := b a - ∑ j, p j * b j

/-- The estimator subtracts the observed baseline increment at every draw. -/
def estimate : (t : ChanceTree A) → t.Path → ℝ
  | .leaf y, _ => y
  | .draw p _ _ b next, ⟨a,path⟩ => (next a).estimate path - credit p b a

/-- Squared discrepancies between the true conditional-value increment and
the chosen baseline increment along the actual trajectory. -/
def residualEnergy : (t : ChanceTree A) → t.Path → ℝ
  | .leaf _, _ => 0
  | .draw p hp total b next, ⟨a,path⟩ =>
      ((next a).value - (draw p hp total b next).value - credit p b a)^2 +
        (next a).residualEnergy path

theorem expect_const (t : ChanceTree A) (c : ℝ) : t.expect (fun _ ↦ c) = c := by
  induction t with
  | leaf => rfl
  | draw p hp total b next ih =>
    simp only [expect,ih,← Finset.sum_mul,total,one_mul]

theorem expect_add (t : ChanceTree A) (f g : t.Path → ℝ) :
    t.expect (fun u ↦ f u + g u) = t.expect f + t.expect g := by
  induction t with
  | leaf => rfl
  | draw p hp total b next ih => simp only [expect,ih,mul_add,Finset.sum_add_distrib]

theorem expect_mul (t : ChanceTree A) (c : ℝ) (f : t.Path → ℝ) :
    t.expect (fun u ↦ c * f u) = c * t.expect f := by
  induction t with
  | leaf => rfl
  | draw p hp total b next ih =>
    simp only [expect,ih,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

theorem expect_shift (t : ChanceTree A) (f : t.Path → ℝ) (c : ℝ) :
    t.expect (fun u ↦ f u - c) = t.expect f - c := by
  simpa only [sub_eq_add_neg, expect_const] using t.expect_add f (fun _ ↦ -c)

theorem credit_mean_zero (p b : A → ℝ) (pm : ∑ a, p a = 1) :
    ∑ a, p a * credit p b a = 0 := by
  simp [credit,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,pm]

/-- On a finite chance tree the expected outcome after subtracting the centered baseline
increments equals the value of the tree. -/
theorem estimate_unbiased (t : ChanceTree A) : t.expect t.estimate = t.value := by
  induction t with
  | leaf => rfl
  | draw p hp total b next ih =>
    simp only [expect,estimate,expect_shift,ih,mul_sub,Finset.sum_sub_distrib,
      credit_mean_zero p b total, sub_zero]
    rfl

private theorem shifted_square (t : ChanceTree A) (f : t.Path → ℝ) (k : ℝ) :
    t.expect (fun u ↦ ((f u - t.expect f) + k)^2) =
    t.expect (fun u ↦ (f u - t.expect f)^2) + k^2 := by
  have h (u : t.Path) : ((f u - t.expect f) + k)^2 =
      (f u - t.expect f)^2 + (2*k)*(f u - t.expect f) + k^2 := by ring
  simp only [h,expect_add,expect_mul,expect_shift,expect_const,sub_self,mul_zero,add_zero]

/-- The variance of the baseline-corrected estimator is exactly the expected sum of
squared residual increments, including early-stopping policies. -/
theorem residual_variance (t : ChanceTree A) :
    t.expect (fun u ↦ (t.estimate u - t.value)^2) = t.expect t.residualEnergy := by
  induction t with
  | leaf => simp [expect,estimate,value,outcome,residualEnergy]
  | draw p hp total b next ih =>
    simp only [expect,estimate,residualEnergy,expect_add,expect_const]
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    let v := (draw p hp total b next).value
    let k := (next a).value - v - credit p b a
    have he (u : (next a).Path) : ((next a).estimate u - credit p b a - v)^2 =
        (((next a).estimate u - (next a).expect (next a).estimate) + k)^2 := by
      rw [estimate_unbiased]
      dsimp [k]
      ring
    change (next a).expect (fun u ↦ ((next a).estimate u - credit p b a - v)^2) = _
    simp_rw [he]
    rw [shifted_square,estimate_unbiased,ih,add_comm]

end ChanceTree

end WhichStep.Basic.Sensitivity.Luck

end

section

/-! ## The generation of a run as a chance tree

Generating `n` tokens from a row-stochastic token kernel `p` after an output `g` is a
`Luck.ChanceTree`: each node is the history so far, carries the kernel row at that
history and a baseline, and each leaf carries the reward of the generated output
(`kernelChanceTree`). Its paths are the token strings (`kernelPath`), and expectation over
the tree is summation against the trace mass of the kernel
(`kernelChanceTree_expect`).

Exact real arithmetic; the reward is any real function of the generated output.
-/

namespace WhichStep.Basic.Sensitivity

open MeasureTheory ProbabilityTheory Sequence Probability

noncomputable section

variable {V : Type*} [Fintype V]

/-- The chance tree of `n` draws from the rows of the kernel `p` after the output `g`, with
baseline `b` at each history and reward `reward` of the final output. -/
def kernelChanceTree (p : TokenKernel V) (rows : IsRowStochastic p) (b : List V → V → ℝ)
    (reward : List V → ℝ) : List V → ℕ → Luck.ChanceTree V
  | g, 0 => .leaf (reward g)
  | g, n + 1 => .draw (p g) (rows g).nonneg (rows g).sum_eq_one (b g)
      fun a => kernelChanceTree p rows b reward (g ++ [a]) n

/-- The path of the chance tree that draws the tokens of `x` in order. -/
def kernelPath (p : TokenKernel V) (rows : IsRowStochastic p) (b : List V → V → ℝ)
    (reward : List V → ℝ) : (g : List V) → (n : ℕ) → (Fin n → V) →
      (kernelChanceTree p rows b reward g n).Path
  | _, 0, _ => ⟨⟩
  | g, n + 1, x => ⟨x 0, kernelPath p rows b reward (g ++ [x 0]) n (Fin.tail x)⟩

variable (p : TokenKernel V) (rows : IsRowStochastic p) (b : List V → V → ℝ)
  (reward : List V → ℝ)

theorem kernelPath_cons (g : List V) (n : ℕ) (a : V) (x : Fin n → V) :
    kernelPath p rows b reward g (n + 1) (Fin.cons a x) =
      ⟨a, kernelPath p rows b reward (g ++ [a]) n x⟩ := rfl

/-- Expectation over the kernel's chance tree is summation against the trace mass. -/
theorem kernelChanceTree_expect (g : List V) (n : ℕ)
    (F : (kernelChanceTree p rows b reward g n).Path → ℝ) :
    (kernelChanceTree p rows b reward g n).expect F =
      ∑ x : Fin n → V, traceMass p g n x * F (kernelPath p rows b reward g n x) := by
  induction n generalizing g with
  | zero =>
    simp only [kernelChanceTree, Luck.ChanceTree.expect, Finset.univ_unique, traceMass_zero,
      one_mul, Finset.sum_singleton]
    rfl
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ : Fin (n + 1) => V).sum_comp, Fintype.sum_prod_type]
    change ∑ a, p g a * (kernelChanceTree p rows b reward (g ++ [a]) n).expect
      (fun path => F ⟨a, path⟩) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = traceMass p g (n + 1) (Fin.cons a x) * F (kernelPath p rows b reward g (n + 1) (Fin.cons a x))
    rw [traceMass_cons, kernelPath_cons, mul_assoc]

/-- The leaf outcome of a path is the reward of the generated output. -/
theorem kernelChanceTree_outcome (g : List V) (n : ℕ) (x : Fin n → V) :
    (kernelChanceTree p rows b reward g n).outcome (kernelPath p rows b reward g n x) =
      reward (g ++ List.ofFn x) := by
  induction n generalizing g with
  | zero => simp [kernelChanceTree, kernelPath, Luck.ChanceTree.outcome]
  | succ n ih =>
    change (kernelChanceTree p rows b reward (g ++ [x 0]) n).outcome
      (kernelPath p rows b reward (g ++ [x 0]) n (Fin.tail x)) = _
    rw [ih, List.ofFn_succ, List.append_assoc, List.singleton_append]
    rfl

/-- The value of the kernel's chance tree is the expected reward under the trace mass. -/
theorem kernelChanceTree_value (g : List V) (n : ℕ) :
    (kernelChanceTree p rows b reward g n).value =
      ∑ x : Fin n → V, traceMass p g n x * reward (g ++ List.ofFn x) := by
  rw [Luck.ChanceTree.value, kernelChanceTree_expect]
  simp only [kernelChanceTree_outcome]

end

end WhichStep.Basic.Sensitivity

end

section

namespace WhichStep.Basic.Sensitivity.Luck

open Decision (expectation)
open Sequence (TokenKernel traceMass)

/-- Expected terminal score under the proposer continuation law after the first `k`
events of `x`. The supplied kernel determines the continuation at every history. -/
noncomputable def proposerPrefixValue {V : Type*} [Fintype V] (K : TokenKernel V)
    (score : List V → ℝ) {n : ℕ} (x : Fin n → V) (k : ℕ) : ℝ :=
  let g := (List.ofFn x).take k
  expectation (traceMass K g (n - k)) (fun y => score (g ++ List.ofFn y))

/-- The change in the expected terminal score at one reveal. -/
noncomputable def proposerChronologicalCredit {V : Type*} [Fintype V] (K : TokenKernel V)
    (score : List V → ℝ) {n : ℕ} (x : Fin n → V) (i : ℕ) : ℝ :=
  proposerPrefixValue K score x (i + 1) - proposerPrefixValue K score x i

end WhichStep.Basic.Sensitivity.Luck

end

section

/-! ## Chronological credit under a proposer

The finite history recursion computes the Doob exposure increments of a terminal
score under the selected continuation law. See Yufei Zhao, *Probabilistic Methods
in Combinatorics*, Example 9.2.4, for the exposure martingale.
-/

namespace WhichStep.Basic.Sensitivity.Luck

open Decision (expectation)
open Sequence (TokenKernel traceMass before)
open Processes (walk walk_eq_trace)

variable {V : Type*} [Fintype V]

/-- The prior uses the proposer's full rollout from the empty history. -/
theorem proposerPrefixValue_zero (K : TokenKernel V) (score : List V → ℝ)
    {n : ℕ} (x : Fin n → V) :
    proposerPrefixValue K score x 0 =
      expectation (traceMass K [] n) (fun y => score (List.ofFn y)) := by
  simp [proposerPrefixValue]

/-- After all events are known the continuation value is the terminal score. -/
theorem proposerPrefixValue_terminal (K : TokenKernel V) (score : List V → ℝ)
    {n : ℕ} (x : Fin n → V) :
    proposerPrefixValue K score x n = score (List.ofFn x) := by
  unfold proposerPrefixValue
  rw [List.take_of_length_le (by simp), Nat.sub_self]
  simp [expectation]

/-- The total signed credit on any path is its terminal score minus the prior mean. -/
theorem sum_proposerChronologicalCredit (K : TokenKernel V) (score : List V → ℝ)
    {n : ℕ} (x : Fin n → V) :
    (∑ i ∈ Finset.range n, proposerChronologicalCredit K score x i) =
      score (List.ofFn x) - expectation (traceMass K [] n) (fun y => score (List.ofFn y)) := by
  rw [show (∑ i ∈ Finset.range n, proposerChronologicalCredit K score x i) =
    proposerPrefixValue K score x n - proposerPrefixValue K score x 0 from
      Finset.sum_range_sub (proposerPrefixValue K score x) n,
    proposerPrefixValue_terminal, proposerPrefixValue_zero]

/-- At a reveal the signed credit is the same centered increment used in the
chance-tree baseline correction with the exact continuation values. -/
theorem proposerChronologicalCredit_eq_credit (K : TokenKernel V) (score : List V → ℝ)
    {n : ℕ} (x : Fin n → V) (i : Fin n) :
    let g := before [] x i
    let v := fun a => expectation (traceMass K (g ++ [a]) (n - (i.val + 1)))
      (fun y => score (g ++ [a] ++ List.ofFn y))
    proposerChronologicalCredit K score x i = ChanceTree.credit (K g) v (x i) := by
  dsimp only
  have beforeEq : before [] x i = (List.ofFn x).take i.val := rfl
  have afterEq : (List.ofFn x).take (i.val + 1) = before [] x i ++ [x i] := by
    rw [List.take_add_one, beforeEq]
    simp
  have left : n - i.val = (n - (i.val + 1)) + 1 := by omega
  unfold proposerChronologicalCredit proposerPrefixValue ChanceTree.credit
  rw [afterEq, ← beforeEq, left]
  change (∑ y, traceMass K _ _ y * _) - (∑ y, traceMass K _ _ y * _) = _
  rw [← walk_eq_trace K score ((n - (i.val + 1)) + 1), walk]
  simp only [walk_eq_trace, expectation]

end WhichStep.Basic.Sensitivity.Luck

end

section

/-! Luck and variance allocations for a finite Hoeffding spectrum. -/

open Finset BigOperators

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Spectrum

variable {I : Type*} [Fintype I] [DecidableEq I]

noncomputable def totalVariance (w : Finset I → ℝ) : ℝ := ∑ s : Finset I, w s

noncomputable def closed (w : Finset I → ℝ) (r : Finset I) : ℝ :=
  ∑ s : Finset I, if s ⊆ r then w s else 0

noncomputable def shapley (w : Finset I → ℝ) (i : I) : ℝ :=
  ∑ s : Finset I, if i ∈ s then w s / s.card else 0

theorem shapley_sum (w : Finset I → ℝ) (zero : w ∅ = 0) :
    (∑ i, shapley w i) = totalVariance w := by
  unfold shapley totalVariance
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter, show (Finset.univ.filter fun i => i ∈ s) = s by ext i; simp, sum_const, nsmul_eq_mul]
  by_cases h : s = ∅
  · simp [h,zero]
  · have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr (nonempty_iff_ne_empty.mpr h)
    field_simp

end Spectrum

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! Nested conditional variance increments and chronology in the variance game. -/

open Finset BigOperators MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Chronological

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- A newly eligible interaction contributes its full energy to the one
coordinate just added. -/
theorem marginal_eq (w : Finset I → ℝ) (i : I) (R : Finset I) (hi : i ∉ R) :
    Spectrum.closed w (insert i R) - Spectrum.closed w R =
      ∑ S : Finset I, if i ∈ S ∧ S ⊆ insert i R then w S else 0 := by
  unfold Spectrum.closed
  rw [← sum_sub_distrib]
  apply sum_congr rfl
  intro S _
  by_cases h : S ⊆ insert i R
  · by_cases hs : i ∈ S
    · have hn : ¬S ⊆ R := fun hr => hi (hr hs)
      simp [h,hs,hn]
    · have hr : S ⊆ R := fun j hj => (mem_insert.mp (h hj)).resolve_left (fun q => hs (q ▸ hj))
      simp [h,hs,hr]
  · have hr : ¬S ⊆ R := fun q => h (q.trans (subset_insert i R))
    simp [h,hr]

end Chronological

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! ## Fixing some coordinates of a product tape

Keep the coordinates in a given set and redraw the others under the product law. This is
the keep-or-redraw operation of Quillien and Lucas (2024, Eq. 1) for a fixed set.
-/

open Finset BigOperators MeasureTheory

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace RealizedKeep

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

/-! ### Fixing none or all of the coordinates -/

variable {X : I → Type*} [∀ j, MeasurableSpace (X j)]

/-- Mean response after fixing precisely `S` to the realized tape and
redrawing the remaining coordinates from the original product law. -/
def fixedMean (μ : ∀ j, Measure (X j)) (f : (∀ j, X j) → ℝ) (x : ∀ j, X j)
    (S : Finset I) : ℝ :=
  ∫ y, f (AdaptiveTrees.refresh S x y) ∂Measure.pi μ

@[simp] theorem fixedMean_empty (μ : ∀ j, Measure (X j)) (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    fixedMean μ f x ∅ = ∫ y, f y ∂Measure.pi μ := by
  have h (y : ∀ j, X j) : AdaptiveTrees.refresh (∅ : Finset I) x y = y := by
    funext j
    simp [AdaptiveTrees.refresh]
  simp [fixedMean, h]

@[simp] theorem fixedMean_univ (μ : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (μ j)] (f : (∀ j, X j) → ℝ) (x : ∀ j, X j) :
    fixedMean μ f x Finset.univ = f x := by
  have h (y : ∀ j, X j) : AdaptiveTrees.refresh (Finset.univ : Finset I) x y = x := by
    funext j
    simp [AdaptiveTrees.refresh]
  simp [fixedMean, h]

end

end RealizedKeep

end WhichStep.Basic.Sensitivity.Pivotality

end

noncomputable section

/-! ## The mean of a rectangle indicator with some coordinates fixed -/

open Finset BigOperators MeasureTheory Set
open scoped Classical

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace RealizedKeep

variable {I : Type*} {X : I → Type*} [Fintype I] [DecidableEq I] [∀ j, MeasurableSpace (X j)]

omit [Fintype I] in
theorem measurable_refresh (S : Finset I) (x : ∀ j, X j) :
    Measurable (AdaptiveTrees.refresh S x : (∀ j, X j) → (∀ j, X j)) := by
  apply Measurable.of_eval
  intro j
  by_cases h : j ∈ S
  · simp [AdaptiveTrees.refresh, h]
  · simpa [AdaptiveTrees.refresh, h] using (measurable_pi_apply (X := X) j)

variable (μ : ∀ j, Measure (X j)) [∀ j, IsProbabilityMeasure (μ j)]

/-- A cylinder event keeps the truth values of its retained coordinates,
and independently averages each other coordinate event. -/
theorem fixedMean_indicator_pi (T : Finset I) (E : ∀ j, Set (X j))
    (hE : ∀ j, MeasurableSet (E j)) (x : ∀ j, X j) (S : Finset I) :
    fixedMean μ ((T : Set I).pi E |>.indicator (1 : (∀ j, X j) → ℝ)) x S =
      ∏ j ∈ T, if j ∈ S then (if x j ∈ E j then 1 else 0) else (μ j).real (E j) := by
  let A (j : I) := if j ∈ S then (if x j ∈ E j then Set.univ else ∅) else E j
  have hA (j : I) : MeasurableSet (A j) := by
    unfold A
    split <;> [split <;> simp; exact hE j]
  have he (y : ∀ j, X j) :
      AdaptiveTrees.refresh S x y ∈ (T : Set I).pi E ↔ y ∈ (T : Set I).pi A := by
    simp only [Set.mem_pi, Finset.mem_coe]
    apply forall_congr'
    intro j
    by_cases h : j ∈ S
    · by_cases h₂ : x j ∈ E j <;> simp [AdaptiveTrees.refresh, A, h, h₂]
    · simp [AdaptiveTrees.refresh, A, h]
  have hπ : MeasurableSet ((T : Set I).pi A) :=
    MeasurableSet.pi (Finset.finite_toSet T).countable (fun j _ => hA j)
  unfold fixedMean
  simp_rw [Set.indicator, he]
  change (∫ y, ((T : Set I).pi A).indicator (1 : (∀ j, X j) → ℝ) y ∂Measure.pi μ) = _
  rw [integral_indicator_one hπ, measureReal_def, Measure.pi_pi_finset, ENNReal.toReal_prod]
  apply prod_congr rfl
  intro j _
  by_cases h : j ∈ S
  · by_cases h₂ : x j ∈ E j <;> simp [A, h, h₂]
  · simp [A, h, measureReal_def]

end RealizedKeep

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! ## Inputs with one value per coordinate -/

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Adaptive

open MeasureTheory MeasureTheory.Measure Set Finset BigOperators
open scoped Function

variable {I : Type*} {A : I → Type*} [Fintype I] [DecidableEq I]
variable [∀ i, MeasurableSpace (A i)]

abbrev Input (A : I → Type*) := ∀ i, A i

end Adaptive

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! ## The four Shapley axioms

A game on a finite player type `I` is a worth `v : Finset I → ℝ` for every
coalition, normalized by `v ∅ = 0`. An allocation rule assigns every game a
payoff to each player. The axioms are those of
[Shapley, *A value for n-person games*, 1953](https://doi.org/10.1515/9781400881970-018):
efficiency, symmetry for interchangeable players, the null-player axiom and
additivity, each imposed only on normalized games.
-/

namespace WhichStep.Basic.Sensitivity.Pivotality

open Finset

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Players `i` and `j` are interchangeable in `v`: adding either one to a
coalition containing neither yields the same worth. -/
def Interchangeable (v : Finset I → ℝ) (i j : I) : Prop :=
  ∀ S : Finset I, i ∉ S → j ∉ S → v (insert i S) = v (insert j S)

/-- Player `i` is null in `v`: adding `i` to any coalition leaves its worth
unchanged. -/
def NullPlayer (v : Finset I → ℝ) (i : I) : Prop :=
  ∀ S : Finset I, v (insert i S) = v S

/-- Efficiency, symmetry, the null-player axiom and additivity on games with
`v ∅ = 0`. No homogeneity or continuity is imposed. -/
structure ShapleyAxioms (φ : (Finset I → ℝ) → I → ℝ) : Prop where
  efficient : ∀ v, v ∅ = 0 → ∑ i, φ v i = v univ
  symmetric : ∀ v, v ∅ = 0 → ∀ i j, Interchangeable v i j → φ v i = φ v j
  null : ∀ v, v ∅ = 0 → ∀ i, NullPlayer v i → φ v i = 0
  additive : ∀ v w, v ∅ = 0 → w ∅ = 0 → φ (v + w) = φ v + φ w

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! Equal splitting of each Hoeffding dividend under a uniform random order. -/

open Finset BigOperators

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Shapley

variable {I : Type*} [Fintype I] [LinearOrder I]

def predecessors (π : Equiv.Perm I) (i : I) : Finset I :=
  univ.filter fun j => π j < π i

def lastIn (π : Equiv.Perm I) (s : Finset I) (i : I) : Prop :=
  i ∈ s ∧ ∀ j ∈ s, π j ≤ π i

instance (π : Equiv.Perm I) (s : Finset I) (i : I) : Decidable (lastIn π s i) :=
  inferInstanceAs (Decidable (i ∈ s ∧ ∀ j ∈ s, π j ≤ π i))

theorem last_iff_insert (π : Equiv.Perm I) (s : Finset I) (i : I) :
    lastIn π s i ↔ i ∈ s ∧ s ⊆ insert i (predecessors π i) := by
  unfold lastIn predecessors
  simp only [Finset.subset_iff,mem_insert,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi, fun j hj => ?_⟩
    rcases lt_or_eq_of_le (h j hj) with hlt | heq
    · exact Or.inr hlt
    · exact Or.inl (π.injective heq)
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun j hj => ?_⟩
    rcases h hj with rfl | lt
    · rfl
    · exact lt.le

omit [Fintype I] in
private theorem last_exists_unique (π : Equiv.Perm I) {s : Finset I} (hs : s.Nonempty) :
    ∃! i, lastIn π s i := by
  obtain ⟨i,hi,hm⟩ := exists_max_image s π hs
  refine ⟨i,⟨hi,hm⟩,fun j hj => ?_⟩
  exact π.injective (le_antisymm (hm j hj.1) (hj.2 i hi))

def lastCount (s : Finset I) (i : I) : ℕ :=
  (univ.filter fun π : Equiv.Perm I => lastIn π s i).card

omit [Fintype I] [LinearOrder I] in
private theorem swap_mem [DecidableEq I] (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) (k : I) :
    Equiv.swap i j k ∈ s ↔ k ∈ s := by
  by_cases h₁ : k = i
  · subst k
    simp [hi,hj]
  by_cases h₂ : k = j
  · subst k
    simp [hi,hj]
  rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

theorem lastCount_eq (s : Finset I) {i j : I} (hi : i ∈ s) (hj : j ∈ s) :
    lastCount s i = lastCount s j := by
  let flip (π : Equiv.Perm I) := (Equiv.swap i j).trans π
  have flip_bij : Function.Bijective flip := by
    apply Function.Involutive.bijective
    intro π
    ext k
    simp [flip]
  unfold lastCount
  apply card_bijective flip flip_bij
  intro π
  simp only [mem_filter,mem_univ,true_and]
  constructor
  · intro h
    refine ⟨hj, fun k hk => ?_⟩
    simpa [flip] using h.2 (Equiv.swap i j k) ((swap_mem s hi hj k).mpr hk)
  · intro h
    refine ⟨hi,fun k hk => ?_⟩
    simpa [flip] using h.2 (Equiv.swap i j k) ((swap_mem s hi hj k).mpr hk)

/-- Each nonempty interaction has exactly one last coordinate in every order,
and all its members occur equally often as that last coordinate. -/
theorem lastCount_mul (s : Finset I) {i : I} (hi : i ∈ s) :
    s.card * lastCount s i = Fintype.card (Equiv.Perm I) := by
  have counts (j : I) :
      lastCount s j = ∑ π : Equiv.Perm I, if lastIn π s j then 1 else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  have total :
      (∑ j ∈ s, lastCount s j) = Fintype.card (Equiv.Perm I) := by
    simp_rw [counts]
    rw [Finset.sum_comm]
    have done (π : Equiv.Perm I) : (∑ j ∈ s, if lastIn π s j then 1 else 0) = 1 := by
      obtain ⟨m,hm,hu⟩ := last_exists_unique π ⟨i,hi⟩
      have e (j : I) : lastIn π s j ↔ j = m :=
        ⟨fun h => hu j h,fun h => h.symm ▸ hm⟩
      simp_rw [e]
      simp [hm.1]
    simp [done]
  have e : (∑ j ∈ s, lastCount s j) = s.card * lastCount s i := by
    calc
      _ = ∑ j ∈ s, lastCount s i := sum_congr rfl (fun j hj => lastCount_eq s hj hi)
      _ = _ := by simp
  rw [← e]
  exact total

/-- Averaging the variance-game marginal over uniform execution orders is
exactly the allocation that splits each dividend evenly. The proof is
linear in the dividends, and also applies to signed unit-level components. -/
theorem average_marginal (w : Finset I → ℝ) (i : I) :
    (∑ π : Equiv.Perm I, (Spectrum.closed w (insert i (predecessors π i)) -
      Spectrum.closed w (predecessors π i))) / (Fintype.card (Equiv.Perm I) : ℝ) =
      Spectrum.shapley w i := by
  have cardpos : 0 < Fintype.card (Equiv.Perm I) := Fintype.card_pos_iff.mpr ⟨Equiv.refl I⟩
  have ne : (Fintype.card (Equiv.Perm I) : ℝ) ≠ 0 := by exact_mod_cast cardpos.ne'
  have hi (π : Equiv.Perm I) : i ∉ predecessors π i := by simp [predecessors]
  have marginal (π : Equiv.Perm I) := Chronological.marginal_eq w i (predecessors π i) (hi π)
  simp_rw [marginal]
  simp_rw [← last_iff_insert]
  unfold Spectrum.shapley
  rw [Finset.sum_comm, Finset.sum_div]
  apply sum_congr rfl
  intro s _
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  change ((lastCount s i : ℝ) * w s) / _ = _
  by_cases his : i ∈ s
  · rw [ite_eq_left his]
    have h := lastCount_mul s his
    have hre : (s.card : ℝ) * lastCount s i = Fintype.card (Equiv.Perm I) := by exact_mod_cast h
    have hs : (s.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr ⟨i,his⟩).ne'
    field_simp
    linear_combination w s * hre
  · have hzero : lastCount s i = 0 := by simp [lastCount,lastIn,his]
    simp [his,hzero]

end Shapley

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! ## Which coordinates suffice to determine a function -/

open Finset MeasureTheory Set BigOperators

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Essential

variable {I : Type*} {A : I → Type*} {Y : Type*} [Fintype I] [DecidableEq I]

def essential (F : Adaptive.Input A → Y) (i : I) : Prop :=
  ∃ x a, F (Function.update x i a) ≠ F x

def sufficient (F : Adaptive.Input A → Y) (s : Finset I) : Prop :=
  ∀ x y, (∀ i ∈ s, x i = y i) → F x = F y

/-- The values on a set of coordinates determine the output exactly when that set contains
every essential coordinate. It may also contain inessential coordinates. -/
theorem sufficient_iff (F : Adaptive.Input A → Y) (s : Finset I) :
    sufficient F s ↔ ∀ i, essential F i → i ∈ s := by
  classical
  constructor
  · intro h i ei
    by_contra hi
    obtain ⟨x,a,ne⟩ := ei
    apply ne
    apply h
    intro j hj
    have hji : j ≠ i := by
      rintro rfl
      exact hi hj
    exact Function.update_of_ne hji a x
  · intro hs x y hagree
    have concord (k : Finset I) (sub : k ⊆ sᶜ) :
        F (AdaptiveTrees.refresh kᶜ x y) = F x := by
      induction k using Finset.induction_on with
      | empty =>
        congr 1
        funext i
        simp [AdaptiveTrees.refresh]
      | @insert i k hi ih =>
        have hin : i ∉ s := mem_compl.mp (sub (mem_insert_self i k))
        have hess : ¬ essential F i := fun ei => hin (hs i ei)
        have eq : AdaptiveTrees.refresh (insert i k)ᶜ x y =
            Function.update (AdaptiveTrees.refresh kᶜ x y) i (y i) := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [AdaptiveTrees.refresh]
          · simp [AdaptiveTrees.refresh,hj]
        rw [eq]
        have same : F (Function.update (AdaptiveTrees.refresh kᶜ x y) i (y i)) =
            F (AdaptiveTrees.refresh kᶜ x y) := by
          by_contra h
          exact hess ⟨_,_,h⟩
        exact same.trans (ih ((Finset.subset_insert i k).trans sub))
    have all := concord sᶜ (by rfl)
    rw [compl_compl] at all
    have eq : AdaptiveTrees.refresh s x y = y := by
      funext i
      by_cases hi : i ∈ s
      · simp [AdaptiveTrees.refresh,hi,hagree i hi]
      · simp [AdaptiveTrees.refresh,hi]
    rw [eq] at all
    exact all.symm

end Essential

end WhichStep.Basic.Sensitivity.Pivotality

end

section

/-! ## The Shapley value and the four axioms

The Shapley value divides the Möbius coefficient of each nonempty coalition equally among
its members. This agrees with the mean marginal contribution under a uniform random order.
The rule satisfies efficiency, symmetry, the null-player axiom and additivity for normalized
games. These axioms determine the value on each scaled unanimity game. See Shapley,
[*A value for n-person games*, 1953](https://doi.org/10.1515/9781400881970-018).
-/

open Finset BigOperators
open WhichStep.Basic.Patching (coalitionInteraction coalitionEffectReconstruction
  coalitionInteraction_sum_powerset)

namespace WhichStep.Basic.Sensitivity.Pivotality

namespace Shapley

variable {I : Type*} [Fintype I]

section OrderFree

variable [DecidableEq I]

/-- Every game is the variance game of its subset Möbius coefficients. -/
theorem closed_coalitionInteraction (v : Finset I → ℝ) :
    Spectrum.closed (coalitionInteraction v) = v := by
  funext S
  rw [Spectrum.closed, ← sum_filter, (coalitionEffectReconstruction v).1 S]
  congr 1
  ext T
  simp

/-- The subset Möbius coefficients of a variance game are its summands. -/
theorem coalitionInteraction_closed (e : Finset I → ℝ) :
    coalitionInteraction (Spectrum.closed e) = e := by
  have h : Spectrum.closed e = fun S => ∑ T ∈ S.powerset, e T := by
    funext S
    rw [Spectrum.closed, ← sum_filter]
    congr 1
    ext T
    simp
  rw [h, coalitionInteraction_sum_powerset]

omit [Fintype I] in
theorem coalitionInteraction_empty (v : Finset I → ℝ) :
    coalitionInteraction v ∅ = v ∅ := by
  simpa using ((coalitionEffectReconstruction v).1 ∅).symm

/-- The Shapley value: each subset Möbius coefficient of the game is split
equally among the members of its coalition. -/
noncomputable def shapleyValue (v : Finset I → ℝ) : I → ℝ :=
  Spectrum.shapley (coalitionInteraction v)

/-- On the variance game of a spectrum, the Shapley value splits each
dividend equally among its members. -/
theorem shapleyValue_closed (w : Finset I → ℝ) :
    shapleyValue (Spectrum.closed w) = Spectrum.shapley w := by
  rw [shapleyValue, coalitionInteraction_closed]

omit [Fintype I] in
/-- Interchangeable players leave the worth of a coalition unchanged when
the coalition is relabeled by their transposition. -/
theorem eq_of_swap {v : Finset I → ℝ} {i j : I} (h : Interchangeable v i j)
    {A B : Finset I} (hAB : ∀ k, k ∈ A ↔ Equiv.swap i j k ∈ B) : v A = v B := by
  rcases eq_or_ne i j with rfl | hij
  · congr 1
    ext k
    simpa using hAB k
  have mem (k : I) (hki : k ≠ i) (hkj : k ≠ j) : k ∈ A ↔ k ∈ B := by
    rw [hAB, Equiv.swap_apply_of_ne_of_ne hki hkj]
  have memi : i ∈ A ↔ j ∈ B := by rw [hAB, Equiv.swap_apply_left]
  have memj : j ∈ A ↔ i ∈ B := by rw [hAB, Equiv.swap_apply_right]
  by_cases hi : i ∈ B <;> by_cases hj : j ∈ B
  · congr 1
    ext k
    by_cases hki : k = i
    · subst hki; simp [memi.mpr hj, hi]
    by_cases hkj : k = j
    · subst hkj; simp [memj.mpr hi, hj]
    exact mem k hki hkj
  · have hS := h (B.erase i) (by simp) (by simp [hj])
    have hA : A = insert j (B.erase i) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [memi, hj, hij]
      by_cases hkj : k = j
      · subst hkj; simp [memj, hi]
      simp [mem k hki hkj, hki, hkj]
    rw [hA, ← hS, insert_erase hi]
  · have hS := h (B.erase j) (by simp [hi]) (by simp)
    have hA : A = insert i (B.erase j) := by
      ext k
      by_cases hki : k = i
      · subst hki; simp [memi, hj]
      by_cases hkj : k = j
      · subst hkj; simp [memj, hi, Ne.symm hij]
      simp [mem k hki hkj, hki, hkj]
    rw [hA, hS, insert_erase hj]
  · congr 1
    ext k
    by_cases hki : k = i
    · subst hki; simp [memi, hj, hi]
    by_cases hkj : k = j
    · subst hkj; simp [memj, hi, hj]
    exact mem k hki hkj

section Uniqueness

variable {φ : (Finset I → ℝ) → I → ℝ}

/-- The four axioms determine the value of every scaled unanimity game:
`c / |S|` to each member of `S` and nothing to the others. -/
theorem axioms_unanimity (hφ : ShapleyAxioms φ) {S : Finset I} (hS : S.Nonempty) (c : ℝ)
    (i : I) : φ (fun T => if S ⊆ T then c else 0) i = if i ∈ S then c / S.card else 0 := by
  set u : Finset I → ℝ := fun T => if S ⊆ T then c else 0 with hu
  have hu0 : u ∅ = 0 := by simp [u, subset_empty, hS.ne_empty]
  have null (k : I) (hk : k ∉ S) : φ u k = 0 :=
    hφ.null u hu0 k fun T => by simp only [u, subset_insert_iff_of_notMem hk]
  split_ifs with hi
  · have eq (k : I) (hk : k ∈ S) : φ u k = φ u i := by
      refine hφ.symmetric u hu0 k i fun T hkT hiT => ?_
      by_cases hki : k = i
      · subst hki; rfl
      have h₁ : ¬S ⊆ insert k T := fun hs => by
        rcases mem_insert.mp (hs hi) with h | h
        · exact hki h.symm
        · exact hiT h
      have h₂ : ¬S ⊆ insert i T := fun hs => by
        rcases mem_insert.mp (hs hk) with h | h
        · exact hki h
        · exact hkT h
      simp [u, h₁, h₂]
    have eff := hφ.efficient u hu0
    rw [← sum_subset (subset_univ S) (fun k _ hk => null k hk), sum_congr rfl eq, sum_const,
      nsmul_eq_mul] at eff
    have huniv : u univ = c := by simp [u]
    have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    rw [huniv] at eff
    field_simp
    linarith
  · exact null i hi

end Uniqueness

end OrderFree

section RandomOrder

variable [LinearOrder I]

/-- The random-order value: the marginal contribution of `i` to the players
preceding it, averaged over uniformly random execution orders. -/
noncomputable def randomOrderValue (v : Finset I → ℝ) (i : I) : ℝ :=
  (∑ π : Equiv.Perm I, (v (insert i (predecessors π i)) - v (predecessors π i))) /
    (Fintype.card (Equiv.Perm I) : ℝ)

/-- On the variance game of a spectrum, the random-order value splits each
dividend equally among its members. -/
theorem randomOrderValue_closed (w : Finset I → ℝ) :
    randomOrderValue (Spectrum.closed w) = Spectrum.shapley w :=
  funext fun i => average_marginal w i

/-- The dividend formula: the random-order value gives each player the sum
of `d S / |S|` over the coalitions `S` containing it, where `d` are the
subset Möbius coefficients of the game. -/
theorem randomOrderValue_eq_dividends (v : Finset I → ℝ) :
    randomOrderValue v = Spectrum.shapley (coalitionInteraction v) := by
  have h := randomOrderValue_closed (coalitionInteraction v)
  rwa [closed_coalitionInteraction] at h

/-- For every linear order on the players, the random-order value is the
Shapley value. -/
theorem randomOrderValue_eq_shapleyValue (v : Finset I → ℝ) :
    randomOrderValue v = shapleyValue v :=
  randomOrderValue_eq_dividends v

theorem randomOrderValue_sum (v : Finset I → ℝ) (hv : v ∅ = 0) :
    ∑ i, randomOrderValue v i = v univ := by
  have h0 : coalitionInteraction v ∅ = 0 := by rw [coalitionInteraction_empty, hv]
  rw [randomOrderValue_eq_dividends, Spectrum.shapley_sum _ h0]
  have h := congrFun (closed_coalitionInteraction v) univ
  rw [← h]
  simp [Spectrum.totalVariance, Spectrum.closed]

theorem randomOrderValue_add (v w : Finset I → ℝ) :
    randomOrderValue (v + w) = randomOrderValue v + randomOrderValue w := by
  funext i
  simp only [randomOrderValue, Pi.add_apply]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun π _ => by ring

theorem randomOrderValue_null (v : Finset I → ℝ) (i : I) (h : NullPlayer v i) :
    randomOrderValue v i = 0 := by
  have h' : ∀ S, v (insert i S) = v S := h
  simp [randomOrderValue, h']

theorem randomOrderValue_symm (v : Finset I → ℝ) {i j : I} (h : Interchangeable v i j) :
    randomOrderValue v i = randomOrderValue v j := by
  unfold randomOrderValue
  congr 1
  let flip (π : Equiv.Perm I) : Equiv.Perm I := (Equiv.swap i j).trans π
  have flip_bij : Function.Bijective flip := by
    apply Function.Involutive.bijective
    intro π
    ext k
    simp [flip]
  rw [← flip_bij.sum_comp (fun π => v (insert j (predecessors π j)) - v (predecessors π j))]
  refine sum_congr rfl fun π _ => ?_
  have hp (k : I) : k ∈ predecessors (flip π) j ↔ Equiv.swap i j k ∈ predecessors π i := by
    simp [predecessors, flip]
  have hq (k : I) :
      k ∈ insert j (predecessors (flip π) j) ↔ Equiv.swap i j k ∈ insert i (predecessors π i) := by
    rw [mem_insert, mem_insert, hp, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  rw [eq_of_swap h hq, eq_of_swap h hp]

/-- The random-order value satisfies the four Shapley axioms. -/
theorem randomOrderValue_shapleyAxioms : ShapleyAxioms (randomOrderValue (I := I)) where
  efficient v hv := randomOrderValue_sum v hv
  symmetric v _ _ _ h := randomOrderValue_symm v h
  null v _ i h := randomOrderValue_null v i h
  additive v w _ _ := randomOrderValue_add v w

end RandomOrder

/-- The Shapley value satisfies the four Shapley axioms on every finite type
with decidable equality. -/
theorem shapleyValue_shapleyAxioms [inst : DecidableEq I] :
    ShapleyAxioms (shapleyValue (I := I)) := by
  obtain ⟨L⟩ : Nonempty (LinearOrder I) :=
    ⟨LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective⟩
  have e : inst = @LinearOrder.toDecidableEq I L := Subsingleton.elim _ _
  subst e
  have h : (randomOrderValue : (Finset I → ℝ) → I → ℝ) = shapleyValue :=
    funext randomOrderValue_eq_shapleyValue
  exact h ▸ randomOrderValue_shapleyAxioms

end Shapley

end WhichStep.Basic.Sensitivity.Pivotality

end
