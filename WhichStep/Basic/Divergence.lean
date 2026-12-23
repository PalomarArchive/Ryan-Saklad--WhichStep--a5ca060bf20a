module

public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import WhichStep.Basic.Choice
public import WhichStep.Basic.Decision

/-! # Relative entropy -/

@[expose] public section

section

/-! ## Kullback-Leibler divergence of finite weight vectors -/

namespace WhichStep.Basic.Divergence

open Real MeasureTheory
open scoped ENNReal

noncomputable section

variable {α : Type*} [Fintype α]

/-- The real sum `∑ i, p i * log (p i / q i)`. For probability vectors with `q` positive on
the support of `p`, this is the Kullback–Leibler divergence in nats. -/
def kl (p q : α → ℝ) : ℝ := ∑ i, p i * log (p i / q i)

end

end WhichStep.Basic.Divergence

end

section

/-! ## The Gibbs variational principle on countable and finite alphabets

For a law `p` on a countable index set, a weight vector `q ≥ 0` charging every atom of `p`,
and a score `f` with `∑ q exp f = Z`, finite energy `∑ p f` and finite divergence
`∑ p log (p / q)`:

`∑ p f - ∑ p log (p / q) ≤ log Z`, with equality exactly when `p = q exp f / Z`.
-/

namespace WhichStep.Basic.Divergence

open Finset Real MeasureTheory
open Decision (expectation)
open Probability (IsProbVec)

private theorem gibbs_term {p q f Z : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hsupp : q = 0 → p = 0)
    (hZ : 0 < Z) :
    p * (f - log (p / q) - log Z) ≤ q * exp f / Z - p ∧
      (p * (f - log (p / q) - log Z) = q * exp f / Z - p ↔ p = q * exp f / Z) := by
  rcases hp.eq_or_lt with h0 | hpos
  · subst h0
    have : 0 ≤ q * exp f / Z := by positivity
    rw [zero_mul, sub_zero]
    exact ⟨this, Iff.rfl⟩
  have hqpos : 0 < q := lt_of_le_of_ne hq fun h => hpos.ne' (hsupp h.symm)
  set r := q * exp f / Z with hr
  have hrpos : 0 < r := by positivity
  have hlog : f - log (p / q) - log Z = log (r / p) := by
    rw [log_div hrpos.ne' hpos.ne', hr, log_div (by positivity) hZ.ne',
      log_mul hqpos.ne' (exp_pos f).ne', log_exp, log_div hpos.ne' hqpos.ne']
    ring
  rw [hlog]
  have hx : 0 < r / p := div_pos hrpos hpos
  have hcancel : p * (r / p) = r := by field_simp
  have key : p * log (r / p) ≤ r - p := by
    have := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hx) hp
    rw [mul_sub, hcancel, mul_one] at this
    exact this
  refine ⟨key, fun heq => ?_, fun heq => ?_⟩
  · by_contra hne
    have hne' : log (r / p) ≠ 0 := by
      intro h0
      have h1 := eq_one_of_pos_of_log_eq_zero hx h0
      exact hne ((div_eq_one_iff_eq hpos.ne').mp h1).symm
    have hlt := add_one_lt_exp hne'
    rw [exp_log hx] at hlt
    have := mul_lt_mul_of_pos_left hlt hpos
    rw [mul_add, mul_one, hcancel] at this
    linarith
  · rw [← heq, div_self hpos.ne', log_one, mul_zero, sub_self]

section Countable

variable {ι : Type*} {p q f : ι → ℝ} {Z : ℝ}

/-- **Countable Gibbs variational principle.** For a law `p`, weights `q ≥ 0` charging every
atom of `p`, `∑ q exp f = Z`, finite energy and finite divergence,
`∑ p f - ∑ p log (p / q) ≤ log Z`, with equality exactly when `p = q exp f / Z`. -/
theorem tsum_mul_sub_tsum_mul_log_div_le_log (hp : ∀ i, 0 ≤ p i) (hp1 : HasSum p 1)
    (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0)
    (hZ : HasSum (fun i => q i * exp (f i)) Z)
    (henergy : Summable fun i => p i * f i) (hkl : Summable fun i => p i * log (p i / q i)) :
    ∑' i, p i * f i - ∑' i, p i * log (p i / q i) ≤ log Z ∧
      (∑' i, p i * f i - ∑' i, p i * log (p i / q i) = log Z ↔
        ∀ i, p i = q i * exp (f i) / Z) := by
  obtain ⟨j, hj⟩ : ∃ j, 0 < p j := by
    by_contra hall
    push Not at hall
    have hzero : p = 0 := funext fun i => le_antisymm (hall i) (hp i)
    rw [hzero] at hp1
    exact one_ne_zero (hp1.unique hasSum_zero)
  have hqj : 0 < q j := lt_of_le_of_ne (hq j) fun h => hj.ne' (hsupp j h.symm)
  have hZpos : 0 < Z := lt_of_lt_of_le (mul_pos hqj (exp_pos _))
    (le_hasSum hZ j fun i _ => mul_nonneg (hq i) (exp_pos _).le)
  have hterm (i : ι) := gibbs_term (f := f i) (hp i) (hq i) (hsupp i) hZpos
  have hmid : HasSum (fun i => p i * (f i - log (p i / q i) - log Z))
      (∑' i, p i * f i - ∑' i, p i * log (p i / q i) - 1 * log Z) := by
    convert (henergy.hasSum.sub hkl.hasSum).sub (hp1.mul_right (log Z)) using 1
    funext i
    ring
  have hgap := ((hZ.div_const Z).sub hp1).sub hmid
  rw [div_self hZpos.ne'] at hgap
  have hval : (1 : ℝ) - 1 - (∑' i, p i * f i - ∑' i, p i * log (p i / q i) - 1 * log Z) =
      log Z - (∑' i, p i * f i - ∑' i, p i * log (p i / q i)) := by ring
  rw [hval] at hgap
  have hnonneg (i : ι) : 0 ≤ q i * exp (f i) / Z - p i - p i * (f i - log (p i / q i) - log Z) :=
    sub_nonneg.mpr (hterm i).1
  refine ⟨by linarith [hgap.nonneg hnonneg], ⟨fun heq => fun i => ?_, fun hall => ?_⟩⟩
  · have h0 : HasSum (fun i => q i * exp (f i) / Z - p i - p i * (f i - log (p i / q i) - log Z))
        0 := by rwa [heq, sub_self] at hgap
    have hz := congrFun ((hasSum_zero_iff_of_nonneg hnonneg).mp h0) i
    exact (hterm i).2.mp (by simp only [Pi.zero_apply] at hz; linarith)
  · have hz : (fun i => q i * exp (f i) / Z - p i - p i * (f i - log (p i / q i) - log Z)) = 0 :=
      funext fun i => by
        simp only [Pi.zero_apply]
        linarith [(hterm i).2.mpr (hall i)]
    have h0 : HasSum (fun i => q i * exp (f i) / Z - p i - p i * (f i - log (p i / q i) - log Z))
        0 := by rw [hz]; exact hasSum_zero
    linarith [hgap.unique h0]

end Countable

section Finite

variable {A : Type*} [Fintype A]

/-- **Finite Gibbs variational principle.** For a probability vector `p` charged only where
the weights `q ≥ 0` are, `expectation p f - kl p q ≤ log (expectation q (exp ∘ f))`, with
equality exactly at the exponential tilt of `q` by `f`. -/
theorem expectation_sub_kl_le_log_expectation_exp {p q : A → ℝ} (hp : IsProbVec p)
    (hq : ∀ i, 0 ≤ q i) (hsupp : ∀ i, q i = 0 → p i = 0) (f : A → ℝ) :
    expectation p f - kl p q ≤ log (expectation q (exp ∘ f)) ∧
      (expectation p f - kl p q = log (expectation q (exp ∘ f)) ↔
        p = Choice.tilt q f) := by
  have h := tsum_mul_sub_tsum_mul_log_div_le_log (f := f) hp.nonneg
    (by simpa [hp.sum_eq_one] using hasSum_fintype p) hq hsupp
    (hasSum_fintype fun i => q i * exp (f i)) (Summable.of_finite) (Summable.of_finite)
  simp only [tsum_fintype] at h
  refine ⟨h.1, h.2.trans ?_⟩
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  simp [Choice.tilt, mul_div_assoc]

end Finite

end WhichStep.Basic.Divergence

end

section

/-! ## Mass at the image of a point under an injection -/

namespace WhichStep.Basic.Divergence

open Probability (pushMass)

variable {X A : Type*} [Fintype X] [DecidableEq A] {f : X → A}

/-- The image of `x` under an injective map has the mass of `x`. -/
theorem pushMass_apply_of_injective (hf : f.Injective) (p : X → ℝ) (x : X) :
    pushMass f p (f x) = p x := by
  rw [pushMass, Finset.sum_eq_single x (fun y _ ne => ite_eq_right (hf.ne ne))
    fun h => absurd (Finset.mem_univ x) h, ite_eq_left rfl]

end WhichStep.Basic.Divergence

end
