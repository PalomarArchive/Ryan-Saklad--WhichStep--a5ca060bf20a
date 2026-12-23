module

public import WhichStep.Basic.Sampling

/-! # Exponential moments and tail bounds for a conditional mean

For a finite observation `X`, Jensen's inequality bounds the exponential moments of the
conditional mean of `G` given `X` by those of `G`. Bounds on the moments in both directions
give a two-sided tail bound for the conditional mean.
-/

@[expose] public section

namespace WhichStep.Basic.Concentration

open MeasureTheory ProbabilityTheory Real
open Probability (eventMass eventMass_def)
open Sampling (MeasurableFibres)

variable {Ω ι : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsFiniteMeasure ν] {X : Ω → ι}
  {G : Ω → ℝ}

/-- Jensen's inequality for the exponential function on an event `E`. -/
private theorem mul_exp_condMean_le (E : Set Ω) (int : Integrable G ν)
    (intExp : Integrable (fun ω => exp (G ω)) ν) :
    ν.real E * exp (∫ ω, G ω ∂cond ν E) ≤ ∫ ω in E, exp (G ω) ∂ν := by
  set A := ∫ ω, G ω ∂cond ν E with hA
  rcases eq_or_ne (ν.real E) 0 with zero | pos
  · rw [zero, zero_mul]
    exact integral_nonneg fun ω => (exp_pos _).le
  · have mean : ∫ ω in E, G ω ∂ν = ν.real E * A := by
      rw [hA, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul, ENNReal.toReal_inv,
        ← measureReal_def, mul_inv_cancel_left₀ pos]
    have intG : Integrable (fun ω => G ω - A) (ν.restrict E) :=
      int.integrableOn.sub (integrable_const A)
    have line : ∫ ω in E, (1 + (G ω - A)) ∂ν = ν.real E := by
      rw [integral_add (integrable_const 1) intG, integral_sub int.integrableOn
        (integrable_const A), mean]
      simp
    calc ν.real E * exp A = ∫ ω in E, exp A * (1 + (G ω - A)) ∂ν := by
          rw [integral_const_mul, line, mul_comm]
      _ ≤ ∫ ω in E, exp (G ω) ∂ν := by
          refine integral_mono (((integrable_const 1).add intG).const_mul _) intExp.integrableOn
            fun ω => ?_
          calc exp A * (1 + (G ω - A)) ≤ exp A * exp (G ω - A) :=
                mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (G ω - A)]) (exp_pos A).le
            _ = exp (G ω) := by rw [← exp_add]; congr 1; ring

variable [Fintype ι]

/-- **Exponential moments of a conditional mean.** The mean of `exp` of the conditional mean of `G`
given an observation `X` with finitely many values is at most the mean of `exp G`. -/
theorem sum_exp_condMean_le (fibres : MeasurableFibres X) (int : Integrable G ν)
    (intExp : Integrable (fun ω => exp (G ω)) ν) :
    ∑ x, ν.real {ω | X ω = x} * exp (∫ ω, G ω ∂cond ν {ω | X ω = x}) ≤ ∫ ω, exp (G ω) ∂ν := by
  have cover : (⋃ x, {ω | X ω = x}) = Set.univ := by ext ω; simp
  have apart : Pairwise fun x y : ι => Disjoint {ω | X ω = x} {ω | X ω = y} := fun x y hxy =>
    Set.disjoint_left.mpr fun ω (hx : X ω = x) (hy : X ω = y) => hxy (hx.symm.trans hy)
  calc ∑ x, ν.real {ω | X ω = x} * exp (∫ ω, G ω ∂cond ν {ω | X ω = x})
      ≤ ∑ x, ∫ ω in {ω | X ω = x}, exp (G ω) ∂ν :=
        Finset.sum_le_sum fun x _ => mul_exp_condMean_le _ int intExp
    _ = ∫ ω, exp (G ω) ∂ν := by
        rw [← integral_iUnion_fintype fibres apart fun x => intExp.integrableOn, cover,
          setIntegral_univ]

/-- If the exponential moments at `l` and `-l` are both bounded by `B`, with `l ≥ 0`, then
the probability that the absolute conditional mean is at least `b` is at most
`2 * B * exp (-l * b)`. -/
theorem eventMass_abs_condMean_le (fibres : MeasurableFibres X) (int : Integrable G ν) {l B : ℝ}
    (hl : 0 ≤ l) (intUp : Integrable (fun ω => exp (l * G ω)) ν)
    (intDown : Integrable (fun ω => exp (-l * G ω)) ν)
    (up : ∫ ω, exp (l * G ω) ∂ν ≤ B) (down : ∫ ω, exp (-l * G ω) ∂ν ≤ B) (b : ℝ) :
    eventMass (fun x => ν.real {ω | X ω = x})
      {x | b ≤ |∫ ω, G ω ∂cond ν {ω | X ω = x}|} ≤ 2 * B * exp (-l * b) := by
  classical
  let A (x : ι) : ℝ := ∫ ω, G ω ∂cond ν {ω | X ω = x}
  have one := (sum_exp_condMean_le fibres (int.const_mul l) intUp).trans up
  have two := (sum_exp_condMean_le fibres (int.const_mul (-l)) intDown).trans down
  simp only [integral_const_mul] at one two
  rw [eventMass_def]
  calc ∑ x, (if x ∈ {x | b ≤ |A x|} then ν.real {ω | X ω = x} else 0)
      ≤ ∑ x, exp (-l * b) * (ν.real {ω | X ω = x} * exp (l * A x) +
          ν.real {ω | X ω = x} * exp (-l * A x)) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have mass : 0 ≤ ν.real {ω | X ω = x} := measureReal_nonneg
        split_ifs with far
        · have far' : b ≤ |A x| := far
          have big : 1 ≤ exp (-l * b) * (exp (l * A x) + exp (-l * A x)) := by
            rcases abs_cases (A x) with ⟨eq, _⟩ | ⟨eq, _⟩ <;> rw [eq] at far'
            · calc (1 : ℝ) ≤ exp (l * (A x - b)) := one_le_exp (mul_nonneg hl (by linarith))
                _ = exp (-l * b) * exp (l * A x) := by rw [← exp_add]; congr 1; ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [exp_pos (-l * A x)])
                  (exp_pos _).le
            · calc (1 : ℝ) ≤ exp (l * (-A x - b)) := one_le_exp (mul_nonneg hl (by linarith))
                _ = exp (-l * b) * exp (-l * A x) := by rw [← exp_add]; congr 1; ring
                _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [exp_pos (l * A x)])
                  (exp_pos _).le
          calc ν.real {ω | X ω = x} = ν.real {ω | X ω = x} * 1 := (mul_one _).symm
            _ ≤ ν.real {ω | X ω = x} * (exp (-l * b) * (exp (l * A x) + exp (-l * A x))) :=
                mul_le_mul_of_nonneg_left big mass
            _ = _ := by ring
        · positivity
    _ = exp (-l * b) * (∑ x, ν.real {ω | X ω = x} * exp (l * A x) +
          ∑ x, ν.real {ω | X ω = x} * exp (-l * A x)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ exp (-l * b) * (B + B) :=
        mul_le_mul_of_nonneg_left (add_le_add one two) (exp_pos _).le
    _ = 2 * B * exp (-l * b) := by ring

end WhichStep.Basic.Concentration
