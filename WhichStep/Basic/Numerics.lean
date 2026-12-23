module

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Tactic

/-! # Stability of inverse sampling under numerical error -/

@[expose] public section

section

/-! ## Single-step inverse-CDF numerical fragility

A factual row loses exactly the parts swept by its two boundaries. Summing
the clipped lengths gives the unconditional fragility. The clipped pieces
in an individual row are disjoint for every valid pair of grids.
-/

noncomputable section

namespace WhichStep.Basic.Numerics.Quantile

open Finset MeasureTheory

/-- Probability mass of seeds that leave the factual row [a,b) under a move
to [c,d). -/
def rowLoss (a b c d : ℝ) := (b-a) - max 0 (min b d - max a c)

private theorem row_le {a b c d : ℝ} :
    rowLoss a b c d ≤ max 0 (c-a) + max 0 (b-d) := by
  unfold rowLoss
  grind

def fragility (n : ℕ) (F G : ℕ → ℝ) :=
  ∑ k ∈ range n, rowLoss (F k) (F (k+1)) (G k) (G (k+1))

theorem fragility_overlap (n : ℕ) (F G : ℕ → ℝ) (h0 : F 0 = 0) (h1 : F n = 1) :
    fragility n F G = 1 - ∑ k ∈ range n,
      max 0 (min (F (k+1)) (G (k+1)) - max (F k) (G k)) := by
  simp only [fragility,rowLoss]
  rw [sum_sub_distrib,sum_range_sub,h0,h1,sub_zero]

private theorem charges (n : ℕ) (F G : ℕ → ℝ) (h0 : F 0 = G 0) (h1 : F n = G n) :
    (∑ k ∈ range n, (max 0 (G k - F k) + max 0 (F (k+1)-G (k+1)))) =
    ∑ k ∈ range n, |F k-G k| := by
  let neg := fun k => max 0 (F k - G k)
  have shift : (∑ k ∈ range n, neg (k+1)) = ∑ k ∈ range n, neg k := by
    have tel := sum_range_sub neg n
    rw [sum_sub_distrib, show neg n = 0 by simp [neg,h1],show neg 0 = 0 by simp [neg,h0]] at tel
    linarith
  rw [sum_add_distrib,show (∑ k ∈ range n, max 0 (F (k+1)-G (k+1))) = ∑ k ∈ range n, neg k from shift,
    ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  by_cases h : 0 ≤ F k - G k
  · rw [abs_of_nonneg h]; dsimp [neg]; grind
  · rw [abs_of_neg (lt_of_not_ge h)]; dsimp [neg]; grind

theorem fragility_bound (n : ℕ) (F G : ℕ → ℝ) (h0 : F 0 = G 0) (h1 : F n = G n) :
    fragility n F G ≤ ∑ k ∈ range n, |F k-G k| := by
  rw [← charges n F G h0 h1]
  exact sum_le_sum fun _ _ => row_le

end WhichStep.Basic.Numerics.Quantile

end

end

section

/-! ## The original RoFormer frequency schedule

With `m` complex modes (twice as many real rotary coordinates), zero-based
mode `j` rotates by `10000^(-j/m)` radians per token. See
[Su et al., Eq. (15)](https://arxiv.org/html/2104.09864v5#S3.SS2.SSS2).
-/

namespace WhichStep.Basic.Numerics

/-- The geometric angular frequencies at a supplied rotary base. -/
noncomputable abbrev geometricRotaryFrequency {m : ℕ} (base : ℝ) (j : Fin m) : ℝ :=
  base ^ (-(j.val : ℝ) / (m : ℝ))

/-- The angular frequency of the zero-based mode in the original RoFormer schedule. -/
noncomputable def roFormerFrequency {m : ℕ} (j : Fin m) : ℝ :=
  geometricRotaryFrequency 10000 j

end WhichStep.Basic.Numerics

end
