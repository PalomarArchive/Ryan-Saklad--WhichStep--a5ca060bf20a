module

public import Mathlib.Probability.Distributions.Uniform
public import WhichStep.Joint.PassGridStatement

/-! # Mesh, slot and label precision as functions of the site bound and target error -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open PassGrid

noncomputable section

/-- Number of grid columns. -/
def columns (δ : ℝ) := ⌈2 / δ⌉₊

/-- Number of common slots for the lists of grids. -/
def slots (n : ℕ) (δ : ℝ) :=
  ⌈(n : ℝ) ^ 2 * Fintype.card (Grid (columns δ)) / δ ^ 2⌉₊

/-- Denominator for the rounded total variation penalties. -/
def resolution (n : ℕ) (δ : ℝ) := ⌈(n : ℝ) / δ⌉₊

/-- Upper bound on the number of label tuples at any depth. -/
def tuples (n : ℕ) (δ : ℝ) :=
  (Fintype.card (Grid (columns δ)) ^ slots n δ * (resolution n δ + 1) * n) ^ n

/-- Threshold above which the list assigned to an answer is guessed directly. -/
def cutoff (n : ℕ) (δ : ℝ) := δ / (2 * (n : ℝ) * tuples n δ)

/-- Denominator for the guessed probabilities of the label tuples. -/
def precision (n : ℕ) (δ : ℝ) :=
  ⌈((n : ℝ) + 1) * n * tuples n δ / δ⌉₊

/-- The dimensions for at most n simultaneous groups meet the grid, sampling,
penalty, prefix and mass-rounding budgets at every positive resolution. -/
def Accuracy : Prop :=
  ∀ {n : ℕ} {δ : ℝ}, 0 < n → 0 < δ →
  let m := columns δ
  let M := slots n δ
  let N := resolution n δ
  let L := tuples n δ
  let Q := precision n δ
  let τ := cutoff n δ
  0 < m ∧ 0 < M ∧ 0 < N ∧ 0 < Q ∧ 0 < τ ∧
  2 / (m : ℝ) ≤ δ ∧ (n : ℝ) ^ 2 * Fintype.card (Grid m) ≤ δ ^ 2 * M ∧
  (n : ℝ) ≤ δ * N ∧ 2 * (n : ℝ) * L * τ ≤ δ ∧
  ((n : ℝ) + 1) * n * L * (1 / Q) ≤ δ

end

end WhichStep.Joint.EarlyPass
