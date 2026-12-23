module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Computability.Language
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.List.Sections
public import Mathlib.GroupTheory.GroupAction.Embedding
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Order.SaddlePoint
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Tactic

/-! # Reading the two ends of an edge in a graph

Given a list of edges whose endpoints are less than `n`, `firstEnd` and `secondEnd` return the
two vertices of any edge in the list as elements of `Fin n`.
-/

@[expose] public section

namespace WhichStep.Replay

/-! ### Endpoints by edge index -/

section Agent

variable {n m : ℕ} {E : List (ℕ × ℕ)}

/-- The first end of an edge in the list. -/
def firstEnd (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (e : Fin E.length) : Fin n :=
  ⟨E[e].1, (ends _ (List.getElem_mem e.isLt)).1⟩

/-- The second end of an edge in the list. -/
def secondEnd (ends : ∀ e ∈ E, e.1 < n ∧ e.2 < n) (e : Fin E.length) : Fin n :=
  ⟨E[e].2, (ends _ (List.getElem_mem e.isLt)).2⟩

end Agent

end WhichStep.Replay
