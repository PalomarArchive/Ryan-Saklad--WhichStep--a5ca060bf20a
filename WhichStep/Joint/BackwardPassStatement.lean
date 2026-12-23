module

public import WhichStep.Joint.RowLawStatement

/-! # An exact backward pass for the probability that a group passes

A path starts at some history. Every step of the group `D` may take any token on it, and every
other step takes its recorded or its natural token. One complete row holds the natural answers of a
step to all histories of its length, so these answers can depend on each other. A backward pass
therefore looks at sets of histories: a vector at depth `n` gives, for every set `B` of histories
of length `n`, a probability that some path from `B` ends in a success.

* `stepBack`: the vector before a step, from the vector after it and the law of the row of the step.
* `passVectors`: the pass. Before every step it forms all updates with the vertices of the polytope
  of row laws, and it keeps the vertices of their convex hull.
* `PrunedPass`: a pass that may also drop a vector if a kept one is no larger in any entry.
* `BackwardPass`: the first pass gives the exact range of the probability that `D` passes. The
  second gives the smallest probability.
* `LeastBlame`: the smallest probability that `D` passes is also the smallest probability that some
  member of `D` is blamed, over all refinements.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Replay Structural

variable {V : Type} {T : ℕ}

/-- A vector at depth `n` has one entry for every set of histories of length `n`. -/
abbrev StartVector (V : Type) (n : ℕ) : Type := Finset (Fin n → V) → ℝ

variable [Fintype V]

open Classical in
/-- The tokens that step `r` may take after the history `x`, if its natural answers are the row
`z`: any token if `r` is in `D`, and otherwise the recorded or the natural token. -/
noncomputable def nextTokens (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T) (z : StepRow V r)
    (x : Fin r → V) : Finset V :=
  if r ∈ D then Finset.univ else {s r, z x}

open Classical in
/-- The histories that step `r` can reach from the histories in `B`. -/
noncomputable def nextStarts (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T) (z : StepRow V r)
    (B : Finset (Fin r → V)) : Finset (Fin (r + 1) → V) :=
  B.biUnion fun x => (nextTokens s D r z x).image fun a => Fin.snoc x a

open Classical in
/-- The vector before step `r`, if the row of this step has the law `q` and the vector after the
step is `v`. -/
noncomputable def stepBack (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T) (q : StepRow V r → ℝ)
    (v : StartVector V (r + 1)) : StartVector V r :=
  fun B => ∑ z, q z * v (nextStarts s D r z B)

omit [Fintype V] in
open Classical in
/-- The vector at the end: one if some history of the set is a success, and zero otherwise. -/
noncomputable def gradeVector (g : List V → Bool) (n : ℕ) : StartVector V n :=
  fun B => if ∃ x ∈ B, g (List.ofFn x) = true then 1 else 0

/-- Take all updates of the vectors in `S` with the vertices of the polytope of row laws, and keep
the vertices of their convex hull. -/
noncomputable def updateVertices (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T))
    (r : Fin T) (S : Set (StartVector V (r + 1))) : Set (StartVector V r) :=
  (convexHull ℝ (Set.image2 (stepBack s D r)
    ({q | PosteriorRow K s r q}.extremePoints ℝ) S)).extremePoints ℝ

/-- **The backward pass.** It starts with the vector of the grades at depth `T` and updates the set
of vectors once for every step, from the last step to the first. -/
noncomputable def passVectors (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (n : ℕ) : Set (StartVector V n) :=
  if lt : n < T then updateVertices K s D ⟨n, lt⟩ (passVectors K s g D (n + 1))
  else {gradeVector g n}
termination_by T - n

/-- **A pass for the minimum.** At every depth it may drop some of the vertices. For every dropped
vector it keeps another one that is no larger in any entry. -/
structure PrunedPass (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (W : (n : ℕ) → Set (StartVector V n)) : Prop where
  last : W T = {gradeVector g T}
  kept : ∀ r : Fin T, W r ⊆ updateVertices K s D r (W (r + 1))
  dropped : ∀ r : Fin T, ∀ v ∈ updateVertices K s D r (W (r + 1)), ∃ w ∈ W r, w ≤ v

omit [Fintype V] in
/-- The entries of the vectors at depth zero for the set that consists of the empty history. -/
def rootEntries (S : Set (StartVector V 0)) : Set ℝ := {p | ∃ v ∈ S, v {Fin.elim0} = p}

/-- **Backward probabilities for independent steps.** Let the recorded run have positive
probability and fail.

* The pass has finitely many vectors at every depth, and at least one. The conditional
  probabilities that `D` passes, over all samplers with independent steps, form the closed interval
  from the smallest to the largest entry at the empty history.
* A pass that drops vectors as in `PrunedPass` still gives the smallest probability. -/
def BackwardPass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ D : Finset (Fin T),
    ((∀ n ≤ T, (passVectors K s g D n).Finite ∧ (passVectors K s g D n).Nonempty) ∧
      ∃ lo hi, IsLeast (rootEntries (passVectors K s g D 0)) lo ∧
        IsGreatest (rootEntries (passVectors K s g D 0)) hi ∧
        attainable K s (Pass g D) = Set.Icc lo hi) ∧
    ∀ W : (n : ℕ) → Set (StartVector V n), PrunedPass K s g D W →
      (∀ n ≤ T, (W n).Finite ∧ (W n).Nonempty) ∧
      ∃ lo, IsLeast (rootEntries (W 0)) lo ∧ IsLeast (attainable K s (Pass g D)) lo

/-- **The smallest probability of blaming the group.** Let `lo` be the smallest conditional
probability that `D` passes, over all samplers with independent steps. For every such sampler, in
every refinement and under each of the three definitions, some member of `D` is blamed with
conditional probability at least `lo`. One sampler and one refinement attain `lo` under all three
definitions. -/
def LeastBlame : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] [Nontrivial V] {T : ℕ} {K : TokenKernel V}
    {s : Fin T → V} (g : List V → Bool) (D : Finset (Fin T)) {lo : ℝ},
  IsLeast (attainable K s (Pass g D)) lo →
    (∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {f : List V → Ω → V}, IsSampler K T μ f →
      ∀ {ν : Type} {W : ν → Type}
        {N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)},
        Refines (Sum.inl (α := Option (Fin T))) N (model T g) → ∀ v : Version,
          lo ≤ onRun μ f s fun u => ∃ i ∈ D, i ∈ members N v u) ∧
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (f : List V → Ω → V)
      (ν : Type) (W : ν → Type)
      (N : Model (List V → V) (Option (Fin T) ⊕ ν) (Sum.elim (Value V) W)),
      IsProbabilityMeasure μ ∧ IsSampler K T μ f ∧
      Refines (Sum.inl (α := Option (Fin T))) N (model T g) ∧
      ∀ v : Version, onRun μ f s (fun u => ∃ i ∈ D, i ∈ members N v u) = lo

end WhichStep.Joint
