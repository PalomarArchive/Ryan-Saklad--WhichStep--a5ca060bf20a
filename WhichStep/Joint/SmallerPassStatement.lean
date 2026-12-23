module

public import WhichStep.Joint.BackwardPassStatement

/-! # The backward pass needs only the sets of histories that can be reached

The pass starts at the empty history. So it needs the entry of a vector at a set `B` only if some
choice of supported rows leads from the empty history to `B` (`Reachable`). All other entries can
be left out, here by writing zero for them. A step of the group reads no row at all.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

variable {V : Type} [Fintype V] {T : ℕ}

/-- The sets of histories that can be reached. The first one consists of the empty history. A step
leads from a set to the next one by a row of supported answers: each answer has positive
probability, and the answer to the recorded history is the recorded token. -/
inductive Reachable (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) :
    (n : ℕ) → Finset (Fin n → V) → Prop
  | start : Reachable K s D 0 {Fin.elim0}
  | step (r : Fin T) {B : Finset (Fin r → V)} (before : Reachable K s D r B) (z : StepRow V r)
      (supported : ∀ x, Allowed K s (List.ofFn x) (z x)) :
      Reachable K s D (r + 1) (nextStarts s D r z B)

/-- The updates of the vectors in `S` with the vertices of the polytope of row laws, with zero
outside `C`. -/
noncomputable def cutUpdates (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T)
    (C : Set (Finset (Fin r → V))) (S : Set (StartVector V (r + 1))) : Set (StartVector V r) :=
  C.indicator '' Set.image2 (stepBack s D r) ({q | PosteriorRow K s r q}.extremePoints ℝ) S

/-- The vertices of the convex hull of these updates. -/
noncomputable def cutVertices (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T)
    (C : Set (Finset (Fin r → V))) (S : Set (StartVector V (r + 1))) : Set (StartVector V r) :=
  (convexHull ℝ (cutUpdates K s D r C S)).extremePoints ℝ

/-- **The pass on the entries in `C`.** This is the calculation of `passVectors`, except that every
vector has zero at all sets of histories outside `C`. -/
noncomputable def smallPassVectors (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (C : (n : ℕ) → Set (Finset (Fin n → V))) (n : ℕ) :
    Set (StartVector V n) :=
  if lt : n < T then cutVertices K s D ⟨n, lt⟩ (C n) (smallPassVectors K s g D C (n + 1))
  else {(C n).indicator (gradeVector g n)}
termination_by T - n

/-- A pass for the minimum on the entries in `C`. It may drop a vector if it keeps another one that
is no larger in any entry. -/
structure PrunedSmallPass (K : TokenKernel V) (s : Fin T → V) (g : List V → Bool)
    (D : Finset (Fin T)) (C : (n : ℕ) → Set (Finset (Fin n → V)))
    (W : (n : ℕ) → Set (StartVector V n)) : Prop where
  last : W T = {(C T).indicator (gradeVector g T)}
  kept : ∀ r : Fin T, W r ⊆ cutVertices K s D r (C r) (W (r + 1))
  dropped : ∀ r : Fin T, ∀ v ∈ cutVertices K s D r (C r) (W (r + 1)), ∃ w ∈ W r, w ≤ v

/-- **A smaller calculation.** Let the recorded run have positive probability and fail.

* Let `C` contain all sets of histories that can be reached. The pass on the entries in `C` gives
  the exact range of the probability that `D` passes. If it drops vectors, it still gives the
  smallest probability.
* At a step of `D` the update is the same change of coordinates for all row laws. -/
def SmallerPass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
  ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
  ∀ D : Finset (Fin T),
    (∀ C : (n : ℕ) → Set (Finset (Fin n → V)), (∀ n B, Reachable K s D n B → B ∈ C n) →
      ((∀ n ≤ T, (smallPassVectors K s g D C n).Finite ∧
          (smallPassVectors K s g D C n).Nonempty) ∧
        ∃ lo hi, IsLeast (rootEntries (smallPassVectors K s g D C 0)) lo ∧
          IsGreatest (rootEntries (smallPassVectors K s g D C 0)) hi ∧
          attainable K s (Pass g D) = Set.Icc lo hi) ∧
      ∀ W : (n : ℕ) → Set (StartVector V n), PrunedSmallPass K s g D C W →
        (∀ n ≤ T, (W n).Finite ∧ (W n).Nonempty) ∧
        ∃ lo, IsLeast (rootEntries (W 0)) lo ∧ IsLeast (attainable K s (Pass g D)) lo) ∧
    ∀ r ∈ D, ∃ J : Finset (Fin r → V) → Finset (Fin (r + 1) → V),
      ∀ q, PosteriorRow K s r q → ∀ v, stepBack s D r q v = fun B => v (J B)

end WhichStep.Joint
