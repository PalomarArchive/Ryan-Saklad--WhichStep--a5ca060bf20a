module

public import WhichStep.Joint.BackwardPassStatement

/-! # Nearly certain answers at several depths -/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability

namespace EarlyDefaults

variable {V : Type} [Fintype V] {T : ℕ}

open Classical in
/-- At the chosen histories the alternative answers have small total conditional cap.
The recorded history is pinned, so there one can use its answer with zero error. -/
def SmallExceptions (K : TokenKernel V) (s : Fin T → V) (r : Fin T)
    (A : Finset (Fin r → V)) (d : StepRow V r) (δ : ℝ) : Prop :=
  ∀ h ∈ A, (h = past s r ∧ d h = s r) ∨
    ∑ b ∈ Finset.univ.erase (d h),
      min 1 (K (List.ofFn h) b / K (before [] s r) (s r)) ≤ δ

/-- Replace the answers at selected histories by defaults. Holds remain available. -/
noncomputable def force {r : ℕ} (A : Finset (Fin r → V)) (d z : StepRow V r) : StepRow V r := by
  classical
  exact fun h => if h ∈ A then d h else z h

/-- The successful tables when specified histories at depths in I always give
their default responses. All interventions and holds still act as before. -/
def wins (s : Fin T → V) (g : List V → Bool) (D : Finset (Fin T))
    (A : (r : Fin T) → Finset (Fin r → V)) (d : (r : Fin T) → StepRow V r)
    (I : Finset (Fin T)) : Set ((r : Fin T) → StepRow V r) :=
  {z | ∃ x : Fin T → V, g (List.ofFn x) = true ∧ ∀ r,
    x r ∈ nextTokens s D r (if r ∈ I then force (A r) (d r) (z r) else z r) (past x r)}

open Classical in
/-- **One error budget per depth.** Forcing nearly certain answers changes the
minimum pass probability by at most the sum of the depth budgets, regardless of
how many histories are forced. Every feasible frozen solution gives a compatible
sampler within this cost. -/
def EarlyDefaultPass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V}, IsRowStochastic K →
    ∀ {s : Fin T → V}, Observed K s → ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)) (A : (r : Fin T) → Finset (Fin r → V))
      (d : (r : Fin T) → StepRow V r) (I : Finset (Fin T)) (δ : Fin T → ℝ),
      (∀ r ∈ I, δ r ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s r (A r) (d r) (δ r)) →
      let P := attainable K s (Pass g D)
      let F := {c | ∃ q : (r : Fin T) → StepRow V r → ℝ,
        (∀ r, PosteriorRow K s r (q r)) ∧ eventMass (tensor q) (wins s g D A d I) = c}
      (∃ p f, IsLeast P p ∧ IsLeast F f ∧ |p - f| ≤ ∑ r ∈ I, δ r) ∧
      (∀ f ∈ F, ∃ p ∈ P, p ≤ f + ∑ r ∈ I, δ r)

end EarlyDefaults

end WhichStep.Joint
