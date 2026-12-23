module

public import WhichStep.Joint.EarlyGridStatement
public import WhichStep.Joint.EarlyProfilesStatement

/-! # Exact costs before rounding the final three variable depths -/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open Basic.Sequence Basic.Probability
open EarlyDefaults

variable {V : Type} [Fintype V] {T : ℕ}

/-- Use the first table before the cut and the second one from the cut on. -/
def splice {X : Fin T → Type} (r : Fin T) (x y : ∀ i, X i) (i : Fin T) : X i :=
  if i < r then x i else y i

open Classical in
/-- Expected cost of the profiles active under the incoming rows. The row at the cut
is independent of all earlier rows, so we integrate it against the same law every time. -/
noncomputable def cost [Nonempty V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T)
    (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
    (I : Finset (Fin T)) (q : (i : Fin T) → StepRow V i → ℝ) : ℝ :=
  ∑ z, tensor q z * ∑ w, q r w * PassGrid.value
    (EarlyGrid.mask (incoming s D (earlyRows A d I z) r) (profile K s g D r u)) w

open Classical in
/-- The profile cost is the least success probability preserving every row law through
the cut. The same later laws work for every earlier law and every choice of defaults. -/
def ExactProfiles : Prop :=
  ∀ {V : Type} [Fintype V] [Nonempty V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∃ low : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (low i)) ∧
      ∀ (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
        (I : Finset (Fin T)), (∀ i ∈ I, i < r) →
        ∀ q : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (q i)) →
          let p := splice r q (Function.update low r (q r))
          (∀ i, PosteriorRow K s i (p i)) ∧
            eventMass (tensor p) (wins s g D A d I) = cost K s g D r u A d I q ∧
            cost K s g D r u A d I q ≤ eventMass (tensor q) (wins s g D A d I)

end WhichStep.Joint.EarlyProfiles
