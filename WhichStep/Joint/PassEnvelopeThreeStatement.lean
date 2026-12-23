module

public import WhichStep.Joint.BackwardPassStatement
public import WhichStep.Joint.PassEnvelopeGridStatement
public import WhichStep.Joint.PassPropagateStatement
public import WhichStep.Joint.QuantilePassStatement

/-! # Additive estimates at three variable depths

The first row is priced by the integral of a maximum. Each profile for that row is itself
a maximum of quantile functions at the second variable depth, over reachable histories.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Sequence Basic.Probability PassGrid

variable {V : Type} [Fintype V] {T : ℕ}

open Classical in
/-- Start at one history at the first depth, allow the natural answer or a hold there,
and continue until the second depth. Unreachable histories contribute no paths. -/
noncomputable def profileStarts (K : TokenKernel V) (s : Fin T → V)
    (D : Finset (Fin T)) (r u : Fin T) (h : Fin r → V) (b : V) : Finset (Fin u → V) :=
  if h ∈ allStarts K s D r then
    propagate K s D u (nextStarts s D r (fun _ => b) {h})
  else ∅

open Classical in
/-- The largest quantile among the reachable descendants, with zero for no descendants. -/
noncomputable def passProfile [Nonempty V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (r u : Fin T) (h : Fin r → V) (b : V) (t : ℝ) : ℝ :=
  let B := profileStarts K s D r u h b
  if ne : B.Nonempty then
    B.sup' ne fun y => rowQuantile K s u (answerScore K s g D u) y t
  else 0

/-- **Three variable depths.** Let the depths that can vary be confined to `r`, `u` and
at most one later step, with `r < u` and `u` outside the group. The LP on grids for the first
row has a minimum within `2 / m` above the least attainable conditional probability of a pass,
for every positive grid size `m`. Any feasible LP value is an upper bound attained or improved
by some sampler with independent steps. There are at most `4 ^ m` envelopes. -/
def PassEnvelopeThree : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i < r, ¬ Varies K s D i) →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∀ {m : ℕ}, 0 < m →
      Fintype.card (Grid m) ≤ 4 ^ m ∧
      GridEstimate K s r m (passProfile K s g D r u) (attainable K s (Pass g D))

open Classical in
/-- Choose the formula by counting variable depths. At zero or one the ordinary pass bound
is exact. At two use the quantile integral at the first. At three use the grid program
on the first row with profiles from the second depth. -/
def DepthEstimate [Inhabited V] (K : TokenKernel V) (s : Fin T → V)
    (g : List V → Bool) (D : Finset (Fin T)) (m : ℕ) : Prop :=
  let I := Finset.univ.filter (Varies K s D)
  let A := attainable K s (Pass g D)
  (I.card ≤ 1 ∧ IsLeast A (passBound K s g D T [])) ∨
    ∃ r ∈ I, (∀ i ∈ I, r ≤ i) ∧
      ((I.card = 2 ∧ IsLeast A (quantileValue K s g D r)) ∨
        (I.card = 3 ∧ ∃ u ∈ I, r < u ∧ (∀ i ∈ I, r < i → u ≤ i) ∧
          Fintype.card (Grid m) ≤ 4 ^ m ∧ GridEstimate K s r m (passProfile K s g D r u) A))

open Classical in
/-- At most three variable depths suffice for the estimate, at every horizon. -/
def ThreeVariableDepths : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)), (Finset.univ.filter (Varies K s D)).card ≤ 3 →
    ∀ {m : ℕ}, 0 < m → DepthEstimate K s g D m

open Classical in
/-- Every group in every failed run of four steps of positive probability admits the
estimate. The answer at the first step is pinned by the record. -/
def FourSteps : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin 4 → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ D : Finset (Fin 4), (Finset.univ.filter (Varies K s D)).card ≤ 3 ∧
      ∀ {m : ℕ}, 0 < m → DepthEstimate K s g D m

end WhichStep.Joint
