module

public import WhichStep.Joint.EarlyGridStatement

/-! # Finite schedules representing a posterior row on disjoint groups of histories -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Sequence Basic.Probability PassGrid EarlyGrid

open Classical in
/-- **Grid schedules for selected groups.** At most `n` disjoint groups of histories are
selected by the early answers. Without observing those answers, the law of a single
posterior row can serve every selection with cost bounded by the schedule score.
Conversely a schedule can reproduce any posterior row's mean score within `2/m + 3δ/2`.
The rounded charges and grid size are independent of the law of the early answers. -/
def GridSchedules : Prop :=
  ∀ {X Z V : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Z]
    [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V} {r : Fin T}
    {m M N n : ℕ} {δ : ℝ},
    (∃ q, PosteriorRow K s r q) → 0 < m → 0 < M → 0 < N → 0 < δ →
    (n : ℝ) ^ 2 * Fintype.card (Grid m) ≤ δ ^ 2 * M → (n : ℝ) ≤ δ * N →
    ∀ (B : X → Finset (Fin r → V)) (f : (Fin r → V) → V → ℝ → ℝ),
    Pairwise (fun x y => Disjoint (B x) (B y)) → (∀ h b, IsProfile (f h b)) →
    ∃ d : X → (Fin M → Grid m) → ℝ, RoundedCharge (feasible K s r m B f) N d ∧
      ∀ (S : Z → Finset X), (∀ z, (S z).card ≤ n) → ∀ p, IsProbVec p →
      (∀ σ, ∃ q, PosteriorRow K s r q ∧ rowCost B S p f q ≤ slotCost p S (cost m S) d σ) ∧
      (∀ q, PosteriorRow K s r q → ∃ σ,
        slotCost p S (cost m S) d σ ≤ rowCost B S p f q + 2 / m + 3 * δ / 2)

open Classical in
/-- Linear program for one penalty. The envelope masses and the answer masses witness
membership in the coverage polytope. The two inequalities on each extra variable say
it dominates both signed discrepancies at that grid. The objective is half their sum. -/
noncomputable def chargeValues {X V : Type} [Fintype V] {T m M : ℕ} (K : TokenKernel V)
    (s : Fin T → V) (r : Fin T) (B : X → Finset (Fin r → V))
    (f : (Fin r → V) → V → ℝ → ℝ) (x : X) (σ : Fin M → Grid m) : Set ℝ :=
  let e := pushMass σ (uniformVec (Fin M))
  {t | ∃ w a, ∃ u : Grid m → ℝ, EnvelopeLP K s r (fits (mask (B x) f)) w a ∧
    (∀ g, w g - e g ≤ u g ∧ e g - w g ≤ u g) ∧ t = (∑ g, u g) / 2}

open Classical in
/-- The minimum of the linear program gives precisely the penalty before rounding.
The rounded value has a code between zero and `N`. -/
def ChargeProgram : Prop :=
  ∀ {X V : Type} [Fintype V] {T m M N : ℕ} {K : TokenKernel V} {s : Fin T → V}
    {r : Fin T} {B : X → Finset (Fin r → V)} {f : (Fin r → V) → V → ℝ → ℝ}
    {d : X → (Fin M → Grid m) → ℝ},
    0 < N → RoundedCharge (feasible K s r m B f) N d →
    ∀ x σ, ∃ t, IsLeast (chargeValues K s r B f x σ) t ∧
      ⌈(N : ℝ) * t⌉₊ ≤ N ∧ d x σ = (⌈(N : ℝ) * t⌉₊ : ℝ) / N

end WhichStep.Joint.EarlySlots
