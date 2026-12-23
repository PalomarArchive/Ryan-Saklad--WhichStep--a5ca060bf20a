module

public import WhichStep.Joint.EarlyComponentsStatement
public import WhichStep.Joint.EarlyProfilesPassStatement

/-! # From independent early rows and common schedules to genuine pass probabilities -/

@[expose] public section

namespace WhichStep.Joint.EarlyPass

open Basic.Sequence Basic.Probability
open EarlyDefaults EarlyComponents EarlySlots PassGrid
open scoped Classical

variable {V : Type} [Fintype V] {T m M : ℕ}

/-- The tree before the last three variable depths, keeping only legal table draws. -/
noncomputable def tree (K : TokenKernel V) (s : Fin T → V) (D : Finset (Fin T)) (r : Fin T)
    (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
    (I : Finset (Fin T)) : CutTree V T :=
  ⟨s, D, A, d, I, EarlyProfiles.legalTables K s, r.val⟩

/-- Schedules are fixed before sampling the early rows. Their mean includes only the
area and the rounded penalties of selected groups. -/
noncomputable def scores (K : TokenKernel V) (P : CutTree V T)
    (fee : Group V T → (Fin M → Grid m) → ℝ) : Set ℝ :=
  {c | ∃ q : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K P.s i (q i)) ∧
    ∃ σ, slotCost (tensor q) P.selected (EarlyGrid.cost m P.selected) fee σ = c}

/-- **Pass approximation by common schedules.** Each schedule score pays for a compatible
sampler up to the sum of the exception budgets. Some score is within that sum plus
the mesh and finite schedule errors of the actual minimum. Only the number of reachable
unfrozen choice points before the cut enters the schedule sizes. -/
def SchedulePass : Prop :=
  ∀ {V : Type} [Fintype V] [Inhabited V] {T : ℕ} {K : TokenKernel V},
    IsRowStochastic K → ∀ {s : Fin T → V}, Observed K s →
    ∀ {g : List V → Bool}, g (List.ofFn s) = false →
    ∀ (D : Finset (Fin T)) (r u : Fin T), r < u → u ∉ D →
    (∀ i : Fin T, r < i → i < u → ¬ Varies K s D i) →
    (∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j) →
    ∀ (A : (i : Fin T) → Finset (Fin i → V)) (d : (i : Fin T) → StepRow V i)
      (I : Finset (Fin T)) (ε : Fin T → ℝ), (∀ i ∈ I, i < r) →
      (∀ i ∈ I, ε i ∈ Set.Icc (0 : ℝ) 1 ∧ SmallExceptions K s i (A i) (d i) (ε i)) →
      let P := tree K s D r A d I
      let n := P.sites.card + 1
      ∀ {m M N : ℕ} {δ : ℝ}, 0 < m → 0 < M → 0 < N → 0 < δ →
        (n : ℝ) ^ 2 * Fintype.card (Grid m) ≤ δ ^ 2 * M → (n : ℝ) ≤ δ * N →
        ∃ (fee : Group V T → (Fin M → Grid m) → ℝ) (p : ℝ),
          RoundedCharge (EarlyGrid.feasible K s r m P.group (EarlyProfiles.profile K s g D r u))
            N fee ∧ IsLeast (attainable K s (Pass g D)) p ∧
          (∀ c ∈ scores K P fee, ∃ w ∈ attainable K s (Pass g D), w ≤ c + ∑ i ∈ I, ε i) ∧
          ∃ c ∈ scores K P fee, c ≤ p + (∑ i ∈ I, ε i) + 2 / m + 3 * δ / 2

end WhichStep.Joint.EarlyPass
