module

public import WhichStep.Joint.EarlyComponents
public import WhichStep.Joint.EarlyProfiles
public import WhichStep.Joint.EarlyProfilesPassStatement

/-! # Pass probabilities and costs on selected groups -/

@[expose] public section

namespace WhichStep.Joint.EarlyProfiles

open Basic.Sequence Basic.Probability
open EarlyDefaults
open scoped Classical

theorem profilePass : ProfilePass := by
  intro V _ _ T K hK s hs g fail D r u lt out between after A d I δ before bud
  obtain ⟨low, _, mean⟩ := exactProfiles hK hs g D r u lt out between after
  obtain ⟨⟨p, c, best, cheap, bound⟩, recover⟩ := earlyDefaultPass hK hs fail D A d I δ bud
  dsimp only
  constructor
  · refine ⟨p, c, best, ⟨?_, ?_⟩, bound⟩
    · obtain ⟨q, hq, eq⟩ := cheap.1
      obtain ⟨h, cost_eq, le⟩ := mean A d I before q hq
      exact ⟨q, hq, le_antisymm (le.trans_eq eq) (cheap.2 ⟨_, h, cost_eq⟩)⟩
    · rintro _ ⟨q, hq, rfl⟩
      obtain ⟨h, cost_eq, _⟩ := mean A d I before q hq
      exact cheap.2 ⟨_, h, cost_eq⟩
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨h, cost_eq, _⟩ := mean A d I before q hq
    exact recover _ ⟨_, h, cost_eq⟩

variable {V X : Type} [Fintype V] [Nonempty V] {T : ℕ} {K : TokenKernel V}
  {s : Fin T → V} {g : List V → Bool} {D : Finset (Fin T)} {r u : Fin T}
  {A : (i : Fin T) → Finset (Fin i → V)} {d : (i : Fin T) → StepRow V i} {I : Finset (Fin T)}
  {B : X → Finset (Fin r → V)} {S : ((i : Fin T) → StepRow V i) → Finset X}
  {q : (i : Fin T) → StepRow V i → ℝ}

omit [Nonempty V] in
/-- Positive tensor mass implies support at every history, including unobserved histories. -/
theorem mem_legalTables (hs : Observed K s) (hq : ∀ i, PosteriorRow K s i (q i))
    {z : (i : Fin T) → StepRow V i} (hz : tensor q z ≠ 0) : z ∈ legalTables K s := by
  intro i h
  refine allowed_row hs (hq i) ?_ h
  intro zero
  exact hz (Finset.prod_eq_zero (Finset.mem_univ i) zero)

omit [Nonempty V] in
/-- The same support tree gives the correct groups for every posterior row law. -/
theorem groups_allowed (hs : Observed K s) (hq : ∀ i, PosteriorRow K s i (q i)) :
    let P := EarlyComponents.CutTree.mk s D A d I (legalTables K s) r.val
    ∀ z, tensor q z ≠ 0 →
      incoming s D (earlyRows A d I z) r = (P.selected z).biUnion P.group := by
  intro P z hz
  exact P.exact_groups (mem_legalTables hs hq hz)

/-- The selected groups need only represent the incoming set on supported draws.
The pivot law may be supplied independently of the distribution on the earlier rows. -/
theorem rowCost_eq (groups : ∀ z, tensor q z ≠ 0 →
    incoming s D (earlyRows A d I z) r = (S z).biUnion B) (p : StepRow V r → ℝ) :
    EarlyGrid.rowCost B S (tensor q) (profile K s g D r u) p =
      ∑ z, tensor q z * ∑ w, p w * PassGrid.value
        (EarlyGrid.mask (incoming s D (earlyRows A d I z) r) (profile K s g D r u)) w := by
  unfold EarlyGrid.rowCost
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases zero : tensor q z = 0
  · rw [zero, zero_mul, zero_mul]
  · rw [groups z zero]

/-- The original posterior law pays at least its selected profile cost. -/
theorem rowCost_le_wins (hK : IsRowStochastic K) (hs : Observed K s)
    (lt : r < u) (out : u ∉ D)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j)
    (before : ∀ i ∈ I, i < r)
    (hq : ∀ i, PosteriorRow K s i (q i))
    (groups : ∀ z, tensor q z ≠ 0 → incoming s D (earlyRows A d I z) r = (S z).biUnion B) :
    EarlyGrid.rowCost B S (tensor q) (profile K s g D r u) (q r) ≤
      eventMass (tensor q) (wins s g D A d I) := by
  rw [rowCost_eq groups]
  obtain ⟨_, _, mean⟩ := exactProfiles hK hs g D r u lt out between after
  exact (mean A d I before q hq).2.2

/-- Every selected profile cost is realized by a legal choice of the later rows. -/
theorem realize_rowCost (hK : IsRowStochastic K) (hs : Observed K s)
    (lt : r < u) (out : u ∉ D)
    (between : ∀ i : Fin T, r < i → i < u → ¬ Varies K s D i)
    (after : ∀ i j, u < i → u < j → Varies K s D i → Varies K s D j → i = j)
    (before : ∀ i ∈ I, i < r)
    (hq : ∀ i, PosteriorRow K s i (q i))
    (groups : ∀ z, tensor q z ≠ 0 → incoming s D (earlyRows A d I z) r = (S z).biUnion B)
    {p : StepRow V r → ℝ} (hp : PosteriorRow K s r p) :
    ∃ x : (i : Fin T) → StepRow V i → ℝ, (∀ i, PosteriorRow K s i (x i)) ∧
      eventMass (tensor x) (wins s g D A d I) =
        EarlyGrid.rowCost B S (tensor q) (profile K s g D r u) p := by
  rw [rowCost_eq groups]
  exact realize hK hs lt out between after before hq hp

end WhichStep.Joint.EarlyProfiles
