module

public import WhichStep.Joint.EarlyLabelsCost
public import WhichStep.Joint.EarlyLabelsGuess
public import WhichStep.Joint.EarlyPassStatement
public import WhichStep.Joint.EarlyPrefix

/-! # Turning a genuine early posterior and schedules into a finite guess -/

@[expose] public section

set_option synthInstance.maxSize 512

namespace WhichStep.Joint.EarlyComponents.CutTree

open Basic.Sequence Basic.Probability
open EarlyLabels EarlySlots PassGrid
open scoped Classical

variable {V : Type} [Fintype V] {T m M N : ℕ} (P : CutTree V T)
  {K : TokenKernel V} {q : (i : Fin T) → StepRow V i → ℝ}

/-- The row bounds at reachable choices include both the factual pin and the unit cap. -/
theorem fits (hK : IsRowStochastic K) (hs : Observed K P.s)
    (hq : ∀ i, PosteriorRow K P.s i (q i)) (p : ↥P.sites) (a : V) :
    pushMass (fun z : StepRow V p.val.1 => z p.val.2) (q p.val.1) a ≤
      min 1 (answerCap K P.s p.val.1 (p.val.2, a)) := by
  have ok : q p.val.1 ∈ {v | PosteriorRow K P.s p.val.1 v} := hq _
  rw [posteriorRow_eq_capped hK hs] at ok
  refine le_min ((isProbVec_pushMass _ (hq _).law).le_one _) ?_
  simpa [pushMass, mul_ite] using ok.2 (p.val.2, a)

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- Reading a site's tuple coordinate has the same marginal as labeling its own row answer. -/
theorem law_at (key : ↥P.sites → V → Y) (v : (i : Fin T) → StepRow V i → ℝ)
    (p : ↥P.sites) :
    pushMass (fun t => t p) (P.law key v (P.depth p)) =
      pushMass (fun z => key p (z p.val.2)) (v p.val.1) := by
  rw [law, pushMass_comp]
  exact congrArg (fun f => pushMass f (v p.val.1)) (funext (P.tuple_at key p))

variable (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
  (d : Group V T → (Fin M → Grid m) → ℝ) (σ : Fin M → Group V T → Grid m)

/-- The label of an answer records its actual list and rounded charge. -/
noncomputable def scheduleKey (p : ↥P.sites) (x : V) : Label m M N ↥P.special :=
  encode P.tag pen p x (fun j => σ j (some (p.val, x)))

/-- Before rounding down the tuple probabilities the expected scores agree exactly. -/
theorem schedule_score (hq : ∀ i, IsProbVec (q i))
    (code : ∀ p : ↥P.sites, ∀ x l,
      d (some (p.val, x)) l = fee (encode P.tag pen p x l)) :
    (∑ t : ↥P.depths → ↥P.sites → Label m M N ↥P.special, tensor (P.law (P.scheduleKey pen σ) q) t *
      tupleScore P.liveTags (fun y : Label m M N ↥P.special => y.2.2) (fun j => σ j none)
        Prod.fst (d none (fun j => σ j none)) fee (fun p => t (P.depth p) p)) =
      slotCost (tensor q) P.selected (EarlyGrid.cost m P.selected) d σ := by
  let key := P.scheduleKey pen σ
  let e := Function.Embedding.subtype (· ∈ P.depths)
  have law := push_tuple (E := fun _ : ↥P.depths => ↥P.sites → Label m M N ↥P.special)
    e (P.tuple key) hq
  refine tupleScore_eq (Function.Embedding.subtype (· ∈ P.sites)) P.live P.liveTags
    (fun y : Label m M N ↥P.special => y.2.2) Prod.fst fee d σ P.selected P.answers
    (fun (t : ↥P.depths → ↥P.sites → Label m M N ↥P.special) p => t (P.depth p) p)
    law ?_ ?_ ?_ ?_
  · intro z
    rw [P.selected_eq]
    ext x
    simp [EarlyLabels.selected]
  · intro z
    rw [P.live_eq]
    apply congrArg
    funext p
    change P.tag p (z p.val.1 p.val.2) = (P.tuple key (P.depth p) (z p.val.1) p).2.2
    rw [P.tuple_at]
    rfl
  · intro z p j
    change _ = (P.tuple key (P.depth p) (z p.val.1) p).1 j
    rw [P.tuple_at]
    rfl
  · intro z p
    change d _ (P.tuple key (P.depth p) (z p.val.1) p).1 =
      fee (P.tuple key (P.depth p) (z p.val.1) p)
    rw [P.tuple_at]
    exact code p _ _

end WhichStep.Joint.EarlyComponents.CutTree

namespace WhichStep.Joint.EarlyLabels

open Basic.Sequence Basic.Probability
open EarlyComponents EarlySlots PassGrid
open scoped Classical

variable {V : Type} [Fintype V] {T m M N Q : ℕ} {τ : ℝ}
  {K : TokenKernel V} {q : (i : Fin T) → StepRow V i → ℝ}

/-- The answer labels of each posterior row have a feasible guessed prefix.
The law of its tuple is the actual image of the entire row, before rounding. -/
theorem guess_feasible (hK : IsRowStochastic K) (P : CutTree V T) (hs : Observed K P.s)
    (hq : ∀ i, PosteriorRow K P.s i (q i)) (ht : 0 < τ)
    (pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1))
    (σ : Fin M → Group V T → Grid m)
    (t : ↥P.depths → (↥P.sites → Label m M N ↥P.special) → Fin (Q + 1))
    (round : ∀ j a, 0 ≤ ((t j a).val : ℝ) / Q ∧
      ((t j a).val : ℝ) / Q ≤ P.law (P.scheduleKey pen σ) q j a ∧
      P.law (P.scheduleKey pen σ) q j a ≤ ((t j a).val : ℝ) / Q + 1 / Q) :
    ∃ g, feasible K P pen (((fun j => σ j none), g, t) : Guess m M N Q τ P) := by
  let : Nonempty (Fin M → Grid m) := ⟨fun _ => ⟨fun _ => 0, monotone_const⟩⟩
  let a (i : ↥P.sites) (row : StepRow V i.val.1) := row i.val.2
  let l (i : ↥P.sites) (x : V) (j : Fin M) := σ j (some (i.val, x))
  let law := P.law (P.scheduleKey pen σ) q
  obtain ⟨π, f, g, J, ok⟩ := depthAllocations
    (Z := fun j : ↥P.depths => StepRow V j.val) P.depth P.tag pen (cap K P)
    a l (fun j => q j.val) τ (fun j => (hq j.val).law) ht P.tag_unique
    (P.fits hK hs hq) (fun _ b k s => (b, k, s))
  let p (i : ↥P.sites) := pushMass (π i ∘ a i) (q i.val.1)
  have supp (i x y) (hy : J i x y ≠ 0) : encode P.tag pen i x (f i x) = y :=
    (ok i).2.2.2.2 x y hy
  refine ⟨g, law, p, J, P.law_prob _ (fun i => (hq i).law), round, ?_,
    fun i => (ok i).2.1, ?_, ?_⟩
  · intro i
    unfold law
    rw [P.law_at]
    exact (ok i).2.2.2.1
  · intro i x y hy
    rw [← supp i x y hy]
    rfl
  · intro i x
    change match prefixSchedule (P.tag i) (pen i) (cap K P i) (g i) x with
      | none => p i x ≤ τ
      | some b => ∀ y, J i x y ≠ 0 → y.1 = b
    rw [(ok i).2.2.1 x]
    split_ifs with small
    · exact fun y hy => congrArg Prod.fst (supp i x y hy).symm
    · exact le_of_not_gt fun h => small (.inr h)

/-- Every posterior and fixed schedule admit a feasible guess of no higher score.
Only the probabilities of the joint tuples are rounded down. -/
theorem guess_upper (hK : IsRowStochastic K) (P : CutTree V T) (hs : Observed K P.s)
    {A : Group V T → Set (Grid m → ℝ)} {d : Group V T → (Fin M → Grid m) → ℝ}
    (hd : RoundedCharge A N d)
    (hm : 0 < m) (hM : 0 < M) (hN : 0 < N) (hQ : 0 < Q) (ht : 0 < τ)
    {pen : ↥P.sites → V → (Fin M → Grid m) → Fin (N + 1)}
    (codes : ∀ (i : ↥P.sites) x l, d (some (i.val, x)) l = fee (encode P.tag pen i x l))
    {c : ℝ} (hc : c ∈ EarlyPass.scores K P d) :
    ∃ v ∈ guessScores K P d pen Q τ, v ≤ c := by
  obtain ⟨q, hq, σ, rfl⟩ := hc
  have prob := P.law_prob (P.scheduleKey pen σ) (fun i => (hq i).law)
  obtain ⟨t, round⟩ := tupleGuess prob hQ
  obtain ⟨g, ok⟩ := guess_feasible hK P hs hq ht pen σ t round
  refine ⟨_, ⟨_, ok, rfl⟩, ?_⟩
  rw [← P.schedule_score pen d σ (fun i => (hq i).law) codes]
  obtain ⟨_, _, _, _, base⟩ := hd none (fun j => σ j none)
  refine Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ ?_
  · exact Finset.prod_le_prod₀ (fun j _ => (round j (z j)).1)
      (fun j _ => (round j (z j)).2.1)
  · exact (tupleScore_range hm hM le_rfl P.liveTags
      (fun y : Label m M N ↥P.special => y.2.2) (fun j => σ j none) Prod.fst
      base (fee_range hN) (fun i => z (P.depth i) i)).1

end WhichStep.Joint.EarlyLabels
