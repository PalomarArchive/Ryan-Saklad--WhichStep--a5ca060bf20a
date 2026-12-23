module

public import Mathlib.Analysis.Convex.KreinMilman
public import WhichStep.Basic.Stability

/-! # How well a token predicts what another law would have drawn -/

@[expose] public section

section

/-! ## Continuity and compactness of Gumbel agreement regions

The agreement of two exponential races is continuous on the simplex when
one law is fixed. Simultaneous agreement lower bounds therefore give a compact
region of third laws.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open Set Probability Sampling

variable {V : Type*} [Fintype V]

/-- The total agreement of two races using the same exponential clocks. -/
def referenceAgreement (p q : V → ℝ) : ℝ :=
  ∑ i, agreementCell p q i

theorem referenceAgreement_comm (p q : V → ℝ) :
    referenceAgreement p q = referenceAgreement q p :=
  raceAgreement_comm p q

/-- An agreement cell is continuous in the second law on the entire simplex.
Clearing the two label denominators leaves a denominator at least as large as
the first law's positive coordinate. -/
theorem continuousOn_agreementCell_law {p : V → ℝ} (hp : IsProbVec p) (i : V) :
    ContinuousOn (fun z => agreementCell p z i) {z | IsProbVec z} := by
  classical
  by_cases hi : p i = 0
  · simp [agreementCell, hi, continuousOn_const]
  have pi_pos := lt_of_le_of_ne (hp.1 i) (Ne.symm hi)
  let D (z : V → ℝ) := ∑ j, max (p j * z i) (z j * p i)
  have positive {z : V → ℝ} (hz : IsProbVec z) : 0 < D z := by
    refine lt_of_lt_of_le pi_pos ?_
    calc
      p i = ∑ j, z j * p i := by rw [← Finset.sum_mul, hz.sum_eq_one, one_mul]
      _ ≤ D z := Finset.sum_le_sum fun _ _ => le_max_right _ _
  have cont : ContinuousOn (fun z => p i * z i / D z) {z | IsProbVec z} := by
    exact (by fun_prop : Continuous (fun z : V → ℝ => p i * z i)).continuousOn.div
      (by unfold D; fun_prop) (fun _ hz => (positive hz).ne')
  apply cont.congr
  intro z hz
  change agreementCell p z i = p i * z i / D z
  by_cases zi : z i = 0
  · simp [agreementCell, zi]
  have strict := mul_pos pi_pos (lt_of_le_of_ne (hz.1 i) (Ne.symm zi))
  have scale : (∑ j, max (p j / p i) (z j / z i)) * (p i * z i) = D z := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [max_mul_of_nonneg _ _ strict.le]
    congr 1 <;> field_simp
  rw [agreementCell, ite_eq_right (not_or.mpr ⟨hi, zi⟩), ← scale,
    mul_comm (∑ j, max (p j / p i) (z j / z i)), ← div_div, div_self strict.ne']

/-- The total agreement is continuous in the second law on the simplex. -/
theorem continuousOn_referenceAgreement {p : V → ℝ} (hp : IsProbVec p) :
    ContinuousOn (referenceAgreement p) {z | IsProbVec z} :=
  continuousOn_finsetSum _ fun i _ => continuousOn_agreementCell_law hp i

/-- Laws meeting both endpoint agreement thresholds form a compact set. -/
theorem isCompact_endpoint_agreement_region {p q : V → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (c d : ℝ) :
    IsCompact {z | IsProbVec z ∧ c ≤ referenceAgreement p z ∧
      d ≤ referenceAgreement q z} := by
  have simplex : IsCompact {z : V → ℝ | IsProbVec z} := by
    have closed : IsClosed {z : V → ℝ | IsProbVec z} := by
      change IsClosed ({z | ∀ i, 0 ≤ z i} ∩ {z : V → ℝ | ∑ i, z i = 1})
      rw [Set.ofPred_forall]
      exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
        (isClosed_eq (by fun_prop) continuous_const)
    apply isCompact_Icc.of_isClosed_subset (s := Icc (fun _ => 0) (fun _ => 1)) closed
    intro z hz
    exact ⟨hz.1, fun i => hz.le_one i⟩
  have closed (w : V → ℝ) (hw : IsProbVec w) (t : ℝ) :
      IsClosed {z | IsProbVec z ∧ t ≤ referenceAgreement w z} :=
    simplex.isClosed.isClosed_le continuousOn_const (continuousOn_referenceAgreement hw)
  refine simplex.of_isClosed_subset ?_ ?_
  · convert (closed p hp c).inter (closed q hq d) using 1
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff]
    tauto
  · intro z hz
    change IsProbVec z ∧ c ≤ referenceAgreement p z ∧ d ≤ referenceAgreement q z at hz
    exact hz.1

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Transportation dual potentials for endpoint agreement

The rewards for agreeing with the first and second endpoint are respectively
`θ` and `1 - θ`. In the finite transportation dual with minimum label price
zero and maximum price at most one, the row potential for two distinct labels
is the maximum of their two rewards net of price and zero. A diagonal row
has potential one minus its price.

Moving a unit of mass from rows `(l,a), (a,r)` to rows `(a,a), (l,r)`
preserves both marginals. The change of the dual objective has an exact sign
criterion. Two such moves have nonnegative combined change under the stated
equalities of the scores at the crossing labels.
-/

namespace WhichStep.Basic.OraclePrediction

/-- The optimal row potential for two distinct endpoint labels with prices
`g` and `h`, in a dual whose minimum label price is zero. -/
def endpointRowPotential (θ g h : ℝ) : ℝ :=
  max (max (θ - g) 0) (max (1 - θ - h) 0)

/-- The objective change per unit of mass shifted from `(l,a), (a,r)` to
`(a,a), (l,r)`, with the row labels represented by their prices. -/
def endpointShift (θ l a r : ℝ) : ℝ :=
  1 - a + endpointRowPotential θ l r -
    endpointRowPotential θ l a - endpointRowPotential θ a r

private theorem max_difference_neg_iff {s A C U W : ℝ}
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W) (hUW : U + W ≤ s) :
    s + max A C - max A W - max U C < 0 ↔ s < A ∧ s < C := by
  grind

private theorem positive_scores_le {θ a : ℝ} (ht₀ : 0 ≤ θ) (ht₁ : θ ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    max (θ - a) 0 + max (1 - θ - a) 0 ≤ 1 - a := by
  grind

/-- A shift is strictly detrimental exactly when both extreme scores exceed
the intermediate label's diagonal potential. -/
theorem endpointShift_neg_iff {θ l a r : ℝ} (ht₀ : 0 ≤ θ) (ht₁ : θ ≤ 1)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) :
    endpointShift θ l a r < 0 ↔ 1 - a < θ - l ∧ 1 - a < 1 - θ - r := by
  unfold endpointShift endpointRowPotential
  rw [max_difference_neg_iff (le_max_right ..) (le_max_right ..) (le_max_right ..)
    (positive_scores_le ht₀ ht₁ ha₀ ha₁)]
  have hs : ¬ 1 - a < 0 := by linarith
  simp [lt_max_iff, hs]

/-- With nonnegative endpoint prices a negative shift forces the intermediate
price above both agreement rewards. -/
theorem max_reward_lt_price_of_endpointShift_neg {θ l a r : ℝ}
    (ht₀ : 0 ≤ θ) (ht₁ : θ ≤ 1) (hl : 0 ≤ l) (hr : 0 ≤ r)
    (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1) (loss : endpointShift θ l a r < 0) :
    max θ (1 - θ) < a := by
  obtain ⟨left, right⟩ := (endpointShift_neg_iff ht₀ ht₁ ha₀ ha₁).mp loss
  exact max_lt (by linarith) (by linarith)

/-- If both extreme scores equal `m ≥ 0` and one of the two scores at the
interior label also equals `m`, the shift gains the smaller reward exactly. -/
theorem endpointShift_eq_min_of_crossing {θ l b r m : ℝ} (hm : 0 ≤ m)
    (left : θ - l = m) (right : 1 - θ - r = m)
    (crossing : θ - b = m ∨ 1 - θ - b = m) :
    endpointShift θ l b r = min θ (1 - θ) := by
  unfold endpointShift endpointRowPotential
  rw [left, right, max_eq_left hm, max_self]
  rcases crossing with h | h <;> rw [h, max_eq_left hm, max_self] <;> grind

/-- With nonnegative extreme prices and a common nonnegative extreme score,
a second shift at a label tied on either reward compensates any loss on the
first shift. -/
theorem endpointShifts_nonneg_of_crossing {θ l a b r m : ℝ}
    (hl : 0 ≤ l) (hr : 0 ≤ r) (ha₀ : 0 ≤ a) (ha₁ : a ≤ 1)
    (hm : 0 ≤ m) (left : θ - l = m) (right : 1 - θ - r = m)
    (crossing : θ - b = m ∨ 1 - θ - b = m) :
    0 ≤ endpointShift θ l a r + endpointShift θ l b r := by
  rw [endpointShift_eq_min_of_crossing hm left right crossing]
  have minor : m ≤ min θ (1 - θ) := le_min (by linarith) (by linarith)
  by_cases loss : endpointShift θ l a r < 0
  · have high := max_reward_lt_price_of_endpointShift_neg (by linarith) (by linarith)
        hl hr ha₀ ha₁ loss
    have hu : θ - a ≤ 0 := by linarith [le_max_left θ (1 - θ)]
    have hv : 1 - θ - a ≤ 0 := by linarith [le_max_right θ (1 - θ)]
    simp only [endpointShift, endpointRowPotential, left, right, max_eq_left hm, max_self,
      max_eq_right hu, max_eq_right hv, max_eq_right hm]
    linarith
  · linarith

end WhichStep.Basic.OraclePrediction

end

section

/-! ## A common sampler for extensions of a fixed endpoint pair

Draw the endpoint pair once. A common uniform rank samples each test law
from its conditional row, recovering every requested endpoint projection.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open MeasureTheory Set
open Probability
open Sampling

variable {V : Type*} [Fintype V] [LinearOrder V] [Nonempty V]
  [MeasurableSpace V] [MeasurableSingletonClass V]

omit [LinearOrder V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V] in
private theorem fibre_partition {g : (V × V) → ℝ → V}
    (A : V × V → Prop) [DecidablePred A] (k : V) :
    {w : (V × V) × ℝ | A w.1 ∧ g w.1 w.2 = k} =
      ⋃ r ∈ Finset.univ.filter A, ({r} : Set (V × V)) ×ˢ {u | g r u = k} := by
  classical
  ext w
  simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_singleton_iff, Finset.mem_filter,
    Finset.mem_univ, true_and]
  refine ⟨fun h => ⟨w.1, h.1, rfl, h.2⟩, ?_⟩
  rintro ⟨r, hr, he, hk⟩
  subst r
  exact ⟨hr, hk⟩

omit [LinearOrder V] [Nonempty V] in
private theorem fibre_mass (ν : Measure (V × V)) [IsProbabilityMeasure ν]
    {g : (V × V) → ℝ → V} (hg : ∀ r, MeasurableFibres (g r))
    (A : V × V → Prop) [DecidablePred A] (k : V) :
    (ν.prod uniformRank).real {w | A w.1 ∧ g w.1 w.2 = k} =
      ∑ r, if A r then ν.real {r} * uniformRank.real {u | g r u = k} else 0 := by
  classical
  let E (r : V × V) := ({r} : Set (V × V)) ×ˢ {u | g r u = k}
  have hDis : (↑(Finset.univ.filter A) : Set (V × V)).PairwiseDisjoint E := by
    intro r _ s _ hrs
    exact Set.disjoint_left.mpr fun _ hr hs => hrs (hr.1.symm.trans hs.1)
  rw [fibre_partition A k, measureReal_biUnion_finset hDis
    (fun r _ => (measurableSet_singleton r).prod (hg r k))]
  simp only [E, measureReal_prod_prod, Finset.sum_filter]

/-- One calibrated sampler realizes the endpoint pair and both endpoint
projections of every prescribed extension. Test laws distinct from both
endpoints may each prescribe their own coupling with the endpoint pair. -/
theorem exists_sampler_of_endpoint_extensions {p q : V → ℝ} {H : V → V → ℝ}
    (hH : IsCoupling p q H) (hp : IsProbVec p) (hq : IsProbVec q) (hpq : p ≠ q)
    (F : Set (V → ℝ)) (T : (V → ℝ) → (V × V) → V → ℝ)
    (hT : ∀ z ∈ F, IsProbVec z → z ≠ p → z ≠ q →
      IsCoupling (fun r : V × V => H r.1 r.2) z (T z)) :
    let μ := (toMeasure (fun r : V × V => H r.1 r.2)
      (hH.isProbVec_uncurry hp.2)).prod uniformRank
    ∃ σ : (V → ℝ) → ((V × V) × ℝ) → V,
      IsCalibratedOn {z | IsProbVec z} μ σ ∧
      (∀ z, IsProbVec z → MeasurableFibres (σ z)) ∧
      sharedNoiseTable μ (σ p) (σ q) = H ∧
      (∀ z ∈ F, IsProbVec z → z ≠ p → z ≠ q →
        (∀ i k, sharedNoiseTable μ (σ p) (σ z) i k = ∑ j, T z (i, j) k) ∧
        (∀ j k, sharedNoiseTable μ (σ q) (σ z) j k = ∑ i, T z (i, j) k)) := by
  classical
  let m (r : V × V) := H r.1 r.2
  have hm : IsProbVec m := hH.isProbVec_uncurry hp.2
  let ν := toMeasure m hm
  let μ := ν.prod uniformRank
  let R (z : V → ℝ) : (V × V) → V → ℝ :=
    if z ∈ F then T z else fun r k => m r * z k
  have coupled {z : V → ℝ} (hz : IsProbVec z) (zp : z ≠ p) (zq : z ≠ q) :
      IsCoupling m z (R z) := by
    by_cases h : z ∈ F
    · simpa [R, h] using hT z h hz zp zq
    · simpa [R, h] using isCoupling_mul hm hz
  let row (z : V → ℝ) (r : V × V) (k : V) :=
    if m r = 0 then z k else R z r k / m r
  have rowProb {z : V → ℝ} (hz : IsProbVec z) (zp : z ≠ p) (zq : z ≠ q) (r : V × V) :
      IsProbVec (row z r) := by
    have c := coupled hz zp zq
    by_cases h : m r = 0
    · simpa [row, h] using hz
    · refine ⟨fun k => ?_, ?_⟩
      · simpa only [row, h, ite_false] using div_nonneg (c.nonneg r k) (hm.1 r)
      · simp only [row, h, ite_false, ← Finset.sum_div, c.row, div_self h]
  have unnormalize {z : V → ℝ} (hz : IsProbVec z) (zp : z ≠ p) (zq : z ≠ q)
      (r : V × V) (k : V) : m r * row z r k = R z r k := by
    have c := coupled hz zp zq
    by_cases h : m r = 0
    · have hzero := ((c.le_left r k).trans_eq h).antisymm (c.nonneg r k)
      simp [h, hzero]
    · simp only [row, h, ite_false]
      field_simp
  let σ (z : V → ℝ) (w : (V × V) × ℝ) : V :=
    if z = p then w.1.1 else if z = q then w.1.2 else orderInverseCDF (row z w.1) w.2
  have sp : σ p = fun w => w.1.1 := by funext w; simp [σ]
  have sq : σ q = fun w => w.1.2 := by funext w; simp [σ, hpq.symm]
  have fibers : ∀ z, IsProbVec z → MeasurableFibres (σ z) := by
    intro z hz
    by_cases zp : z = p
    · rw [zp, sp]
      exact measurableFibres_of_measurable (measurable_fst.comp measurable_fst)
    · by_cases zq : z = q
      · rw [zq, sq]
        exact measurableFibres_of_measurable (measurable_snd.comp measurable_fst)
      · intro k
        simp only [σ, zp, zq, ite_false]
        rw [show {w : (V × V) × ℝ | orderInverseCDF (row z w.1) w.2 = k} =
          {w | True ∧ orderInverseCDF (row z w.1) w.2 = k} by simp,
          fibre_partition (g := fun r => orderInverseCDF (row z r)) (fun _ => True)]
        exact MeasurableSet.iUnion fun r => MeasurableSet.iUnion fun _ =>
          (measurableSet_singleton r).prod
            (orderInverseCDF_measurableFibres _ (rowProb hz zp zq r).1 k)
  have endpointJoint : sharedNoiseTable μ (σ p) (σ q) = H := by
    funext i j
    rw [sp, sq, sharedNoiseTable]
    change μ.real {w : (V × V) × ℝ | w.1.1 = i ∧ w.1.2 = j} = H i j
    rw [show {w : (V × V) × ℝ | w.1.1 = i ∧ w.1.2 = j} =
      ({(i, j)} : Set (V × V)) ×ˢ Set.univ by ext w; simp [Prod.ext_iff]]
    simp [μ, ν, m, measureReal_prod_prod]
  have lookup {z : V → ℝ} (hz : IsProbVec z) (zp : z ≠ p) (zq : z ≠ q)
      (A : V × V → Prop) [DecidablePred A] (k : V) :
      μ.real {w | A w.1 ∧ σ z w = k} = ∑ r, if A r then R z r k else 0 := by
    simp only [μ, σ, zp, zq, ite_false]
    rw [fibre_mass ν (fun r => orderInverseCDF_measurableFibres _ (rowProb hz zp zq r).1) A k]
    simp only [ν, toMeasure_real_singleton, orderInverseCDF_law _ (rowProb hz zp zq _),
      unnormalize hz zp zq]
  change ∃ σ, IsCalibratedOn _ μ σ ∧ _
  have endCoupling := isCoupling_sharedNoiseTable (μ := μ) (fibers p hp) (fibers q hq)
  rw [endpointJoint] at endCoupling
  refine ⟨σ, ?_, fibers, endpointJoint, ?_⟩
  · intro z hz k
    by_cases zp : z = p
    · subst z
      exact (endCoupling.row k).symm.trans (hH.row k)
    · by_cases zq : z = q
      · subst z
        exact (endCoupling.col k).symm.trans (hH.col k)
      · change μ.real {w | σ z w = k} = z k
        rw [show {w | σ z w = k} = {w | True ∧ σ z w = k} by simp,
          lookup (show IsProbVec z from hz) zp zq (fun _ => True)]
        simpa using (coupled hz zp zq).col k
  · intro z hf hz zp zq
    constructor
    · intro i k
      rw [sp, sharedNoiseTable, lookup hz zp zq (fun r : V × V => r.1 = i), Fintype.sum_prod_type]
      simp [R, hf]
    · intro j k
      rw [sq, sharedNoiseTable, lookup hz zp zq (fun r : V × V => r.2 = j), Fintype.sum_prod_type]
      simp [R, hf]

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Normalized prices for endpoint agreement

Finite transportation with endpoint-agreement rewards admits a dual test
using label prices in `[0, 1]` with one price zero. Subtracting the least price
preserves the dual objective for equal masses. Clipping at one then preserves
the row maxima and weakly lowers the column term.
-/

open scoped BigOperators

namespace WhichStep.Basic.OraclePrediction

variable {V : Type*}

/-- Label prices range between zero and one and attain zero. -/
def IsNormalizedEndpointPrice (g : V → ℝ) : Prop :=
  (∀ k, g k ∈ Set.Icc 0 1) ∧ ∃ k, g k = 0

variable [DecidableEq V]

/-- A label earns the indicated reward for each endpoint with which it agrees. -/
def endpointAgreementReward (θ : ℝ) (r : V × V) (k : V) : ℝ :=
  (if k = r.1 then θ else 0) + (if k = r.2 then 1 - θ else 0)

/-- The row potential for a pair of labels under normalized label prices. -/
def endpointPairPotential (θ : ℝ) (g : V → ℝ) (r : V × V) : ℝ :=
  if r.1 = r.2 then 1 - g r.1 else endpointRowPotential θ (g r.1) (g r.2)

@[simp] theorem endpointPairPotential_diag (θ : ℝ) (g : V → ℝ) (i : V) :
    endpointPairPotential θ g (i, i) = 1 - g i := by
  simp [endpointPairPotential]

theorem endpointPairPotential_of_ne (θ : ℝ) (g : V → ℝ) {i j : V} (hij : i ≠ j) :
    endpointPairPotential θ g (i, j) = endpointRowPotential θ (g i) (g j) := by
  simp [endpointPairPotential, hij]

/-- A convex weight gives rewards between zero and one on each row. -/
theorem endpointAgreementReward_mem_Icc {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    (r : V × V) (k : V) : endpointAgreementReward θ r k ∈ Set.Icc 0 1 := by
  have ⟨hθ₀, hθ₁⟩ := hθ
  unfold endpointAgreementReward
  split_ifs <;> constructor <;> linarith

/-- The row potential and bounded prices dominate every endpoint reward. -/
theorem endpointAgreementReward_le_potential_add_price {g : V → ℝ}
    (hg : ∀ k, g k ∈ Set.Icc 0 1) (θ : ℝ) (r : V × V) (k : V) :
    endpointAgreementReward θ r k ≤ endpointPairPotential θ g r + g k := by
  obtain ⟨i, j⟩ := r
  by_cases hij : i = j
  · subst j
    by_cases hk : k = i
    · subst k
      simp [endpointAgreementReward]
    · simp [endpointAgreementReward, hk]
      linarith [(hg i).2, (hg k).1]
  · rw [endpointPairPotential_of_ne θ g hij]
    unfold endpointAgreementReward endpointRowPotential
    by_cases hi : k = i
    · subst k
      simp [hij]
      have h := (le_max_left (θ - g i) 0).trans
        (le_max_left _ (max (1 - θ - g j) 0))
      linarith
    · by_cases hj : k = j
      · subst k
        simp [hi]
        have h := (le_max_left (1 - θ - g j) 0).trans
          (le_max_right (max (θ - g i) 0) _)
        linarith
      · simp [hi, hj]
        have h := (le_max_right (θ - g i) 0).trans
          (le_max_left _ (max (1 - θ - g j) 0))
        linarith [(hg k).1]

variable [Fintype V] [Nonempty V]

/-- Under normalized prices the endpoint row formula gives the maximum
reward minus price over all labels. -/
theorem endpointPairPotential_eq_sup {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    {g : V → ℝ} (hg : IsNormalizedEndpointPrice g) (r : V × V) :
    endpointPairPotential θ g r =
      Finset.univ.sup' Finset.univ_nonempty (fun k => endpointAgreementReward θ r k - g k) := by
  let score (k : V) := endpointAgreementReward θ r k - g k
  let u := Finset.univ.sup' Finset.univ_nonempty score
  have le_u (k : V) : score k ≤ u := Finset.le_sup' score (Finset.mem_univ k)
  obtain ⟨k₀, hk₀⟩ := hg.2
  have hu : 0 ≤ u := by
    have h := le_u k₀
    dsimp [score] at h
    rw [hk₀, sub_zero] at h
    exact (endpointAgreementReward_mem_Icc hθ r k₀).1.trans h
  change endpointPairPotential θ g r = u
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun k _ => ?_)
  · obtain ⟨i, j⟩ := r
    by_cases hij : i = j
    · subst j
      simpa [score, endpointAgreementReward] using le_u i
    · have hi : θ - g i ≤ u := by
        simpa [score, endpointAgreementReward, hij] using le_u i
      have hj : 1 - θ - g j ≤ u := by
        simpa [score, endpointAgreementReward, Ne.symm hij] using le_u j
      rw [endpointPairPotential_of_ne θ g hij, endpointRowPotential]
      exact max_le (max_le hi hu) (max_le hj hu)
  · exact sub_le_iff_le_add.mpr (endpointAgreementReward_le_potential_add_price hg.1 θ r k)

/-- The unrestricted column-price test is equivalent to the test with
normalized prices and the explicit endpoint row potentials. -/
theorem endpointAgreementColumnPrices_iff_normalized {θ : ℝ} (hθ : θ ∈ Set.Icc 0 1)
    {p : V × V → ℝ} {q : V → ℝ} (hp : ∀ r, 0 ≤ p r) (hq : ∀ k, 0 ≤ q k)
    (hmass : ∑ r, p r = ∑ k, q k) (target : ℝ) :
    (∀ g : V → ℝ, target ≤
      (∑ r, p r * Finset.univ.sup' Finset.univ_nonempty
        (fun k => endpointAgreementReward θ r k - g k)) + ∑ k, q k * g k) ↔
    (∀ g : V → ℝ, IsNormalizedEndpointPrice g → target ≤
      (∑ r, p r * endpointPairPotential θ g r) + ∑ k, q k * g k) := by
  constructor
  · intro h g hg
    simpa only [endpointPairPotential_eq_sup hθ hg] using h g
  · intro h g
    obtain ⟨k₀, _, hk₀⟩ :=
      Finset.exists_min_image Finset.univ g Finset.univ_nonempty
    let m := g k₀
    let v (k : V) := min (g k - m) 1
    let u (r : V × V) := Finset.univ.sup' Finset.univ_nonempty
      (fun k => endpointAgreementReward θ r k - g k)
    have hv : IsNormalizedEndpointPrice v := by
      refine ⟨fun k => ⟨le_min (sub_nonneg.mpr (hk₀ k (Finset.mem_univ k))) zero_le_one,
        min_le_right _ _⟩, ⟨k₀, ?_⟩⟩
      simp [v, m]
    have hu (r : V × V) (k : V) : endpointAgreementReward θ r k - g k ≤ u r :=
      Finset.le_sup' (fun k => endpointAgreementReward θ r k - g k) (Finset.mem_univ k)
    have hrow (r : V × V) : endpointPairPotential θ v r ≤ u r + m := by
      rw [endpointPairPotential_eq_sup hθ hv]
      apply Finset.sup'_le _ _
      intro k _
      dsimp only [v]
      by_cases hk : g k - m ≤ 1
      · rw [min_eq_left hk]
        linarith [hu r k]
      · rw [min_eq_right (le_of_not_ge hk)]
        have hnonneg : 0 ≤ u r + m := by
          dsimp only [m]
          linarith [hu r k₀, (endpointAgreementReward_mem_Icc hθ r k₀).1]
        exact (sub_nonpos.mpr (endpointAgreementReward_mem_Icc hθ r k).2).trans hnonneg
    change target ≤ (∑ r, p r * u r) + ∑ k, q k * g k
    calc
      target ≤ (∑ r, p r * endpointPairPotential θ v r) + ∑ k, q k * v k := h v hv
      _ ≤ (∑ r, p r * (u r + m)) + ∑ k, q k * (g k - m) := by
        exact add_le_add
          (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hrow r) (hp r))
          (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (min_le_left _ _) (hq k))
      _ = (∑ r, p r * u r) + ∑ k, q k * g k := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.sum_mul, hmass]
        ring

end WhichStep.Basic.OraclePrediction

end

section

/-! ## Tightness of the endpoint dual under common clocks

For the reference pair table, the dual slack is the expected slack of the
constraint selected by the three common-clock winners. Nonnegative slack
therefore vanishes exactly when the selected constraint is almost surely tight.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open MeasureTheory Set
open Probability Sampling

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The endpoint transportation dual objective minus the weighted reference
agreements of the two endpoints with the third law. -/
def endpointDualSlack (H : V → V → ℝ) (p q z : V → ℝ) (θ : ℝ) (g : V → ℝ) : ℝ :=
  (∑ i, ∑ j, H i j * endpointPairPotential θ g (i, j)) + (∑ k, z k * g k) -
    (θ * raceAgreement p z + (1 - θ) * raceAgreement q z)

variable [Inhabited V]

private theorem integral_clock_agreement {p q : V → ℝ} (hp : IsProbVec p) (hq : IsProbVec q)
    (c : ℝ) :
    Integrable (fun x => if draw q x = draw p x then c else 0) (clocks V) ∧
      (∫ x, (if draw q x = draw p x then c else 0) ∂clocks V) =
        c * raceAgreement p q := by
  let A : Set (V → ℝ) := {x | draw p x = draw q x}
  have hA : MeasurableSet A := by
    have h : A = ⋃ i, {x | draw p x = i} ∩ {x | draw q x = i} := by
      ext x
      simp only [A, mem_ofPred_eq, mem_iUnion, mem_inter_iff]
      exact ⟨fun e => ⟨draw q x, e, rfl⟩, fun ⟨_, h₁, h₂⟩ => h₁.trans h₂.symm⟩
    rw [h]
    exact MeasurableSet.iUnion fun i =>
      (draw_measurableFibres p i).inter (draw_measurableFibres q i)
  have he : (fun x => if draw q x = draw p x then c else 0) = A.indicator (fun _ => c) := by
    funext x
    simp only [Set.indicator_apply, A, mem_ofPred_eq]
    by_cases h : draw q x = draw p x
    · rw [ite_eq_left h, ite_eq_left h.symm]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]
  have hm : (clocks V).real A = raceAgreement p q := by
    change ((clocks V) {x | draw p x = draw q x}).toReal = ∑ i, agreementCell p q i
    rw [draw_agreement_mass p q hp hq (draw p) (draw q)
      (draw_respects p) (draw_respects q), ENNReal.toReal_ofReal]
    exact Finset.sum_nonneg fun i _ => agreementCell_nonneg hp.1 i
  rw [he]
  refine ⟨(integrable_const c).indicator hA, ?_⟩
  rw [integral_indicator_const c hA, hm, smul_eq_mul, mul_comm]

private def endpointClockGap (p q z : V → ℝ) (θ : ℝ) (g : V → ℝ) (x : V → ℝ) : ℝ :=
  endpointPairPotential θ g (draw p x, draw q x) + g (draw z x) -
    endpointAgreementReward θ (draw p x, draw q x) (draw z x)

private theorem endpointClockGap_expectation {p q z : V → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hz : IsProbVec z) (θ : ℝ) (g : V → ℝ) :
    Integrable (endpointClockGap p q z θ g) (clocks V) ∧
      endpointDualSlack (raceTable p q) p q z θ g =
        ∫ x, endpointClockGap p q z θ g x ∂clocks V := by
  have hpair : MeasurableFibres (fun x => (draw p x, draw q x)) := by
    intro ij
    simpa only [Prod.ext_iff, Set.ofPred_and] using
      (draw_measurableFibres p ij.1).inter (draw_measurableFibres q ij.2)
  have hiPair := Decision.integrable_comp_of_measurableFibres
    (μ := clocks V) hpair (endpointPairPotential θ g)
  have hPair := Decision.integral_comp_eq_sum_fibres
    (μ := clocks V) hpair (endpointPairPotential θ g)
  have hiPrice := Decision.integrable_comp_of_measurableFibres
    (μ := clocks V) (draw_measurableFibres z) g
  have hPrice := Decision.integral_comp_eq_sum_fibres
    (μ := clocks V) (draw_measurableFibres z) g
  obtain ⟨hiLeft, hLeft⟩ := integral_clock_agreement hp hz θ
  obtain ⟨hiRight, hRight⟩ := integral_clock_agreement hq hz (1 - θ)
  have hPrice' : (∫ x, g (draw z x) ∂clocks V) = ∑ k, z k * g k := by
    simpa only [draw_law z hz] using hPrice
  have hPair' : (∫ x, endpointPairPotential θ g (draw p x, draw q x) ∂clocks V) =
      ∑ i, ∑ j, raceTable p q i j * endpointPairPotential θ g (i, j) := by
    rw [hPair, Fintype.sum_prod_type,
      raceTable_eq_sharedNoiseTable p q hp hq (draw p) (draw q) (draw_respects p) (draw_respects q)]
    simp only [sharedNoiseTable, Prod.mk.injEq]
  simp only [endpointClockGap, endpointAgreementReward]
  refine ⟨(hiPair.add hiPrice).sub (hiLeft.add hiRight), ?_⟩
  have hsplit := integral_sub (hiPair.add hiPrice) (hiLeft.add hiRight)
  simp only [Pi.add_apply] at hsplit
  rw [hsplit, integral_add hiPair hiPrice, integral_add hiLeft hiRight,
    hPair', hPrice', hLeft, hRight]
  rfl

omit [Fintype V] in
private theorem endpointClockGap_nonneg {p q z g : V → ℝ}
    (hg : ∀ k, g k ∈ Icc 0 1) (θ : ℝ) : 0 ≤ endpointClockGap p q z θ g := by
  intro x
  exact sub_nonneg.mpr (endpointAgreementReward_le_potential_add_price hg θ _ _)

/-- The dual slack of the common-clock endpoint table is nonnegative. -/
theorem endpointBaselineSlack_nonneg {p q z g : V → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hz : IsProbVec z)
    (hg : ∀ k, g k ∈ Icc 0 1) (θ : ℝ) :
    0 ≤ endpointDualSlack (raceTable p q) p q z θ g := by
  rw [(endpointClockGap_expectation hp hq hz θ g).2]
  exact integral_nonneg (endpointClockGap_nonneg hg θ)

/-- The common-clock dual slack vanishes exactly when the three winners
select a tight dual constraint almost surely. -/
theorem endpointBaselineSlack_eq_zero_iff_clock_tight {p q z g : V → ℝ}
    (hp : IsProbVec p) (hq : IsProbVec q) (hz : IsProbVec z)
    (hg : ∀ k, g k ∈ Icc 0 1) (θ : ℝ) :
    endpointDualSlack (raceTable p q) p q z θ g = 0 ↔
      ∀ᵐ x ∂clocks V, endpointPairPotential θ g (draw p x, draw q x) + g (draw z x) =
        endpointAgreementReward θ (draw p x, draw q x) (draw z x) := by
  obtain ⟨hi, he⟩ := endpointClockGap_expectation hp hq hz θ g
  rw [he, integral_eq_zero_iff_of_nonneg (endpointClockGap_nonneg hg θ) hi]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun _ => sub_eq_zero)

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Agreement and pivots for two four-atom laws

For a descending law and a uniform law, the shared Gumbel race saturates the
common mass at the two extremal atoms and has two unsaturated interior
cells. The two interior pivots are explicit, and any law at least as close
to the descending law in reference agreement has full support.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction.Examples

open Probability
open Sampling

/-- The descending law on four atoms. -/
def p : Fin 4 → ℝ := ![28 / 100, 26 / 100, 24 / 100, 22 / 100]

/-- The uniform law on four atoms. -/
def q : Fin 4 → ℝ := fun _ => 1 / 4

theorem p_isProbVec : IsProbVec p :=
  ⟨by intro i; fin_cases i <;> norm_num [p], by norm_num [p, Fin.sum_univ_succ]⟩

theorem q_isProbVec : IsProbVec q :=
  ⟨by norm_num [q], by norm_num [q, Fin.sum_univ_succ]⟩

theorem agreementCell_eq (i : Fin 4) :
    agreementCell p q i = ![1 / 4, 13 / 53, 4 / 17, 11 / 50] i := by
  fin_cases i <;> norm_num [agreementCell, p, q, Fin.sum_univ_succ, max_def]

theorem sum_agreementCell_eq : (∑ i, agreementCell p q i) = 85647 / 90100 := by
  simp_rw [agreementCell_eq]
  norm_num [Fin.sum_univ_succ]

/-- The two four-atom laws agree under common clocks with probability `85647/90100`. -/
theorem raceAgreement_eq : raceAgreement p q = 85647 / 90100 :=
  sum_agreementCell_eq

/-- The starting shared-clock table has positive mass exactly on its upper triangle. -/
theorem raceTable_pos_iff (i j : Fin 4) : 0 < raceTable p q i j ↔ i ≤ j := by
  by_cases hij : i = j
  · subst j
    rw [Sampling.raceTable_diag_eq p q p_isProbVec.1 q_isProbVec.1, agreementCell_eq]
    fin_cases i <;> norm_num
  rw [raceTable, MeasureTheory.measureReal_def, ENNReal.toReal_pos_iff]
  simp only [MeasureTheory.measure_lt_top, and_true]
  rw [Gumbel.OffDiagonal.off_diagonal_pos_iff p q i j hij p_isProbVec q_isProbVec]
  have hi : 0 < p i := by fin_cases i <;> norm_num [p]
  have hqi : 0 < q i := by norm_num [q]
  have hqj : 0 < q j := by norm_num [q]
  simp only [hi, hqj, true_and, Gumbel.OffDiagonal.ratio, hqi.ne', hqj.ne', ite_false,
    ENNReal.ofReal_lt_ofReal_iff (div_pos hi hqi)]
  fin_cases i <;> fin_cases j <;> norm_num at hij <;> norm_num [p, q]

theorem totalVariation_le_of_agreement {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (close : raceAgreement p q ≤ raceAgreement p z) :
    totalVariation p z ≤ 4453 / 90100 := by
  have upper := disagreement_ge_tv (raceTable_coupling p z p_isProbVec hz)
  rw [disagreement_eq (raceTable_coupling p z p_isProbVec hz), p_isProbVec.sum_eq_one] at upper
  simp_rw [Sampling.raceTable_diag_eq p z p_isProbVec.1 hz.1] at upper
  rw [raceAgreement_eq, raceAgreement_def] at close
  linarith

/-- Between two vectors of equal total mass, total variation bounds the decrease at each
coordinate. -/
theorem sub_le_totalVariation {V : Type*} [Fintype V] {u v : V → ℝ}
    (mass : ∑ i, u i = ∑ i, v i) (i : V) :
    u i - v i ≤ totalVariation u v :=
  (le_abs_self _).trans <| Probability.abs_sub_le_totalVariation mass i

/-- An agreement-close law lies in a coordinate band of radius (4453/90100)
about the descending law. -/
theorem coordinate_bounds_of_agreement {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (close : raceAgreement p q ≤ raceAgreement p z) (i : Fin 4) :
    p i - 4453 / 90100 ≤ z i ∧ z i ≤ p i + 4453 / 90100 := by
  have ht := totalVariation_le_of_agreement hz close
  have lower := sub_le_totalVariation (p_isProbVec.sum_eq_one.trans hz.sum_eq_one.symm) i
  have upper := sub_le_totalVariation (hz.sum_eq_one.trans p_isProbVec.sum_eq_one.symm) i
  rw [totalVariation_comm z p] at upper
  exact ⟨by linarith, by linarith⟩

theorem isFullSupport_of_agreement {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (close : raceAgreement p q ≤ raceAgreement p z) :
    IsFullSupport z := by
  intro i
  refine lt_of_lt_of_le ?_ (coordinate_bounds_of_agreement hz close i).1
  fin_cases i <;> norm_num [p]

end WhichStep.Basic.OraclePrediction.Examples

end

end

section

/-! ## Tight common-clock constraints for the four-atom perturbation

If a transportation dual is tight for a full-support third law under the
shared exponential clocks, its objective cannot decrease under the sum of
the two interior shifts.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction.Examples

open Probability
open MeasureTheory Set
open Stability (winner_isOpen clocks_open_pos)

private theorem p_pos (i : Fin 4) : 0 < p i := by fin_cases i <;> norm_num [p]
private theorem q_pos (i : Fin 4) : 0 < q i := by norm_num [q]

private theorem p_strictAnti : StrictAnti p := by
  intro i j hij
  revert hij
  fin_cases i <;> fin_cases j <;> norm_num [p]

private theorem of_ae_of_open {V : Type*} [Fintype V] {U : Set (V → ℝ)} (hU : IsOpen U)
    {x : V → ℝ} (hx : x ∈ U) (hpos : IsFullSupport x) {P : Prop}
    (hae : ∀ᵐ y ∂Sampling.clocks (V), y ∈ U → P) : P := by
  by_contra hP
  have hnull : ∀ᵐ y ∂Sampling.clocks (V), y ∉ U :=
    hae.mono fun _ hy hyU => hP (hy hyU)
  exact (clocks_open_pos hU hx hpos).ne' (by simpa using (ae_iff.mp hnull))

private theorem draw_eq_of_winner {V : Type*} [Fintype V] [Inhabited V] {u x : V → ℝ} (hu : IsProbVec u)
    (hx : IsFullSupport x) {i : V} (hi : x ∈ Sampling.winner u i) :
    Sampling.draw u x = i :=
  Sampling.draw_respects u x i ((Sampling.winner_iff_gumbel u hu.nonneg i x hx).mp hi)

/-- An almost sure property of three draws holds for every strict triple
of winners realized by positive clocks. -/
theorem of_ae_of_strict_winners {V : Type*} [Fintype V] [Inhabited V]
    {P Q z : V → ℝ} (hP : IsProbVec P) (hQ : IsProbVec Q) (hz : IsProbVec z)
    {R : V → V → V → Prop}
    (hae : ∀ᵐ x ∂Sampling.clocks V,
      R (Sampling.draw P x)
        (Sampling.draw Q x)
        (Sampling.draw z x))
    {x : V → ℝ} (hpos : IsFullSupport x) {i j k : V}
    (hi : x ∈ Sampling.winner P i)
    (hj : x ∈ Sampling.winner Q j)
    (hk : x ∈ Sampling.winner z k) :
    R i j k := by
  apply of_ae_of_open (((winner_isOpen P i).inter (winner_isOpen Q j)).inter (winner_isOpen z k))
    (show x ∈ (Sampling.winner P i ∩
      Sampling.winner Q j) ∩
      Sampling.winner z k from ⟨⟨hi, hj⟩, hk⟩) hpos
  filter_upwards [hae, Sampling.clocks_positive (V := V)] with y hy hp hyU
  rwa [draw_eq_of_winner hP hp hyU.1.1, draw_eq_of_winner hQ hp hyU.1.2,
    draw_eq_of_winner hz hp hyU.2] at hy

private abbrev ClockTight (z : Fin 4 → ℝ) (θ : ℝ) (g : Fin 4 → ℝ) : Prop :=
  ∀ᵐ x ∂Sampling.clocks (Fin 4), endpointPairPotential θ g (Sampling.draw p x, Sampling.draw q x) + g (Sampling.draw z x) =
    endpointAgreementReward θ (Sampling.draw p x, Sampling.draw q x) (Sampling.draw z x)

private theorem clock_tight_on_winners {z : Fin 4 → ℝ} (hz : IsProbVec z)
    {θ : ℝ} {g : Fin 4 → ℝ} (htight : ClockTight z θ g)
    {x : Fin 4 → ℝ} (hpos : IsFullSupport x) {i j k : Fin 4}
    (hi : x ∈ Sampling.winner p i) (hj : x ∈ Sampling.winner q j) (hk : x ∈ Sampling.winner z k) :
    endpointPairPotential θ g (i, j) + g k = endpointAgreementReward θ (i, j) k := by
  exact of_ae_of_strict_winners p_isProbVec
    q_isProbVec hz
    (R := fun i j k => endpointPairPotential θ g (i, j) + g k = endpointAgreementReward θ (i, j) k)
    htight hpos hi hj hk

/-- A row for which only one third winner can be tight forces that label to
weakly beat each competitor everywhere on the strict row. -/
private theorem weak_z_clock_of_forced_row {z : Fin 4 → ℝ} (hz : IsProbVec z)
    {θ : ℝ} {g : Fin 4 → ℝ} (htight : ClockTight z θ g) {i j l : Fin 4}
    (hforce : ∀ k, endpointPairPotential θ g (i, j) + g k =
      endpointAgreementReward θ (i, j) k → k = l)
    {x : Fin 4 → ℝ} (hpos : IsFullSupport x)
    (hi : x ∈ Sampling.winner p i) (hj : x ∈ Sampling.winner q j) (k : Fin 4) :
    z k * x l ≤ z l * x k := by
  by_contra hn
  have hlt : z l * x k < z k * x l := lt_of_not_ge hn
  have hkl : k ≠ l := by rintro rfl; exact (lt_irrefl _) hlt
  let U := (Sampling.winner p i ∩ Sampling.winner q j) ∩ {x : Fin 4 → ℝ | z l * x k < z k * x l}
  have hU : IsOpen U :=
    ((winner_isOpen p i).inter (winner_isOpen q j)).inter
      (isOpen_lt (continuous_const.mul (continuous_apply k))
        (continuous_const.mul (continuous_apply l)))
  apply of_ae_of_open hU (show x ∈ U from ⟨⟨hi, hj⟩, hlt⟩) hpos
  filter_upwards [htight, Sampling.clocks_positive (V := Fin 4), Sampling.ae_unique_winner z hz]
    with y hy hyp hwin hyU
  obtain ⟨w, hw, -⟩ := hwin
  rw [draw_eq_of_winner p_isProbVec hyp hyU.1.1,
    draw_eq_of_winner q_isProbVec hyp hyU.1.2, draw_eq_of_winner hz hyp hw] at hy
  have he := hforce w hy
  subst w
  exact (not_lt_of_ge (hw.2.2 k hkl).le) hyU.2

private theorem weak_z_clock_of_boundary {z : Fin 4 → ℝ} (hz : IsProbVec z)
    {θ : ℝ} {g : Fin 4 → ℝ} (htight : ClockTight z θ g) {i j l : Fin 4}
    (hforce : ∀ k, endpointPairPotential θ g (i, j) + g k =
      endpointAgreementReward θ (i, j) k → k = l)
    {w x : Fin 4 → ℝ} (hw : IsFullSupport w) (hx : IsFullSupport x)
    (hwp : ∀ k, p k * w i ≤ p i * w k) (hwq : ∀ k, q k * w j ≤ q j * w k)
    (hxp : x ∈ Sampling.winner p i) (hxq : x ∈ Sampling.winner q j) (k : Fin 4) :
    z k * w l ≤ z l * w k := by
  let v (t : ℝ) (c : Fin 4) := w c + t * x c
  have hclosed : IsClosed {t : ℝ | z k * v t l ≤ z l * v t k} :=
    isClosed_le (by dsimp [v]; fun_prop) (by dsimp [v]; fun_prop)
  have hsubset : Ioi (0 : ℝ) ⊆ {t : ℝ | z k * v t l ≤ z l * v t k} := by
    intro t ht
    apply weak_z_clock_of_forced_row hz htight hforce (fun c =>
      add_pos (hw c) (mul_pos ht (hx c))) ?_ ?_ k
    · refine ⟨p_pos i, add_pos (hw i) (mul_pos ht (hx i)), fun c hc => ?_⟩
      change p c * (w i + t * x i) < p i * (w c + t * x c)
      nlinarith only [add_lt_add_of_le_of_lt (hwp c) (mul_lt_mul_of_pos_left (hxp.2.2 c hc) ht)]
    · refine ⟨q_pos j, add_pos (hw j) (mul_pos ht (hx j)), fun c hc => ?_⟩
      change q c * (w j + t * x j) < q j * (w c + t * x c)
      nlinarith only [add_lt_add_of_le_of_lt (hwq c) (mul_lt_mul_of_pos_left (hxq.2.2 c hc) ht)]
  have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact show (0 : ℝ) ≤ 0 from le_rfl
  have hmem := hclosed.closure_subset_iff.mpr hsubset hzero
  simpa [v] using hmem

/-- Two selected clocks can be held fixed while raising all competitors
enough for any of the three races whose selected winner lies in the pair. -/
private theorem pair_clocks {z : Fin 4 → ℝ} (hz : IsFullSupport z)
    {i j : Fin 4} (hne : i ≠ j) {t : ℝ} (ht : 0 < t) :
    ∃ x : Fin 4 → ℝ, IsFullSupport x ∧
      ∀ u ∈ ({p, q, z} : Set (Fin 4 → ℝ)),
        (u j < u i * t → x ∈ Sampling.winner u i) ∧
        (u i * t < u j → x ∈ Sampling.winner u j) := by
  classical
  let laws : Finset (Fin 4 → ℝ) := {p, q, z}
  have hpos (u : Fin 4 → ℝ) (hu : u ∈ laws) (k : Fin 4) : 0 < u k := by
    rw [show u ∈ laws ↔ u = p ∨ u = q ∨ u = z by simp [laws]] at hu
    rcases hu with rfl | rfl | rfl
    · exact p_pos k
    · exact q_pos k
    · exact hz k
  let need (u : Fin 4 → ℝ) (k : Fin 4) := u k * max 1 t / min (u i) (u j)
  let x (k : Fin 4) := if k = i then 1 else if k = j then t else 1 + ∑ u ∈ laws, need u k
  have hneed (u : Fin 4 → ℝ) (hu : u ∈ laws) (k : Fin 4) : 0 ≤ need u k :=
    (div_pos (mul_pos (hpos u hu k) ((zero_lt_one : (0 : ℝ) < 1).trans_le
      (le_max_left _ _))) (lt_min (hpos u hu i) (hpos u hu j))).le
  have hxpos (k : Fin 4) : 0 < x k := by
    by_cases hi : k = i
    · simp [x, hi]
    by_cases hj : k = j
    · simp [x, hj, hne.symm, ht]
    simp only [x, hi, hj, ite_false]
    linarith [Finset.sum_nonneg (fun u hu => hneed u hu k)]
  have hb (u : Fin 4 → ℝ) (hu : u ∈ laws) {k : Fin 4} (hki : k ≠ i) (hkj : k ≠ j) :
      u k * max 1 t < x k * min (u i) (u j) := by
    apply (div_lt_iff₀ (lt_min (hpos u hu i) (hpos u hu j))).mp
    change need u k < x k
    simp only [x, hki, hkj, ite_false]
    linarith [Finset.single_le_sum (fun v hv => hneed v hv k) hu]
  refine ⟨x, hxpos, fun u hu => ?_⟩
  have hu' : u ∈ laws := by simpa [laws] using hu
  have xi : x i = 1 := by simp [x]
  have xj : x j = t := by simp [x, hne.symm]
  constructor
  · intro h
    refine ⟨hpos u hu' i, hxpos i, fun k hk => ?_⟩
    by_cases hj : k = j
    · simpa [hj, xi, xj] using h
    rw [xi, mul_one, mul_comm (u i) (x k)]
    exact (le_mul_of_one_le_right (hpos u hu' k).le (le_max_left _ _)).trans_lt
      ((hb u hu' hk hj).trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (hxpos k).le))
  · intro h
    refine ⟨hpos u hu' j, hxpos j, fun k hk => ?_⟩
    by_cases hi : k = i
    · simpa [hi, xi, xj] using h
    rw [xj, mul_comm (u j) (x k)]
    exact (mul_le_mul_of_nonneg_left (le_max_right _ _) (hpos u hu' k).le).trans_lt
      ((hb u hu' hi hk).trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (hxpos k).le))

private theorem ordered_pair_clocks {z : Fin 4 → ℝ} (hz : IsFullSupport z)
    {i j : Fin 4} (hij : i < j) {t : ℝ} (hl : p j / p i < t) (hr : t < 1) :
    ∃ x : Fin 4 → ℝ, IsFullSupport x ∧ x ∈ Sampling.winner p i ∧ x ∈ Sampling.winner q j ∧
      (z j / z i < t → x ∈ Sampling.winner z i) ∧ (t < z j / z i → x ∈ Sampling.winner z j) := by
  obtain ⟨x, hx, hw⟩ := pair_clocks hz hij.ne ((div_pos (p_pos j) (p_pos i)).trans hl)
  have hp := (hw p (by simp)).1 (by rw [mul_comm]; exact (div_lt_iff₀ (p_pos i)).mp hl)
  have hq := (hw q (by simp)).2 (by simp [q]; linarith)
  have hz' := hw z (by simp)
  refine ⟨x, hx, hp, hq, fun ht => hz'.1 ?_, fun ht => hz'.2 ?_⟩
  · rw [mul_comm]; exact (div_lt_iff₀ (hz i)).mp ht
  · rw [mul_comm]; exact (lt_div_iff₀ (hz i)).mp ht

/-- Every strictly ordered pair of core labels has a positive-clock witness. -/
theorem has_ordered_row {i j : Fin 4} (hij : i < j) :
    ∃ x : Fin 4 → ℝ, IsFullSupport x ∧ x ∈ Sampling.winner p i ∧ x ∈ Sampling.winner q j := by
  obtain ⟨t, hlo, hhi⟩ :=
    exists_between ((div_lt_one (p_pos i)).mpr (p_strictAnti hij))
  obtain ⟨x, hx, hp, hq, -⟩ := ordered_pair_clocks p_pos hij hlo hhi
  exact ⟨x, hx, hp, hq⟩

private theorem row_nonneg {θ : ℝ} {g : Fin 4 → ℝ} {i j : Fin 4} (hne : i ≠ j) :
    0 ≤ endpointPairPotential θ g (i, j) := by
  simp [endpointPairPotential, hne, endpointRowPotential, le_max_iff]

private theorem row_pos_left {θ : ℝ} {g : Fin 4 → ℝ} {i j : Fin 4} (hne : i ≠ j)
    (h : 0 < θ - g i) : 0 < endpointPairPotential θ g (i, j) := by
  simp only [endpointPairPotential, hne, ite_false, endpointRowPotential]
  exact (h.trans_le (le_max_left _ _)).trans_le (le_max_left _ _)

private theorem row_pos_right {θ : ℝ} {g : Fin 4 → ℝ} {i j : Fin 4} (hne : i ≠ j)
    (h : 0 < 1 - θ - g j) : 0 < endpointPairPotential θ g (i, j) := by
  simp only [endpointPairPotential, hne, ite_false, endpointRowPotential]
  exact (h.trans_le (le_max_left _ _)).trans_le (le_max_right _ _)

private theorem force_left_or_right {θ : ℝ} {g : Fin 4 → ℝ} {i j k : Fin 4}
    (hg : 0 ≤ g k) (h : 0 < endpointPairPotential θ g (i, j))
    (ht : endpointPairPotential θ g (i, j) + g k = endpointAgreementReward θ (i, j) k) :
    k = i ∨ k = j := by
  by_contra! hn
  simp [endpointAgreementReward, hn.1, hn.2] at ht
  linarith

private theorem inside_forces_boundary {z : Fin 4 → ℝ} (hz : IsProbVec z)
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) {g : Fin 4 → ℝ} (hg : ∀ i, g i ∈ Icc 0 1)
    (htight : ClockTight z θ g) {a : Fin 4} (h0a : 0 < a) (ha3 : a < 3)
    (hloss : endpointShift θ (g 0) (g a) (g 3) < 0) :
    let w := fun k => max (p k) (p a)
    (∀ k, z k * w 0 ≤ z 0 * w k) ∧ (∀ k, z k * w 3 ≤ z 3 * w k) := by
  let w (k : Fin 4) := max (p k) (p a)
  have hp0 : w 0 = p 0 := max_eq_left (p_strictAnti h0a).le
  have hp3 : w 3 = p a := max_eq_right (p_strictAnti ha3).le
  have hpa : w a = p a := max_self _
  have hw (k : Fin 4) : 0 < w k := (p_pos k).trans_le (le_max_left _ _)
  obtain ⟨hl, hr⟩ := (endpointShift_neg_iff hθ.1 hθ.2 (hg a).1 (hg a).2).mp hloss
  have hhigh := max_reward_lt_price_of_endpointShift_neg hθ.1 hθ.2 (hg 0).1
    (hg 3).1 (hg a).1 (hg a).2 hloss
  have hforce0 (k : Fin 4) (ht : endpointPairPotential θ g (0, a) + g k =
      endpointAgreementReward θ (0, a) k) : k = 0 := by
    have hpos := row_pos_left h0a.ne (show 0 < θ - g 0 by linarith [(hg a).2])
    rcases force_left_or_right (hg k).1 hpos ht with h | rfl
    · exact h
    simp [endpointAgreementReward, h0a.ne.symm] at ht
    linarith [le_max_right θ (1 - θ)]
  have hforce3 (k : Fin 4) (ht : endpointPairPotential θ g (a, 3) + g k =
      endpointAgreementReward θ (a, 3) k) : k = 3 := by
    have hpos := row_pos_right ha3.ne (show 0 < 1 - θ - g 3 by linarith [(hg a).2])
    rcases force_left_or_right (hg k).1 hpos ht with rfl | h
    · simp [endpointAgreementReward, ha3.ne] at ht
      linarith [le_max_left θ (1 - θ)]
    · exact h
  obtain ⟨x, hx, hxp, hxq⟩ := has_ordered_row h0a
  obtain ⟨y, hy, hyp, hyq⟩ := has_ordered_row ha3
  constructor
  · apply weak_z_clock_of_boundary hz htight hforce0 hw hx ?_ ?_ hxp hxq
    · intro k
      rw [hp0, mul_comm (p k)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (p_pos 0).le
    · intro k
      simp only [q, hpa]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  · apply weak_z_clock_of_boundary hz htight hforce3 hw hy ?_ ?_ hyp hyq
    · intro k
      rw [hpa, mul_comm (p k)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (p_pos a).le
    · intro k
      simp only [q, hp3]
      exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

private theorem diagonal_undercut_price_one {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (hzpos : IsFullSupport z) {θ : ℝ} {g : Fin 4 → ℝ} (hg : ∀ i, g i ∈ Icc 0 1)
    (htight : ClockTight z θ g) {b k : Fin 4} (hbk : b ≠ k)
    (hlo : max (p k / p b) 1 < z k / z b) :
    g b = 1 := by
  obtain ⟨t, htlo, hthi⟩ := exists_between hlo
  have ht₁ : 1 < t := (le_max_right _ _).trans_lt htlo
  obtain ⟨x, hx, hw⟩ := pair_clocks hzpos hbk (zero_lt_one.trans ht₁)
  have hp := (hw p (by simp)).1 (by
    rw [mul_comm]; exact (div_lt_iff₀ (p_pos b)).mp ((le_max_left _ _).trans_lt htlo))
  have hq := (hw q (by simp)).1 (by simp [q]; linarith)
  have hzw := (hw z (by simp)).2 (by rw [mul_comm]; exact (lt_div_iff₀ (hzpos b)).mp hthi)
  have ht := clock_tight_on_winners hz htight hx hp hq hzw
  simp [endpointPairPotential, endpointAgreementReward, hbk.symm] at ht
  linarith [(hg b).2, (hg k).1]

private theorem expensive_pair_impossible {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (hzpos : IsFullSupport z) {θ : ℝ} {g : Fin 4 → ℝ} (htight : ClockTight z θ g)
    {i j : Fin 4} (hij : i < j) (hi : θ < g i) (hj : 1 - θ < g j) : False := by
  have hrange := (div_lt_one (p_pos i)).mpr (p_strictAnti hij)
  obtain ⟨s, hlo, hhi⟩ := exists_between hrange
  have hnonneg := row_nonneg (θ := θ) (g := g) hij.ne
  by_cases hs : z j / z i < s
  · obtain ⟨x, hx, hp, hq, hzw, -⟩ := ordered_pair_clocks hzpos hij hlo hhi
    have ht := clock_tight_on_winners hz htight hx hp hq (hzw hs)
    simp [endpointAgreementReward, hij.ne] at ht
    linarith
  · obtain ⟨t, htlo, hthi⟩ := exists_between hlo
    obtain ⟨x, hx, hp, hq, -, hzw⟩ := ordered_pair_clocks hzpos hij htlo (hthi.trans hhi)
    have ht := clock_tight_on_winners hz htight hx hp hq (hzw (hthi.trans_le (le_of_not_gt hs)))
    simp [endpointAgreementReward, hij.ne.symm] at ht
    linarith

private theorem crossing_scores {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (hzpos : IsFullSupport z) {θ : ℝ} {g : Fin 4 → ℝ} (htight : ClockTight z θ g)
    {i j : Fin 4} (hij : i < j) (hlo : p j / p i < z j / z i) (hhi : z j / z i < 1) :
    θ - g i = endpointPairPotential θ g (i, j) ∧
      1 - θ - g j = endpointPairPotential θ g (i, j) := by
  obtain ⟨s, hslo, hshi⟩ := exists_between hhi
  obtain ⟨t, htlo, hthi⟩ := exists_between hlo
  obtain ⟨x, hx, hp, hq, hzw, -⟩ := ordered_pair_clocks hzpos hij (hlo.trans hslo) hshi
  obtain ⟨y, hy, hyp, hyq, -, hyzw⟩ := ordered_pair_clocks hzpos hij htlo (hthi.trans hhi)
  have hl := clock_tight_on_winners hz htight hx hp hq (hzw hslo)
  have hr := clock_tight_on_winners hz htight hy hyp hyq (hyzw hthi)
  simp [endpointAgreementReward, hij.ne, hij.ne.symm] at hl hr
  exact ⟨by linarith, by linarith⟩

private theorem endpoint_shifts_of_one_loss {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (hzpos : IsFullSupport z) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {g : Fin 4 → ℝ} (hg : ∀ i, g i ∈ Icc 0 1) (htight : ClockTight z θ g)
    {a b : Fin 4} (h0a : 0 < a) (ha3 : a < 3) (h0b : 0 < b) (hb3 : b < 3)
    (hab : a ≠ b) (hloss : endpointShift θ (g 0) (g a) (g 3) < 0) :
    0 ≤ endpointShift θ (g 0) (g a) (g 3) + endpointShift θ (g 0) (g b) (g 3) := by
  let w (k : Fin 4) := max (p k) (p a)
  have hp0 : w 0 = p 0 := max_eq_left (p_strictAnti h0a).le
  have hp3 : w 3 = p a := max_eq_right (p_strictAnti ha3).le
  have hw (k : Fin 4) : 0 < w k := (p_pos k).trans_le (le_max_left _ _)
  obtain ⟨hleft, hright⟩ := inside_forces_boundary hz hθ hg htight h0a ha3 hloss
  have h03 : z 3 * w 0 = z 0 * w 3 := le_antisymm (hleft 3) (hright 0)
  have hhigh := max_reward_lt_price_of_endpointShift_neg hθ.1 hθ.2 (hg 0).1 (hg 3).1
    (hg a).1 (hg a).2 hloss
  have haL : θ < g a := (le_max_left _ _).trans_lt hhigh
  have haR : 1 - θ < g a := (le_max_right _ _).trans_lt hhigh
  have hb : z b * w 0 = z 0 * w b := by
    apply le_antisymm (hleft b)
    by_contra h
    have hlt : z b * w 0 < z 0 * w b := lt_of_not_ge h
    rcases lt_or_gt_of_ne hab with hab' | hba
    · have hwb : w b = p a := max_eq_right (p_strictAnti hab').le
      have hzratio : (1 : ℝ) < z 3 / z b := by
        rw [one_lt_div (hzpos b)]
        exact (mul_lt_mul_iff_left₀ (hw 0)).mp (by rw [h03, hp3, ← hwb]; exact hlt)
      have hdiag : g b = 1 := diagonal_undercut_price_one hz hzpos hg htight hb3.ne (by
        rw [max_eq_right ((div_lt_one (p_pos b)).mpr (p_strictAnti hb3)).le]
        exact hzratio)
      exact expensive_pair_impossible hz hzpos htight hab' haL (by linarith [(hg a).2])
    · have hwb : w b = p b := max_eq_left (p_strictAnti hba).le
      have hzratio : p 0 / p b < z 0 / z b := (div_lt_div_iff₀ (p_pos b) (hzpos b)).mpr (by
        rwa [← hp0, ← hwb, mul_comm (w 0)])
      have hdiag : g b = 1 := diagonal_undercut_price_one hz hzpos hg htight h0b.ne.symm (by
        rw [max_eq_left ((one_lt_div (p_pos b)).mpr (p_strictAnti h0b)).le]
        exact hzratio)
      exact expensive_pair_impossible hz hzpos htight hba (by linarith [(hg a).2]) haR
  let t := z 0 / w 0
  have heq {k : Fin 4} (hk : z k * w 0 = z 0 * w k) : z k = t * w k := by
    rw [show t * w k = (z 0 * w k) / w 0 by dsimp [t]; ring]
    exact (eq_div_iff (hw 0).ne').mpr hk
  have hz0 : z 0 = t * w 0 := heq rfl
  have hz3 : z 3 = t * w 3 := heq h03
  have hzb : z b = t * w b := heq hb
  have mixed {i j : Fin 4} (hi : i < a) (hj : a < j)
      (hzi : z i = t * w i) (hzj : z j = t * w j) :
      θ - g i = endpointPairPotential θ g (i, j) ∧
        1 - θ - g j = endpointPairPotential θ g (i, j) := by
    have eq : z j / z i = p a / p i := by
      apply (div_eq_div_iff (hzpos i).ne' (p_pos i).ne').mpr
      rw [hzi, hzj, show w i = p i from max_eq_left (p_strictAnti hi).le,
        show w j = p a from max_eq_right (p_strictAnti hj).le]
      ring
    apply crossing_scores hz hzpos htight (hi.trans hj)
    · rw [eq]; exact (div_lt_div_iff_of_pos_right (p_pos i)).mpr (p_strictAnti hj)
    · rw [eq]; exact (div_lt_one (p_pos i)).mpr (p_strictAnti hi)
  obtain ⟨hlm, hrm⟩ := mixed h0a ha3 hz0 hz3
  have hm := row_nonneg (θ := θ) (g := g) (h0a.trans ha3).ne
  apply endpointShifts_nonneg_of_crossing (hg 0).1 (hg 3).1 (hg a).1 (hg a).2 hm hlm hrm
  rcases lt_or_gt_of_ne hab with hab' | hba
  · obtain ⟨hx, hy⟩ := mixed h0a hab' hz0 hzb
    exact Or.inr (hy.trans (hx.symm.trans hlm))
  · obtain ⟨hx, hy⟩ := mixed hba ha3 hzb hz3
    exact Or.inl (hx.trans (hy.symm.trans hrm))

/-- At a normalized dual tight under the shared clocks with a full-support
third law, the combined change of the two interior shifts is nonnegative. -/
theorem endpointShifts_nonneg_of_clock_tight {z : Fin 4 → ℝ} (hz : IsProbVec z)
    (hzpos : IsFullSupport z) {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1)
    {g : Fin 4 → ℝ} (hg : ∀ i, g i ∈ Icc 0 1)
    (htight : ∀ᵐ x ∂Sampling.clocks (Fin 4), endpointPairPotential θ g (Sampling.draw p x, Sampling.draw q x) + g (Sampling.draw z x) =
      endpointAgreementReward θ (Sampling.draw p x, Sampling.draw q x) (Sampling.draw z x)) :
    0 ≤ endpointShift θ (g 0) (g 1) (g 3) + endpointShift θ (g 0) (g 2) (g 3) := by
  by_cases h1 : endpointShift θ (g 0) (g 1) (g 3) < 0
  · exact endpoint_shifts_of_one_loss hz hzpos hθ hg htight
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide)
      (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide) (by decide) h1
  by_cases h2 : endpointShift θ (g 0) (g 2) (g 3) < 0
  · rw [add_comm]
    exact endpoint_shifts_of_one_loss hz hzpos hθ hg htight
      (show (0 : Fin 4) < 2 by decide) (show (2 : Fin 4) < 3 by decide)
      (show (0 : Fin 4) < 1 by decide) (show (1 : Fin 4) < 3 by decide) (by decide) h2
  exact add_nonneg (le_of_not_gt h1) (le_of_not_gt h2)

end WhichStep.Basic.OraclePrediction.Examples

end

end

section

/-! ## The qualifying region for the four-atom endpoint example

Every law agreeing with both endpoints at least as often as they agree with
one another lies in a compact region of full-support laws. The endpoint dual
slack is continuous in the law throughout this region.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction.Examples

open Set
open Probability

/-- Third laws that meet the starting agreement level with each endpoint. -/
def region : Set (Fin 4 → ℝ) :=
  {z | IsProbVec z ∧ referenceAgreement p q ≤ referenceAgreement p z ∧
    referenceAgreement p q ≤ referenceAgreement q z}

theorem region_compact : IsCompact region :=
  isCompact_endpoint_agreement_region p_isProbVec q_isProbVec _ _

theorem region_fullSupport {z : Fin 4 → ℝ} (hz : z ∈ region) :
    IsFullSupport z :=
  isFullSupport_of_agreement hz.1 hz.2.1

theorem continuousOn_referenceAgreement_p : ContinuousOn (referenceAgreement p) region :=
  (continuousOn_referenceAgreement p_isProbVec).mono (fun _ hz => hz.1)

theorem continuousOn_referenceAgreement_q : ContinuousOn (referenceAgreement q) region :=
  (continuousOn_referenceAgreement q_isProbVec).mono (fun _ hz => hz.1)

/-- The endpoint dual slack depends continuously on the third law for fixed
pair table, agreement weight and prices. -/
theorem continuousOn_endpointDualSlack (H : Fin 4 → Fin 4 → ℝ) (θ : ℝ) (g : Fin 4 → ℝ) :
    ContinuousOn (fun z => endpointDualSlack H p q z θ g) region := by
  have price : Continuous (fun z : Fin 4 → ℝ => ∑ i, z i * g i) := by fun_prop
  have target : ContinuousOn (fun z => θ * referenceAgreement p z +
      (1 - θ) * referenceAgreement q z) region :=
    (continuousOn_const.mul continuousOn_referenceAgreement_p).add
      (continuousOn_const.mul continuousOn_referenceAgreement_q)
  exact (continuousOn_const.add price.continuousOn).sub target

end WhichStep.Basic.OraclePrediction.Examples

end

end

section

/-! ## A simultaneous shift at the two interior atoms

Two marginal-preserving moves increase the two interior diagonal masses
of the four-atom race table. Their effects on the transportation dual
add, and each move is measured by `endpointShift`.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction.Examples

open Filter Probability Sampling
open scoped Topology

namespace FourAtomPivot

/-- The sum of the two signed moves from `(0,a), (a,3)` to
`(a,a), (0,3)` for the interior labels `a = 1, 2`. -/
def shiftDirection : Fin 4 → Fin 4 → ℝ :=
  ![![0, -1, -1, 2], ![0, 1, 0, -1], ![0, 0, 1, -1], ![0, 0, 0, 0]]

/-- Add the same amount to the two interior diagonals while preserving
the marginals of the shared-clock table. -/
def shiftedTable (ε : ℝ) (i j : Fin 4) : ℝ :=
  raceTable p q i j + ε * shiftDirection i j

/-- The signed shift preserves every row sum. -/
theorem shiftDirection_row (i : Fin 4) : ∑ j, shiftDirection i j = 0 := by
  fin_cases i <;> norm_num [shiftDirection, Fin.sum_univ_succ]

/-- The signed shift preserves every column sum. -/
theorem shiftDirection_col (j : Fin 4) : ∑ i, shiftDirection i j = 0 := by
  fin_cases j <;> norm_num [shiftDirection, Fin.sum_univ_succ]

/-- The signed move has zero row and column sums. The four decremented
cells stay nonnegative as long as the shift does not exceed them. -/
theorem shiftedTable_isCoupling {ε : ℝ} (hε : 0 ≤ ε)
    (h01 : ε ≤ raceTable p q 0 1) (h02 : ε ≤ raceTable p q 0 2)
    (h13 : ε ≤ raceTable p q 1 3) (h23 : ε ≤ raceTable p q 2 3) :
    IsCoupling p q (shiftedTable ε) := by
  have h := raceTable_coupling p q p_isProbVec q_isProbVec
  refine ⟨?_, fun i => ?_, fun j => ?_⟩
  · intro i j
    have hcell := h.nonneg i j
    fin_cases i <;> fin_cases j <;>
      norm_num [shiftedTable, shiftDirection] at hcell ⊢ <;> linarith
  · simp only [shiftedTable, Finset.sum_add_distrib, ← Finset.mul_sum, shiftDirection_row,
      h.row, mul_zero, add_zero]
  · simp only [shiftedTable, Finset.sum_add_distrib, ← Finset.mul_sum, shiftDirection_col,
      h.col, mul_zero, add_zero]

/-- Every sufficiently small positive shift is a coupling of the two endpoints. -/
theorem eventually_shiftedTable_isCoupling :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, IsCoupling p q (shiftedTable ε) := by
  have small {i j : Fin 4} (hij : i ≤ j) : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < raceTable p q i j :=
    (eventually_lt_nhds ((raceTable_pos_iff i j).2 hij)).filter_mono nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)), small (i := 0) (j := 1) (by decide),
    small (i := 0) (j := 2) (by decide), small (i := 1) (j := 3) (by decide),
    small (i := 2) (j := 3) (by decide)] with ε hε h01 h02 h13 h23
  exact shiftedTable_isCoupling (Set.mem_Ioi.mp hε).le h01.le h02.le h13.le h23.le

@[simp] theorem shiftedTable_diagonal_one (ε : ℝ) :
    shiftedTable ε 1 1 = agreementCell p q 1 + ε := by
  norm_num [shiftedTable, shiftDirection, Sampling.raceTable_diag_eq p q p_isProbVec.1 q_isProbVec.1]

@[simp] theorem shiftedTable_diagonal_two (ε : ℝ) :
    shiftedTable ε 2 2 = agreementCell p q 2 + ε := by
  norm_num [shiftedTable, shiftDirection, Sampling.raceTable_diag_eq p q p_isProbVec.1 q_isProbVec.1]

/-- The diagonal gains are one shift at each interior label. -/
theorem shiftedTable_sum_diagonal (ε : ℝ) :
    (∑ i, shiftedTable ε i i) = raceAgreement p q + 2 * ε := by
  simp only [shiftedTable, raceAgreement, Sampling.raceTable_diag_eq p q p_isProbVec.1 q_isProbVec.1,
    Finset.sum_add_distrib, ← Finset.mul_sum]
  norm_num [shiftDirection, Fin.sum_univ_succ]
  ring

private theorem shiftDirection_weighted_sum (f : Fin 4 × Fin 4 → ℝ) :
    (∑ r, shiftDirection r.1 r.2 * f r) =
      f (1, 1) + f (0, 3) - f (0, 1) - f (1, 3) +
        (f (2, 2) + f (0, 3) - f (0, 2) - f (2, 3)) := by
  rw [Fintype.sum_prod_type]
  norm_num [shiftDirection, Fin.sum_univ_succ]
  ring

/-- The derivative of the dual row term is the sum of its two interior shifts. -/
theorem shiftDirection_potential_sum (θ : ℝ) (g : Fin 4 → ℝ) :
    (∑ r, shiftDirection r.1 r.2 * endpointPairPotential θ g r) =
      endpointShift θ (g 0) (g 1) (g 3) + endpointShift θ (g 0) (g 2) (g 3) := by
  rw [shiftDirection_weighted_sum]
  norm_num [endpointShift, endpointPairPotential]

/-- The dual row term changes by the step size times the sum of the two shifts. -/
theorem shiftedTable_potential_sum (ε θ : ℝ) (g : Fin 4 → ℝ) :
    (∑ r, shiftedTable ε r.1 r.2 * endpointPairPotential θ g r) =
      (∑ r, raceTable p q r.1 r.2 * endpointPairPotential θ g r) +
        ε * (endpointShift θ (g 0) (g 1) (g 3) + endpointShift θ (g 0) (g 2) (g 3)) := by
  simp only [shiftedTable, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum,
    shiftDirection_potential_sum]

end FourAtomPivot

end WhichStep.Basic.OraclePrediction.Examples

end

end

section

/-! ## Simultaneous reward guarantees for a finite transport table

A single coupling meets a finite list of reward thresholds if every probability
mixture of the thresholds can be met by some coupling. The separating weights
come from the upper orthant of acceptable reward vectors.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open Set Probability

/-- An attainable compact convex set meets an upper orthant exactly when
every nonnegative normalized linear score can meet the score of its corner. -/
theorem exists_dominating_iff_weighted {I : Type*} [Fintype I]
    {K : Set (I → ℝ)} (hK : IsCompact K) (hconv : Convex ℝ K) (hne : K.Nonempty)
    (target : I → ℝ) :
    (∃ v ∈ K, target ≤ v) ↔
      ∀ w : I → ℝ, IsProbVec w → ∃ v ∈ K, ∑ i, w i * target i ≤ ∑ i, w i * v i := by
  classical
  constructor
  · rintro ⟨v, hv, hle⟩ w hw
    exact ⟨v, hv, Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hw.1 i)⟩
  intro hw
  by_contra hn
  have disj : Disjoint K (Ici target) :=
    Set.disjoint_left.mpr fun v hv ht => hn ⟨v, hv, ht⟩
  obtain ⟨f, a, b, low, gap, high⟩ :=
    geometric_hahn_banach_compact_closed hconv hK (convex_Ici target) isClosed_Ici disj
  let c (i : I) := f (Pi.single i (1 : ℝ))
  have linear (v : I → ℝ) : f v = ∑ i, c i * v i := by
    have expand : v = ∑ i, v i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [expand, map_sum]
    simp [c, mul_comm, smul_eq_mul]
  have nonneg (i : I) : 0 ≤ c i := by
    by_contra! neg
    let s := (f target - b + 1) / (-c i)
    have above := high target (Set.mem_Ici.mpr le_rfl)
    have hs : 0 ≤ s := div_nonneg (by linarith) (by linarith)
    let d := s • (Pi.single i (1 : ℝ) : I → ℝ)
    have hd : target ≤ target + d := by
      intro j
      change target j ≤ target j + s * (Pi.single i (1 : ℝ) : I → ℝ) j
      exact le_add_of_nonneg_right (mul_nonneg hs (by simp [Pi.single_apply]; positivity))
    have shifted := high (target + d) hd
    rw [map_add, show f d = s * c i from by simp [d, c]] at shifted
    have hs' := (div_mul_cancel₀ (f target - b + 1) (by linarith : -c i ≠ 0))
    dsimp [s] at shifted
    linarith
  let total := ∑ i, c i
  have ht : 0 < total := by
    apply lt_of_le_of_ne (Finset.sum_nonneg fun i _ => nonneg i)
    intro zero
    have allzero := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nonneg i)).mp zero.symm
    have z (v : I → ℝ) : f v = 0 := by simp [linear, allzero]
    obtain ⟨v,hv⟩ := hne
    have := high target (Set.mem_Ici.mpr le_rfl)
    have := low v hv
    simp only [z] at *
    linarith
  let w (i : I) := c i / total
  have prob : IsProbVec w := ⟨fun i => div_nonneg (nonneg i) ht.le, by
    simp [w, ← Finset.sum_div, total, ht.ne']⟩
  obtain ⟨v,hv,test⟩ := hw w prob
  have eval (x : I → ℝ) : ∑ i, w i * x i = f x / total := by
    rw [linear, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [w]
    ring
  rw [eval, eval] at test
  have le := (div_le_div_iff_of_pos_right ht).mp test
  linarith [high target (Set.mem_Ici.mpr le_rfl), low v hv]

/-- For finite couplings, agreement on every weighted objective is equivalent
to joint attainment of all the lower bounds by a single table. -/
theorem exists_coupling_joint_rewards_iff {I X Y : Type*} [Fintype I] [Fintype X] [Fintype Y]
    {p : X → ℝ} {q : Y → ℝ} (hp : ∀ x, 0 ≤ p x) (hq : ∀ y, 0 ≤ q y)
    (mass : ∑ x, p x = ∑ y, q y) (reward : I → X → Y → ℝ) (target : I → ℝ) :
    (∃ J, IsCoupling p q J ∧ ∀ i, target i ≤ ∑ x, ∑ y, J x y * reward i x y) ↔
      ∀ w : I → ℝ, IsProbVec w → ∃ J, IsCoupling p q J ∧
        ∑ i, w i * target i ≤ ∑ x, ∑ y, J x y * (∑ i, w i * reward i x y) := by
  classical
  let R (J : X → Y → ℝ) (i : I) := ∑ x, ∑ y, J x y * reward i x y
  let C := {J | IsCoupling p q J}
  have convexC : Convex ℝ C := convex_setOf_isCoupling p q
  have cR : Continuous R := by dsimp [R]; fun_prop
  have linearR (J L : X → Y → ℝ) (a b : ℝ) :
      R (a • J + b • L) = a • R J + b • R L := by
    ext i
    simp only [R, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have convexR : Convex ℝ (R '' C) := by
    rintro _ ⟨J,hJ,rfl⟩ _ ⟨L,hL,rfl⟩ a b ha hb hab
    exact ⟨_, convexC hJ hL ha hb hab, linearR J L a b⟩
  have nonempty : C.Nonempty := exists_coupling hp hq mass
  have mix (w : I → ℝ) (J : X → Y → ℝ) :
      ∑ i, w i * R J i = ∑ x, ∑ y, J x y * (∑ i, w i * reward i x y) := by
    simp only [R, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro i _
    ring
  have criterion := exists_dominating_iff_weighted
    ((isCompact_setOf_isCoupling p q).image cR) convexR (nonempty.image R) target
  simpa only [Set.exists_mem_image, mix, R, C, Set.mem_ofPred_eq, Pi.le_def] using criterion

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Dual certificates for two simultaneous endpoint agreements -/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open Probability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- One extension meets both endpoint agreement thresholds exactly when each
weighted threshold can be met by a coupling of the prescribed marginals. -/
theorem exists_endpoint_extension_iff_weighted {p : V × V → ℝ} {q : V → ℝ}
    (hp : ∀ r, 0 ≤ p r) (hq : ∀ k, 0 ≤ q k) (mass : ∑ r, p r = ∑ k, q k)
    (a b : ℝ) :
    (∃ T, IsCoupling p q T ∧ a ≤ ∑ r, T r r.1 ∧ b ≤ ∑ r, T r r.2) ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∃ T, IsCoupling p q T ∧
        θ * a + (1 - θ) * b ≤ ∑ r, ∑ k, T r k * endpointAgreementReward θ r k := by
  let first (r : V × V) (k : V) : ℝ := if k = r.1 then 1 else 0
  let second (r : V × V) (k : V) : ℝ := if k = r.2 then 1 else 0
  have criterion := exists_coupling_joint_rewards_iff hp hq mass ![first, second] ![a,b]
  have one (T : (V × V) → V → ℝ) (i : Fin 2) :
      (∑ r, ∑ k, T r k * ![first,second] i r k) =
        ![∑ r, T r r.1, ∑ r, T r r.2] i := by
    fin_cases i <;> simp [first, second, mul_ite]
  have combine (θ : ℝ) (r : V × V) (k : V) :
      θ * first r k + (1 - θ) * second r k = endpointAgreementReward θ r k := by
    simp [first, second, endpointAgreementReward, mul_ite]
  constructor
  · rintro ⟨T, hT, ha, hb⟩ θ hθ
    have h : ∀ i : Fin 2, ![a,b] i ≤ ∑ r, ∑ k, T r k * ![first,second] i r k := by
      intro i
      rw [one]
      fin_cases i <;> assumption
    have prob : IsProbVec ![θ, 1 - θ] := by
      refine ⟨?_, by simp [Fin.sum_univ_two]⟩
      intro i
      fin_cases i
      · exact hθ.1
      · exact sub_nonneg.mpr hθ.2
    simpa [Fin.sum_univ_two, combine] using criterion.mp ⟨T, hT, h⟩ ![θ, 1 - θ] prob
  intro tests
  have hs : ∀ w : Fin 2 → ℝ, IsProbVec w → ∃ T, IsCoupling p q T ∧
      ∑ i, w i * ![a,b] i ≤ ∑ r, ∑ k, T r k * (∑ i, w i * ![first,second] i r k) := by
    intro w hw
    have total := hw.2
    rw [Fin.sum_univ_two] at total
    have w1 : w 1 = 1 - w 0 := by linarith
    simpa [Fin.sum_univ_two, w1, combine] using
      tests (w 0) ⟨hw.1 0, by linarith [hw.1 1]⟩
  obtain ⟨T, hT, h⟩ := criterion.mpr hs
  exact ⟨T, hT, by simpa [first, mul_ite] using h 0, by simpa [second, mul_ite] using h 1⟩

/-- Simultaneous endpoint extension is equivalent to testing every mixture
of the two agreement rewards against every normalized vector of label prices. -/
theorem exists_endpoint_extension_iff_prices [Nonempty V] {p : V × V → ℝ} {q : V → ℝ}
    (hp : ∀ r, 0 ≤ p r) (hq : ∀ k, 0 ≤ q k) (mass : ∑ r, p r = ∑ k, q k)
    (a b : ℝ) :
    (∃ T, IsCoupling p q T ∧ a ≤ ∑ r, T r r.1 ∧ b ≤ ∑ r, T r r.2) ↔
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ g : V → ℝ, IsNormalizedEndpointPrice g →
        θ * a + (1 - θ) * b ≤ (∑ r, p r * endpointPairPotential θ g r) + ∑ k, q k * g k := by
  rw [exists_endpoint_extension_iff_weighted hp hq mass]
  exact forall_congr' fun θ => forall_congr' fun hθ =>
    (exists_coupling_reward_ge_iff_column_prices hp hq mass (endpointAgreementReward θ)
      (θ * a + (1 - θ) * b)).trans
        (endpointAgreementColumnPrices_iff_normalized hθ hp hq mass _)

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Applying a function cannot increase total variation -/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open Probability (pushMass totalVariation)
variable {X V : Type*} [Fintype X] [Fintype V] [DecidableEq V]

theorem push_tv_le (f : X → V) (p q : X → ℝ) :
    totalVariation (pushMass f p) (pushMass f q) ≤ totalVariation p q :=
  Probability.totalVariation_pushMass_le f p q

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Uniform perturbations of endpoint agreement tests

A finite family of affine inequalities has finitely many extreme points:
the active constraints determine a vertex uniquely. For a compact family
of third laws, nonnegative directional derivatives at tight dual tests
then give one positive perturbation valid at every dual test and every law.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction

open Set Filter AffineMap
open scoped Topology

/-- The vertices of a finite intersection of closed affine halfspaces are
finite, even when the intersection is unbounded. -/
theorem finite_extremePoints_affine_inequalities {E I : Type*}
    [AddCommGroup E] [Module ℝ E] [Finite I] (f : I → E →ᵃ[ℝ] ℝ) :
    ({x | ∀ i, 0 ≤ f i x}.extremePoints ℝ).Finite := by
  classical
  let active (x : E) : Set I := {i | f i x = 0}
  apply Set.Finite.of_injOn (f := active) (t := univ) (fun _ _ => mem_univ _)
    _ (Set.toFinite _)
  intro x hx y hy same
  have localFeasible : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 ≤ f i (lineMap x y t) := by
    apply eventually_all.mpr
    intro i
    by_cases hi : f i x = 0
    · have hj : f i y = 0 := (Set.ext_iff.mp same i).mp hi
      exact .of_forall fun t => by simp [apply_lineMap, hi, hj]
    · have pos := lt_of_le_of_ne (hx.1 i) (Ne.symm hi)
      have cont : Continuous (fun t : ℝ => (1 - t) * f i x + t * f i y) := by fun_prop
      have start : 0 < (1 - (0 : ℝ)) * f i x + 0 * f i y := by simpa using pos
      filter_upwards [(tendsto_const_nhds (x := (0 : ℝ))).eventually_lt (cont.continuousAt (x := 0)) start] with t ht
      simpa [apply_lineMap, lineMap_apply_ring] using ht.le
  obtain ⟨δ, δpos, small⟩ := Metric.eventually_nhds_iff.mp localFeasible
  let t := δ / 2
  have tp : 0 < t := half_pos δpos
  have ins : ∀ i, 0 ≤ f i (lineMap x y (-t)) :=
    small (by simpa only [Real.dist_eq, sub_zero, abs_neg, abs_of_pos tp] using half_lt_self δpos)
  have mid : x ∈ openSegment ℝ (lineMap x y (-t)) y := by
    rw [openSegment_eq_image_lineMap]
    refine ⟨t / (1+t), ⟨div_pos tp (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
    rw [lineMap_lineMap_left, show 1 - (1 - t / (1 + t)) * (1 - -t) = 0 by
      field_simp; ring, lineMap_apply_zero]
  exact ((mem_extremePoints.mp hx).2 _ ins _ hy.1 mid).2.symm

private theorem affine_nonneg_of_vertices {N : Type*} [Fintype N]
    {K : Set (N → ℝ)} (hc : IsCompact K) (hv : Convex ℝ K)
    (a : (N → ℝ) →ᵃ[ℝ] ℝ) (h : ∀ x ∈ K.extremePoints ℝ, 0 ≤ a x) :
    ∀ x ∈ K, 0 ≤ a x := by
  let S := a ⁻¹' Ici (0 : ℝ)
  have hS : Convex ℝ S := (convex_Ici (0 : ℝ)).affine_preimage a
  have cS : IsClosed S := isClosed_Ici.preimage a.continuous_of_finiteDimensional
  have incl : K ⊆ S := by
    rw [← closure_convexHull_extremePoints hc hv]
    exact closure_minimal (convexHull_min h hS) cS
  exact incl

/-- For a compact polytope of dual tests and a compact family of laws, affine
slacks stay nonnegative under all sufficiently small positive shifts provided
the affine shift is nonnegative at each tight vertex. -/
theorem eventually_uniform_affine_shift {N Z I : Type*} [Fintype N] [Finite I]
    [TopologicalSpace Z] (f : I → (N → ℝ) →ᵃ[ℝ] ℝ)
    (K : Set (N → ℝ)) (hK : K = {x | ∀ i, 0 ≤ f i x}) (kc : IsCompact K)
    (B : Set Z) (bc : IsCompact B) (slack : Z → (N → ℝ) →ᵃ[ℝ] ℝ)
    (shift : (N → ℝ) →ᵃ[ℝ] ℝ)
    (continuous : ∀ x ∈ K.extremePoints ℝ, ContinuousOn (fun z => slack z x) B)
    (feasible : ∀ x ∈ K.extremePoints ℝ, ∀ z ∈ B, 0 ≤ slack z x)
    (tight : ∀ x ∈ K.extremePoints ℝ, ∀ z ∈ B, slack z x = 0 → 0 ≤ shift x) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x ∈ K, ∀ z ∈ B, 0 ≤ slack z x + ε * shift x := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | bne
  · simp
  have vf : (K.extremePoints ℝ).Finite := hK ▸ finite_extremePoints_affine_inequalities f
  have kv : Convex ℝ K := by
    rw [hK, show {x | ∀ i, 0 ≤ f i x} = ⋂ i, (f i) ⁻¹' Ici 0 by ext; simp]
    exact convex_iInter fun i => (convex_Ici (0 : ℝ)).affine_preimage (f i)
  have each (x) (hx : x ∈ K.extremePoints ℝ) :
      ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z ∈ B, 0 ≤ slack z x + ε * shift x := by
    by_cases gain : 0 ≤ shift x
    · filter_upwards [self_mem_nhdsWithin] with ε hε z hz
      exact add_nonneg (feasible x hx z hz) (mul_nonneg (le_of_lt hε) gain)
    obtain ⟨z₀, hz₀, least⟩ := bc.exists_isMinOn bne (continuous x hx)
    have pos : 0 < slack z₀ x := lt_of_le_of_ne (feasible x hx z₀ hz₀)
      (fun h => gain (tight x hx z₀ hz₀ h.symm))
    have cont : Continuous (fun ε : ℝ => slack z₀ x + ε * shift x) := by fun_prop
    have start : 0 < slack z₀ x + (0 : ℝ) * shift x := by simpa
    have ev := (tendsto_const_nhds (x := (0 : ℝ))).eventually_lt (cont.continuousAt (x := 0)) start
    filter_upwards [Filter.Eventually.filter_mono nhdsWithin_le_nhds ev] with ε hε z hz
    have le : slack z₀ x ≤ slack z x := isMinOn_iff.mp least z hz
    linarith only [hε, le]
  filter_upwards [vf.eventually_all.mpr each] with ε hε x hx z hz
  exact affine_nonneg_of_vertices kc kv (slack z + ε • shift)
    (fun v hv => hε v hv z hz) x hx

section DualCells

variable {V : Type*}

/- Coordinate `none` is the first endpoint weight; coordinate `some i`
is the price of label `i`. -/
private abbrev Parameters (V : Type*) := Option V → ℝ

private abbrev Form (V : Type*) := Parameters V →ᵃ[ℝ] ℝ

private def coordinate (i : Option V) : Form V := (LinearMap.proj i).toAffineMap

private def unitForm : Form V := AffineMap.const ℝ _ 1

private def score (r : V × V) (j : Fin 3) : Form V :=
  ![0, coordinate none - coordinate (some r.1),
    unitForm - coordinate none - coordinate (some r.2)] j

private def rowForm [DecidableEq V] (s : V × V → Fin 3) (r : V × V) : Form V :=
  if r.1 = r.2 then unitForm - coordinate (some r.1) else score r (s r)

/- The two copies of `Option V` bound all coordinates, the distinguished
price is zero, and the final inequalities specify a maximizing score. -/
private abbrev Constraints (V : Type*) :=
  Option V ⊕ Option V ⊕ Unit ⊕ ((V × V) × Fin 3)

private def cellForm (a : V) (s : V × V → Fin 3) : Constraints V → Form V
  | .inl i => coordinate i
  | .inr (.inl i) => unitForm - coordinate i
  | .inr (.inr (.inl _)) => -coordinate (some a)
  | .inr (.inr (.inr (r, j))) => score r (s r) - score r j

private def dualCell (a : V) (s : V × V → Fin 3) : Set (Parameters V) :=
  {x | ∀ i, 0 ≤ cellForm a s i x}

private theorem mem_dualCell {a : V} {s : V × V → Fin 3} {x : Parameters V} :
    x ∈ dualCell a s ↔ (∀ i, x i ∈ Icc 0 1) ∧ x (some a) = 0 ∧
      ∀ r j, score r j x ≤ score r (s r) x := by
  constructor
  · intro h
    have lb (i : Option V) : 0 ≤ x i := h (.inl i)
    have ub (i : Option V) : 0 ≤ 1 - x i := h (.inr (.inl i))
    have zero : 0 ≤ -x (some a) := h (.inr (.inr (.inl ())))
    exact ⟨fun i => ⟨lb i, sub_nonneg.mp (ub i)⟩, by linarith [lb (some a)],
      fun r j => sub_nonneg.mp (h (.inr (.inr (.inr (r, j)))))⟩
  · rintro ⟨h, zero, best⟩ (i | i | u | ⟨r,j⟩)
    · exact (h i).1
    · exact sub_nonneg.mpr (h i).2
    · change 0 ≤ -x (some a)
      simp [zero]
    · exact sub_nonneg.mpr (best r j)

private theorem compact_dualCell [Fintype V] (a : V) (s : V × V → Fin 3) : IsCompact (dualCell a s) := by
  have closed : IsClosed (dualCell a s) := by
    unfold dualCell
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i =>
      isClosed_le continuous_const (cellForm a s i).continuous_of_finiteDimensional
  apply isCompact_Icc.of_isClosed_subset (s := Icc (fun _ => 0) (fun _ => 1)) closed
  intro x hx
  exact ⟨fun i => ((mem_dualCell.mp hx).1 i).1, fun i => ((mem_dualCell.mp hx).1 i).2⟩

private theorem rows_on_cell [DecidableEq V] {a : V} {s : V × V → Fin 3} {x : Parameters V}
    (hx : x ∈ dualCell a s) (r : V × V) :
    rowForm s r x = endpointPairPotential (x none) (fun i => x (some i)) r := by
  by_cases h : r.1 = r.2
  · simp only [rowForm, endpointPairPotential, ite_eq_left h]
    rfl
  · simp only [rowForm, endpointPairPotential, ite_eq_right h, endpointRowPotential]
    have h₀ : 0 ≤ score r (s r) x := (mem_dualCell.mp hx).2.2 r 0
    have h₁ : x none - x (some r.1) ≤ score r (s r) x := (mem_dualCell.mp hx).2.2 r 1
    have h₂ : 1 - x none - x (some r.2) ≤ score r (s r) x := (mem_dualCell.mp hx).2.2 r 2
    apply le_antisymm _ (max_le (max_le h₁ h₀) (max_le h₂ h₀))
    generalize s r = t
    fin_cases t
    · exact (le_max_right _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_left _ _)
    · exact (le_max_left _ _).trans (le_max_right _ _)

private theorem sum_forms_apply {A : Type*} (t : Finset A) (f : A → Form V)
    (x : Parameters V) : (∑ i ∈ t, f i) x = ∑ i ∈ t, f i x := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert i t hi ih => simp [hi, ih]

/-- For every sufficiently small positive perturbation, all normalized dual
tests remain feasible over the entire compact family of third laws. It suffices
that the signed row shift has nonnegative objective at each tight test. -/
theorem eventually_endpointDualSlack_add [Fintype V] [DecidableEq V]
    {p q : V → ℝ} (H D : V → V → ℝ) (B : Set (V → ℝ)) (bc : IsCompact B)
    (continuous : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ g, IsNormalizedEndpointPrice g →
      ContinuousOn (fun z => endpointDualSlack H p q z θ g) B)
    (feasible : ∀ z ∈ B, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ g, IsNormalizedEndpointPrice g →
      0 ≤ endpointDualSlack H p q z θ g)
    (tight : ∀ z ∈ B, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ g, IsNormalizedEndpointPrice g →
      endpointDualSlack H p q z θ g = 0 →
      0 ≤ ∑ r : V × V, D r.1 r.2 * endpointPairPotential θ g r) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ z ∈ B, ∀ θ ∈ Icc (0 : ℝ) 1, ∀ g,
      IsNormalizedEndpointPrice g → 0 ≤ endpointDualSlack H p q z θ g +
        ε * (∑ r : V × V, D r.1 r.2 * endpointPairPotential θ g r) := by
  classical
  have each (c : V × (V × V → Fin 3)) : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ∀ x ∈ dualCell c.1 c.2, ∀ z ∈ B,
        0 ≤ endpointDualSlack H p q z (x none) (fun i => x (some i)) +
          ε * (∑ r : V × V, D r.1 r.2 * endpointPairPotential (x none) (fun i => x (some i)) r) := by
    let weighted (M : V → V → ℝ) : Form V := ∑ r : V × V, M r.1 r.2 • rowForm c.2 r
    let slack (z : V → ℝ) : Form V := weighted H + (∑ i, z i • coordinate (some i)) -
      (Sampling.raceAgreement p z • coordinate none +
        Sampling.raceAgreement q z • (unitForm - coordinate none))
    have weight_eq (M : V → V → ℝ) {x} (hx : x ∈ dualCell c.1 c.2) :
        weighted M x = ∑ r : V × V, M r.1 r.2 *
          endpointPairPotential (x none) (fun i => x (some i)) r := by
      simp only [weighted, sum_forms_apply, AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul,
        rows_on_cell hx]
    have slack_eq (z : V → ℝ) {x} (hx : x ∈ dualCell c.1 c.2) :
        slack z x = endpointDualSlack H p q z (x none) (fun i => x (some i)) := by
      simp only [slack, AffineMap.coe_sub, Pi.sub_apply, AffineMap.coe_add, Pi.add_apply,
        weight_eq H hx, endpointDualSlack, Fintype.sum_prod_type, sum_forms_apply,
        AffineMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      change _ + (∑ i, z i * x (some i)) -
        (Sampling.raceAgreement p z * x none + Sampling.raceAgreement q z * (1 - x none)) = _
      ring
    have admissible {x} (hx : x ∈ dualCell c.1 c.2) :
        x none ∈ Icc 0 1 ∧ IsNormalizedEndpointPrice (fun i => x (some i)) := by
      obtain ⟨box, zero, _⟩ := mem_dualCell.mp hx
      exact ⟨box none, fun i => box (some i), c.1, zero⟩
    have ev := eventually_uniform_affine_shift (cellForm c.1 c.2) (dualCell c.1 c.2) rfl
      (compact_dualCell c.1 c.2) B bc slack (weighted D)
      (fun x hx => (continuous _ (admissible hx.1).1 _ (admissible hx.1).2).congr
        (fun z _ => slack_eq z hx.1))
      (fun x hx z hz => (slack_eq z hx.1).symm ▸
        feasible _ hz _ (admissible hx.1).1 _ (admissible hx.1).2)
      (fun x hx z hz he => (weight_eq D hx.1).symm ▸
        tight _ hz _ (admissible hx.1).1 _ (admissible hx.1).2 ((slack_eq z hx.1).symm.trans he))
    filter_upwards [ev] with ε hε x hx z hz
    simpa only [slack_eq z hx, weight_eq D hx] using hε x hx z hz
  filter_upwards [eventually_all.mpr each] with ε all z hz θ hθ g hg
  let x : Parameters V := fun i => i.elim θ g
  have best (r : V × V) : ∃ j : Fin 3, ∀ k, score r k x ≤ score r j x := by
    obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun k => score r k x) Finset.univ_nonempty
    exact ⟨j, fun k => hj k (Finset.mem_univ k)⟩
  choose s hs using best
  obtain ⟨a, ha⟩ := hg.2
  have box (i : Option V) : x i ∈ Icc 0 1 := by
    cases i with
    | none => exact hθ
    | some i => exact hg.1 i
  exact all (a,s) x (mem_dualCell.mpr ⟨box, ha, hs⟩) z hz

end DualCells

end WhichStep.Basic.OraclePrediction

end

end

section

/-! ## Four-atom counterexample to endpoint collision loss

One calibrated sampler increases both interior collision cells of the
reference pair and meets each reference agreement with every qualifying
third law. A uniform transportation perturbation supplies the pair table
and all of its required extensions.
-/

noncomputable section

namespace WhichStep.Basic.OraclePrediction.Examples

open Filter MeasureTheory Set
open scoped Topology
open Probability Sampling

/-- A single positive shift preserves the endpoint marginals and admits
an extension with both reference agreement bounds for every qualifying law. -/
theorem exists_shifted_endpoint_extensions :
    ∃ ε > 0, IsCoupling p q (FourAtomPivot.shiftedTable ε) ∧
      ∀ z ∈ region, ∃ T : (Fin 4 × Fin 4) → Fin 4 → ℝ,
        IsCoupling (fun r => FourAtomPivot.shiftedTable ε r.1 r.2) z T ∧
        referenceAgreement p z ≤ (∑ r, T r r.1) ∧
        referenceAgreement q z ≤ (∑ r, T r r.2) := by
  have dual := eventually_endpointDualSlack_add (raceTable p q) FourAtomPivot.shiftDirection
    region region_compact
    (fun θ _ g _ => continuousOn_endpointDualSlack (raceTable p q) θ g)
    (fun z hz θ _ g hg => endpointBaselineSlack_nonneg p_isProbVec q_isProbVec hz.1 hg.1 θ)
    (by
      intro z hz θ hθ g hg tight
      rw [FourAtomPivot.shiftDirection_potential_sum]
      exact endpointShifts_nonneg_of_clock_tight hz.1 (region_fullSupport hz) hθ hg.1
        ((endpointBaselineSlack_eq_zero_iff_clock_tight p_isProbVec q_isProbVec hz.1 hg.1 θ).mp
          tight))
  have positive : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, εpos, coupled, tests⟩ :=
    (positive.and (FourAtomPivot.eventually_shiftedTable_isCoupling.and dual)).exists
  refine ⟨ε, εpos, coupled, fun z hz => ?_⟩
  have mass := (coupled.isProbVec_uncurry p_isProbVec.sum_eq_one).sum_eq_one.trans
    hz.1.sum_eq_one.symm
  apply (exists_endpoint_extension_iff_prices (fun r => coupled.nonneg r.1 r.2)
    hz.1.nonneg mass _ _).mpr
  intro θ hθ g hg
  have valid := tests z hz θ hθ g hg
  simp only [endpointDualSlack, FourAtomPivot.shiftDirection_potential_sum] at valid
  rw [FourAtomPivot.shiftedTable_potential_sum, Fintype.sum_prod_type]
  simp only [referenceAgreement, raceAgreement] at valid ⊢
  linarith only [valid]

/-- A single calibrated sampler on the four labels improves both interior
collision cells and the total agreement of the two endpoints. For every
probability law in their agreement region, its agreement with each endpoint
is at least the corresponding shared-clock agreement. -/
theorem exists_sampler_improving_endpoint_agreement :
    ∃ μ : Measure ((Fin 4 × Fin 4) × ℝ), IsProbabilityMeasure μ ∧
      ∃ σ : (Fin 4 → ℝ) → ((Fin 4 × Fin 4) × ℝ) → Fin 4,
        IsCalibratedOn {z | IsProbVec z} μ σ ∧
        (∀ z, IsProbVec z → MeasurableFibres (σ z)) ∧
        agreementCell p q 1 < sharedNoiseTable μ (σ p) (σ q) 1 1 ∧
        agreementCell p q 2 < sharedNoiseTable μ (σ p) (σ q) 2 2 ∧
        referenceAgreement p q < (∑ i, sharedNoiseTable μ (σ p) (σ q) i i) ∧
        ∀ z ∈ region,
          referenceAgreement p z ≤ (∑ i, sharedNoiseTable μ (σ p) (σ z) i i) ∧
          referenceAgreement q z ≤ (∑ i, sharedNoiseTable μ (σ q) (σ z) i i) := by
  classical
  obtain ⟨ε, εpos, coupled, extensions⟩ := exists_shifted_endpoint_extensions
  let T (z : Fin 4 → ℝ) : (Fin 4 × Fin 4) → Fin 4 → ℝ :=
    if hz : z ∈ region then Classical.choose (extensions z hz) else fun _ _ => 0
  have tableAt (z : Fin 4 → ℝ) (hz : z ∈ region) :
      IsCoupling (fun r => FourAtomPivot.shiftedTable ε r.1 r.2) z (T z) ∧
      referenceAgreement p z ≤ (∑ r, T z r r.1) ∧
      referenceAgreement q z ≤ (∑ r, T z r r.2) := by
    simpa only [T, dite_eq_left hz] using Classical.choose_spec (extensions z hz)
  have different : p ≠ q := by
    intro eq
    have zeroth := congrFun eq 0
    norm_num [p, q] at zeroth
  let μ := (toMeasure (fun r : Fin 4 × Fin 4 => FourAtomPivot.shiftedTable ε r.1 r.2)
    (coupled.isProbVec_uncurry p_isProbVec.sum_eq_one)).prod uniformRank
  obtain ⟨σ, calibrated, fibres, endpoint, projections⟩ :=
    exists_sampler_of_endpoint_extensions coupled p_isProbVec q_isProbVec different
      region T (fun z hz _ _ _ => (tableAt z hz).1)
  have total : referenceAgreement p q < ∑ i, sharedNoiseTable μ (σ p) (σ q) i i := by
    rw [referenceAgreement, endpoint, FourAtomPivot.shiftedTable_sum_diagonal, raceAgreement_def]
    linarith
  have selfAgreement (z : Fin 4 → ℝ) (hz : IsProbVec z) :
      referenceAgreement z z = ∑ i, sharedNoiseTable μ (σ z) (σ z) i i := by
    simp only [referenceAgreement, agreement_self z hz.sum_eq_one, sharedNoiseTable, and_self]
    exact Finset.sum_congr rfl fun i _ => (calibrated z hz i).symm
  refine ⟨μ, inferInstance, σ, calibrated, fibres, ?_, ?_, total, ?_⟩
  · rw [endpoint, FourAtomPivot.shiftedTable_diagonal_one]
    linarith
  · rw [endpoint, FourAtomPivot.shiftedTable_diagonal_two]
    linarith
  intro z hz
  by_cases zp : z = p
  · subst z
    refine ⟨(selfAgreement p p_isProbVec).le, ?_⟩
    simpa only [referenceAgreement_comm q p, sharedNoiseTable, and_comm] using total.le
  by_cases zq : z = q
  · subst z
    exact ⟨total.le, (selfAgreement q q_isProbVec).le⟩
  obtain ⟨left, right⟩ := projections z hz hz.1 zp zq
  have ⟨boundLeft, boundRight⟩ := (tableAt z hz).2
  constructor
  · calc
      referenceAgreement p z ≤ ∑ r, T z r r.1 := boundLeft
      _ = ∑ i, sharedNoiseTable μ (σ p) (σ z) i i := by
        rw [Fintype.sum_prod_type]
        exact Finset.sum_congr rfl fun i _ => (left i i).symm
  · calc
      referenceAgreement q z ≤ ∑ r, T z r r.2 := boundRight
      _ = ∑ i, sharedNoiseTable μ (σ q) (σ z) i i := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (right i i).symm

end WhichStep.Basic.OraclePrediction.Examples

end

end
