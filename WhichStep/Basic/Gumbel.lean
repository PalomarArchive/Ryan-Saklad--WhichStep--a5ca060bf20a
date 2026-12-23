module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import WhichStep.Basic.Decision
public import WhichStep.Basic.Sequence
public import WhichStep.Basic.Symmetry

/-! # Two laws that read the same Gumbel noise -/

@[expose] public section

section

/-! ## Finite Moulton–Jiang agreement and its total variation bound

For each token, divide its common mass under the two laws by the sum of their pointwise
maxima. This gives a lower bound for its contribution to agreement. Thus the probability of
disagreement is at most `2d/(1+d)` for laws at total variation `d`.
-/

open WhichStep.Basic.Probability (totalVariation totalVariation_eq)
open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel

variable {V : Type*} [Fintype V]

-- The closed-form diagonal mass of the shared Gumbel race.

/-- Each token contributes at least its common mass divided by the
total mass of the pointwise maximum. Zeros are allowed in either model. -/
theorem agreement_cell_lower (p q : V → ℝ) (hp : IsProbVec p) (hq : ∀ v, 0 ≤ q v)
    (i : V) :
    min (p i) (q i) / (∑ j, max (p j) (q j)) ≤ Sampling.agreementCell p q i := by
  obtain ⟨hp, pm⟩ := hp
  classical
  have hS : 0 < ∑ j, max (p j) (q j) :=
    lt_of_lt_of_le (pm ▸ zero_lt_one : 0 < ∑ j, p j)
      (Finset.sum_le_sum fun j _ ↦ le_max_left _ _)
  by_cases h : p i = 0 ∨ q i = 0
  · simp only [Sampling.agreementCell, h, ↓reduceIte]
    rcases h with h | h
    · simp [h, min_eq_left (hq i)]
    · simp [h, min_eq_right (hp i)]
  have hpi : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm fun hi ↦ h (Or.inl hi))
  have hqi : 0 < q i := lt_of_le_of_ne (hq i) (Ne.symm fun hi ↦ h (Or.inr hi))
  let m := min (p i) (q i)
  have hm : 0 < m := lt_min hpi hqi
  let D := ∑ j, max (p j / p i) (q j / q i)
  have hD : 0 < D := by
    apply lt_of_lt_of_le (b := max (p i / p i) (q i / q i))
    · simp [hpi.ne', hqi.ne']
    · exact Finset.single_le_sum (f := fun j ↦ max (p j / p i) (q j / q i)) (fun j _ ↦ (div_nonneg (hp j) hpi.le).trans (le_max_left _ _))
        (Finset.mem_univ i)
  have ub (j : V) : max (p j / p i) (q j / q i) ≤ max (p j) (q j) / m := by
    apply max_le
    · exact (div_le_div_of_nonneg_left (hp j) hm (min_le_left _ _)).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) hm.le)
    · exact (div_le_div_of_nonneg_left (hq j) hm (min_le_right _ _)).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) hm.le)
  have hbound : D ≤ (∑ j, max (p j) (q j)) / m :=
    (Finset.sum_le_sum fun j _ ↦ ub j).trans_eq (Finset.sum_div ..).symm
  simp only [Sampling.agreementCell, h, ↓reduceIte]
  apply (div_le_div_iff₀ hS hD).2
  simpa [one_mul, mul_comm, D, m] using (le_div_iff₀ hm).1 hbound

/-- The disagreement of the finite closed-form agreement is bounded by
2 TV/(1+TV), including masked tokens with zero marginal mass. -/
theorem agreement_tv_bound (p q : V → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    1 - ∑ i, Sampling.agreementCell p q i ≤ 2 * totalVariation p q / (1 + totalVariation p q) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  have htv := totalVariation_eq (pm.trans qm.symm)
  rw [pm] at htv
  have hs : ∑ i, max (p i) (q i) = 1 + totalVariation p q := by
    have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset V)) rfl
      (fun i _ ↦ min_add_max (p i) (q i))
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, pm, qm] at hsum
    linarith
  have bound := Finset.sum_le_sum (s := (Finset.univ : Finset V))
    (fun i _ ↦ agreement_cell_lower p q ⟨hp, pm⟩ hq i)
  rw [← Finset.sum_div, hs] at bound
  have hnon : 0 ≤ totalVariation p q := div_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg _) (by norm_num)
  have hpos : 0 < 1 + totalVariation p q := by linarith
  apply (le_div_iff₀ hpos).2
  have h := (div_le_iff₀ hpos).1 bound
  nlinarith

end WhichStep.Basic.Gumbel

end

section

/-! ## Classes of tokens in a shared Gumbel race

Two probability rows `p`, `q` drive Gumbel-max races on one row of exponential clocks, and a
labelling `c : V → C` sorts tokens into classes. The probability that both races emit a token of
class `γ` is the class agreement `classAgreement c p q γ`.

If `q / p` is constant on `γ` (`RatioConstantOn c p q γ`, stated cross-multiplied), the two races
never emit distinct tokens of `γ` (`raceTable_eq_zero_of_cross`), so the class agreement is the token
agreement on `γ` (`classAgreement_eq_sum_agreementCell`).
-/

namespace WhichStep.Basic.Gumbel

open Finset MeasureTheory
open Sampling (raceTable agreementCell winner raceTable_eq_winner raceTable_diag_eq)

noncomputable section

variable {V C : Type*} [Fintype V] [DecidableEq C]

/-- The class agreement of two Gumbel races on common clocks: the probability that both emit a
token of class `γ`. -/
def classAgreement (c : V → C) (p q : V → ℝ) (γ : C) : ℝ :=
  ∑ a ∈ univ.filter (fun a => c a = γ), ∑ b ∈ univ.filter (fun b => c b = γ), raceTable p q a b

/-- The ratio `q / p` is constant on the class `γ`, stated cross-multiplied so that zero masses
are allowed. -/
def RatioConstantOn (c : V → C) (p q : V → ℝ) (γ : C) : Prop :=
  ∀ a b, c a = γ → c b = γ → q a * p b = q b * p a

/-- **Distinct tokens of a proportionally edited pair never win together.** For nonnegative
rows with `q a * p b = q b * p a` and `a ≠ b`, the race cell `(a, b)` is zero. -/
theorem raceTable_eq_zero_of_cross {p q : V → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {a b : V} (hab : a ≠ b) (cross : q a * p b = q b * p a) : raceTable p q a b = 0 := by
  rw [raceTable_eq_winner p q hp hq]
  have e : winner p a ∩ winner q b = ∅ := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro ⟨_, _, wa⟩ ⟨hqb, _, wb⟩
    have h1 := wa b (Ne.symm hab)
    have h2 := wb a hab
    have h3 : q b * (p a * x b) = p b * (q a * x b) := by linear_combination (-x b) * cross
    nlinarith [mul_lt_mul_of_pos_left h1 hqb, mul_le_mul_of_nonneg_left h2.le (hp b)]
  rw [e]
  simp

/-- **An edit constant on the class keeps the token.** If `q / p` is constant on `γ`, the class
agreement at `γ` is the token agreement `∑ a with c a = γ, agreementCell p q a`. -/
theorem classAgreement_eq_sum_agreementCell {c : V → C} {p q : V → ℝ} (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) {γ : C} (ratio : RatioConstantOn c p q γ) :
    classAgreement c p q γ = ∑ a ∈ univ.filter (fun a => c a = γ), agreementCell p q a := by
  unfold classAgreement
  refine sum_congr rfl fun a ha => ?_
  have ha' := (mem_filter.mp ha).2
  rw [sum_eq_single_of_mem a ha fun b hb hba =>
      raceTable_eq_zero_of_cross hp hq (Ne.symm hba) (ratio a b ha' (mem_filter.mp hb).2),
    raceTable_diag_eq p q hp hq]

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Statement: two parties that go through one list of random pairs

Gumbel-max is not the only method whose guarantee for the worst pair of laws is `2 * d / (1 + d)`.
Another one reads an endless list of random pairs `(a, u)`, each with a uniform token `a` and an
independent uniform number `u` between `0` and `1`. For the law `p` it returns the token of the
first pair with `u < p a`.
-/

namespace WhichStep.Basic.Gumbel

open MeasureTheory
open Probability (IsProbVec isProbVec_uniformVec toMeasure totalVariation uniformVec)
open Sampling (IsCalibrated uniformRank)

universe u

noncomputable section

section List

variable (V : Type u) [Fintype V] [Nonempty V]

/-- The law of a random pair: a uniform token and an independent uniform number. -/
def pairLaw [MeasurableSpace V] : Measure (V × ℝ) :=
  (toMeasure (uniformVec V) isProbVec_uniformVec).prod uniformRank

/-- The law of an endless list of independent random pairs. -/
def pairList [MeasurableSpace V] : Measure (ℕ → V × ℝ) :=
  Measure.infinitePi fun _ => pairLaw V

variable {V}

omit [Fintype V] in
open Classical in
/-- The token `a` of the first pair `(a, u)` in the list with `u < p a`, and any token if there is
no such pair. -/
def firstAccepted (p : V → ℝ) (x : ℕ → V × ℝ) : V :=
  if h : ∃ k, (x k).2 < p (x k).1 then (x (Nat.find h)).1 else Classical.arbitrary V

end List

/-- **A common list of random pairs.** The first accepted token has the law `p`. If two parties go
through the same list, one for the law `p` and one for the law `q`, then they return different
tokens with probability at most `2 * d / (1 + d)`, where `d` is the total variation distance of `p`
and `q`. -/
def CommonListKeepsClose : Prop :=
  ∀ {V : Type u} [Fintype V] [Nonempty V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p q : V → ℝ}, IsProbVec p → IsProbVec q →
    IsCalibrated (pairList V) (firstAccepted p) p ∧
    (pairList V).real {x | firstAccepted p x ≠ firstAccepted q x} ≤
      2 * totalVariation p q / (1 + totalVariation p q)

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Two parties that go through one list of random pairs

This section proves `CommonListKeepsClose`. If the first pair of the list is not accepted, the search
starts again on the rest of the list, which has the same law (`mul_real_eq_of_restart`). So for
the first accepted token only the law of an accepted pair matters. Two parties look at the first
pair that one of them accepts. If both accept it, they return the same token. This has the
probability `∑ a, min (p a) (q a)` divided by `∑ a, max (p a) (q a)`.
-/

namespace WhichStep.Basic.Gumbel

open MeasureTheory Set
open Probability (toMeasure_real_singleton totalVariation totalVariation_eq uniformVec)
open Sampling (MeasurableFibres uniformRank_real_Iio)
open Sequence (measurePreserving_infinitePi_head_tail)

universe u

/-! ### A search that starts again -/

/-- Let `D` be an event about a list of independent entries with the law `μ`. If the first entry is
not in `A`, let `D` happen exactly if it happens for the rest of the list. Then the probability of
`D` times that of `A` is the probability that the first entry is in `A` and `D` happens. -/
theorem mul_real_eq_of_restart {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {A : Set U} (hA : MeasurableSet A) {D : Set (ℕ → U)}
    (hD : MeasurableSet D) (restart : ∀ x : ℕ → U, x 0 ∉ A → (x ∈ D ↔ (fun i => x (i + 1)) ∈ D)) :
    μ.real A * (Measure.infinitePi fun _ : ℕ => μ).real D =
      (Measure.infinitePi fun _ : ℕ => μ).real ({x | x 0 ∈ A} ∩ D) := by
  have cut := measurePreserving_infinitePi_head_tail μ
  have m0 : MeasurableSet {x : ℕ → U | x 0 ∈ A} := measurable_pi_apply 0 hA
  have rest : (Measure.infinitePi fun _ : ℕ => μ).real (D \ {x | x 0 ∈ A}) =
      (1 - μ.real A) * (Measure.infinitePi fun _ : ℕ => μ).real D := by
    have e : D \ {x | x 0 ∈ A} =
        (fun x : ℕ → U => (x 0, fun i => x (i + 1))) ⁻¹' (Aᶜ ×ˢ D) := by
      ext x
      exact ⟨fun h => ⟨h.2, (restart x h.2).mp h.1⟩, fun h => ⟨(restart x h.1).mpr h.2, h.1⟩⟩
    rw [e, cut.measureReal_preimage (hA.compl.prod hD).nullMeasurableSet, measureReal_prod_prod,
      probReal_compl_eq_one_sub hA]
  have split := measureReal_inter_add_sdiff (μ := Measure.infinitePi fun _ : ℕ => μ) (s := D) m0
  rw [rest, inter_comm] at split
  linarith

variable {V : Type u} [Fintype V] [Nonempty V] {p q : V → ℝ}

/-! ### The first accepted pair -/

omit [Fintype V] in
theorem firstAccepted_of_accept {x : ℕ → V × ℝ} (h : (x 0).2 < p (x 0).1) :
    firstAccepted p x = (x 0).1 := by
  classical
  have some_ : ∃ k, (x k).2 < p (x k).1 := ⟨0, h⟩
  rw [firstAccepted, dite_eq_left some_, (Nat.find_eq_zero some_).mpr h]

omit [Fintype V] in
theorem firstAccepted_of_refuse {x : ℕ → V × ℝ} (h : ¬(x 0).2 < p (x 0).1) :
    firstAccepted p x = firstAccepted p fun i => x (i + 1) := by
  classical
  by_cases some_ : ∃ k, (x k).2 < p (x k).1
  · have later : ∃ k, (x (k + 1)).2 < p (x (k + 1)).1 := by
      obtain ⟨k, hk⟩ := some_
      cases k with
      | zero => exact absurd hk h
      | succ k => exact ⟨k, hk⟩
    rw [firstAccepted, firstAccepted, dite_eq_left some_, dite_eq_left later,
      Nat.find_comp_succ some_ later h]
  · have never : ¬∃ k, (x (k + 1)).2 < p (x (k + 1)).1 := fun ⟨k, hk⟩ => some_ ⟨k + 1, hk⟩
    rw [firstAccepted, firstAccepted, dite_eq_right some_, dite_eq_right never]

variable [MeasurableSpace V] [MeasurableSingletonClass V]

omit [Nonempty V] in
private theorem measurableSet_below (f : V → ℝ) : MeasurableSet {y : V × ℝ | y.2 < f y.1} :=
  measurableSet_lt measurable_snd ((measurable_of_finite f).comp measurable_fst)

theorem firstAccepted_measurableFibres (p : V → ℝ) : MeasurableFibres (firstAccepted p) := by
  classical
  intro a
  have accept (k : ℕ) : MeasurableSet {x : ℕ → V × ℝ | (x k).2 < p (x k).1} := by
    have h : MeasurableSet ((fun x : ℕ → V × ℝ => x k) ⁻¹' {y | y.2 < p y.1}) :=
      measurable_pi_apply k (measurableSet_below p)
    exact h
  have e : {x | firstAccepted p x = a} =
      (⋃ k, ((⋂ j, ⋂ _ : j < k, {x : ℕ → V × ℝ | (x j).2 < p (x j).1}ᶜ) ∩
        {x | (x k).2 < p (x k).1}) ∩ {x | (x k).1 = a}) ∪
      ((⋂ k, {x : ℕ → V × ℝ | (x k).2 < p (x k).1}ᶜ) ∩ {_x | Classical.arbitrary V = a}) := by
    ext x
    by_cases h : ∃ k, (x k).2 < p (x k).1
    · have value : firstAccepted p x = (x (Nat.find h)).1 := by rw [firstAccepted, dite_eq_left h]
      constructor
      · intro hx
        refine .inl (mem_iUnion.mpr ⟨Nat.find h, ⟨mem_iInter₂.mpr fun j hj => ?_, ?_⟩, ?_⟩)
        · exact Nat.find_min h hj
        · exact Nat.find_spec h
        · exact value.symm.trans hx
      · rintro (hx | hx)
        · obtain ⟨k, ⟨before, now⟩, token⟩ := mem_iUnion.mp hx
          have first : Nat.find h = k :=
            (Nat.find_eq_iff h).mpr ⟨now, fun j hj => mem_iInter₂.mp before j hj⟩
          exact (value.trans (by rw [first])).trans token
        · exact absurd h (not_exists.mpr (mem_iInter.mp hx.1))
    · have value : firstAccepted p x = Classical.arbitrary V := by
        rw [firstAccepted, dite_eq_right h]
      constructor
      · exact fun hx => .inr ⟨mem_iInter.mpr (not_exists.mp h), value.symm.trans hx⟩
      · rintro (hx | hx)
        · obtain ⟨k, ⟨-, now⟩, -⟩ := mem_iUnion.mp hx
          exact absurd ⟨k, now⟩ h
        · exact value.trans hx.2
  rw [e]
  refine .union (.iUnion fun k => ((MeasurableSet.iInter fun j => .iInter fun _ =>
    (accept j).compl).inter (accept k)).inter ?_) (.inter (.iInter fun k => (accept k).compl)
      (.const _))
  exact (measurable_fst.comp (measurable_pi_apply k)) (measurableSet_singleton a)

/-! ### Two parties -/

instance : IsProbabilityMeasure (pairLaw V) := by
  unfold pairLaw
  infer_instance

/-- A random pair lies below the graph of `f` with probability `∑ a, f a` divided by the number of
tokens. -/
theorem pairLaw_below {f : V → ℝ} (lo : ∀ a, 0 ≤ f a) (hi : ∀ a, f a ≤ 1) :
    (pairLaw V).real {y | y.2 < f y.1} = (∑ a, f a) / Fintype.card V := by
  have e : {y : V × ℝ | y.2 < f y.1} = ⋃ a, {a} ×ˢ Iio (f a) := by
    ext ⟨a, u⟩
    simp
  have apart : Pairwise (Function.onFun Disjoint fun a => ({a} ×ˢ Iio (f a) : Set (V × ℝ))) := by
    intro a b ab
    refine disjoint_left.mpr fun y (h : y ∈ {a} ×ˢ Iio (f a)) (h' : y ∈ {b} ×ˢ Iio (f b)) => ?_
    exact ab ((show y.1 = a from h.1).symm.trans h'.1)
  rw [e, measureReal_iUnion_fintype apart fun a =>
    (measurableSet_singleton a).prod measurableSet_Iio, Finset.sum_div]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [pairLaw, measureReal_prod_prod, toMeasure_real_singleton, uniformRank_real_Iio (lo a) (hi a)]
  simp only [uniformVec]
  ring

theorem commonListKeepsClose : CommonListKeepsClose.{u} := by
  intro V _ _ _ _ p q hp hq
  have card : 0 < (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
  have p1 (a) : p a ≤ 1 := hp.le_one a
  have q1 (a) : q a ≤ 1 := hq.le_one a
  constructor
  · intro a
    have step := mul_real_eq_of_restart (μ := pairLaw V) (measurableSet_below p)
      (firstAccepted_measurableFibres p a) fun x hx => by
        exact Iff.of_eq (congrArg (· = a) (firstAccepted_of_refuse hx))
    have e : {x : ℕ → V × ℝ | x 0 ∈ {y : V × ℝ | y.2 < p y.1}} ∩ {x | firstAccepted p x = a} =
        (fun x => x 0) ⁻¹' ({a} ×ˢ Iio (p a)) := by
      ext x
      constructor
      · rintro ⟨h, h'⟩
        have token : (x 0).1 = a := (firstAccepted_of_accept h).symm.trans h'
        have low : (x 0).2 < p (x 0).1 := h
        rw [token] at low
        exact ⟨token, low⟩
      · rintro ⟨token, h⟩
        have h' : (x 0).2 < p (x 0).1 := by
          rw [show (x 0).1 = a from token]
          exact h
        exact ⟨h', (firstAccepted_of_accept h').trans token⟩
    have head := measurePreserving_eval_infinitePi (fun _ : ℕ => pairLaw V) 0
    have m : MeasurableSet ({a} ×ˢ Iio (p a) : Set (V × ℝ)) :=
      (measurableSet_singleton a).prod measurableSet_Iio
    rw [e, head.measureReal_preimage m.nullMeasurableSet, pairLaw_below hp.1 p1, hp.2, pairLaw,
      measureReal_prod_prod, toMeasure_real_singleton, uniformRank_real_Iio (hp.1 a) (p1 a)]
      at step
    simp only [uniformVec] at step
    exact mul_left_cancel₀ (one_div_pos.mpr card).ne' step
  · have both (y : V × ℝ) :
        (y.2 < p y.1 ∨ y.2 < q y.1) ↔ y.2 < (fun a => max (p a) (q a)) y.1 := lt_max_iff.symm
    have differ : MeasurableSet {x | firstAccepted p x ≠ firstAccepted q x} :=
      ((firstAccepted_measurableFibres p).measurableSet_eq
        (firstAccepted_measurableFibres q)).compl
    have step := mul_real_eq_of_restart (μ := pairLaw V)
      (measurableSet_below fun a => max (p a) (q a)) differ fun x hx => by
        obtain ⟨hp', hq'⟩ := not_or.mp (mt (both (x 0)).mp hx)
        exact Iff.of_eq (congrArg₂ (· ≠ ·) (firstAccepted_of_refuse hp')
          (firstAccepted_of_refuse hq'))
    have sub : {x : ℕ → V × ℝ | x 0 ∈ {y : V × ℝ | y.2 < (fun a => max (p a) (q a)) y.1}} ∩
        {x | firstAccepted p x ≠ firstAccepted q x} ⊆ (fun x => x 0) ⁻¹'
          ({y | y.2 < (fun a => max (p a) (q a)) y.1} \
            {y | y.2 < (fun a => min (p a) (q a)) y.1}) := by
      rintro x ⟨h, h'⟩
      refine ⟨h, fun low => h' ?_⟩
      have low' : (x 0).2 < min (p (x 0).1) (q (x 0).1) := low
      obtain ⟨hp', hq'⟩ := lt_min_iff.mp low'
      exact (firstAccepted_of_accept hp').trans (firstAccepted_of_accept hq').symm
    have head := measurePreserving_eval_infinitePi (fun _ : ℕ => pairLaw V) 0
    have m := (measurableSet_below fun a => max (p a) (q a)).diff
      (measurableSet_below fun a => min (p a) (q a))
    have le := measureReal_mono (μ := Measure.infinitePi fun _ : ℕ => pairLaw V) sub
    have inner : {y : V × ℝ | y.2 < (fun a => min (p a) (q a)) y.1} ⊆
        {y | y.2 < (fun a => max (p a) (q a)) y.1} :=
      fun y (hy : y.2 < min (p y.1) (q y.1)) => hy.trans_le min_le_max
    rw [← step, head.measureReal_preimage m.nullMeasurableSet, measureReal_sdiff inner
      (measurableSet_below fun a => min (p a) (q a)),
      pairLaw_below (fun a => le_max_of_le_left (hp.1 a)) (fun a => max_le (p1 a) (q1 a)),
      pairLaw_below (fun a => le_min (hp.1 a) (hq.1 a)) (fun a => min_le_of_left_le (p1 a))] at le
    have small : ∑ a, min (p a) (q a) = 1 - totalVariation p q := by
      rw [totalVariation_eq (hp.2.trans hq.2.symm), hp.2]
      ring
    have large : ∑ a, max (p a) (q a) = 1 + totalVariation p q := by
      have total : ∑ a, max (p a) (q a) + ∑ a, min (p a) (q a) = 2 := by
        rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun a _ => max_add_min (p a) (q a),
          Finset.sum_add_distrib, hp.2, hq.2]
        norm_num
      linarith
    have d0 : 0 ≤ totalVariation p q :=
      div_nonneg (Finset.sum_nonneg fun a _ => abs_nonneg _) zero_le_two
    rw [small, large, ← sub_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right card] at le
    rw [le_div_iff₀ (by linarith)]
    change (Measure.infinitePi fun _ : ℕ => pairLaw V).real _ * _ ≤ _
    linarith

end WhichStep.Basic.Gumbel

end

section

/-! ## Statement: keep the token or redraw it

A run draws a token from the law `p` with Gumbel-max, and a replay reads the same noise and draws
from the law `q`. `KeepOrRedrawIsGumbel` gives a recipe for the pair of tokens that does not
mention clocks. Draw a number `t`, the threshold, independently of the token of the run. The tokens
`c` with `q c > 0` and `p c ≤ t * q c` gain. The replay keeps the token of the run if this token
gains. Otherwise it draws a new token from `q`, restricted to the tokens that gain.
-/

namespace WhichStep.Basic.Gumbel

open MeasureTheory Set
open Probability (IsProbVec restrictLaw toMeasure)
open Sampling (IsCalibratedOn MeasurableFibres raceTable)

universe u v

noncomputable section

section Recipe

variable {V : Type u} [Fintype V]

open Classical in
/-- The tokens that gain at the threshold `t` when the law `p` is replaced by `q`. -/
def gainers (p q : V → ℝ) (t : ℝ) : Finset V := {c | 0 < q c ∧ p c ≤ t * q c}

/-- The law of the threshold. It is larger than `t ≥ 0` with probability
`1 / ∑ c, max (p c) (t * q c)`. -/
def IsThresholdLaw (p q : V → ℝ) (ν : Measure ℝ) : Prop :=
  ∀ t, 0 ≤ t → ν.real (Ioi t) = 1 / ∑ c, max (p c) (t * q c)

/-- Keep the token `a` if it gains at the threshold `t`. Otherwise draw a token from `q`, restricted
to the tokens that gain, with the sampler `S` and the noise `x`. -/
def keepOrRedraw [DecidableEq V] {U : Type v} (S : (V → ℝ) → U → V) (p q : V → ℝ) (a : V) (t : ℝ)
    (x : U) : V :=
  if a ∈ gainers p q t then a else S (restrictLaw q (gainers p q t)) x

end Recipe

/-- **Keep or redraw.** Let `p` and `q` be laws on a finite set of tokens. There is a threshold with
the law `IsThresholdLaw`. Draw a token `a` from `p`, a threshold `t` and fresh noise for any exact
sampler, all independent. Then `a` and the token of `keepOrRedraw` have the joint law of the two
answers that Gumbel-max gives to `p` and to `q` on one noise. -/
def KeepOrRedrawIsGumbel : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] [MeasurableSpace V] [MeasurableSingletonClass V]
    {p q : V → ℝ} (hp : IsProbVec p), IsProbVec q →
    (∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ IsThresholdLaw p q ν) ∧
    ∀ {ν : Measure ℝ} [IsProbabilityMeasure ν], IsThresholdLaw p q ν →
    ∀ {U : Type v} [MeasurableSpace U] {κ : Measure U} [IsProbabilityMeasure κ]
      {S : (V → ℝ) → U → V}, (∀ r, MeasurableFibres (S r)) →
      IsCalibratedOn {r | IsProbVec r} κ S → ∀ a b,
      ((toMeasure p hp).prod (ν.prod κ)).real
        {x | x.1 = a ∧ keepOrRedraw S p q x.1 x.2.1 x.2.2 = b} = raceTable p q a b

end

end WhichStep.Basic.Gumbel

end

section

/-! The analytic change of variables reducing an off-diagonal Gumbel cell to a
slope integral. Clock units are
`x = pᵢ a`, `y = qⱼ b`; the slope is `t = b/a`.
-/

namespace WhichStep.Basic.Gumbel.OffDiagonal

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal BigOperators
noncomputable section

variable {V : Type*} [Fintype V]

def rawMass (p q : V → ℝ) (i j : V) : ℝ≥0∞ :=
  ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ),
    if p j*(x/p i) < y ∧ q i*(y/q j) < x then
      ENNReal.ofReal (exp (-(∑ k, max (p k*(x/p i)) (q k*(y/q j))))) else 0

def slopeMass (p q : V → ℝ) (i j : V) : ℝ≥0∞ :=
  ∫⁻ t in Ioi (0:ℝ), if p j < q j*t ∧ q i*t < p i then
    ENNReal.ofReal (1 / (∑ k, max (p k) (q k*t))^2) else 0

/-- Positive dilation on the positive half-line: `∫_{x>0} f x = c ∫_{t>0} f (c t)` for
`c > 0`; no regularity is necessary because the dilation is a measurable equivalence. -/
theorem dilate {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ≥0∞) :
    (∫⁻ x in Ioi (0:ℝ), f x) = ENNReal.ofReal c * ∫⁻ t in Ioi (0:ℝ), f (c*t) := by
  have hm := Real.smul_map_volume_mul_left hc.ne'
  rw [abs_of_pos hc] at hm
  calc
    _ = ∫⁻ x in Ioi (0:ℝ), f x ∂(ENNReal.ofReal c • Measure.map (c * ·) volume) := by rw [hm]
    _ = _ := by
      rw [Measure.restrict_smul, lintegral_smul_measure, (measurableEmbedding_mulLeft₀ hc.ne').restrict_map,
        (measurableEmbedding_mulLeft₀ hc.ne').lintegral_map]
      rw [show (fun x => c*x) ⁻¹' Ioi 0 = Ioi 0 by ext x; exact mul_pos_iff_of_pos_left hc]
      rfl

/-- The radial integral after sending `b` to `a*t`. -/
private theorem radial {C : ℝ} (hC : 0 < C) :
    (∫⁻ a in Ioi (0:ℝ), ENNReal.ofReal a * ENNReal.ofReal (exp (-(C*a)))) =
      ENNReal.ofReal (1/C^2) := by
  rw [← lintegral_indicator measurableSet_Ioi]
  calc
    _ = ∫⁻ a, ENNReal.ofReal (1/C^2) * gammaPDF 2 C a := by
      apply lintegral_congr
      intro a
      by_cases ha : 0 ≤ a
      · rw [gammaPDF_of_nonneg ha]
        have hg : Real.Gamma 2 = 1 := by simp
        norm_num [hg, Real.rpow_two]
        rcases ha.eq_or_lt with h | h
        · subst a
          simp
        · rw [indicator_of_mem (show a ∈ Ioi 0 from h), ← ENNReal.ofReal_mul h.le, ← ENNReal.ofReal_mul (by positivity)]
          apply congrArg ENNReal.ofReal
          field_simp
      · simp [gammaPDF_of_neg (lt_of_not_ge ha), indicator_of_notMem (show a ∉ Ioi 0 by exact not_lt.mpr (le_of_lt (lt_of_not_ge ha)))]
    _ = _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_gammaPDF_eq_one (by norm_num) hC, mul_one]

private def radialKernel (p q : V → ℝ) (i j : V) (a t : ℝ) :=
  if p j < q j*t ∧ q i*t < p i then
    ENNReal.ofReal a * ENNReal.ofReal (exp (-((∑ k, max (p k) (q k*t))*a))) else 0

private theorem kernel_measurable (p q : V → ℝ) (i j : V) :
    Measurable (Function.uncurry (radialKernel p q i j)) := by
  unfold Function.uncurry radialKernel
  apply Measurable.ite
  · change MeasurableSet
      ({z : ℝ × ℝ | p j < q j * z.2} ∩ {z : ℝ × ℝ | q i * z.2 < p i})
    apply MeasurableSet.inter <;> exact measurableSet_lt (by fun_prop) (by fun_prop)
  · fun_prop
  · fun_prop

/-- Positive half-line dilations transform the two clock coordinates to the
first race time and the slope `t = (y/qⱼ)/(x/pᵢ)`. -/
private theorem raw_to_radial (p q : V → ℝ) (i j : V) (hi : 0 < p i) (hj : 0 < q j) :
    rawMass p q i j = ENNReal.ofReal (p i*q j) *
      ∫⁻ a in Ioi (0:ℝ), ∫⁻ t in Ioi (0:ℝ), radialKernel p q i j a t := by
  unfold rawMass
  rw [dilate hi, ENNReal.ofReal_mul hi.le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro a ha
  dsimp only
  have hap : 0 < a := ha
  rw [dilate (mul_pos hj hap), ENNReal.ofReal_mul hj.le, mul_assoc]
  congr 1
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_congr
  intro t
  have hx : p i*a/p i = a := by field_simp
  have hy : q j*a*t/q j = a*t := by field_simp
  have hg₁ : p j*a < q j*a*t ↔ p j < q j*t := by
    rw [mul_right_comm (q j) a t, mul_lt_mul_iff_left₀ hap]
  have hg₂ : q i*(a*t) < p i*a ↔ q i*t < p i := by
    rw [mul_comm a t, ← mul_assoc, mul_lt_mul_iff_left₀ hap]
  have hsum : (∑ k, max (p k * a) (q k*(a*t))) = (∑ k, max (p k) (q k*t))*a := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro k _
    rw [max_mul_of_nonneg _ _ hap.le]
    ring_nf
  simp only [hx, hy, hg₁, hg₂, hsum, radialKernel]
  split_ifs <;> simp

/-- Exact one-dimensional positive-slope reduction of the off-diagonal
joint-clock integral, valid for arbitrary nonnegative weights, including
zero weights on competitors. -/
theorem rawMass_eq_slopeMass (p q : V → ℝ) (i j : V)
    (hp : ∀ k, 0 ≤ p k) (hi : 0 < p i) (hj : 0 < q j) :
    rawMass p q i j = ENNReal.ofReal (p i*q j) * slopeMass p q i j := by
  rw [raw_to_radial p q i j hi hj, lintegral_lintegral_swap (kernel_measurable p q i j).aemeasurable]
  congr 1
  unfold slopeMass
  apply lintegral_congr
  intro t
  unfold radialKernel
  by_cases ht : p j < q j*t ∧ q i*t < p i
  · simp only [ht]
    apply radial
    exact hi.trans_le ((le_max_left _ _).trans (Finset.single_le_sum
      (f := fun k => max (p k) (q k*t)) (fun k _ => (hp k).trans (le_max_left _ _)) (Finset.mem_univ i)))
  · simp [ht]

end

end WhichStep.Basic.Gumbel.OffDiagonal

end

section

/-! ## Conditioning on the two selected clocks of an off-diagonal Gumbel cell -/

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal
noncomputable section

namespace WhichStep.Basic.Gumbel.OffDiagonal

private theorem lintegral_clock (f : ℝ → ℝ≥0∞) :
    ∫⁻ x, f x ∂expMeasure 1 = ∫⁻ x in Ioi 0, ENNReal.ofReal (exp (-x)) * f x := by
  change (∫⁻ x, f x ∂volume.withDensity (exponentialPDF 1)) = _
  have hm : Measurable (exponentialPDF 1) := ENNReal.measurable_ofReal.comp (measurable_exponentialPDFReal 1)
  rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Filter.Eventually.of_forall fun x ↦ ENNReal.ofReal_lt_top) f, restrict_Ioi_eq_restrict_Ici,
    ← lintegral_indicator measurableSet_Ici]
  apply lintegral_congr
  intro x
  by_cases hx : 0 ≤ x
  · simp [Set.indicator, hx, exponentialPDF_of_nonneg hx]
  · simp [Set.indicator, hx, exponentialPDF_of_neg (lt_of_not_ge hx)]

variable {n : ℕ}

private def threshold (p q : Fin (n+2) → ℝ) (i j k : Fin (n+2)) (x y : ℝ) :=
  max (p k*(x/p i)) (q k*(y/q j))

private def gate (p q : Fin (n+2) → ℝ) (i j : Fin (n+2)) (x y : ℝ) : Prop :=
  p j*(x/p i) < y ∧ q i*(y/q j) < x

private def region (p q : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1)) :
    Set (ℝ × ℝ × (Fin n → ℝ)) :=
  {z | 0 < z.1 ∧ 0 < z.2.1 ∧ gate p q i (i.succAbove j) z.1 z.2.1 ∧
    ∀ k, threshold p q i (i.succAbove j) (i.succAbove (j.succAbove k)) z.1 z.2.1 < z.2.2 k}

private theorem region_measurable (p q : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurableSet (region p q i j) := by
  unfold region gate threshold
  simp only [Set.ofPred_and, Set.ofPred_forall]
  repeat' apply MeasurableSet.inter
  all_goals first | exact MeasurableSet.iInter fun k ↦ measurableSet_lt (by fun_prop) (by fun_prop) | apply measurableSet_lt <;> fun_prop

private def splitClocks (i : Fin (n+2)) (j : Fin (n+1)) (z : Fin (n+2) → ℝ) :
    ℝ × ℝ × (Fin n → ℝ) := (z i, z (i.succAbove j), fun k ↦ z (i.succAbove (j.succAbove k)))

private theorem split_preserving (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (splitClocks i j) (Measure.pi (fun _ ↦ expMeasure 1))
      ((expMeasure 1).prod ((expMeasure 1).prod (Measure.pi (fun _ ↦ expMeasure 1)))) :=
  ((MeasurePreserving.id (expMeasure 1)).prod (measurePreserving_piFinSuccAbove (fun _ ↦ expMeasure 1) j)).comp
    (measurePreserving_piFinSuccAbove (fun _ ↦ expMeasure 1) i)

private theorem winner_time {V : Type*} (p : V → ℝ) (i : V) (z : V → ℝ) (hp : 0 < p i) :
    z ∈ Sampling.winner p i ↔ 0 < z i ∧ ∀ k, k ≠ i → p k*(z i/p i) < z k := by
  simp only [Sampling.winner, mem_ofPred_eq, hp, true_and, ← mul_div_assoc, div_lt_iff₀ hp]
  simp only [mul_comm (p i)]

private theorem event_preimage (p q : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1))
    (hp : 0 < p i) (hq : 0 < q (i.succAbove j)) :
    Sampling.winner p i ∩ Sampling.winner q (i.succAbove j) = splitClocks i j ⁻¹' region p q i j := by
  ext z
  simp only [mem_inter_iff, winner_time p i z hp, winner_time q _ z hq, mem_preimage,
    region, gate, threshold, splitClocks, mem_ofPred_eq, max_lt_iff]
  constructor
  · rintro ⟨⟨hi, hP⟩, hj, hQ⟩
    refine ⟨hi, hj, ⟨hP _ (Fin.succAbove_ne i j), hQ _ (Ne.symm (Fin.succAbove_ne i j))⟩, ?_⟩
    intro k
    exact ⟨hP _ (Fin.succAbove_ne i (j.succAbove k)),
      hQ _ (fun he ↦ Fin.succAbove_ne j k (Fin.succAbove_right_inj.mp he))⟩
  · rintro ⟨hi,hj,⟨hpj,hqi⟩,h⟩
    refine ⟨⟨hi, ?_⟩, hj, ?_⟩
    · intro k hk
      obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hk
      by_cases hs : s = j
      · simpa [hs] using hpj
      · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hs
        exact (h l).1
    · intro k hk
      by_cases he : k = i
      · simpa [he] using hqi
      · obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq he
        obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq (fun hs ↦ hk (congrArg i.succAbove hs))
        exact (h l).2

private theorem independent_tails (t : Fin n → ℝ) (ht : ∀ k, 0 ≤ t k) :
    Measure.pi (fun _ : Fin n ↦ expMeasure 1) (univ.pi fun k ↦ Ioi (t k)) =
      ENNReal.ofReal (exp (-(∑ k, t k))) := by
  have tail (r : ℝ) (hr : 0 ≤ r) : expMeasure 1 (Ioi r) = ENNReal.ofReal (exp (-r)) := by
    rw [← ofReal_measureReal, ← compl_Iic, probReal_compl_eq_one_sub measurableSet_Iic,
      ← cdf_eq_real, cdf_expMeasure_eq one_pos, ite_eq_left hr]
    simp
  rw [Measure.pi_pi]
  simp_rw [tail _ (ht _)]
  rw [← ENNReal.ofReal_prod_of_nonneg (by intros; positivity), ← Real.exp_sum, Finset.sum_neg_distrib]

private theorem section_tails (p q : Fin (n+2) → ℝ) (i : Fin (n+2)) (j : Fin (n+1))
    (hp : ∀ k, 0 ≤ p k) (_hq : ∀ k, 0 ≤ q k) (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
    let J := i.succAbove j
    let E := region p q i j
    Measure.pi (fun _ : Fin n ↦ expMeasure 1) {z | (x,y,z) ∈ E} =
      if p J*(x/p i)<y ∧ q i*(y/q J)<x then
        ENNReal.ofReal (exp (-(∑ k, threshold p q i J (i.succAbove (j.succAbove k)) x y))) else 0 := by
  dsimp only
  by_cases hg : gate p q i (i.succAbove j) x y
  · have he : {z | (x,y,z) ∈ region p q i j} = univ.pi
        (fun k ↦ Ioi (threshold p q i (i.succAbove j) (i.succAbove (j.succAbove k)) x y)) := by
      ext z; simp [region,hx,hy,hg]
    rw [he, independent_tails]
    · simp [gate] at hg
      simp [hg]
    · intro k
      exact (mul_nonneg (hp _) (div_nonneg hx.le (hp i))).trans (le_max_left _ _)
  · have he : {z | (x,y,z) ∈ region p q i j} = ∅ := by ext z; simp [region,hg,hx,hy]
    rw [he]
    dsimp only [gate] at hg
    simp only [hg, ↓reduceIte, measure_empty]

/-- For arbitrary distinct selected tokens in a common exponential race, conditioning
on their original clock values gives a two-dimensional integral over them.
Each remaining clock contributes its survival probability at the larger threshold.
Zero weights are allowed, including either cross-weight at the two selected tokens. -/
theorem off_diagonal_event_mass (p q : Fin (n+2) → ℝ) (i j : Fin (n+2)) (hij : i ≠ j)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (hpi : 0 < p i) (hqj : 0 < q j) :
    Measure.pi (fun _ : Fin (n+2) ↦ expMeasure 1) (Sampling.winner p i ∩ Sampling.winner q j) =
      ∫⁻ x in Ioi (0:ℝ), ∫⁻ y in Ioi (0:ℝ),
        if p j*(x/p i) < y ∧ q i*(y/q j) < x then
          ENNReal.ofReal (exp (-(∑ k, max (p k*(x/p i)) (q k*(y/q j))))) else 0 := by
  obtain ⟨s,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let j := i.succAbove s
  have hm := region_measurable p q i s
  rw [event_preimage p q i s hpi hqj, (split_preserving i s).measure_preimage hm.nullMeasurableSet,
    Measure.prod_apply hm, lintegral_clock]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro x hx
  dsimp only
  rw [Measure.prod_apply (μ := expMeasure 1) (ν := Measure.pi (fun _ : Fin n ↦ expMeasure 1)) (measurable_prodMk_left (x := x) hm), lintegral_clock, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply setLIntegral_congr_fun measurableSet_Ioi
  intro y hy
  change ENNReal.ofReal (exp (-x)) * (ENNReal.ofReal (exp (-y)) *
    (Measure.pi (fun _ : Fin n ↦ expMeasure 1)) {z | (x,y,z) ∈ region p q i s}) = _
  rw [section_tails p q i s hp hq x y hx hy]
  by_cases hg : p j*(x/p i) < y ∧ q i*(y/q j) < x
  · change p (i.succAbove s)*(x/p i) < y ∧ q i*(y/q (i.succAbove s)) < x at hg
    simp only [hg, and_self, ↓reduceIte, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    apply congrArg ENNReal.ofReal
    apply congrArg Real.exp
    let f := fun k ↦ max (p k*(x/p i)) (q k*(y/q j))
    have hi : f i = x := by
      dsimp only [f]
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ hpi.ne', max_eq_left hg.2.le]
    have hj : f j = y := by
      dsimp only [f]
      rw [show q j * (y/q j) = y by field_simp [show q j ≠ 0 from hqj.ne'], max_eq_right hg.1.le]
    change -x + (-y + -(∑ k, f (i.succAbove (s.succAbove k)))) = -(∑ k, f k)
    rw [i.sum_univ_succAbove f, s.sum_univ_succAbove, hi, hj]
    ring
  · change ¬(p (i.succAbove s)*(x/p i) < y ∧ q i*(y/q (i.succAbove s)) < x) at hg
    simp [hg]

end WhichStep.Basic.Gumbel.OffDiagonal

end

end

section

/-! The slope integral for off-diagonal Gumbel coupling cells, including a masked target token
and the finite limiting value of the primitive at an infinite likelihood ratio.
-/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel.OffDiagonal

open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section

variable {V : Type*} [Fintype V]

def envelope (p q : V → ℝ) (t : ℝ) := ∑ k, max (p k) (q k * t)

def density (p q : V → ℝ) (t : ℝ) := 1 / (envelope p q t)^2

/-- Extended ratio of a token on the union of the two supports. -/
def ratio (a b : ℝ) : ℝ≥0∞ := if b = 0 then ⊤ else ENNReal.ofReal (a / b)

/-- Φ on the extended nonnegative reals. The value at infinity is the
improper integral over the entire positive half-line. -/
def phi (p q : V → ℝ) (t : ℝ≥0∞) : ℝ :=
  if t = ⊤ then ∫ s in Ioi (0 : ℝ), density p q s else ∫ s in 0..t.toReal, density p q s

variable (p q : V → ℝ)

/-- The diagonal Moulton–Jiang mass in envelope form: pᵢ/∑ₖ max(pₖ, qₖ pᵢ/qᵢ). -/
theorem diagonal_envelope (i : V) (hi : 0 < p i) (hj : 0 < q i) :
    Sampling.agreementCell p q i = p i / envelope p q (p i / q i) := by
  have term (k : V) : max (p k / p i) (q k / q i) =
      max (p k) (q k * (p i / q i)) / p i := by
    rw [← max_div_div_right hi.le]
    congr 1
    field_simp
  simp only [Sampling.agreementCell, hi.ne', hj.ne', or_self,
    ↓reduceIte, term, envelope]
  rw [← Finset.sum_div,one_div,inv_div]

private theorem envelope_one (pm : ∑ k, p k = 1) (t : ℝ) : 1 ≤ envelope p q t := by
  rw [← pm]
  exact Finset.sum_le_sum fun k _ => le_max_left _ _

private theorem envelope_slope (qm : ∑ k, q k = 1) (t : ℝ) : t ≤ envelope p q t := by
  calc t = ∑ k, q k * t := by rw [← Finset.sum_mul,qm,one_mul]
       _ ≤ _ := Finset.sum_le_sum fun k _ => le_max_right _ _

private theorem continuous_density (pm : ∑ k, p k = 1) : Continuous (density p q) := by
  unfold density
  have hc : Continuous (envelope p q) := by unfold envelope; fun_prop
  exact continuous_const.div (hc.pow 2) (fun t => pow_ne_zero _ (zero_lt_one.trans_le (envelope_one p q pm t)).ne')

private theorem density_pos (pm : ∑ k, p k = 1) (t : ℝ) : 0 < density p q t :=
  one_div_pos.mpr (sq_pos_of_pos (zero_lt_one.trans_le (envelope_one p q pm t)))

/-- The sum of maxima is at least one and at least t. Hence the density is
integrable both near zero and at infinity without any lower bound on individual probabilities. -/
theorem integrable_density (pm : ∑ k, p k = 1) (qm : ∑ k, q k = 1) :
    IntegrableOn (density p q) (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  apply IntegrableOn.union
  · exact ((continuous_density p q pm).intervalIntegrable 0 1).1
  · apply (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) (zero_lt_one : (0:ℝ) < 1)).mono_nonneg
      (continuous_density p q pm).aestronglyMeasurable (ae_of_all _ fun t => (density_pos p q pm t).le)
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    have h : 0 < t := zero_lt_one.trans ht
    rw [Real.rpow_neg h.le, Real.rpow_two]
    simpa only [density,one_div] using one_div_le_one_div_of_le (sq_pos_of_pos h) (pow_le_pow_left₀ h.le (envelope_slope p q qm t) 2)

theorem phi_finite (a : ℝ) (ha : 0 ≤ a) :
    phi p q (ENNReal.ofReal a) = ∫ s in 0..a, density p q s := by
  simp [phi, ENNReal.toReal_ofReal ha]

@[simp] theorem phi_infty : phi p q ⊤ = ∫ s in Ioi (0 : ℝ), density p q s := by simp [phi]

theorem phi_tendsto (pm : ∑ k, p k = 1) (qm : ∑ k, q k = 1) :
    Tendsto (fun a : ℝ => phi p q (ENNReal.ofReal a)) atTop (𝓝 (phi p q ⊤)) := by
  rw [phi_infty]
  apply (intervalIntegral_tendsto_integral_Ioi 0 (integrable_density p q pm qm) tendsto_id).congr'
  filter_upwards [eventually_ge_atTop (0:ℝ)] with t ht using (phi_finite p q t ht).symm

/-- Strict monotonicity includes comparisons with the infinite endpoint. -/
theorem phi_strictMono (pm : ∑ k, p k = 1) (qm : ∑ k, q k = 1) : StrictMono (phi p q) := by
  have int (a b : ℝ) := (continuous_density p q pm).intervalIntegrable a b (μ := volume)
  have mono : StrictMono (fun a : ℝ => ∫ s in 0..a, density p q s) := by
    intro a b h
    have pos := intervalIntegral.intervalIntegral_pos_of_pos (int a b) (density_pos p q pm) h
    change (∫ s in 0..a, density p q s) < ∫ s in 0..b, density p q s
    rw [← intervalIntegral.integral_add_adjacent_intervals (int 0 a) (int a b)]
    linarith
  intro a b hab
  have ha : a ≠ ⊤ := ne_top_of_lt hab
  rw [phi, ite_eq_right_iff.mpr (fun h => (ha h).elim)]
  by_cases hb : b = ⊤
  · subst b
    have nonneg := ENNReal.toReal_nonneg (a := a)
    have h := mono (show a.toReal < a.toReal + 1 by linarith)
    apply h.trans_le
    have t := phi_tendsto p q pm qm
    apply ge_of_tendsto t
    filter_upwards [eventually_ge_atTop (a.toReal + 1)] with x hx
    rw [phi_finite p q x (by linarith)]
    exact mono.monotone hx
  · rw [phi, ite_eq_right_iff.mpr (fun h => (hb h).elim)]
    exact mono ((ENNReal.toReal_lt_toReal ha hb).mpr hab)

private theorem gated (pm : ∑ k, p k = 1) (qm : ∑ k, q k = 1)
    (A : Set ℝ) (hm : MeasurableSet A) (h : A ⊆ Ioi 0) :
    (∫⁻ t in Ioi 0, A.indicator (fun s => ENNReal.ofReal (density p q s)) t) =
      ENNReal.ofReal (∫ t in A, density p q t) := by
  rw [lintegral_indicator hm, Measure.restrict_restrict hm, inter_eq_left.mpr h,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_density p q pm qm).mono_set h)
      (ae_of_all _ fun t => (density_pos p q pm t).le)]

/-- Integrating the open slope interval yields the positive part of the Φ
difference. A masked edited probability at i gives an infinite upper endpoint. -/
theorem slope_phi (hp : IsProbVec p) (hq : IsProbVec q)
    (i j : V) (hi : 0 < p i) (hj : 0 < q j) :
    (∫⁻ t in Ioi (0:ℝ), if p j < q j*t ∧ q i*t < p i then
      ENNReal.ofReal (1 / (∑ k, max (p k) (q k*t))^2) else 0) =
      ENNReal.ofReal (max 0 (phi p q (ratio (p i) (q i)) - phi p q (ratio (p j) (q j)))) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  let a := p j / q j
  have ha : 0 ≤ a := div_nonneg (hp j) hj.le
  have lower (t : ℝ) : p j < q j*t ↔ a < t := by rw [mul_comm]; exact (div_lt_iff₀ hj).symm
  rw [show ratio (p j) (q j) = ENNReal.ofReal a by simp [ratio,hj.ne',a], phi_finite p q a ha]
  by_cases hz : q i = 0
  · have eq (t : ℝ) : (if p j < q j*t ∧ q i*t < p i then
          ENNReal.ofReal (density p q t) else 0) = (Ioi a).indicator (fun s => ENNReal.ofReal (density p q s)) t := by
      simp [lower,hz,hi,Set.indicator_apply]
    change (∫⁻ t in Ioi 0, if p j < q j*t ∧ q i*t < p i then ENNReal.ofReal (density p q t) else 0) = _
    simp only [eq, gated p q pm qm _ measurableSet_Ioi (Ioi_subset_Ioi ha)]
    simp only [ratio,hz,↓reduceIte,phi_infty]
    have add := intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := a)
      (integrable_density p q pm qm) ((integrable_density p q pm qm).mono_set (Ioi_subset_Ioi ha))
    have nn : 0 ≤ ∫ t in Ioi a, density p q t := integral_nonneg fun t => (density_pos p q pm t).le
    rw [show (∫ t in Ioi (0:ℝ), density p q t) - (∫ t in 0..a, density p q t) =
      ∫ t in Ioi a, density p q t by linarith, max_eq_right nn]
  · have pos := (hq i).lt_of_ne (Ne.symm hz)
    let b := p i / q i
    have hb : 0 ≤ b := div_nonneg hi.le pos.le
    have upper (t : ℝ) : q i*t < p i ↔ t < b := by rw [mul_comm]; exact (lt_div_iff₀ pos).symm
    have eq (t : ℝ) : (if p j < q j*t ∧ q i*t < p i then
          ENNReal.ofReal (density p q t) else 0) = (Ioo a b).indicator (fun s => ENNReal.ofReal (density p q s)) t := by
      simp [lower,upper,Set.indicator_apply]
    change (∫⁻ t in Ioi 0, if p j < q j*t ∧ q i*t < p i then ENNReal.ofReal (density p q t) else 0) = _
    have subset : Ioo a b ⊆ Ioi 0 := fun t h => ha.trans_lt h.1
    rw [show ratio (p i) (q i) = ENNReal.ofReal b by simp [ratio,hz,b], phi_finite p q b hb]
    simp only [eq,gated p q pm qm _ measurableSet_Ioo subset]
    have int (x y : ℝ) := (continuous_density p q pm).intervalIntegrable x y (μ := volume)
    have add := intervalIntegral.integral_add_adjacent_intervals (int 0 a) (int a b)
    by_cases hab : a ≤ b
    · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab]
      have nn := intervalIntegral.integral_nonneg (μ := volume) hab (fun t _ => (density_pos p q pm t).le)
      rw [show (∫ t in 0..b, density p q t) - (∫ t in 0..a, density p q t) = ∫ t in a..b, density p q t by linarith,
        max_eq_right nn]
    · rw [Ioo_eq_empty (not_lt.mpr (le_of_not_ge hab)),setIntegral_empty,ENNReal.ofReal_zero]
      have nn := intervalIntegral.integral_nonneg (μ := volume) (le_of_not_ge hab) (fun t _ => (density_pos p q pm t).le)
      rw [intervalIntegral.integral_symm a b] at nn
      rw [max_eq_left (by linarith),ENNReal.ofReal_zero]

end

end WhichStep.Basic.Gumbel.OffDiagonal

end

section

/-! ## Cells of the shared-clock Gumbel coupling

A diagonal cell vanishes if either probability is zero. Otherwise its mass is given by
`diagonal_formula`. Off the diagonal, `off_diagonal_formula` uses the integral between
likelihood ratios, including the infinite endpoint when the denominator vanishes.
-/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel.OffDiagonal

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

noncomputable section

variable {n : ℕ}

private theorem gumbel_cell_eq_race {V : Type*} [Fintype V] (p q : V → ℝ)
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) (i j : V) :
    Sampling.clocks V (Sampling.gumbelWinner p i ∩ Sampling.gumbelWinner q j) =
      Sampling.clocks V (Sampling.winner p i ∩ Sampling.winner q j) := by
  apply measure_congr
  filter_upwards [Sampling.clocks_positive (V := V)] with x hx
  simp only [mem_inter_iff, Sampling.winner_iff_gumbel p hp i x hx, Sampling.winner_iff_gumbel q hq j x hx]

/-- The diagonal cell in envelope form: pᵢ/∑ₖ max(pₖ, qₖ pᵢ/qᵢ). A token absent
from either law contributes zero. -/
theorem diagonal_formula (p q : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    Sampling.clocks (Fin (n+1)) (Sampling.gumbelWinner p i ∩ Sampling.gumbelWinner q i) =
      ENNReal.ofReal (if q i = 0 then 0 else p i / envelope p q (p i/q i)) := by
  rw [Sampling.gumbel_diagonal p q hp hq i]
  rcases (hp i).eq_or_lt with hi | hi
  · simp [Sampling.agreementCell, ← hi]
  rcases (hq i).eq_or_lt with hj | hj
  · simp [Sampling.agreementCell, ← hj]
  rw [ite_eq_right (ne_of_gt hj), diagonal_envelope p q i hi hj]

theorem diagonal_pos_iff (p q : Fin (n+1) → ℝ) (i : Fin (n+1))
    (hp : ∀ k, 0 ≤ p k) (hq : ∀ k, 0 ≤ q k) :
    0 < Sampling.clocks (Fin (n+1)) (Sampling.gumbelWinner p i ∩ Sampling.gumbelWinner q i) ↔
      0 < p i ∧ 0 < q i := by
  rw [diagonal_formula p q i hp hq, ENNReal.ofReal_pos]
  rcases (hp i).eq_or_lt with hi | hi
  · simp [← hi]
  rcases (hq i).eq_or_lt with hj | hj
  · simp [← hj]
  simp only [ite_eq_right hj.ne', hi, hj, and_self, iff_true]
  apply div_pos hi
  apply hi.trans_le
  exact (le_max_left _ _).trans (Finset.single_le_sum
    (f := fun k => max (p k) (q k*(p i/q i))) (fun k _ => (hp k).trans (le_max_left _ _))
    (Finset.mem_univ i))

/-- The exact off-diagonal cell of the token-keyed Gumbel coupling.
If a selected token has zero probability, the prefactor vanishes. Zero
cross-weights give endpoints zero or infinity in the primitive Φ. -/
theorem off_diagonal_formula (p q : Fin (n+2) → ℝ) (i j : Fin (n+2)) (hij : i ≠ j)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    Sampling.clocks (Fin (n+2)) (Sampling.gumbelWinner p i ∩ Sampling.gumbelWinner q j) =
      ENNReal.ofReal (p i*q j * max 0 (phi p q (ratio (p i) (q i)) - phi p q (ratio (p j) (q j)))) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  rcases (hp i).eq_or_lt with hi | hi
  · have hset : Sampling.gumbelWinner p i = ∅ := by simp [Sampling.gumbelWinner, ← hi]
    simp [hset, ← hi]
  rcases (hq j).eq_or_lt with hj | hj
  · have hset : Sampling.gumbelWinner q j = ∅ := by simp [Sampling.gumbelWinner, ← hj]
    simp [hset, ← hj]
  rw [gumbel_cell_eq_race p q hp hq i j, off_diagonal_event_mass p q i j hij hp hq hi hj]
  change rawMass p q i j = _
  rw [rawMass_eq_slopeMass p q i j hp hi hj, slopeMass, slope_phi p q ⟨hp, pm⟩ ⟨hq, qm⟩ i j hi hj,
    ENNReal.ofReal_mul (mul_nonneg hi.le hj.le)]

/-- An off-diagonal cell (i,j) has positive mass exactly when pᵢ>0, qⱼ>0 and
pⱼ/qⱼ < pᵢ/qᵢ, with the zero- and infinite-ratio cases interpreted on the
extended nonnegative reals. -/
theorem off_diagonal_pos_iff (p q : Fin (n+2) → ℝ) (i j : Fin (n+2)) (hij : i ≠ j)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    0 < Sampling.clocks (Fin (n+2)) (Sampling.gumbelWinner p i ∩ Sampling.gumbelWinner q j) ↔
      0 < p i ∧ 0 < q j ∧ ratio (p j) (q j) < ratio (p i) (q i) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  have pos_iff {a b : ℝ} (ha : 0 ≤ a) (_hb : 0 ≤ b) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
    rw [mul_pos_iff]
    simp [not_lt.mpr ha]
  rw [off_diagonal_formula p q i j hij ⟨hp, pm⟩ ⟨hq, qm⟩, ENNReal.ofReal_pos,
    pos_iff (mul_nonneg (hp i) (hq j)) (le_max_left _ _),
    pos_iff (hp i) (hq j), lt_max_iff, lt_self_iff_false, false_or,
    sub_pos, (phi_strictMono p q pm qm).lt_iff_lt, and_assoc]

end

end WhichStep.Basic.Gumbel.OffDiagonal

end

section

/-! ## The uniform law on a nonempty finite set and its restriction -/

noncomputable section

open Finset MeasureTheory ProbabilityTheory
namespace WhichStep.Basic.Gumbel

variable {V : Type*} [Fintype V] [DecidableEq V]

def uniform (S : Finset V) (i : V) : ℝ := if i ∈ S then 1 / S.card else 0

omit [Fintype V] in
theorem uniform_nonneg (S : Finset V) (i : V) : 0 ≤ uniform S i := by
  unfold uniform
  split <;> positivity

theorem uniform_sum {S : Finset V} (h : S.Nonempty) : ∑ i, uniform S i = 1 := by
  have hc : (S.card : ℝ) ≠ 0 := by exact_mod_cast h.card_pos.ne'
  simp [uniform, Finset.sum_ite_mem, hc]

omit [Fintype V] in
/-- The uniform law on `S` is the constant weight restricted to `S`. -/
theorem uniform_eq_restrictLaw (S : Finset V) :
    uniform S = Probability.restrictLaw (fun _ => 1) S := by
  funext i
  simp [uniform, Probability.restrictLaw]

end WhichStep.Basic.Gumbel

end

end

section

/-! ## One-step evaluation under the shared Gumbel race -/

open MeasureTheory ProbabilityTheory Set

noncomputable section

namespace WhichStep.Basic.Gumbel

variable {n : ℕ}

/-- The joint token table of two decoders running on the same fresh clock tape. -/
def sharedClockTable (a b : (Fin (n+1) → ℝ) → Fin (n+1)) (i j : Fin (n+1)) : ℝ :=
  (Measure.pi (fun _ : Fin (n+1) ↦ expMeasure 1)).real {x | a x = i ∧ b x = j}

end WhichStep.Basic.Gumbel

end

end

section

/-! ## Two decoders reading the same clocks

When each decoder respects the winner of its race, the pair of outputs has the race table
as its joint law.
-/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology
noncomputable section

variable {n : ℕ}

theorem raceTable_eq_draws (p q : Fin (n+1) → ℝ) (hp : IsProbVec p) (hq : IsProbVec q)
    (a b : (Fin (n+1) → ℝ) → Fin (n+1))
    (wa : ∀ x i, x ∈ Sampling.gumbelWinner p i → a x = i) (wb : ∀ x j, x ∈ Sampling.gumbelWinner q j → b x = j) :
    Sampling.raceTable p q = sharedClockTable a b := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  exact Sampling.raceTable_eq_sharedNoiseTable p q ⟨hp, pm⟩ ⟨hq, qm⟩ a b wa wb

end

end WhichStep.Basic.Gumbel

end

section

/-! ## One calibrated Gumbel sampler on a common clock tape -/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

variable {n : ℕ}

theorem draw_table (p q : Fin (n+1) → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    sharedClockTable (Sampling.draw p) (Sampling.draw q) = Sampling.raceTable p q := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  exact (raceTable_eq_draws p q ⟨hp, pm⟩ ⟨hq, qm⟩ _ _ (Sampling.draw_respects p) (Sampling.draw_respects q)).symm

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Stability for two Gumbel-max draws on shared clocks

Almost surely, a change to another token strictly increases its mass relative to the old
token. The comparison uses cross products to include zero probabilities.
-/

noncomputable section

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel

open MeasureTheory ProbabilityTheory Set Finset Real

variable {V : Type*} [Fintype V] [Inhabited V]

private theorem actual_winner (p : V → ℝ) (hp : IsProbVec p) :
    ∀ᵐ x ∂Sampling.clocks V, x ∈ Sampling.winner p (Sampling.draw p x) := by
  obtain ⟨hp, pm⟩ := hp
  filter_upwards [Sampling.clocks_positive (V := V),Sampling.ae_unique_winner p ⟨hp, pm⟩] with x hx h
  obtain ⟨i,hi,_⟩ := h
  simpa only [Sampling.draw_respects p x i ((Sampling.winner_iff_gumbel p hp i x hx).mp hi)] using hi

/-- A shared-clock move from i to j strictly increases the relative mass
of j. For positive p this is exactly the inequality of likelihood ratios. -/
theorem stability (p q : V → ℝ) (hp : IsProbVec p) (hq : IsProbVec q) :
    ∀ᵐ x ∂Sampling.clocks V,∀ i j,i≠j → Sampling.draw p x=i → q j*p i ≤ q i*p j → Sampling.draw q x≠j := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  filter_upwards [actual_winner p ⟨hp, pm⟩,actual_winner q ⟨hq, qm⟩] with x a b
  intro i j ne hi ratio hj
  rw [hi] at a; rw [hj] at b
  have first := a.2.2 j ne.symm
  have last := b.2.2 i ne
  have h1 := mul_le_mul_of_nonneg_right ratio a.2.1.le
  have h2 := mul_le_mul_of_nonneg_left first.le (hq i)
  have h3 := mul_lt_mul_of_pos_left last a.1
  linarith only [h1,h2,h3]

end WhichStep.Basic.Gumbel

end

end

section

/-! ## Which cells of the shared-clock Gumbel race have positive probability -/

open WhichStep.Basic.Probability (IsProbVec)
namespace WhichStep.Basic.Gumbel

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
noncomputable section

variable {V : Type*} [Fintype V]

private theorem ratio_lt_cross {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hc : 0 < c) (hd : 0 ≤ d) :
    OffDiagonal.ratio a b < OffDiagonal.ratio c d ↔ d*a < b*c := by
  by_cases z : d=0
  · simp [OffDiagonal.ratio,hb.ne',z,mul_pos hb hc]
  · have pos := hd.lt_of_ne (Ne.symm z)
    simp only [OffDiagonal.ratio,hb.ne',z,↓reduceIte, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (div_nonneg ha hb.le),
      div_lt_div_iff₀ hb pos]
    rw [mul_comm a d,mul_comm c b]

private theorem numbered_pos {n : ℕ} (p q : Fin (n+1) → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q)
    (i j : Fin (n+1)) :
    0 < Sampling.raceTable p q i j ↔ 0 < p i ∧ 0 < q j ∧ (i=j ∨ q i*p j < q j*p i) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  rw [Sampling.raceTable,measureReal_def,ENNReal.toReal_pos_iff]
  simp only [measure_lt_top, and_true]
  by_cases same : i=j
  · subst j
    simpa using OffDiagonal.diagonal_pos_iff p q i hp hq
  · rcases n with _|n
    · exact (same (Fin.ext (by omega))).elim
    · rw [OffDiagonal.off_diagonal_pos_iff p q i j same ⟨hp, pm⟩ ⟨hq, qm⟩]
      simp only [same,false_or]
      exact and_congr_right fun pi => and_congr_right fun qj => ratio_lt_cross (hp j) qj pi (hq i)

/-- Relabeling the tokens preserves the joint Gumbel probabilities:
the underlying iid product clock measure is invariant under the reindexing. -/
theorem cell_reindex {W : Type*} [Fintype W] (e : W ≃ V) (p q : V → ℝ) (i j : W) :
    Sampling.raceTable (Symmetry.reindex e.symm p) (Symmetry.reindex e.symm q) i j =
      Sampling.raceTable p q (e i) (e j) := by
  show Sampling.raceTable (p ∘ e) (q ∘ e) i j = _
  let E := MeasurableEquiv.piCongrLeft (fun _ : V => ℝ) e
  have coord (z : W → ℝ) (k : W) : E z (e k) = z k :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : V => ℝ) e z k
  have win (w : V → ℝ) (k : W) (z : W → ℝ) :
      E z ∈ Sampling.gumbelWinner w (e k) ↔ z ∈ Sampling.gumbelWinner (w ∘ e) k := by
    constructor
    · rintro ⟨hk,hw⟩
      refine ⟨hk,fun a ne pos => ?_⟩
      simpa only [Function.comp_apply,coord] using hw (e a) (e.injective.ne ne) pos
    · rintro ⟨hk,hw⟩
      refine ⟨hk,fun a ne pos => ?_⟩
      obtain ⟨a,rfl⟩ := e.surjective a
      simpa only [Function.comp_apply,coord] using hw a (fun eq => ne (congrArg e eq)) pos
  have pre : E ⁻¹' (Sampling.gumbelWinner p (e i) ∩ Sampling.gumbelWinner q (e j)) =
      Sampling.gumbelWinner (p ∘ e) i ∩ Sampling.gumbelWinner (q ∘ e) j :=
    Set.ext fun z => and_congr (win p i z) (win q j z)
  have prob := (measurePreserving_piCongrLeft (fun _ : V => expMeasure 1) e).measure_preimage_emb
    E.measurableEmbedding (Sampling.gumbelWinner p (e i) ∩ Sampling.gumbelWinner q (e j))
  simp only [Sampling.raceTable,measureReal_def]
  exact congrArg ENNReal.toReal ((congrArg (Sampling.clocks W) pre).symm.trans prob)

variable [Nonempty V]

private def numbering : Fin ((Fintype.card V - 1)+1) ≃ V :=
  (Fintype.equivFinOfCardEq (by have h := Fintype.card_pos (α := V); omega)).symm

/-- For positive factual rows, the diagonal and exactly the strictly
stability-permitted alternatives have positive probability. Cross-multiplication
also covers tokens masked in only one world. -/
theorem cell_pos_iff (p q : V → ℝ) (hp : IsProbVec p) (hq : IsProbVec q)
    (i j : V) :
    0 < Sampling.raceTable p q i j ↔ 0 < p i ∧ 0 < q j ∧ (i=j ∨ q i*p j < q j*p i) := by
  obtain ⟨hp, pm⟩ := hp
  obtain ⟨hq, qm⟩ := hq
  let e := numbering (V := V)
  obtain ⟨i,rfl⟩ := e.surjective i
  obtain ⟨j,rfl⟩ := e.surjective j
  rw [← cell_reindex e]
  simpa only [Symmetry.reindex_apply,Equiv.symm_symm,Equiv.apply_eq_iff_eq] using
    numbered_pos (Symmetry.reindex e.symm p) (Symmetry.reindex e.symm q)
      ⟨(fun k => hp (e k)), ((e.sum_comp p).trans pm)⟩ ⟨(fun k => hq (e k)), ((e.sum_comp q).trans qm)⟩ i j

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Gumbel-max keeps replays close

Suppose `N` assigns cost zero to equal tokens. For all pairs of laws, the expected cost with
shared clocks is at most the cost under independent sampling if and only if `N` satisfies
the triangle inequality. For tokens with scores the replay is worse than the run at most
as often as a rerun.
-/

namespace WhichStep.Basic.Gumbel

open Filter MeasureTheory Set
open scoped Topology
open Decision (integral_comp_eq_sum_fibres)
open Probability (IsProbVec)
open Sampling (MeasurableFibres agreementCell clocks draw draw_measurableFibres draw_respects
  raceTable raceTable_coupling raceTable_diag_eq raceTable_eq_sharedNoiseTable sharedNoiseTable)
open OffDiagonal (density envelope integrable_density off_diagonal_formula slope_phi)

noncomputable section

section Slopes

variable {V : Type*} [Fintype V] {p q : V → ℝ}

private theorem measurable_density : Measurable (density p q) := by
  unfold density envelope
  fun_prop

private theorem density_nonneg (t : ℝ) : 0 ≤ density p q t :=
  one_div_nonneg.mpr (sq_nonneg _)

omit [Fintype V] in
private theorem measurableSet_slopes (a b : V) :
    MeasurableSet {t : ℝ | p b ≤ q b * t ∧ q a * t < p a} :=
  (measurableSet_le measurable_const (measurable_const_mul (q b))).inter
    (measurableSet_lt (measurable_const_mul (q a)) measurable_const)

/-- **A changed answer as an integral over slopes.** In one race the law `p` gets the token `a`
and the law `q` another token `b` with probability `p a * q b` times the integral of
`1 / (∑ c, max (p c) (q c * t)) ^ 2` over the slopes `t` at which `b` gains and `a` loses. -/
theorem raceTable_eq_integral_slope (hp : IsProbVec p) (hq : IsProbVec q) {a b : V}
    (ne : a ≠ b) :
    raceTable p q a b =
      p a * q b * ∫ t in {t | 0 < t ∧ p b ≤ q b * t ∧ q a * t < p a}, density p q t := by
  classical
  -- it is enough to number the tokens
  obtain ⟨n, hn⟩ : ∃ n, Fintype.card V = n + 2 :=
    Nat.exists_eq_add_of_le' (Fintype.one_lt_card_iff.mpr ⟨a, b, ne⟩)
  let e : Fin (n + 2) ≃ V := (Fintype.equivFinOfCardEq hn).symm
  obtain ⟨i, rfl⟩ := e.surjective a
  obtain ⟨j, rfl⟩ := e.surjective b
  have hij : i ≠ j := fun h => ne (congrArg e h)
  rw [← cell_reindex e]
  have dens (t : ℝ) : density p q t = density (p ∘ e) (q ∘ e) t := by
    simp only [density, envelope]
    rw [← e.sum_comp fun k => max (p k) (q k * t)]
    rfl
  simp only [dens]
  change raceTable (p ∘ e) (q ∘ e) i j = (p ∘ e) i * (q ∘ e) j *
    ∫ t in {t | 0 < t ∧ (p ∘ e) j ≤ (q ∘ e) j * t ∧ (q ∘ e) i * t < (p ∘ e) i},
      density (p ∘ e) (q ∘ e) t
  have hp' : IsProbVec (p ∘ e) := ⟨fun k => hp.1 _, (e.sum_comp p).trans hp.2⟩
  have hq' : IsProbVec (q ∘ e) := ⟨fun k => hq.1 _, (e.sum_comp q).trans hq.2⟩
  generalize p ∘ e = p' at hp' ⊢
  generalize q ∘ e = q' at hq' ⊢
  rw [raceTable, measureReal_def, off_diagonal_formula p' q' i j hij hp' hq',
    ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (hp'.1 i) (hq'.1 j)) (le_max_left _ _))]
  rcases (hp'.1 i).eq_or_lt with hi | hi
  · simp [← hi]
  rcases (hq'.1 j).eq_or_lt with hj | hj
  · simp [← hj]
  congr 1
  have split : {t : ℝ | 0 < t ∧ p' j ≤ q' j * t ∧ q' i * t < p' i} =
      Ioi 0 ∩ {t | p' j ≤ q' j * t ∧ q' i * t < p' i} := rfl
  rw [split, ← setIntegral_indicator (measurableSet_slopes i j),
    integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun t => indicator_nonneg (fun t _ => density_nonneg t) t)
      (measurable_density.indicator (measurableSet_slopes i j)).aestronglyMeasurable,
    ← ENNReal.toReal_ofReal (le_max_left 0 _), ← slope_phi p' q' hp' hq' i j hi hj]
  congr 1
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (Measure.ae_ne volume (p' j / q' j))] with t ht
  have strict : p' j < q' j * t ↔ p' j ≤ q' j * t := by
    refine ⟨le_of_lt, fun h => lt_of_le_of_ne h fun eq => ht ?_⟩
    rw [eq, mul_div_cancel_left₀ _ hj.ne']
  simp only [strict, indicator_apply, mem_ofPred_eq]
  split_ifs <;> simp [density, envelope]

/-! ### The tokens that gain and the tokens that lose at a slope -/

/-- The part of `p` on the tokens that gain at slope `t`. -/
private def kept (p q : V → ℝ) (t : ℝ) (c : V) : ℝ := if p c ≤ q c * t then p c else 0

/-- The part of `p` on the tokens that lose at slope `t`. -/
private def moved (p q : V → ℝ) (t : ℝ) (c : V) : ℝ := if p c ≤ q c * t then 0 else p c

/-- The part of `q` on the tokens that gain at slope `t`. -/
private def fresh (p q : V → ℝ) (t : ℝ) (c : V) : ℝ := if p c ≤ q c * t then q c else 0

omit [Fintype V] in
private theorem moved_add_kept (t : ℝ) (c : V) : moved p q t c + kept p q t c = p c := by
  unfold moved kept
  split_ifs <;> simp

omit [Fintype V] in
private theorem max_eq (t : ℝ) (c : V) :
    max (p c) (q c * t) = moved p q t c + fresh p q t c * t := by
  unfold moved fresh
  split_ifs with h
  · rw [max_eq_right h, zero_add]
  · rw [max_eq_left (not_le.mp h).le, zero_mul, add_zero]

private theorem envelope_eq (t : ℝ) :
    envelope p q t = ∑ c, moved p q t c + (∑ c, fresh p q t c) * t := by
  simp only [envelope, max_eq, Finset.sum_add_distrib, Finset.sum_mul]

private theorem one_le_envelope (hp : IsProbVec p) (t : ℝ) : 1 ≤ envelope p q t := by
  rw [← hp.2]
  exact Finset.sum_le_sum fun k _ => le_max_left _ _

private theorem hasDerivWithinAt_max {r s : ℝ} (hs : 0 ≤ s) (x : ℝ) :
    HasDerivWithinAt (fun t => max r (s * t)) (if r ≤ s * x then s else 0) (Ioi x) x := by
  split_ifs with h
  · have line : HasDerivWithinAt (fun t => s * t) s (Ioi x) x := by
      simpa using ((hasDerivAt_id x).const_mul s).hasDerivWithinAt
    exact line.congr (fun t ht => max_eq_right
      (h.trans (mul_le_mul_of_nonneg_left (le_of_lt ht) hs))) (max_eq_right h)
  · have near : ∀ᶠ t in 𝓝 x, s * t < r :=
      (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
        (not_le.mp h)
    exact ((hasDerivAt_const x r).congr_of_eventuallyEq
      (near.mono fun t ht => max_eq_left ht.le)).hasDerivWithinAt

/-- The share of `b` in the envelope, with the probability `p b` taken off, grows at the rate at
which a rerun of the race draws `b`. -/
private theorem hasDerivWithinAt_share (hp : IsProbVec p) (hq : IsProbVec q) (b : V) (x : ℝ) :
    HasDerivWithinAt (fun t => (max (p b) (q b * t) - p b) / envelope p q t)
      (density p q x * ((∑ c, fresh p q x c) * kept p q x b + (∑ c, moved p q x c) * fresh p q x b))
      (Ioi x) x := by
  have top : HasDerivWithinAt (fun t => max (p b) (q b * t) - p b) (fresh p q x b) (Ioi x) x :=
    (hasDerivWithinAt_max (hq.1 b) x).sub_const _
  have bottom : HasDerivWithinAt (envelope p q) (∑ c, fresh p q x c) (Ioi x) x :=
    HasDerivWithinAt.fun_sum fun c _ => hasDerivWithinAt_max (hq.1 c) x
  convert top.div bottom (zero_lt_one.trans_le (one_le_envelope hp x)).ne' using 1
  have cut : p b = moved p q x b + kept p q x b := (moved_add_kept x b).symm
  have num : fresh p q x b * envelope p q x - (max (p b) (q b * x) - p b) * ∑ c, fresh p q x c =
      (∑ c, fresh p q x c) * kept p q x b + (∑ c, moved p q x c) * fresh p q x b := by
    rw [envelope_eq, max_eq]
    linear_combination (∑ c, fresh p q x c) * cut
  rw [num, density]
  ring

/-- For large slopes the share of `b` tends to `q b`. -/
private theorem tendsto_share (hp : IsProbVec p) (hq : IsProbVec q) (b : V) :
    Tendsto (fun t => (max (p b) (q b * t) - p b) / envelope p q t) atTop (𝓝 (q b)) := by
  have low : Tendsto (fun t : ℝ => q b - (q b + p b) / (1 + t)) atTop (𝓝 (q b)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' low tendsto_const_nhds ?_ ?_
  all_goals
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have pos : 0 < envelope p q t := zero_lt_one.trans_le (one_le_envelope hp t)
  · have small : envelope p q t ≤ 1 + t := by
      calc envelope p q t ≤ ∑ c, (p c + q c * t) := Finset.sum_le_sum fun c _ =>
            max_le (le_add_of_nonneg_right (mul_nonneg (hq.1 c) ht))
              (le_add_of_nonneg_left (hp.1 c))
        _ = 1 + t := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, hq.2, one_mul]
    have gain : 0 ≤ max (p b) (q b * t) - p b := sub_nonneg.mpr (le_max_left _ _)
    have line : q b * t - p b ≤ max (p b) (q b * t) - p b := sub_le_sub_right (le_max_right _ _) _
    have eq : q b - (q b + p b) / (1 + t) = (q b * t - p b) / (1 + t) := by
      field_simp
      ring
    rw [eq, div_le_div_iff₀ (by linarith) pos]
    exact (mul_le_mul_of_nonneg_right line pos.le).trans (mul_le_mul_of_nonneg_left small gain)
  · have large : t ≤ envelope p q t := by
      calc t = ∑ c, q c * t := by rw [← Finset.sum_mul, hq.2, one_mul]
        _ ≤ _ := Finset.sum_le_sum fun c _ => le_max_right _ _
    rw [div_le_iff₀ pos]
    have cap : max (p b) (q b * t) ≤ p b + q b * t :=
      max_le (le_add_of_nonneg_right (mul_nonneg (hq.1 b) ht)) (le_add_of_nonneg_left (hp.1 b))
    linarith [mul_le_mul_of_nonneg_left large (hq.1 b)]

/-! ### Keep or redraw -/

variable {N : V → V → ℝ}

/-- **Keep or redraw.** A token is drawn from the law `u + v`. A token of the part `v` is kept, and
a token of the part `u` is replaced by a fresh draw from the part `w`. If `N` satisfies the
triangle inequality, then the mean of `N` between the old and the new token is at most its mean
between the old token and the new token of an independent repetition. Both sides are multiplied by
the mass of `w`. -/
private theorem keep_or_redraw_le {u v w : V → ℝ} (hu : ∀ a, 0 ≤ u a) (hv : ∀ a, 0 ≤ v a)
    (hw : ∀ a, 0 ≤ w a) (one : ∑ a, u a + ∑ a, v a = 1) (zero : ∀ a, N a a = 0)
    (triangle : ∀ a b c, N a c ≤ N a b + N b c) :
    ∑ a, ∑ b, u a * w b * N a b ≤
      ∑ a, ∑ b, (u a + v a) * ((∑ c, w c) * v b + (∑ c, u c) * w b) * N a b := by
  have pairs : 0 ≤ ∑ a, ∑ b, v a * v b * N a b := by
    have swap : ∑ a, ∑ b, v a * v b * N a b = ∑ a, ∑ b, v a * v b * N b a := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have both : 0 ≤ ∑ a, ∑ b, v a * v b * N a b + ∑ a, ∑ b, v a * v b * N b a := by
      simp only [← Finset.sum_add_distrib, ← mul_add]
      exact Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ =>
        mul_nonneg (mul_nonneg (hv a) (hv b)) ((zero a).symm.le.trans (triangle a b a))
    linarith
  have triples : 0 ≤ ∑ a, ∑ b, ∑ c, u a * v b * w c * (N a b + N b c - N a c) :=
    Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hu a) (hv b)) (hw c)) (sub_nonneg.mpr (triangle a b c))
  have first : ∑ a, ∑ b, ∑ c, u a * v b * w c * N a b =
      (∑ c, w c) * ∑ a, ∑ b, u a * v b * N a b := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
  have second : ∑ a, ∑ b, ∑ c, u a * v b * w c * N b c =
      (∑ a, u a) * ∑ b, ∑ c, v b * w c * N b c := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have third : ∑ a, ∑ b, ∑ c, u a * v b * w c * N a c =
      (∑ b, v b) * ∑ a, ∑ c, u a * w c * N a c := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  have rerun (r s : ℝ) : ∑ a, ∑ b, (u a + v a) * (r * v b + s * w b) * N a b =
      r * ∑ a, ∑ b, u a * v b * N a b + r * ∑ a, ∑ b, v a * v b * N a b +
        s * ∑ a, ∑ b, u a * w b * N a b + s * ∑ a, ∑ b, v a * w b * N a b := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, first, second,
    third] at triples
  rw [rerun]
  have weight := mul_nonneg (Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => hw c) pairs
  have kept : ∑ a, v a = 1 - ∑ a, u a := by linarith
  rw [kept] at triples
  linarith

/-- The mean of a function of two answers on one noise is a sum over their joint table. -/
private theorem integral_pair {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {σ τ : Ω → V} (hσ : MeasurableFibres σ) (hτ : MeasurableFibres τ) :
    ∫ z, N (σ z) (τ z) ∂μ = ∑ a, ∑ b, sharedNoiseTable μ σ τ a b * N a b := by
  rw [integral_comp_eq_sum_fibres (MeasurableFibres.prodMk hσ hτ) fun c => N c.1 c.2,
    Fintype.sum_prod_type]
  simp only [sharedNoiseTable, Prod.ext_iff]

/-- The mean of a function of the two answers of Gumbel-max is a sum over the race table. -/
private theorem integral_draw [Inhabited V] (hp : IsProbVec p) (hq : IsProbVec q) :
    ∫ z, N (draw p z) (draw q z) ∂clocks V = ∑ a, ∑ b, raceTable p q a b * N a b := by
  rw [integral_pair (draw_measurableFibres p) (draw_measurableFibres q),
    raceTable_eq_sharedNoiseTable p q hp hq _ _ (draw_respects p) (draw_respects q)]

/-- **Gumbel-max keeps replays close.** Let `N` be zero at equal tokens and satisfy the triangle
inequality. If the laws `p` and `q` read the same noise with Gumbel-max, then the mean of `N`
between their tokens is at most its mean for independent draws. -/
theorem gumbel_close [Inhabited V] (hp : IsProbVec p) (hq : IsProbVec q)
    (zero : ∀ a, N a a = 0) (triangle : ∀ a b c, N a c ≤ N a b + N b c) :
    ∫ z, N (draw p z) (draw q z) ∂clocks V ≤ ∑ a, ∑ b, p a * q b * N a b := by
  classical
  let cell (a b : V) : ℝ → ℝ :=
    {t : ℝ | p b ≤ q b * t ∧ q a * t < p a}.indicator (density p q)
  have cell_int (a b : V) : IntegrableOn (cell a b) (Ioi 0) :=
    (integrable_density p q hp.2 hq.2).indicator (measurableSet_slopes a b)
  -- the mean of `N` for Gumbel-max as an integral over slopes
  let φ (t : ℝ) : ℝ := ∑ a, ∑ b, p a * q b * N a b * cell a b t
  have φ_int : IntegrableOn φ (Ioi 0) :=
    integrable_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (cell_int a b).const_mul _
  have mean : ∫ z, N (draw p z) (draw q z) ∂clocks V = ∫ t in Ioi 0, φ t := by
    rw [integral_draw hp hq, integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ =>
      (cell_int a b).const_mul _]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [integral_finsetSum _ fun b _ => (cell_int a b).const_mul _]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [integral_const_mul]
    by_cases ne : a = b
    · rw [ne, zero]
      ring
    · rw [raceTable_eq_integral_slope hp hq ne, setIntegral_indicator (measurableSet_slopes a b)]
      have same : {t : ℝ | 0 < t ∧ p b ≤ q b * t ∧ q a * t < p a} =
          Ioi 0 ∩ {t | p b ≤ q b * t ∧ q a * t < p a} := rfl
      rw [same]
      ring
  have φ_eq (t : ℝ) : φ t = density p q t * ∑ a, ∑ b, moved p q t a * fresh p q t b * N a b := by
    simp only [φ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [cell, indicator_apply, mem_ofPred_eq, moved, fresh, ← not_le]
    by_cases ha : p a ≤ q a * t <;> by_cases hb : p b ≤ q b * t <;> simp [ha, hb]
    ring
  -- the mean of `N` for a rerun as the growth of a function of the slope
  let H (t : ℝ) : ℝ := ∑ a, ∑ b, p a * N a b * ((max (p b) (q b * t) - p b) / envelope p q t)
  let H' (t : ℝ) : ℝ := ∑ a, ∑ b, p a * N a b * (density p q t *
    ((∑ c, fresh p q t c) * kept p q t b + (∑ c, moved p q t c) * fresh p q t b))
  have H_deriv (x : ℝ) : HasDerivWithinAt H (H' x) (Ioi x) x :=
    HasDerivWithinAt.fun_sum fun a _ => HasDerivWithinAt.fun_sum fun b _ =>
      (hasDerivWithinAt_share hp hq b x).const_mul _
  have H_cont : Continuous H := by
    refine continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      continuous_const.mul (Continuous.div (by fun_prop) (by unfold envelope; fun_prop) fun t =>
        (zero_lt_one.trans_le (one_le_envelope hp t)).ne')
  have H_zero : H 0 = 0 := by simp [H, max_eq_left (hp.1 _)]
  have H_lim : Tendsto H atTop (𝓝 (∑ a, ∑ b, p a * q b * N a b)) := by
    refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ => ?_
    have h := (tendsto_share hp hq b).const_mul (p a * N a b)
    rwa [show p a * N a b * q b = p a * q b * N a b by ring] at h
  have le (x : ℝ) : φ x ≤ H' x := by
    have total : ∑ a, moved p q x a + ∑ a, kept p q x a = 1 := by
      rw [← Finset.sum_add_distrib, ← hp.2]
      exact Finset.sum_congr rfl fun c _ => moved_add_kept x c
    have step := keep_or_redraw_le (N := N) (u := moved p q x) (v := kept p q x)
      (w := fresh p q x) (fun c => by unfold moved; split_ifs <;> simp [hp.1 c])
      (fun c => by unfold kept; split_ifs <;> simp [hp.1 c])
      (fun c => by unfold fresh; split_ifs <;> simp [hq.1 c]) total zero triangle
    have scaled := mul_le_mul_of_nonneg_left step (density_nonneg (p := p) (q := q) x)
    rw [φ_eq]
    refine scaled.trans_eq ?_
    simp only [H', Finset.mul_sum (a := density p q x)]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [moved_add_kept]
    ring
  have upto (R : ℝ) (hR : 0 ≤ R) : ∫ t in (0 : ℝ)..R, φ t ≤ H R := by
    have grow := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hR H_cont.continuousOn
      (fun x _ => H_deriv x) ((integrableOn_Icc_iff_integrableOn_Ioc).mpr
        (φ_int.mono_set Ioc_subset_Ioi_self)) fun x _ => le x
    rwa [H_zero, sub_zero] at grow
  rw [mean]
  exact le_of_tendsto_of_tendsto (intervalIntegral_tendsto_integral_Ioi 0 φ_int tendsto_id) H_lim
    ((eventually_ge_atTop 0).mono upto)

/-! ### The triangle inequality is needed -/

/-- A fair coin between the tokens `a` and `b`. -/
private def coin [DecidableEq V] (a b c : V) : ℝ := if c = a ∨ c = b then 1 / 2 else 0

private theorem sum_coin [DecidableEq V] {a b : V} (ne : a ≠ b) (f : V → ℝ) :
    ∑ c, coin a b c * f c = (f a + f b) / 2 := by
  rw [Fintype.sum_eq_add a b ne fun c hc => by simp [coin, hc.1, hc.2]]
  simp only [coin, true_or, or_true, ite_true]
  ring

private theorem isProbVec_coin [DecidableEq V] {a b : V} (ne : a ≠ b) :
    IsProbVec (coin a b) := by
  refine ⟨fun c => by unfold coin; split_ifs <;> norm_num, ?_⟩
  simpa using sum_coin ne fun _ => 1

/-- The race between a fair coin on `a` and `b` and a fair coin on `b` and `c`. -/
private theorem race_coins [DecidableEq V] {a b c : V} (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    ∑ x, ∑ y, raceTable (coin a b) (coin b c) x y * N x y =
      N a b / 6 + N a c / 3 + N b b / 3 + N b c / 6 := by
  have hp := isProbVec_coin ab
  have hq := isProbVec_coin bc
  have pair := raceTable_coupling (coin a b) (coin b c) hp hq
  have left (x y : V) (h : x ≠ a ∧ x ≠ b) : raceTable (coin a b) (coin b c) x y = 0 :=
    le_antisymm ((pair.le_left x y).trans (by simp [coin, h.1, h.2])) (pair.nonneg x y)
  have right (x y : V) (h : y ≠ b ∧ y ≠ c) : raceTable (coin a b) (coin b c) x y = 0 :=
    le_antisymm ((pair.le_right x y).trans (by simp [coin, h.1, h.2])) (pair.nonneg x y)
  have both : raceTable (coin a b) (coin b c) b b = 1 / 3 := by
    rw [raceTable_diag_eq _ _ hp.1 hq.1, agreementCell]
    have term (k : V) : max (coin a b k / coin a b b) (coin b c k / coin b c b) =
        (if k = a then 1 else 0) + (if k = b then 1 else 0) + (if k = c then 1 else 0) := by
      by_cases ka : k = a
      · simp [coin, ka, ab, ac]
      by_cases kb : k = b
      · simp [coin, kb, ab.symm, bc]
      by_cases kc : k = c
      · simp [coin, kc, bc.symm, ac.symm]
      simp [coin, ka, kb, kc]
    simp only [term, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    norm_num [coin]
  have row_a := pair.row a
  have row_b := pair.row b
  have col_b := pair.col b
  rw [Fintype.sum_eq_add b c bc fun y hy => right _ y hy] at row_a row_b
  rw [Fintype.sum_eq_add a b ab fun x hx => left x _ hx] at col_b
  rw [Fintype.sum_eq_add a b ab fun x hx => Finset.sum_eq_zero fun y _ => by
      rw [left x y hx, zero_mul],
    Fintype.sum_eq_add b c bc fun y hy => by rw [right a y hy, zero_mul],
    Fintype.sum_eq_add b c bc fun y hy => by rw [right b y hy, zero_mul]]
  simp only [coin, true_or, or_true, ite_true] at row_a row_b col_b
  have bc_cell : raceTable (coin a b) (coin b c) b c = 1 / 6 := by linarith
  have ab_cell : raceTable (coin a b) (coin b c) a b = 1 / 6 := by linarith
  have ac_cell : raceTable (coin a b) (coin b c) a c = 1 / 3 := by linarith
  rw [both, bc_cell, ab_cell, ac_cell]
  ring

/-- **Which distances a replay with Gumbel-max keeps small.** Let `N` be a real function of two
tokens that is zero at equal tokens. The mean of `N` between the token of the run and the token of
its replay is for all pairs of laws at most the mean for independent draws if and only if `N`
satisfies the triangle inequality. -/
theorem gumbel_close_iff [Inhabited V] (zero : ∀ a, N a a = 0) :
    (∀ p q : V → ℝ, IsProbVec p → IsProbVec q →
      ∫ z, N (draw p z) (draw q z) ∂clocks V ≤ ∑ a, ∑ b, p a * q b * N a b) ↔
    ∀ a b c, N a c ≤ N a b + N b c := by
  classical
  refine ⟨fun close => ?_, fun triangle p q hp hq => gumbel_close hp hq zero triangle⟩
  have rerun {a b c d : V} (ab : a ≠ b) (cd : c ≠ d) :
      ∑ x, ∑ y, coin a b x * coin c d y * N x y = (N a c + N a d + N b c + N b d) / 4 := by
    simp only [mul_assoc, ← Finset.mul_sum, sum_coin ab, sum_coin cd]
    ring
  have two {a b : V} (ab : a ≠ b) : 0 ≤ N a b + N b a := by
    have h := close _ _ (isProbVec_coin ab) (isProbVec_coin ab)
    simp only [zero, integral_zero, rerun ab ab] at h
    linarith
  intro a b c
  by_cases ab : a = b
  · rw [ab, zero, zero_add]
  by_cases bc : b = c
  · rw [bc, zero, add_zero]
  by_cases ac : a = c
  · rw [← ac, zero]
    exact two ab
  have h := close _ _ (isProbVec_coin ab) (isProbVec_coin bc)
  rw [integral_draw (isProbVec_coin ab) (isProbVec_coin bc), race_coins ab bc ac, rerun ab bc,
    zero] at h
  linarith

/-- **Worse at most as often as a rerun.** Tokens have scores. With Gumbel-max, the replay has a
lower score than the run with at most the probability that independent draws have. -/
theorem gumbel_worse_le [Inhabited V] {S : Type*} [LinearOrder S] (g : V → S) (hp : IsProbVec p)
    (hq : IsProbVec q) :
    (clocks V).real {z | g (draw q z) < g (draw p z)} ≤
      ∑ a, ∑ b, if g b < g a then p a * q b else 0 := by
  have close := gumbel_close (N := fun a b => if g b < g a then 1 else 0) hp hq (by simp)
    fun a b c => by
      by_cases ab : g b < g a
      · rw [ite_eq_left ab]
        split_ifs <;> norm_num
      · by_cases ac : g c < g a
        · simp [ab, ac, ac.trans_le (not_lt.mp ab)]
        · simp only [ab, ac, ite_false, zero_add]
          split_ifs <;> norm_num
  have pair := MeasurableFibres.prodMk (draw_measurableFibres p) (draw_measurableFibres q)
  have mean : ∫ z, (if g (draw q z) < g (draw p z) then (1 : ℝ) else 0) ∂clocks V =
      (clocks V).real {z | g (draw q z) < g (draw p z)} := by
    refine (integral_congr_ae (ae_of_all _ fun z => ?_)).trans
      (integral_indicator_one (pair.measurableSet_preimage {c | g c.2 < g c.1}))
    simp [indicator_apply]
  rw [← mean]
  simpa only [mul_ite, mul_one, mul_zero] using close

end Slopes

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Keep the token or redraw it

This section proves `KeepOrRedrawIsGumbel`. Let `Λ t = ∑ c, max (p c) (q c * t)`. The slope of `Λ` at
`t` is the mass `gain p q t` of `q` on the tokens that gain at `t`. So the threshold has the density
`gain p q t / Λ t ^ 2` on the positive numbers (`thresholdLaw`, `eq_thresholdLaw`). If the token `a`
is not kept, the fresh draw is `b` with probability `q b / gain p q t`. The factor `gain p q t`
cancels, and what remains is the integral over the slopes in `raceTable_eq_integral_slope`. Both
first tokens have the law `p`, so the pairs with two equal tokens agree, too.
-/

namespace WhichStep.Basic.Gumbel

open Filter MeasureTheory Set
open scoped Topology ENNReal
open Probability (IsProbVec isProbVec_restrictLaw restrictLaw restrictLaw_of_mem
  restrictLaw_of_not_mem toMeasure toMeasure_real_singleton)
open Sampling (IsCalibratedOn MeasurableFibres raceTable raceTable_coupling)
open OffDiagonal (density envelope integrable_density)

universe u v

noncomputable section

section Threshold

variable {V : Type*} [Fintype V] {p q : V → ℝ}

theorem mem_gainers {t : ℝ} {c : V} : c ∈ gainers p q t ↔ 0 < q c ∧ p c ≤ t * q c := by
  simp [gainers]

/-- The mass of `q` on the tokens that gain at the threshold `t`. -/
def gain (p q : V → ℝ) (t : ℝ) : ℝ := ∑ c ∈ gainers p q t, q c

theorem gain_nonneg (hq : ∀ c, 0 ≤ q c) (t : ℝ) : 0 ≤ gain p q t :=
  Finset.sum_nonneg fun c _ => hq c

theorem gain_le_one (hq : IsProbVec q) (t : ℝ) : gain p q t ≤ 1 :=
  (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun c _ _ => hq.1 c).trans_eq hq.2

omit [Fintype V] in
private theorem measurableSet_gains (c : V) : MeasurableSet {t : ℝ | 0 < q c ∧ p c ≤ t * q c} :=
  (MeasurableSet.const _).inter (measurableSet_le measurable_const (measurable_id.mul_const (q c)))

theorem measurable_gain : Measurable (gain p q) := by
  classical
  have e : gain p q = fun t => ∑ c, if 0 < q c ∧ p c ≤ t * q c then q c else 0 := by
    funext t
    rw [gain, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext c; simp [mem_gainers]) fun _ _ => rfl
  rw [e]
  exact Finset.measurable_fun_sum _ fun c _ =>
    Measurable.ite (measurableSet_gains c) measurable_const measurable_const

private theorem one_le_sum_max (hp : IsProbVec p) (t : ℝ) : 1 ≤ envelope p q t :=
  hp.2.symm.le.trans (Finset.sum_le_sum fun _ _ => le_max_left _ _)

private theorem le_sum_max (hq : IsProbVec q) (t : ℝ) : t ≤ envelope p q t :=
  calc t = ∑ c, q c * t := by rw [← Finset.sum_mul, hq.2, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun _ _ => le_max_right _ _

/-- The slope of the sum of maxima to the right of `x` is the mass of `q` on the tokens that gain
at `x`. -/
theorem hasDerivWithinAt_envelope (hq : ∀ c, 0 ≤ q c) (x : ℝ) :
    HasDerivWithinAt (envelope p q) (gain p q x) (Ioi x) x := by
  classical
  have term (c : V) : HasDerivWithinAt (fun t => max (p c) (q c * t))
      (if c ∈ gainers p q x then q c else 0) (Ioi x) x := by
    split_ifs with h
    · have le := (mem_gainers.mp h).2
      have line : HasDerivWithinAt (fun t => q c * t) (q c) (Ioi x) x := by
        simpa using ((hasDerivAt_id x).const_mul (q c)).hasDerivWithinAt
      refine line.congr (fun t ht => max_eq_right ?_) (max_eq_right (by linarith))
      linarith [mul_le_mul_of_nonneg_left (le_of_lt ht) (hq c)]
    · rcases (hq c).eq_or_lt with zero | pos
      · simpa [← zero] using hasDerivWithinAt_const x (Ioi x) (max (p c) 0)
      · have lt : q c * x < p c := by
          by_contra! le
          exact h (mem_gainers.mpr ⟨pos, by linarith⟩)
        have near : ∀ᶠ t in 𝓝 x, q c * t < p c :=
          ContinuousAt.eventually_lt (by fun_prop) (by fun_prop) lt
        exact ((hasDerivAt_const x (p c)).congr_of_eventuallyEq
          (near.mono fun t ht => max_eq_left ht.le)).hasDerivWithinAt
  have total := HasDerivWithinAt.fun_sum fun c (_ : c ∈ Finset.univ) => term c
  rwa [Finset.sum_ite_mem, Finset.univ_inter] at total

variable (p q) in
/-- The law of the threshold, given by its density on the positive numbers. -/
def thresholdLaw : Measure ℝ :=
  (volume.restrict (Ioi 0)).withDensity fun t => ENNReal.ofReal (gain p q t * density p q t)

private theorem density_nonneg' (t : ℝ) : 0 ≤ density p q t := one_div_nonneg.mpr (sq_nonneg _)

private theorem measurable_density' : Measurable (density p q) := by
  unfold density envelope
  fun_prop

private theorem integrableOn_gain (hp : IsProbVec p) (hq : IsProbVec q) :
    IntegrableOn (fun t => gain p q t * density p q t) (Ioi 0) := by
  refine (integrable_density p q hp.2 hq.2).mono'
    (measurable_gain.mul measurable_density').aestronglyMeasurable (ae_of_all _ fun t => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (gain_nonneg hq.1 t) (density_nonneg' t))]
  exact mul_le_of_le_one_left (density_nonneg' t) (gain_le_one hq t)

/-- The tails of the threshold's law. -/
theorem thresholdLaw_Ioi (hp : IsProbVec p) (hq : IsProbVec q) {t : ℝ} (ht : 0 ≤ t) :
    thresholdLaw p q (Ioi t) = ENNReal.ofReal (1 / ∑ c, max (p c) (t * q c)) := by
  have int := (integrableOn_gain hp hq).mono_set (Ioi_subset_Ioi ht)
  have ne (x : ℝ) : envelope p q x ≠ 0 := (zero_lt_one.trans_le (one_le_sum_max hp x)).ne'
  have cont : Continuous fun x => -(envelope p q x)⁻¹ :=
    (Continuous.inv₀ (by unfold envelope; fun_prop) ne).neg
  have slope (x : ℝ) : HasDerivWithinAt (fun x => -(envelope p q x)⁻¹)
      (gain p q x * density p q x) (Ioi x) x := by
    convert ((hasDerivWithinAt_envelope hq.1 x).inv (ne x)).neg using 1
    rw [density]
    ring
  have upto (R : ℝ) (hR : t ≤ R) : ∫ x in t..R, gain p q x * density p q x =
      (envelope p q t)⁻¹ - (envelope p q R)⁻¹ := by
    rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hR cont.continuousOn
      (fun x _ => slope x) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hR).mpr
        (int.mono_set Ioc_subset_Ioi_self))]
    ring
  have limit : Tendsto (fun R => (envelope p q t)⁻¹ - (envelope p q R)⁻¹) atTop
      (𝓝 ((envelope p q t)⁻¹ - 0)) :=
    tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
      (tendsto_atTop_mono (le_sum_max hq) tendsto_id))
  have value : ∫ x in Ioi t, gain p q x * density p q x = (envelope p q t)⁻¹ - 0 :=
    tendsto_nhds_unique (intervalIntegral_tendsto_integral_Ioi t int tendsto_id)
      (limit.congr' ((eventually_ge_atTop t).mono fun R hR => (upto R hR).symm))
  rw [thresholdLaw, withDensity_apply _ measurableSet_Ioi, Measure.restrict_restrict
    measurableSet_Ioi, inter_eq_left.mpr (Ioi_subset_Ioi ht), ← ofReal_integral_eq_lintegral_ofReal
      int (ae_of_all _ fun x => mul_nonneg (gain_nonneg hq.1 x) (density_nonneg' x)), value,
    sub_zero, one_div]
  simp only [envelope, mul_comm]

private theorem sum_max_zero (hp : IsProbVec p) : 1 / ∑ c, max (p c) (0 * q c) = 1 := by
  simp [max_eq_left (hp.1 _), hp.2]

theorem isProbabilityMeasure_thresholdLaw (hp : IsProbVec p) (hq : IsProbVec q) :
    IsProbabilityMeasure (thresholdLaw p q) := by
  have all : thresholdLaw p q univ = thresholdLaw p q (Ioi 0) := by
    rw [thresholdLaw, withDensity_apply _ .univ, withDensity_apply _ measurableSet_Ioi,
      Measure.restrict_univ, Measure.restrict_restrict measurableSet_Ioi, inter_self]
  exact ⟨by rw [all, thresholdLaw_Ioi hp hq le_rfl, sum_max_zero hp, ENNReal.ofReal_one]⟩

/-- The tails determine the law of the threshold. -/
theorem eq_thresholdLaw (hp : IsProbVec p) (hq : IsProbVec q) {ν : Measure ℝ}
    [IsProbabilityMeasure ν] (law : IsThresholdLaw p q ν) : ν = thresholdLaw p q := by
  have := isProbabilityMeasure_thresholdLaw hp hq
  have tail (t : ℝ) (ht : 0 ≤ t) : ν (Ioi t) = thresholdLaw p q (Ioi t) := by
    rw [thresholdLaw_Ioi hp hq ht, ← law t ht, ofReal_measureReal]
  have same (t : ℝ) : ν (Ioi t) = thresholdLaw p q (Ioi t) := by
    rcases le_or_gt 0 t with ht | ht
    · exact tail t ht
    · have one {ρ : Measure ℝ} [IsProbabilityMeasure ρ] (h : ρ (Ioi 0) = 1) : ρ (Ioi t) = 1 :=
        le_antisymm prob_le_one (h ▸ measure_mono (Ioi_subset_Ioi ht.le))
      have full : thresholdLaw p q (Ioi 0) = 1 := by
        rw [thresholdLaw_Ioi hp hq le_rfl, sum_max_zero hp, ENNReal.ofReal_one]
      rw [one ((tail 0 le_rfl).trans full), one full]
  refine Measure.ext_of_Iic _ _ fun t => ?_
  rw [← compl_Ioi, prob_compl_eq_one_sub measurableSet_Ioi,
    prob_compl_eq_one_sub measurableSet_Ioi, same]

end Threshold

/-! ### The recipe -/

section Recipe

variable {V : Type u} [Fintype V] [DecidableEq V] {p q : V → ℝ} {U : Type v} [MeasurableSpace U]
  {κ : Measure U} {S : (V → ℝ) → U → V}

private theorem measurableSet_recipe (fib : ∀ r, MeasurableFibres (S r)) (a b : V) :
    MeasurableSet {x : ℝ × U | keepOrRedraw S p q a x.1 x.2 = b} := by
  have e : {x : ℝ × U | keepOrRedraw S p q a x.1 x.2 = b} = ⋃ M : Finset V,
      {t | gainers p q t = M} ×ˢ {x | (if a ∈ M then a else S (restrictLaw q M) x) = b} := by
    ext x
    refine Iff.trans ?_ mem_iUnion.symm
    exact ⟨fun h => ⟨_, rfl, h⟩, fun ⟨M, hM, h⟩ => by subst hM; exact h⟩
  rw [e]
  refine .iUnion fun M => .prod ?_ ?_
  · have cut : {t | gainers p q t = M} = ⋂ c, {t | 0 < q c ∧ p c ≤ t * q c ↔ c ∈ M} := by
      ext t
      refine Iff.trans ?_ mem_iInter.symm
      exact Finset.ext_iff.trans (forall_congr' fun c => iff_congr mem_gainers Iff.rfl)
    rw [cut]
    exact .iInter fun c => (measurableSet_gains c).iff (.const _)
  · by_cases ha : a ∈ M
    · simp only [ha, ite_true]
      exact .const _
    · simp only [ha, ite_false]
      exact fib _ b

/-- The probability that the recipe replaces the token `a` by another token `b`. -/
private theorem redraw_prob (hp : IsProbVec p) (hq : IsProbVec q) [IsProbabilityMeasure κ]
    (fib : ∀ r, MeasurableFibres (S r)) (cal : IsCalibratedOn {r | IsProbVec r} κ S) {a b : V}
    (ne : a ≠ b) (pa : 0 < p a) :
    ((thresholdLaw p q).prod κ) {x | keepOrRedraw S p q a x.1 x.2 = b} =
      ENNReal.ofReal
        (q b * ∫ t in {t | 0 < t ∧ p b ≤ q b * t ∧ q a * t < p a}, density p q t) := by
  let A : Set ℝ := {t | p b ≤ q b * t ∧ q a * t < p a}
  have mA : MeasurableSet A :=
    (measurableSet_le measurable_const (measurable_const_mul (q b))).inter
      (measurableSet_lt (measurable_const_mul (q a)) measurable_const)
  have m := measurableSet_recipe (p := p) (q := q) fib a b
  have value (t : ℝ) : ENNReal.ofReal (gain p q t * density p q t) *
      κ (Prod.mk t ⁻¹' {x | keepOrRedraw S p q a x.1 x.2 = b}) =
        ENNReal.ofReal (A.indicator (fun t => q b * density p q t) t) := by
    have slice : Prod.mk t ⁻¹' {x : ℝ × U | keepOrRedraw S p q a x.1 x.2 = b} =
        {x | keepOrRedraw S p q a t x = b} := rfl
    rw [slice]
    by_cases ha : a ∈ gainers p q t
    · have out : t ∉ A := fun h => by linarith [(mem_gainers.mp ha).2, h.2]
      simp [keepOrRedraw, ha, ne, indicator_of_notMem out]
    have lose : q a * t < p a := by
      by_contra! le
      rcases (hq.1 a).eq_or_lt with zero | pos
      · rw [← zero, zero_mul] at le
        exact pa.not_ge le
      · exact ha (mem_gainers.mpr ⟨pos, by linarith⟩)
    simp only [keepOrRedraw, ha, ite_false]
    rcases (gain_nonneg hq.1 t).eq_or_lt with zero | pos
    · have none : A.indicator (fun t => q b * density p q t) t = 0 := by
        by_cases hb : t ∈ A
        · have qb : q b = 0 := by
            by_contra ne0
            have mem : b ∈ gainers p q t :=
              mem_gainers.mpr ⟨(hq.1 b).lt_of_ne' ne0, by linarith [hb.1]⟩
            have := Finset.single_le_sum (fun c _ => hq.1 c) mem
            exact ne0 (le_antisymm (this.trans_eq zero.symm) (hq.1 b))
          rw [indicator_of_mem hb, qb, zero_mul]
        · exact indicator_of_notMem hb _
      rw [← zero, zero_mul, ENNReal.ofReal_zero, zero_mul, none, ENNReal.ofReal_zero]
    · have law := cal _ (isProbVec_restrictLaw hq.1 pos) b
      rw [← ofReal_measureReal, law, ← ENNReal.ofReal_mul
        (mul_nonneg pos.le (density_nonneg' t))]
      congr 1
      by_cases hb : b ∈ gainers p q t
      · have mem : t ∈ A := ⟨by linarith [(mem_gainers.mp hb).2], lose⟩
        rw [restrictLaw_of_mem q hb, indicator_of_mem mem]
        have : gain p q t ≠ 0 := pos.ne'
        change gain p q t * density p q t * (q b / gain p q t) = _
        field_simp
      · rw [restrictLaw_of_not_mem q hb, mul_zero]
        by_cases mem : t ∈ A
        · have qb : q b = 0 := by
            by_contra ne0
            exact hb (mem_gainers.mpr ⟨(hq.1 b).lt_of_ne' ne0, by linarith [mem.1]⟩)
          rw [indicator_of_mem mem, qb, zero_mul]
        · rw [indicator_of_notMem mem]
  have int : IntegrableOn (fun t => q b * density p q t) (Ioi 0) :=
    (integrable_density p q hp.2 hq.2).const_mul (q b)
  have dens : Measurable fun t => ENNReal.ofReal (gain p q t * density p q t) :=
    (measurable_gain.mul measurable_density').ennreal_ofReal
  rw [Measure.prod_apply m, thresholdLaw, lintegral_withDensity_eq_lintegral_mul _ dens
    (measurable_measure_prodMk_left m)]
  simp only [Pi.mul_apply, value]
  rw [← ofReal_integral_eq_lintegral_ofReal (int.indicator mA) (ae_of_all _ fun t =>
    indicator_nonneg (fun t _ => mul_nonneg (hq.1 b) (density_nonneg' t)) t),
    setIntegral_indicator mA, integral_const_mul]
  rfl

theorem keepOrRedrawIsGumbel : KeepOrRedrawIsGumbel.{u, v} := by
  intro V _ _ _ _ p q hp hq
  have prob := isProbabilityMeasure_thresholdLaw hp hq
  refine ⟨⟨thresholdLaw p q, prob, fun t ht => ?_⟩, ?_⟩
  · rw [measureReal_def, thresholdLaw_Ioi hp hq ht, ENNReal.toReal_ofReal]
    exact one_div_nonneg.mpr (Finset.sum_nonneg fun c _ => le_max_of_le_left (hp.1 c))
  intro ν _ law U _ κ _ S fib cal
  obtain rfl := eq_thresholdLaw hp hq law
  have cell (a b : V) : ((toMeasure p hp).prod ((thresholdLaw p q).prod κ)).real
      {x | x.1 = a ∧ keepOrRedraw S p q x.1 x.2.1 x.2.2 = b} =
        p a * ((thresholdLaw p q).prod κ).real {x | keepOrRedraw S p q a x.1 x.2 = b} := by
    have e : {x : V × ℝ × U | x.1 = a ∧ keepOrRedraw S p q x.1 x.2.1 x.2.2 = b} =
        {a} ×ˢ {x | keepOrRedraw S p q a x.1 x.2 = b} := by
      ext ⟨c, x⟩
      exact ⟨fun ⟨h, h'⟩ => ⟨h, h ▸ h'⟩, fun ⟨h, h'⟩ => ⟨h, (h : c = a) ▸ h'⟩⟩
    rw [e, measureReal_prod_prod, toMeasure_real_singleton]
  have off {a b : V} (ne : a ≠ b) : p a * ((thresholdLaw p q).prod κ).real
      {x | keepOrRedraw S p q a x.1 x.2 = b} = raceTable p q a b := by
    rw [raceTable_eq_integral_slope hp hq ne]
    rcases (hp.1 a).eq_or_lt with pa | pa
    · rw [← pa]
      ring
    · rw [measureReal_def, redraw_prob hp hq fib cal ne pa, ENNReal.toReal_ofReal, mul_assoc]
      exact mul_nonneg (hq.1 b) (setIntegral_nonneg_of_ae (ae_of_all _ density_nonneg'))
  intro a b
  rw [cell]
  by_cases ab : a = b
  swap
  · exact off ab
  subst ab
  have sum : ∑ b, ((thresholdLaw p q).prod κ).real {x | keepOrRedraw S p q a x.1 x.2 = b} = 1 := by
    have all : ⋃ b, {x : ℝ × U | keepOrRedraw S p q a x.1 x.2 = b} = univ :=
      iUnion_eq_univ_iff.mpr fun x => ⟨_, rfl⟩
    rw [← measureReal_iUnion_fintype (fun b c bc => disjoint_left.mpr fun x h h' =>
      bc (Eq.trans (Eq.symm h) h')) fun b => measurableSet_recipe fib a b, all, probReal_univ]
  have row := (raceTable_coupling p q hp hq).row a
  have split := congrArg (p a * ·) sum
  simp only [mul_one, Finset.mul_sum] at split
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at row split
  have rest : ∑ b ∈ Finset.univ.erase a, p a * ((thresholdLaw p q).prod κ).real
      {x | keepOrRedraw S p q a x.1 x.2 = b} = ∑ b ∈ Finset.univ.erase a, raceTable p q a b :=
    Finset.sum_congr rfl fun b hb => off (Finset.ne_of_mem_erase hb).symm
  linarith

end Recipe

end

end WhichStep.Basic.Gumbel

end

section

/-! ## Gumbel-max keeps replays close over many steps

Suppose the next-token law depends only on the last token and the position. From histories
of equal length, the expected distance between the last tokens of a run and its replay is at
most the value for independent runs. The distance need only vanish on equal tokens and satisfy
the triangle inequality. When success is determined by the last token, the chance of failure
followed by rescue is at most the product of the marginal probabilities.
-/

namespace WhichStep.Basic.Gumbel

open MeasureTheory Set
open Decision (integrable_comp_of_measurableFibres integral_comp_eq_sum_fibres)
open Probability (IsRowStochastic)
open Sampling (MeasurableFibres clocks draw draw_law draw_measurableFibres)
open Sequence (TokenKernel measurableFibres_rollout rollout rollout_succ tapeLaw tapeLaw_succ)

noncomputable section

variable {V U : Type*} {s : List V → U → V}

/-- The last token of a run that has the token `a` after `h` and then goes on for `m` steps. -/
private def lastAfter (s : List V → U → V) (h : List V) (m : ℕ) (a : V) (v : Fin m → U) : V :=
  (Fin.cons a (rollout s (h ++ [a]) m v) : Fin (m + 1) → V) (Fin.last m)

private theorem rollout_last (h : List V) (m : ℕ) (u : Fin (m + 1) → U) :
    rollout s h (m + 1) u (Fin.last m) = lastAfter s h m (s h (u 0)) (Fin.tail u) :=
  rfl

/-- If each step reads only the last token and the position, then so does the rest of the run. -/
private theorem lastAfter_congr
    (memory : ∀ (h h' : List V) (a : V), h.length = h'.length → s (h ++ [a]) = s (h' ++ [a]))
    {h h' : List V} (len : h.length = h'.length) (m : ℕ) (a : V) (v : Fin m → U) :
    lastAfter s h m a v = lastAfter s h' m a v := by
  have runs (n : ℕ) : ∀ (h h' : List V) (a : V) (v : Fin n → U), h.length = h'.length →
      rollout s (h ++ [a]) n v = rollout s (h' ++ [a]) n v := by
    induction n with
    | zero => exact fun _ _ _ _ _ => rfl
    | succ n ih =>
      intro h h' a v len
      rw [rollout_succ, rollout_succ, memory h h' a len, ih _ (h' ++ [a]) _ _ (by simp [len])]
  rw [lastAfter, lastAfter, runs m h h' a v len]

variable [Fintype V] [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]
  {N : V → V → ℝ}

private theorem measurableFibres_lastAfter (fibres : ∀ h, MeasurableFibres (s h)) (h : List V)
    (m : ℕ) (a : V) : MeasurableFibres (lastAfter s h m a) := fun b =>
  (measurableFibres_rollout s fibres (h ++ [a]) m).measurableSet_preimage
    {x | (Fin.cons a x : Fin (m + 1) → V) (Fin.last m) = b}

private theorem integrable_pair {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsFiniteMeasure ν] {σ τ : Ω → V} (hσ : MeasurableFibres σ) (hτ : MeasurableFibres τ)
    (N : V → V → ℝ) : Integrable (fun z => N (σ z) (τ z)) ν :=
  integrable_comp_of_measurableFibres (MeasurableFibres.prodMk hσ hτ) fun c => N c.1 c.2

/-- The first coordinate of the noise can be averaged last. -/
private theorem integral_tape_succ {A : Type*} [Fintype A] {σ : U → A} (fib : MeasurableFibres σ)
    {m : ℕ} {F : A → (Fin m → U) → ℝ} (int : ∀ a, Integrable (F a) (tapeLaw μ m)) :
    ∫ u, F (σ (u 0)) (Fin.tail u) ∂tapeLaw μ (m + 1) =
      ∫ z, ∫ v, F (σ z) v ∂tapeLaw μ m ∂μ := by
  classical
  have joint : Integrable (fun w : U × (Fin m → U) => F (σ w.1) w.2) (μ.prod (tapeLaw μ m)) := by
    have eq : (fun w : U × (Fin m → U) => F (σ w.1) w.2) =
        fun w => ∑ a, {z | σ z = a}.indicator (fun _ => (1 : ℝ)) w.1 * F a w.2 := by
      funext w
      simp [indicator_apply]
    rw [eq]
    exact integrable_finsetSum _ fun a _ =>
      ((integrable_const (1 : ℝ)).indicator (fib a)).mul_prod (int a)
  rw [← integral_prod _ joint,
    ← (tapeLaw_succ μ m).integral_comp' fun w => F (σ w.1) w.2]
  rfl

/-- The mean of a function of the last token, split at the first token. -/
private theorem integral_last {K : TokenKernel V} (fibres : ∀ h, MeasurableFibres (s h))
    (law : ∀ h a, μ.real {z | s h z = a} = K h a) (g : V → ℝ) (h : List V) (m : ℕ) :
    ∫ u, g (rollout s h (m + 1) u (Fin.last m)) ∂tapeLaw μ (m + 1) =
      ∑ a, K h a * ∫ v, g (lastAfter s h m a v) ∂tapeLaw μ m := by
  simp only [rollout_last]
  rw [integral_tape_succ (F := fun a v => g (lastAfter s h m a v)) (fibres h) fun a =>
      integrable_comp_of_measurableFibres (measurableFibres_lastAfter fibres h m a) g,
    integral_comp_eq_sum_fibres (fibres h) fun a => ∫ v, g (lastAfter s h m a v) ∂tapeLaw μ m]
  simp only [law]

/-- **Any number of steps.** Two runs with Gumbel-max start after the histories `h` and `h'` of
equal length. The law of each next token depends only on the last token and on the position. Let
`N` be zero at equal tokens and satisfy the triangle inequality. If the two runs read the same
noise, then the mean of `N` between their last tokens is at most its mean for two runs with
independent noises. -/
theorem gumbel_close_rollout [Inhabited V] {K : TokenKernel V} (hK : IsRowStochastic K)
    (memory : ∀ (h h' : List V) (a : V), h.length = h'.length → K (h ++ [a]) = K (h' ++ [a]))
    (zero : ∀ a, N a a = 0) (triangle : ∀ a b c, N a c ≤ N a b + N b c) (m : ℕ) {h h' : List V}
    (len : h.length = h'.length) :
    ∫ u, N (rollout (fun g => draw (K g)) h (m + 1) u (Fin.last m))
        (rollout (fun g => draw (K g)) h' (m + 1) u (Fin.last m)) ∂tapeLaw (clocks V) (m + 1) ≤
      ∫ u, ∫ u', N (rollout (fun g => draw (K g)) h (m + 1) u (Fin.last m))
        (rollout (fun g => draw (K g)) h' (m + 1) u' (Fin.last m))
          ∂tapeLaw (clocks V) (m + 1) ∂tapeLaw (clocks V) (m + 1) := by
  let s : List V → (V → ℝ) → V := fun g => draw (K g)
  have fibres (g : List V) : MeasurableFibres (s g) := draw_measurableFibres (K g)
  have law (g : List V) (a : V) : (clocks V).real {z | s g z = a} = K g a := draw_law _ (hK g) a
  have memory' (h h' : List V) (a : V) (len : h.length = h'.length) :
      s (h ++ [a]) = s (h' ++ [a]) := congrArg draw (memory h h' a len)
  -- one more step in front
  have step (m : ℕ) (rest : ∀ (h h' : List V) (a b : V), h.length = h'.length →
      ∫ v, N (lastAfter s h m a v) (lastAfter s h' m b v) ∂tapeLaw (clocks V) m ≤
        ∫ v, ∫ v', N (lastAfter s h m a v) (lastAfter s h' m b v')
          ∂tapeLaw (clocks V) m ∂tapeLaw (clocks V) m) (h h' : List V)
      (len : h.length = h'.length) :
      ∫ u, N (rollout s h (m + 1) u (Fin.last m)) (rollout s h' (m + 1) u (Fin.last m))
          ∂tapeLaw (clocks V) (m + 1) ≤
        ∫ u, ∫ u', N (rollout s h (m + 1) u (Fin.last m)) (rollout s h' (m + 1) u' (Fin.last m))
          ∂tapeLaw (clocks V) (m + 1) ∂tapeLaw (clocks V) (m + 1) := by
    have fib (g : List V) (a : V) := measurableFibres_lastAfter fibres g m a
    let W (a b : V) : ℝ := ∫ v, N (lastAfter s h m a v) (lastAfter s h m b v) ∂tapeLaw (clocks V) m
    have shared : ∫ u, N (rollout s h (m + 1) u (Fin.last m)) (rollout s h' (m + 1) u (Fin.last m))
        ∂tapeLaw (clocks V) (m + 1) = ∫ z, W (draw (K h) z) (draw (K h') z) ∂clocks V := by
      simp only [rollout_last]
      rw [integral_tape_succ (σ := fun z => (s h z, s h' z))
        (F := fun c v => N (lastAfter s h m c.1 v) (lastAfter s h' m c.2 v))
        (MeasurableFibres.prodMk (fibres h) (fibres h')) fun c =>
          integrable_pair (fib h c.1) (fib h' c.2) N]
      simp only [W, lastAfter_congr memory' len.symm]
      rfl
    have rerun : ∫ u, ∫ u', N (rollout s h (m + 1) u (Fin.last m))
        (rollout s h' (m + 1) u' (Fin.last m))
          ∂tapeLaw (clocks V) (m + 1) ∂tapeLaw (clocks V) (m + 1) =
        ∑ a, ∑ b, K h a * K h' b * ∫ v, ∫ v', N (lastAfter s h m a v) (lastAfter s h' m b v')
          ∂tapeLaw (clocks V) m ∂tapeLaw (clocks V) m := by
      rw [integral_last fibres law (fun c => ∫ u', N c (rollout s h' (m + 1) u' (Fin.last m))
        ∂tapeLaw (clocks V) (m + 1))]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [integral_last fibres law]
      rw [integral_finsetSum _ fun b _ => integrable_comp_of_measurableFibres (fib h a)
        fun c => K h' b * ∫ v', N c (lastAfter s h' m b v') ∂tapeLaw (clocks V) m, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [integral_const_mul, mul_assoc]
    rw [shared, rerun]
    refine (gumbel_close (N := W) (hK h) (hK h') (fun a => ?_) fun a b c => ?_).trans ?_
    · simp only [W, zero, integral_zero]
    · rw [← integral_add (integrable_pair (fib h a) (fib h b) N)
        (integrable_pair (fib h b) (fib h c) N)]
      exact integral_mono (integrable_pair (fib h a) (fib h c) N)
        ((integrable_pair (fib h a) (fib h b) N).add (integrable_pair (fib h b) (fib h c) N))
        fun v => triangle _ _ _
    · refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_left ?_ (mul_nonneg ((hK h).1 a) ((hK h').1 b))
      refine le_trans (le_of_eq ?_) (rest h h' a b len)
      simp only [W, lastAfter_congr memory' len.symm]
  refine step m ?_ h h' len
  clear len
  induction m with
  | zero =>
    intro h h' a b _
    simp [lastAfter]
  | succ m ih =>
    intro h h' a b len
    exact step m ih (h ++ [a]) (h' ++ [b]) (by simp [len])

/-- **A change rescues no larger share than a rerun.** Success means that the last token lies in
`S`. In the setting of `gumbel_close_rollout`, the chance that the run fails and its replay
succeeds is at most the product of the chance that the run fails and the chance that the replay
succeeds. -/
theorem gumbel_rescue_le_mul [Inhabited V] {K : TokenKernel V} (hK : IsRowStochastic K)
    (memory : ∀ (h h' : List V) (a : V), h.length = h'.length → K (h ++ [a]) = K (h' ++ [a]))
    (S : Set V) (m : ℕ) {h h' : List V} (len : h.length = h'.length) :
    (tapeLaw (clocks V) (m + 1)).real
        {u | rollout (fun g => draw (K g)) h (m + 1) u (Fin.last m) ∉ S ∧
          rollout (fun g => draw (K g)) h' (m + 1) u (Fin.last m) ∈ S} ≤
      (tapeLaw (clocks V) (m + 1)).real
          {u | rollout (fun g => draw (K g)) h (m + 1) u (Fin.last m) ∉ S} *
        (tapeLaw (clocks V) (m + 1)).real
          {u | rollout (fun g => draw (K g)) h' (m + 1) u (Fin.last m) ∈ S} := by
  classical
  let last (h : List V) (u : Fin (m + 1) → V → ℝ) : V :=
    rollout (fun g => draw (K g)) h (m + 1) u (Fin.last m)
  have event (h : List V) (A : Set V) : MeasurableSet {u | last h u ∈ A} :=
    (measurableFibres_rollout (fun g => draw (K g)) (fun g => draw_measurableFibres (K g)) h
      (m + 1)).measurableSet_preimage {x | x (Fin.last m) ∈ A}
  have close := gumbel_close_rollout (N := fun a b => Sᶜ.indicator 1 a * S.indicator 1 b) hK memory
    (fun a => by by_cases a ∈ S <;> simp [*])
    (fun a b c => by by_cases a ∈ S <;> by_cases b ∈ S <;> by_cases c ∈ S <;> simp [*]) m len
  have both : ∫ u, Sᶜ.indicator (1 : V → ℝ) (last h u) * S.indicator 1 (last h' u)
      ∂tapeLaw (clocks V) (m + 1) =
        (tapeLaw (clocks V) (m + 1)).real {u | last h u ∉ S ∧ last h' u ∈ S} := by
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans
      (integral_indicator_one ((event h Sᶜ).inter (event h' S)))
    by_cases ha : last h u ∈ S <;> by_cases hb : last h' u ∈ S <;> simp [ha, hb]
  have one (h : List V) (A : Set V) : ∫ u, A.indicator (1 : V → ℝ) (last h u)
      ∂tapeLaw (clocks V) (m + 1) = (tapeLaw (clocks V) (m + 1)).real {u | last h u ∈ A} :=
    integral_indicator_one (event h A)
  change ∫ u, Sᶜ.indicator (1 : V → ℝ) (last h u) * S.indicator 1 (last h' u)
      ∂tapeLaw (clocks V) (m + 1) ≤ ∫ u, ∫ u', Sᶜ.indicator (1 : V → ℝ) (last h u) *
        S.indicator 1 (last h' u') ∂tapeLaw (clocks V) (m + 1) ∂tapeLaw (clocks V) (m + 1) at close
  simp only [both, integral_const_mul, integral_mul_const, one] at close
  exact close

end

end WhichStep.Basic.Gumbel

end
