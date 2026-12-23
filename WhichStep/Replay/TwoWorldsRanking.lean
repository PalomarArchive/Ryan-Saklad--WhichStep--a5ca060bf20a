module

public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Replay.TwoWorldsRange

/-! # One uniform number per step ranks the last two steps

A step that ranks the tokens by a score and reads one uniform number gives every history its own
law and every pair of histories the same joint behaviour: for each threshold, the events that the
score exceeds it are nested. So one step is best for all pairs of histories at once.

* `HasBestLaws`: a set of laws has, for every score, one law that gives all upper sets of the
  score their largest chance. A single law has this property, and so has the set of all laws that
  are at most a law divided by a positive number (`hasBestLaws_rowEnvelope`).
* `exists_ranking_pairLow`, `exists_ranking_pairHigh`: let the question be that the first run fails
  and the second succeeds, and let at most two tokens be left. Then answers that rank the tokens
  with one uniform number attain the lower end and the upper end of the recursion at all pairs of
  histories at once.
* `exists_table_of_answers`: answers that read one noise have a law of tables.
* `pairLow_bits`, `pairHigh_bits`, `pairMean_rankedBits`: for bits with rational chances, the two
  ends of the recursion and the mean under a sampler that ranks its bits are finite computations.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Bounds (rowEnvelope)
open Basic.Probability (IsCoupling IsProbVec IsRowStochastic bernoulliVec bernoulliVec_apply_false
  bernoulliVec_apply_true eventMass eventMass_compl_eq eventMass_def eventMass_le_one
  isProbVec_bernoulliVec pushMass)
open Basic.Sampling (IsCalibrated MeasurableFibres ae_mem_Ico_uniformRank inverseCDF inverseCDF_law
  inverseCDF_measurableFibres inverseCDF_monotoneOn measurableSet_mem_of_fibres
  measureReal_mem_eq_eventMass measureReal_pair_mem_eq_eventMass sharedNoiseTable uniformRank
  uniformRank_real_Ici uniformRank_real_Ico_eq_max uniformRank_real_Iio)
open Basic.Sequence (TokenKernel)
open Basic.Compatibility (pairMass tablePolytope)

universe u

/-! ### Sums over thresholds -/

section Thresholds

/-- A weighted sum of lengths of intervals is the integral over all points of the weight of the
intervals that contain the point. So it is monotone in these weights. -/
private theorem sum_mul_length_le {ι : Type*} [Fintype ι] {R J lo hi : ι → ℝ}
    (le : ∀ c, eventMass R {i | c ∈ Ico (lo i) (hi i)} ≤
      eventMass J {i | c ∈ Ico (lo i) (hi i)}) :
    ∑ i, R i * max (hi i - lo i) 0 ≤ ∑ i, J i * max (hi i - lo i) 0 := by
  classical
  have int (M : ι → ℝ) (i : ι) :
      Integrable fun c => M i * (Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) c :=
    ((integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (C := (1 : ℝ))
      (by simp))).const_mul _
  have point (M : ι → ℝ) : (fun c => eventMass M {i | c ∈ Ico (lo i) (hi i)}) =
      fun c => ∑ i, M i * (Ico (lo i) (hi i)).indicator (1 : ℝ → ℝ) c := by
    funext c
    rw [eventMass_def]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : c ∈ Ico (lo i) (hi i)
    · rw [indicator_of_mem h, ite_eq_left (show i ∈ {i | c ∈ Ico (lo i) (hi i)} from h)]
      simp
    · rw [indicator_of_notMem h, ite_eq_right (show i ∉ {i | c ∈ Ico (lo i) (hi i)} from h)]
      simp
  have eq (M : ι → ℝ) : ∑ i, M i * max (hi i - lo i) 0 =
      ∫ c, eventMass M {i | c ∈ Ico (lo i) (hi i)} := by
    rw [point, integral_finsetSum _ fun i _ => int M i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_indicator_one measurableSet_Ico, Real.volume_real_Ico]
  have integrable (M : ι → ℝ) : Integrable fun c => eventMass M {i | c ∈ Ico (lo i) (hi i)} := by
    rw [point]
    exact integrable_finsetSum _ fun i _ => int M i
  rw [eq, eq]
  exact integral_mono (integrable R) (integrable J) le

/-- Two sets of numbers that both contain, with a number in `[0, 1)`, all smaller numbers in
`[0, 1)` are nested there. So a uniform number is in both with the smaller of the two chances. -/
private theorem uniformRank_real_inter {A B : Set ℝ}
    (hA : ∀ z ∈ A, z ∈ Ico (0 : ℝ) 1 → ∀ w ∈ Ico (0 : ℝ) 1, w ≤ z → w ∈ A)
    (hB : ∀ z ∈ B, z ∈ Ico (0 : ℝ) 1 → ∀ w ∈ Ico (0 : ℝ) 1, w ≤ z → w ∈ B) :
    uniformRank.real (A ∩ B) = min (uniformRank.real A) (uniformRank.real B) := by
  have nested : (∀ z ∈ Ico (0 : ℝ) 1, z ∈ A → z ∈ B) ∨ (∀ z ∈ Ico (0 : ℝ) 1, z ∈ B → z ∈ A) := by
    by_contra h
    push Not at h
    obtain ⟨⟨z, hz, hzA, hzB⟩, w, hw, hwB, hwA⟩ := h
    rcases le_total z w with le | le
    · exact hzB (hB w hwB hw z hz le)
    · exact hwA (hA z hzA hz w hw le)
  rcases nested with h | h
  · have eq : uniformRank.real (A ∩ B) = uniformRank.real A := by
      refine measureReal_congr ?_
      filter_upwards [ae_mem_Ico_uniformRank] with z hz
      exact ⟨fun hzAB => hzAB.1, fun hzA => ⟨hzA, h z hz hzA⟩⟩
    rw [eq, min_eq_left]
    rw [← eq]
    exact measureReal_mono inter_subset_right
  · have eq : uniformRank.real (A ∩ B) = uniformRank.real B := by
      refine measureReal_congr ?_
      filter_upwards [ae_mem_Ico_uniformRank] with z hz
      exact ⟨fun hzAB => hzAB.2, fun hzB => ⟨h z hz hzB, hzB⟩⟩
    rw [eq, min_eq_right]
    rw [← eq]
    exact measureReal_mono inter_subset_left

end Thresholds

variable {V : Type u} [Fintype V]

/-! ### Best laws and ranked answers -/

/-- A set of laws has best laws: for every score `x` some law of the set gives every upper set of
the score the largest chance that the laws of the set allow. An upper set contains, with a token,
all tokens with the same or a higher score. -/
structure HasBestLaws (P : Set (V → ℝ)) : Prop where
  /-- The members of the set are probability vectors. -/
  prob : ∀ p ∈ P, IsProbVec p
  /-- For every score one law is best for all upper sets of the score. -/
  best : ∀ x : V → ℝ, ∃ p ∈ P, ∀ p' ∈ P, ∀ A : Set V,
    (∀ b ∈ A, ∀ b', x b ≤ x b' → b' ∈ A) → eventMass p' A ≤ eventMass p A

/-- A single law is the best law of its set. -/
theorem hasBestLaws_singleton {p : V → ℝ} (hp : IsProbVec p) : HasBestLaws {p} where
  prob q hq := by rwa [mem_singleton_iff.mp hq]
  best _ := ⟨p, rfl, fun q hq _ _ => by rw [mem_singleton_iff.mp hq]⟩

/-- **Ranking.** Every probability vector is the law of an answer that reads one uniform number
and whose score falls as the number grows. -/
theorem exists_ranked_answer {p : V → ℝ} (hp : IsProbVec p) (x : V → ℝ) :
    ∃ e : ℝ → V, MeasurableFibres e ∧ IsCalibrated uniformRank e p ∧
      AntitoneOn (fun z => x (e z)) (Ico 0 1) := by
  have hV : Nonempty V := hp.nonempty
  let σ : Fin (Fintype.card V - 1 + 1) ≃ V :=
    (finCongr (Nat.sub_add_cancel Fintype.card_pos)).trans (Fintype.equivFin V).symm
  let τ : Fin (Fintype.card V - 1 + 1) ≃ V := (Tuple.sortDesc (x ∘ σ)).trans σ
  have anti : Antitone (x ∘ τ) := Tuple.antitone_sortDesc (x ∘ σ)
  have hq : IsProbVec (p ∘ τ) := hp.comp_equiv τ
  have fibre (b : V) : {z | τ (inverseCDF (p ∘ τ) z) = b} =
      {z | inverseCDF (p ∘ τ) z = τ.symm b} := by
    ext z
    exact τ.eq_symm_apply.symm
  refine ⟨fun z => τ (inverseCDF (p ∘ τ) z), fun b => ?_, fun b => ?_,
    fun z hz w hw le => anti (inverseCDF_monotoneOn _ hq hz hw le)⟩
  · rw [fibre]
    exact inverseCDF_measurableFibres _ hq.nonneg _
  · rw [fibre, inverseCDF_law _ hq]
    simp

/-- **Best parts of a law.** The laws that are at most `q` divided by `α` have best laws: take the
part of `q` of mass `α` with the highest scores. -/
theorem hasBestLaws_rowEnvelope {q : V → ℝ} (hq : IsProbVec q) {α : ℝ} (pos : 0 < α)
    (le : α ≤ 1) : HasBestLaws (rowEnvelope q α) where
  prob p hp := ⟨fun b => (hp.1 b).1, hp.2⟩
  best x := by
    obtain ⟨e, fibres, law, anti⟩ := exists_ranked_answer hq x
    have win : uniformRank.real (Iio α) = α := uniformRank_real_Iio pos.le le
    let ν : Measure ℝ := uniformRank.restrict (Iio α)
    have mass (A : Set V) : eventMass (fun b => ν.real {z | e z = b} / α) A =
        uniformRank.real ({z | e z ∈ A} ∩ Iio α) / α := by
      have key := measureReal_mem_eq_eventMass ν fibres A
      rw [measureReal_restrict_apply (measurableSet_mem_of_fibres fibres A)] at key
      rw [key]
      classical
      rw [eventMass_def, eventMass_def, Finset.sum_div]
      exact Finset.sum_congr rfl fun b _ => by split <;> simp
    refine ⟨fun b => ν.real {z | e z = b} / α, ⟨fun b => ⟨by positivity, ?_⟩, ?_⟩, ?_⟩
    · refine div_le_div_of_nonneg_right ?_ pos.le
      rw [← law b, measureReal_restrict_apply (fibres b)]
      exact measureReal_mono inter_subset_left
    · have key := mass univ
      rw [Basic.Probability.eventMass_univ] at key
      rw [key]
      simp only [mem_univ, ofPred_true, univ_inter, win]
      exact div_self pos.ne'
    · intro p hp A upper
      rw [mass]
      by_cases full : ∀ z ∈ Ico (0 : ℝ) α, e z ∈ A
      · have eq : uniformRank.real ({z | e z ∈ A} ∩ Iio α) = α := by
          refine (measureReal_congr ?_).trans win
          filter_upwards [ae_mem_Ico_uniformRank] with z hz
          exact ⟨fun h => h.2, fun h => ⟨full z ⟨hz.1, h⟩, h⟩⟩
        rw [eq, div_self pos.ne']
        exact eventMass_le_one ⟨fun b => (hp.1 b).1, hp.2⟩ A
      · push Not at full
        obtain ⟨z₀, hz₀, out⟩ := full
        have eq : uniformRank.real ({z | e z ∈ A} ∩ Iio α) = eventMass q A := by
          have key := measureReal_mem_eq_eventMass uniformRank fibres A
          rw [show (fun b => uniformRank.real {z | e z = b}) = q from funext law] at key
          rw [← key]
          refine measureReal_congr ?_
          filter_upwards [ae_mem_Ico_uniformRank] with z hz
          refine ⟨fun h => h.1, fun h => ⟨h, ?_⟩⟩
          by_contra far
          have later : z₀ ≤ z := hz₀.2.le.trans (not_lt.mp far)
          exact out (upper _ h _ (anti ⟨hz₀.1, hz₀.2.trans_le le⟩ hz later))
        rw [eq]
        classical
        rw [eventMass_def, eventMass_def, Finset.sum_div]
        refine Finset.sum_le_sum fun b _ => ?_
        split
        · exact (hp.1 b).2
        · simp

/-- The answer `e` reads one uniform number and has the law `p`, which the set `P` allows. Its
score `x` falls as the number grows, and no law in `P` exceeds a threshold of the score with a
larger chance. -/
structure RanksBest (P : Set (V → ℝ)) (x p : V → ℝ) (e : ℝ → V) : Prop where
  /-- The answer is measurable in the uniform number. -/
  fibres : MeasurableFibres e
  /-- The answer has the law `p`. -/
  law : IsCalibrated uniformRank e p
  /-- The law is allowed. -/
  mem : p ∈ P
  /-- The score falls as the number grows. -/
  anti : AntitoneOn (fun z => x (e z)) (Ico 0 1)
  /-- The law exceeds every threshold with the largest chance. -/
  most : ∀ p' ∈ P, ∀ c, eventMass p' {b | c < x b} ≤ eventMass p {b | c < x b}

/-- The answer `e` reads one uniform number and has the law `p`, which the set `P` allows. Its
score `x` falls as the number grows, and no law in `P` exceeds a threshold of the score with a
smaller chance. -/
structure RanksWorst (P : Set (V → ℝ)) (x p : V → ℝ) (e : ℝ → V) : Prop where
  /-- The answer is measurable in the uniform number. -/
  fibres : MeasurableFibres e
  /-- The answer has the law `p`. -/
  law : IsCalibrated uniformRank e p
  /-- The law is allowed. -/
  mem : p ∈ P
  /-- The score falls as the number grows. -/
  anti : AntitoneOn (fun z => x (e z)) (Ico 0 1)
  /-- The law exceeds every threshold with the smallest chance. -/
  least : ∀ p' ∈ P, ∀ c, eventMass p {b | c < x b} ≤ eventMass p' {b | c < x b}

/-- In a set with best laws some ranked answer is best for a given score. -/
theorem HasBestLaws.exists_ranksBest {P : Set (V → ℝ)} (hP : HasBestLaws P) (x : V → ℝ) :
    ∃ p e, RanksBest P x p e := by
  obtain ⟨p, hp, best⟩ := hP.best x
  obtain ⟨e, fibres, law, anti⟩ := exists_ranked_answer (hP.prob p hp) x
  exact ⟨p, e, fibres, law, hp, anti, fun p' hp' c =>
    best p' hp' _ fun b hb b' le => lt_of_lt_of_le hb le⟩

/-- In a set with best laws some ranked answer is worst for a given score. -/
theorem HasBestLaws.exists_ranksWorst {P : Set (V → ℝ)} (hP : HasBestLaws P) (x : V → ℝ) :
    ∃ p e, RanksWorst P x p e := by
  obtain ⟨p, hp, best⟩ := hP.best fun b => -x b
  obtain ⟨e, fibres, law, anti⟩ := exists_ranked_answer (hP.prob p hp) x
  refine ⟨p, e, fibres, law, hp, anti, fun p' hp' c => ?_⟩
  have key := best p' hp' {b | c < x b}ᶜ fun b hb b' le => by
    simp only [mem_compl_iff, mem_ofPred_eq, not_lt] at hb ⊢
    linarith
  rw [eventMass_compl_eq (hP.prob p' hp'), eventMass_compl_eq (hP.prob p hp)] at key
  linarith

/-! ### One step -/

/-- **Ranked answers are nested.** Two ranked answers that read the same uniform number exceed two
thresholds together with the smaller of the two chances. -/
private theorem eventMass_ranked {x y p q : V → ℝ} {e e' : ℝ → V} (fibres : MeasurableFibres e)
    (fibres' : MeasurableFibres e') (law : IsCalibrated uniformRank e p)
    (law' : IsCalibrated uniformRank e' q) (anti : AntitoneOn (fun z => x (e z)) (Ico 0 1))
    (anti' : AntitoneOn (fun z => y (e' z)) (Ico 0 1)) (c c' : ℝ) :
    eventMass (Function.uncurry (sharedNoiseTable uniformRank e e'))
        ({b | c < x b} ×ˢ {b | c' < y b}) =
      min (eventMass p {b | c < x b}) (eventMass q {b | c' < y b}) := by
  have left := measureReal_mem_eq_eventMass uniformRank fibres {b | c < x b}
  have right := measureReal_mem_eq_eventMass uniformRank fibres' {b | c' < y b}
  rw [show (fun b => uniformRank.real {z | e z = b}) = p from funext law] at left
  rw [show (fun b => uniformRank.real {z | e' z = b}) = q from funext law'] at right
  rw [← measureReal_pair_mem_eq_eventMass uniformRank fibres fibres', ← left, ← right]
  refine Eq.trans (congrArg uniformRank.real ?_)
    (uniformRank_real_inter (A := {z | e z ∈ {b | c < x b}}) (B := {z | e' z ∈ {b | c' < y b}})
      (fun z hz hz1 w hw le => lt_of_lt_of_le hz (anti hw hz1 le))
      fun z hz hz1 w hw le => lt_of_lt_of_le hz (anti' hw hz1 le))
  ext z
  simp

/-- The part of a rectangle outside a first event has the rest of the mass of the second event. -/
private theorem eventMass_compl_prod {p q : V → ℝ} {J : V → V → ℝ} (hJ : IsCoupling p q J)
    (A B : Set V) : eventMass (Function.uncurry J) (Aᶜ ×ˢ B) =
      eventMass q B - eventMass (Function.uncurry J) (A ×ˢ B) := by
  classical
  have col : eventMass q B = ∑ b, ∑ b', if b' ∈ B then J b b' else 0 := by
    rw [eventMass_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases h : b' ∈ B <;> simp [h, hJ.col b']
  rw [col, Basic.Probability.eventMass_uncurry_prod,
    Basic.Probability.eventMass_uncurry_prod, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b' _ => ?_
  by_cases h : b ∈ A <;> by_cases h' : b' ∈ B <;> simp [h, h']

/-- **One step, lower end.** Among all joint laws of allowed next tokens, two answers that rank
their tokens with one uniform number make the mean of `max (y - x) 0` smallest. The first answer is
best for its score `x`, the second is worst for its score `y`. -/
private theorem ranked_le {P P' : Set (V → ℝ)} {x y p q : V → ℝ} {e e' : ℝ → V}
    (he : RanksBest P x p e) (he' : RanksWorst P' y q e') {p' q' : V → ℝ} (hp' : p' ∈ P)
    (hq' : q' ∈ P') {J : V → V → ℝ} (hJ : IsCoupling p' q' J) :
    ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * max (y b' - x b) 0 ≤
      ∑ b, ∑ b', J b b' * max (y b' - x b) 0 := by
  have shared := he.law.isCoupling he'.law he.fibres he'.fibres
  have key := sum_mul_length_le (R := Function.uncurry (sharedNoiseTable uniformRank e e'))
    (J := Function.uncurry J) (lo := fun i => x i.1) (hi := fun i => y i.2) fun c => by
      have event : {i : V × V | c ∈ Ico (x i.1) (y i.2)} =
          {b | c < x b}ᶜ ×ˢ {b | c < y b} := by
        ext i
        simp [not_lt]
      rw [event, eventMass_compl_prod shared, eventMass_compl_prod hJ,
        eventMass_ranked he.fibres he'.fibres he.law he'.law he.anti he'.anti]
      have most := he.most p' hp' c
      have least := he'.least q' hq' c
      have small := (hJ.eventMass_prod_mem_Icc {b | c < x b} {b | c < y b}).2
      rcases le_total (eventMass p {b | c < x b}) (eventMass q {b | c < y b}) with h | h
      · rw [min_eq_left h]
        have := small.trans (min_le_left _ _)
        linarith
      · rw [min_eq_right h]
        have := small.trans (min_le_right _ _)
        linarith
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using key

/-- **One step, upper end.** Among all joint laws of allowed next tokens, two answers that rank
their tokens with one uniform number make the mean of `min x y` largest. Both answers are best for
their scores, and the scores are not negative. -/
private theorem le_ranked {P P' : Set (V → ℝ)} {x y p q : V → ℝ} {e e' : ℝ → V}
    (he : RanksBest P x p e) (he' : RanksBest P' y q e') (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b)
    {p' q' : V → ℝ} (hp' : p' ∈ P) (hq' : q' ∈ P') {J : V → V → ℝ} (hJ : IsCoupling p' q' J) :
    ∑ b, ∑ b', J b b' * min (x b) (y b') ≤
      ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * min (x b) (y b') := by
  have key := sum_mul_length_le (R := Function.uncurry J)
    (J := Function.uncurry (sharedNoiseTable uniformRank e e')) (lo := fun _ => 0)
    (hi := fun i => min (x i.1) (y i.2)) fun c => by
      by_cases hc : 0 ≤ c
      · have event : {i : V × V | c ∈ Ico 0 (min (x i.1) (y i.2))} =
            {b | c < x b} ×ˢ {b | c < y b} := by
          ext i
          simp [hc]
        rw [event, eventMass_ranked he.fibres he'.fibres he.law he'.law he.anti he'.anti]
        exact (hJ.eventMass_prod_mem_Icc _ _).2.trans
          (min_le_min (he.most p' hp' c) (he'.most q' hq' c))
      · have event : {i : V × V | c ∈ Ico 0 (min (x i.1) (y i.2))} = ∅ := by
          ext i
          simp [hc]
        rw [event]
        simp
  have length (i : V × V) : max (min (x i.1) (y i.2) - 0) 0 = min (x i.1) (y i.2) := by
    rw [sub_zero, max_eq_left (le_min (hx _) (hy _))]
  simp only [length] at key
  simpa only [Fintype.sum_prod_type, Function.uncurry_apply_pair] using key

/-- The mean of a score with values `0` and `1` is the chance that it exceeds `1/2`. -/
private theorem eventMass_eq_mean {x : V → ℝ} (hx : ∀ b, x b = 0 ∨ x b = 1) (p : V → ℝ) :
    eventMass p {b | 1 / 2 < x b} = ∑ b, p b * x b := by
  classical
  rw [eventMass_def]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases hx b with h | h <;> norm_num [h]

/-- For scores with values `0` and `1` the smallest mean of `max (y - x) 0` depends only on the two
means. -/
private theorem ranked_eq_max {P P' : Set (V → ℝ)} {x y p q : V → ℝ} {e e' : ℝ → V}
    (he : RanksBest P x p e) (he' : RanksWorst P' y q e') (hx : ∀ b, x b = 0 ∨ x b = 1)
    (hy : ∀ b, y b = 0 ∨ y b = 1) :
    ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * max (y b' - x b) 0 =
      max (∑ b, q b * y b - ∑ b, p b * x b) 0 := by
  classical
  have shared := he.law.isCoupling he'.law he.fibres he'.fibres
  have key : ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * max (y b' - x b) 0 =
      eventMass (Function.uncurry (sharedNoiseTable uniformRank e e'))
        ({b | 1 / 2 < x b}ᶜ ×ˢ {b | 1 / 2 < y b}) := by
    rw [Basic.Probability.eventMass_uncurry_prod]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rcases hx b with h | h <;> rcases hy b' with h' | h' <;> norm_num [h, h']
  rw [key, eventMass_compl_prod shared,
    eventMass_ranked he.fibres he'.fibres he.law he'.law he.anti he'.anti, eventMass_eq_mean hx,
    eventMass_eq_mean hy]
  rcases le_total (∑ b, p b * x b) (∑ b, q b * y b) with h | h
  · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_right (sub_nonpos.mpr h), sub_self]

/-- For scores with values `0` and `1` the largest mean of `min x y` is the smaller of the two
means. -/
private theorem ranked_eq_min {P P' : Set (V → ℝ)} {x y p q : V → ℝ} {e e' : ℝ → V}
    (he : RanksBest P x p e) (he' : RanksBest P' y q e') (hx : ∀ b, x b = 0 ∨ x b = 1)
    (hy : ∀ b, y b = 0 ∨ y b = 1) :
    ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * min (x b) (y b') =
      min (∑ b, p b * x b) (∑ b, q b * y b) := by
  classical
  have key : ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' * min (x b) (y b') =
      eventMass (Function.uncurry (sharedNoiseTable uniformRank e e'))
        ({b | 1 / 2 < x b} ×ˢ {b | 1 / 2 < y b}) := by
    rw [Basic.Probability.eventMass_uncurry_prod]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ => ?_
    rcases hx b with h | h <;> rcases hy b' with h' | h' <;> norm_num [h, h']
  rw [key, eventMass_ranked he.fibres he'.fibres he.law he'.law he.anti he'.anti,
    eventMass_eq_mean hx, eventMass_eq_mean hy]

/-! ### The last two steps -/

variable {Q Q' : List V → Set (V → ℝ)}

/-- If the next lower ends have the form `max (y - x) 0`, two ranked answers attain the lower
end. -/
private theorem pairLow_succ_eq_ranked {c : List V → List V → ℝ} {n : ℕ} {h h' : List V}
    {x y p q : V → ℝ} {e e' : ℝ → V}
    (score : ∀ b b', pairLow Q Q' c n (h ++ [b]) (h' ++ [b']) = max (y b' - x b) 0)
    (prob : ∀ p ∈ Q h, IsProbVec p) (he : RanksBest (Q h) x p e)
    (he' : RanksWorst (Q' h') y q e') :
    pairLow Q Q' c (n + 1) h h' = ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' *
      pairLow Q Q' c n (h ++ [b]) (h' ++ [b']) := by
  have shared := he.law.isCoupling he'.law he.fibres he'.fibres
  refine le_antisymm (pairLow_succ_le prob he.mem he'.mem shared c n)
    (le_csInf ⟨_, p, he.mem, q, he'.mem, _, shared, rfl⟩ ?_)
  rintro _ ⟨p', hp', q', hq', J, hJ, rfl⟩
  simp only [score]
  exact ranked_le he he' hp' hq' hJ

/-- If the next upper ends have the form `min x y` with scores that are not negative, two ranked
answers attain the upper end. -/
private theorem pairHigh_succ_eq_ranked {c : List V → List V → ℝ} {n : ℕ} {h h' : List V}
    {x y p q : V → ℝ} {e e' : ℝ → V}
    (score : ∀ b b', pairHigh Q Q' c n (h ++ [b]) (h' ++ [b']) = min (x b) (y b'))
    (hx : ∀ b, 0 ≤ x b) (hy : ∀ b, 0 ≤ y b) (prob : ∀ p ∈ Q h, IsProbVec p)
    (he : RanksBest (Q h) x p e) (he' : RanksBest (Q' h') y q e') :
    pairHigh Q Q' c (n + 1) h h' = ∑ b, ∑ b', sharedNoiseTable uniformRank e e' b b' *
      pairHigh Q Q' c n (h ++ [b]) (h' ++ [b']) := by
  have shared := he.law.isCoupling he'.law he.fibres he'.fibres
  refine le_antisymm (csSup_le ⟨_, p, he.mem, q, he'.mem, _, shared, rfl⟩ ?_)
    (le_pairHigh_succ prob he.mem he'.mem shared c n)
  rintro _ ⟨p', hp', q', hq', J, hJ, rfl⟩
  simp only [score]
  exact le_ranked he he' hx hy hp' hq' hJ

omit [Fintype V] in
/-- For an outcome with values `0` and `1` the first run fails and the second succeeds exactly when
the outcome rises. -/
private theorem rescues_eq_max {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) (h h' : List V) :
    rescues g h h' = max (g h' - g h) 0 := by
  rcases hg h with e | e <;> rcases hg h' with e' | e' <;> norm_num [rescues, e, e']

omit [Fintype V] in
/-- For an outcome with values `0` and `1` the first run fails and the second succeeds exactly when
both a failure of the first and a success of the second occur. -/
private theorem rescues_eq_min {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) (h h' : List V) :
    rescues g h h' = min (1 - g h) (g h') := by
  rcases hg h with e | e <;> rcases hg h' with e' | e' <;> norm_num [rescues, e, e']

/-- The answers `e` read one uniform number, and the answer to every history has a law that the
rows `Q` allow. -/
def AnswersFrom (Q : List V → Set (V → ℝ)) (e : List V → ℝ → V) : Prop :=
  ∀ h, MeasurableFibres (e h) ∧ ∃ p ∈ Q h, IsCalibrated uniformRank (e h) p

/-- **The last two steps, lower end.** Let every row of the two runs have best laws, and let the
question be that the first run fails and the second succeeds. For runs of `T` tokens there are
answers for the first run and answers for the second run that read one uniform number and attain
the lower end of the recursion at every pair of histories with one or two tokens left. -/
theorem exists_ranking_pairLow (hQ : ∀ h, HasBestLaws (Q h)) (hQ' : ∀ h, HasBestLaws (Q' h))
    {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) (T : ℕ) :
    ∃ e e' : List V → ℝ → V, AnswersFrom Q e ∧ AnswersFrom Q' e' ∧
      ∀ n ≤ 1, ∀ h h', h.length + (n + 1) = T → h'.length + (n + 1) = T →
        pairLow Q Q' (rescues g) (n + 1) h h' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e h) (e' h') b b' *
            pairLow Q Q' (rescues g) n (h ++ [b]) (h' ++ [b']) := by
  choose p₁ e₁ he₁ using fun h => (hQ h).exists_ranksBest fun b => g (h ++ [b])
  choose q₁ e₁' he₁' using fun h => (hQ' h).exists_ranksWorst fun b => g (h ++ [b])
  choose p₂ e₂ he₂ using fun h =>
    (hQ h).exists_ranksBest fun b => ∑ a, p₁ (h ++ [b]) a * g (h ++ [b] ++ [a])
  choose q₂ e₂' he₂' using fun h =>
    (hQ' h).exists_ranksWorst fun b => ∑ a, q₁ (h ++ [b]) a * g (h ++ [b] ++ [a])
  have one (h h' : List V) := pairLow_succ_eq_ranked (c := rescues g) (n := 0) (h := h) (h' := h')
    (fun b b' => rescues_eq_max hg _ _) (hQ h).prob (he₁ h) (he₁' h')
  have form (h h' : List V) : pairLow Q Q' (rescues g) 1 h h' =
      max (∑ b, q₁ h' b * g (h' ++ [b]) - ∑ b, p₁ h b * g (h ++ [b])) 0 := by
    rw [one h h', ← ranked_eq_max (he₁ h) (he₁' h') (fun b => hg _) fun b => hg _]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
      congrArg _ (rescues_eq_max hg _ _)
  have two (h h' : List V) := pairLow_succ_eq_ranked (c := rescues g) (n := 1) (h := h) (h' := h')
    (fun b b' => form _ _) (hQ h).prob (he₂ h) (he₂' h')
  refine ⟨fun h => if h.length + 1 = T then e₁ h else e₂ h,
    fun h => if h.length + 1 = T then e₁' h else e₂' h, fun h => ?_, fun h => ?_, ?_⟩
  · dsimp only
    split
    · exact ⟨(he₁ h).fibres, p₁ h, (he₁ h).mem, (he₁ h).law⟩
    · exact ⟨(he₂ h).fibres, p₂ h, (he₂ h).mem, (he₂ h).law⟩
  · dsimp only
    split
    · exact ⟨(he₁' h).fibres, q₁ h, (he₁' h).mem, (he₁' h).law⟩
    · exact ⟨(he₂' h).fibres, q₂ h, (he₂' h).mem, (he₂' h).law⟩
  · intro n hn h h' len len'
    interval_cases n
    · simp only [len, len', ite_true]
      exact one h h'
    · simp only [show ¬ h.length + 1 = T by omega, show ¬ h'.length + 1 = T by omega, ite_false]
      exact two h h'

/-- **The last two steps, upper end.** Let every row of the two runs have best laws, and let the
question be that the first run fails and the second succeeds. For runs of `T` tokens there are
answers for the first run and answers for the second run that read one uniform number and attain
the upper end of the recursion at every pair of histories with one or two tokens left. -/
theorem exists_ranking_pairHigh (hQ : ∀ h, HasBestLaws (Q h)) (hQ' : ∀ h, HasBestLaws (Q' h))
    {g : List V → ℝ} (hg : ∀ h, g h = 0 ∨ g h = 1) (T : ℕ) :
    ∃ e e' : List V → ℝ → V, AnswersFrom Q e ∧ AnswersFrom Q' e' ∧
      ∀ n ≤ 1, ∀ h h', h.length + (n + 1) = T → h'.length + (n + 1) = T →
        pairHigh Q Q' (rescues g) (n + 1) h h' =
          ∑ b, ∑ b', sharedNoiseTable uniformRank (e h) (e' h') b b' *
            pairHigh Q Q' (rescues g) n (h ++ [b]) (h' ++ [b']) := by
  have hf (h : List V) : 1 - g h = 0 ∨ 1 - g h = 1 := by
    rcases hg h with e | e <;> norm_num [e]
  have pos (h : List V) : 0 ≤ g h := by rcases hg h with e | e <;> norm_num [e]
  have pos' (h : List V) : 0 ≤ 1 - g h := by rcases hf h with e | e <;> norm_num [e]
  choose p₁ e₁ he₁ using fun h => (hQ h).exists_ranksBest fun b => 1 - g (h ++ [b])
  choose q₁ e₁' he₁' using fun h => (hQ' h).exists_ranksBest fun b => g (h ++ [b])
  choose p₂ e₂ he₂ using fun h =>
    (hQ h).exists_ranksBest fun b => ∑ a, p₁ (h ++ [b]) a * (1 - g (h ++ [b] ++ [a]))
  choose q₂ e₂' he₂' using fun h =>
    (hQ' h).exists_ranksBest fun b => ∑ a, q₁ (h ++ [b]) a * g (h ++ [b] ++ [a])
  have one (h h' : List V) := pairHigh_succ_eq_ranked (c := rescues g) (n := 0) (h := h)
    (h' := h') (fun b b' => rescues_eq_min hg _ _) (fun b => pos' _) (fun b => pos _) (hQ h).prob
    (he₁ h) (he₁' h')
  have form (h h' : List V) : pairHigh Q Q' (rescues g) 1 h h' =
      min (∑ b, p₁ h b * (1 - g (h ++ [b]))) (∑ b, q₁ h' b * g (h' ++ [b])) := by
    rw [one h h', ← ranked_eq_min (he₁ h) (he₁' h') (fun b => hf _) fun b => hg _]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun b' _ =>
      congrArg _ (rescues_eq_min hg _ _)
  have two (h h' : List V) := pairHigh_succ_eq_ranked (c := rescues g) (n := 1) (h := h)
    (h' := h') (fun b b' => form _ _)
    (fun b => Finset.sum_nonneg fun a _ =>
      mul_nonneg (((hQ _).prob _ (he₁ _).mem).nonneg a) (pos' _))
    (fun b => Finset.sum_nonneg fun a _ =>
      mul_nonneg (((hQ' _).prob _ (he₁' _).mem).nonneg a) (pos _)) (hQ h).prob (he₂ h) (he₂' h')
  refine ⟨fun h => if h.length + 1 = T then e₁ h else e₂ h,
    fun h => if h.length + 1 = T then e₁' h else e₂' h, fun h => ?_, fun h => ?_, ?_⟩
  · dsimp only
    split
    · exact ⟨(he₁ h).fibres, p₁ h, (he₁ h).mem, (he₁ h).law⟩
    · exact ⟨(he₂ h).fibres, p₂ h, (he₂ h).mem, (he₂ h).law⟩
  · dsimp only
    split
    · exact ⟨(he₁' h).fibres, q₁ h, (he₁' h).mem, (he₁' h).law⟩
    · exact ⟨(he₂' h).fibres, q₂ h, (he₂' h).mem, (he₂' h).law⟩
  · intro n hn h h' len len'
    interval_cases n
    · simp only [len, len', ite_true]
      exact one h h'
    · simp only [show ¬ h.length + 1 = T by omega, show ¬ h'.length + 1 = T by omega, ite_false]
      exact two h h'

/-! ### Tables of answers -/

/-- **Answers on one noise have a law of tables.** Let the answers `d i` read one noise and have
the laws `p i`. Some law on tables with one entry for each `i` has the marginals `p i`, and every
pair of entries has the joint law of the two answers. -/
theorem exists_table_of_answers {I U : Type*} [Fintype I] [DecidableEq I] [DecidableEq V]
    [MeasurableSpace U] (μ : Measure U) [IsProbabilityMeasure μ] {d : I → U → V}
    (fibres : ∀ i, MeasurableFibres (d i)) {p : I → V → ℝ} (law : ∀ i, IsCalibrated μ (d i) (p i)) :
    ∃ m ∈ tablePolytope p, ∀ i j, pairMass m i j = sharedNoiseTable μ (d i) (d j) := by
  classical
  have table : MeasurableFibres fun z i => d i z := by
    intro w
    have eq : {z | (fun i => d i z) = w} = ⋂ i, {z | d i z = w i} := by
      ext z
      simp [funext_iff]
    rw [eq]
    exact MeasurableSet.iInter fun i => fibres i (w i)
  have event (A : Set (I → V)) [DecidablePred (· ∈ A)] :
      ∑ w, (if w ∈ A then μ.real {z | (fun i => d i z) = w} else 0) =
        μ.real {z | (fun i => d i z) ∈ A} := by
    rw [measureReal_mem_eq_eventMass μ table, eventMass_def]
  refine ⟨fun w => μ.real {z | (fun i => d i z) = w}, ⟨fun w => measureReal_nonneg, ?_,
    fun i b => ?_⟩, fun i j => ?_⟩
  · simpa using event univ
  · exact (event {w | w i = b}).trans (law i b)
  · funext b b'
    refine (Eq.trans ?_ (event {w | w i = b ∧ w j = b'}))
    simp only [pairMass, pushMass, Prod.mk.injEq, mem_ofPred_eq]

/-! ### Two tokens

The joint law of two bits with given chances is determined by the chance that both are `true`. This
chance is greatest when both bits are read from one uniform number in the same order, and least
when they are read in opposite orders. So for two tokens the recursion is a finite computation, and
so is the mean of a question under a sampler that reads its bits in this way. -/

section Bits

/-- The mean of a question about two continuations on the same noise is computed backward. It is the
sum, over the two next tokens, of their joint chance times the mean after them. -/
theorem pairMean_succ_eq_sum {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] {f : List V → U → V} (fibres : ∀ g, MeasurableFibres (f g))
    (c : List V → List V → ℝ) (m : ℕ) (h h' : List V) : pairMean μ f c (m + 1) h h' =
      ∑ b, ∑ b', sharedNoiseTable μ (f h) (f h') b b' *
        pairMean μ f c m (h ++ [b]) (h' ++ [b']) := by
  simp only [pairMean_eq_coupledTrace_mean fibres, coupledTrace_mean_succ]

/-- The mean of `w` on two bits that are `true` with the chances `p` and `q` and are both `true`
with the chance `t`. -/
def bitMean {R : Type*} [Ring R] (p q t : R) (w : Bool → Bool → R) : R :=
  (1 - p - q + t) * w false false + (q - t) * w false true + (p - t) * w true false +
    t * w true true

/-- **Joint laws of two bits.** Under a joint law of two bits that are `true` with the chances `p`
and `q`, the mean of `w` depends only on the chance that both are `true`. This chance is at least
`0` and `p + q - 1`, and at most `p` and `q`. -/
theorem sum_coupling_bits {p q : ℝ} {J : Bool → Bool → ℝ}
    (hJ : IsCoupling (bernoulliVec p) (bernoulliVec q) J) (w : Bool → Bool → ℝ) :
    ∑ b, ∑ b', J b b' * w b b' = bitMean p q (J true true) w ∧
      J true true ∈ Icc (max 0 (p + q - 1)) (min p q) := by
  have row := hJ.row true
  have row' := hJ.row false
  have col := hJ.col true
  simp only [Fintype.sum_bool, bernoulliVec_apply_true, bernoulliVec_apply_false] at row row' col
  have h₁ := hJ.nonneg true false
  have h₂ := hJ.nonneg false true
  have h₃ := hJ.nonneg false false
  refine ⟨?_, max_le (hJ.nonneg _ _) (by linarith), le_min (by linarith) (by linarith)⟩
  simp only [Fintype.sum_bool, bitMean]
  rw [show J true false = p - J true true by linarith,
    show J false true = q - J true true by linarith,
    show J false false = 1 - p - q + J true true by linarith]
  ring

/-- The mean is an affine function of the chance that both bits are `true`. So it lies between its
values at two ends. -/
private theorem bitMean_between {p q t lo hi : ℝ} (ht : t ∈ Icc lo hi) (w : Bool → Bool → ℝ) :
    min (bitMean p q lo w) (bitMean p q hi w) ≤ bitMean p q t w ∧
      bitMean p q t w ≤ max (bitMean p q lo w) (bitMean p q hi w) := by
  have left := sub_nonneg.mpr ht.1
  have right := sub_nonneg.mpr ht.2
  unfold bitMean
  rcases le_total 0 (w false false - w false true - w true false + w true true) with up | down
  · have h₁ := mul_nonneg left up
    have h₂ := mul_nonneg right up
    exact ⟨min_le_of_left_le (by linarith), le_max_of_le_right (by linarith)⟩
  · have h₁ := mul_nonpos_of_nonneg_of_nonpos left down
    have h₂ := mul_nonpos_of_nonneg_of_nonpos right down
    exact ⟨min_le_of_right_le (by linarith), le_max_of_le_left (by linarith)⟩

/-- The bit that is read from one number `z` and is `true` with the chance `x` when `z` is uniform.
With `up` it is `true` for the greatest numbers, and otherwise for the least. -/
noncomputable def rankedBit (x : ℝ) (up : Bool) (z : ℝ) : Bool :=
  if up then decide (1 - x ≤ z) else decide (z < x)

private theorem rankedBit_eq_true (x : ℝ) (up : Bool) :
    {z | rankedBit x up z = true} = if up then Ici (1 - x) else Iio x := by
  cases up <;> ext z <;> simp [rankedBit]

/-- The bit that is read from one number has measurable fibres. -/
theorem measurableFibres_rankedBit (x : ℝ) (up : Bool) : MeasurableFibres (rankedBit x up) := by
  have yes : MeasurableSet {z | rankedBit x up z = true} := by
    rw [rankedBit_eq_true]
    split
    · exact measurableSet_Ici
    · exact measurableSet_Iio
  intro b
  cases b
  · have eq : {z | rankedBit x up z = false} = {z | rankedBit x up z = true}ᶜ := by
      ext z
      simp
    rw [eq]
    exact yes.compl
  · exact yes

/-- The bit that is read from a uniform number is `true` with the chance `x`. -/
theorem isCalibrated_rankedBit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (up : Bool) :
    IsCalibrated uniformRank (rankedBit x up) (bernoulliVec x) := by
  have yes : uniformRank.real {z | rankedBit x up z = true} = x := by
    rw [rankedBit_eq_true]
    split
    · rw [uniformRank_real_Ici (by linarith [hx.2]) (by linarith [hx.1])]
      ring
    · exact uniformRank_real_Iio hx.1 hx.2
  intro b
  cases b
  · have eq : {z | rankedBit x up z = false} = {z | rankedBit x up z = true}ᶜ := by
      ext z
      simp
    rw [eq, measureReal_compl (measurableFibres_rankedBit x up true), probReal_univ, yes]
    rfl
  · exact yes

/-- Two bits that are read from one uniform number in the same order are both `true` with the
greatest possible chance, and in opposite orders with the least possible chance. -/
private theorem rankedBit_both {p q : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (hq : q ∈ Icc (0 : ℝ) 1)
    (up up' : Bool) : sharedNoiseTable uniformRank (rankedBit p up) (rankedBit q up') true true =
      if up = up' then min p q else max 0 (p + q - 1) := by
  have eq : {z | rankedBit p up z = true ∧ rankedBit q up' z = true} =
      (if up then Ici (1 - p) else Iio p) ∩ if up' then Ici (1 - q) else Iio q := by
    rw [← rankedBit_eq_true, ← rankedBit_eq_true]
    rfl
  rw [sharedNoiseTable, eq]
  obtain ⟨p₀, p₁⟩ := hp
  obtain ⟨q₀, q₁⟩ := hq
  cases up <;> cases up'
  · simp only [Bool.false_eq_true, ite_false, ite_true, Iio_inter_Iio]
    exact uniformRank_real_Iio (le_min p₀ q₀) (min_le_of_left_le p₁)
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [inter_comm, Ici_inter_Iio, uniformRank_real_Ico_eq_max (by linarith) p₁, max_comm]
    congr 1
    ring
  · simp only [Bool.true_eq_false, Bool.false_eq_true, ite_false, ite_true]
    rw [Ici_inter_Iio, uniformRank_real_Ico_eq_max (by linarith) q₁, max_comm]
    congr 1
    ring
  · simp only [ite_true, Ici_inter_Ici]
    rw [uniformRank_real_Ici (le_max_of_le_left (by linarith)) (max_le (by linarith) (by linarith))]
    rcases le_total p q with le | le
    · rw [min_eq_left le, max_eq_left (by linarith)]
      ring
    · rw [min_eq_right le, max_eq_right (by linarith)]
      ring

/-- The kernel on bits whose next bit after the history `h` is `true` with the chance `x h`. -/
noncomputable def bitKernel (x : List Bool → ℚ) : TokenKernel Bool := fun h => bernoulliVec (x h)

variable {x : List Bool → ℚ}

private theorem cast_mem_Icc {r : ℚ} (hr : r ∈ Icc (0 : ℚ) 1) : (r : ℝ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by exact_mod_cast hr.1, by exact_mod_cast hr.2⟩

/-- A kernel on bits is row-stochastic if its chances lie between `0` and `1`. -/
theorem isRowStochastic_bitKernel (range : ∀ h, x h ∈ Icc (0 : ℚ) 1) :
    IsRowStochastic (bitKernel x) :=
  fun h => isProbVec_bernoulliVec (cast_mem_Icc (range h)).1 (cast_mem_Icc (range h)).2

/-- The sampler that reads every bit from the uniform number of its step. After the histories with
`up h` the bit is `true` for the greatest numbers, and after the others for the least. -/
noncomputable def rankedBits (x : List Bool → ℚ) (up : List Bool → Bool) (h : List Bool) :
    ℝ → Bool := rankedBit (x h) (up h)

/-- The sampler that reads its bits from uniform numbers has the given chances. -/
theorem isSampler_rankedBits (range : ∀ h, x h ∈ Icc (0 : ℚ) 1) (up : List Bool → Bool) (T : ℕ) :
    IsSampler (bitKernel x) T uniformRank (rankedBits x up) where
  fibres _ := measurableFibres_rankedBit _ _
  law h _ := isCalibrated_rankedBit (cast_mem_Icc (range h)) _

omit [Fintype V] in
/-- For an outcome with rational values the question whether the first run fails and the second
succeeds has rational values. -/
theorem rescues_cast (g : List V → ℚ) :
    rescues (fun h => (g h : ℝ)) = fun h h' => (((1 - g h) * g h' : ℚ) : ℝ) := by
  funext h h'
  simp [rescues]

/-- The lower end of the recursion for bits, computed from the chances. At every pair of histories
the two next bits are ranked in the same order or in opposite orders, whichever is less. -/
def bitLow (x : List Bool → ℚ) (c : List Bool → List Bool → ℚ) : ℕ → List Bool → List Bool → ℚ
  | 0, h, h' => c h h'
  | n + 1, h, h' =>
    min (bitMean (x h) (x h') (max 0 (x h + x h' - 1)) fun b b' =>
        bitLow x c n (h ++ [b]) (h' ++ [b']))
      (bitMean (x h) (x h') (min (x h) (x h')) fun b b' => bitLow x c n (h ++ [b]) (h' ++ [b']))

/-- The upper end of the recursion for bits, computed from the chances. At every pair of histories
the two next bits are ranked in the same order or in opposite orders, whichever is greater. -/
def bitHigh (x : List Bool → ℚ) (c : List Bool → List Bool → ℚ) : ℕ → List Bool → List Bool → ℚ
  | 0, h, h' => c h h'
  | n + 1, h, h' =>
    max (bitMean (x h) (x h') (max 0 (x h + x h' - 1)) fun b b' =>
        bitHigh x c n (h ++ [b]) (h' ++ [b']))
      (bitMean (x h) (x h') (min (x h) (x h')) fun b b' => bitHigh x c n (h ++ [b]) (h' ++ [b']))

/-- The mean of a question for bits that are read from uniform numbers, computed from the chances.
The two next bits are ranked in the same order if `up` agrees at the two histories, and in opposite
orders otherwise. -/
def bitRanked (x : List Bool → ℚ) (up : List Bool → Bool) (c : List Bool → List Bool → ℚ) :
    ℕ → List Bool → List Bool → ℚ
  | 0, h, h' => c h h'
  | n + 1, h, h' =>
    bitMean (x h) (x h') (if up h = up h' then min (x h) (x h') else max 0 (x h + x h' - 1))
      fun b b' => bitRanked x up c n (h ++ [b]) (h' ++ [b'])

/-- **The mean of a question under ranked bits.** For the sampler that reads its bits from uniform
numbers the mean of a question is the computed number `bitRanked`. -/
theorem pairMean_rankedBits (range : ∀ h, x h ∈ Icc (0 : ℚ) 1) (up : List Bool → Bool)
    (c : List Bool → List Bool → ℚ) (n : ℕ) (h h' : List Bool) :
    pairMean uniformRank (rankedBits x up) (fun g g' => (c g g' : ℝ)) n h h' =
      bitRanked x up c n h h' := by
  have fibres (g : List Bool) : MeasurableFibres (rankedBits x up g) :=
    measurableFibres_rankedBit _ _
  induction n generalizing h h' with
  | zero => simp [pairMean, bitRanked]
  | succ n ih =>
    have law := (isCalibrated_rankedBit (cast_mem_Icc (range h)) (up h)).isCoupling
      (isCalibrated_rankedBit (cast_mem_Icc (range h')) (up h')) (fibres h) (fibres h')
    rw [pairMean_succ_eq_sum fibres]
    refine (sum_coupling_bits law _).1.trans ?_
    rw [rankedBit_both (cast_mem_Icc (range h)) (cast_mem_Icc (range h'))]
    simp only [ih, bitRanked, bitMean]
    split <;> push_cast <;> rfl

private theorem pairLow_succ_bits (range : ∀ h, x h ∈ Icc (0 : ℚ) 1)
    (c : List Bool → List Bool → ℝ) (n : ℕ) (h h' : List Bool) :
    pairLow (fun g => {bitKernel x g}) (fun g => {bitKernel x g}) c (n + 1) h h' =
      min (bitMean (x h : ℝ) (x h') (max 0 (x h + x h' - 1)) fun b b' =>
          pairLow (fun g => {bitKernel x g}) (fun g => {bitKernel x g}) c n (h ++ [b]) (h' ++ [b']))
        (bitMean (x h : ℝ) (x h') (min (x h) (x h')) fun b b' =>
          pairLow (fun g => {bitKernel x g}) (fun g => {bitKernel x g}) c n (h ++ [b])
            (h' ++ [b'])) := by
  have prob (g : List Bool) : ∀ p ∈ ({bitKernel x g} : Set (Bool → ℝ)), IsProbVec p :=
    fun p hp => mem_singleton_iff.mp hp ▸ isRowStochastic_bitKernel range g
  have at_most (up : Bool) := by
    have law := (isCalibrated_rankedBit (cast_mem_Icc (range h)) true).isCoupling
      (isCalibrated_rankedBit (cast_mem_Icc (range h')) up) (measurableFibres_rankedBit _ _)
      (measurableFibres_rankedBit _ _)
    have le := pairLow_succ_le (Q := fun g => {bitKernel x g}) (Q' := fun g => {bitKernel x g})
      (prob h) rfl rfl law c n
    rw [(sum_coupling_bits law _).1,
      rankedBit_both (cast_mem_Icc (range h)) (cast_mem_Icc (range h'))] at le
    exact le
  refine le_antisymm (le_min (at_most false) (at_most true)) ?_
  obtain ⟨p, hp, q, hq, J, hJ, eq⟩ := exists_coupling_pairLow (Q := fun g => {bitKernel x g})
    (Q' := fun g => {bitKernel x g}) (h := h) (h' := h') isCompact_singleton isCompact_singleton
    (singleton_nonempty _) (singleton_nonempty _) (prob h) (prob h') c n
  rw [mem_singleton_iff.mp hp, mem_singleton_iff.mp hq] at hJ
  rw [eq, (sum_coupling_bits hJ _).1]
  exact (bitMean_between (sum_coupling_bits hJ fun _ _ => 0).2 _).1

/-- **The lower end for bits is computed.** For a kernel on bits with rational chances and a
rational question the lower end of the recursion is the computed number `bitLow`. -/
theorem pairLow_bits (range : ∀ h, x h ∈ Icc (0 : ℚ) 1) (c : List Bool → List Bool → ℚ) (n : ℕ)
    (h h' : List Bool) : pairLow (fun g => {bitKernel x g}) (fun g => {bitKernel x g})
      (fun g g' => (c g g' : ℝ)) n h h' = bitLow x c n h h' := by
  induction n generalizing h h' with
  | zero => rfl
  | succ n ih =>
    rw [pairLow_succ_bits range]
    simp only [ih, bitLow, bitMean]
    push_cast
    rfl

/-- **The upper end for bits is computed.** For a kernel on bits with rational chances and a
rational question the upper end of the recursion is the computed number `bitHigh`. -/
theorem pairHigh_bits (range : ∀ h, x h ∈ Icc (0 : ℚ) 1) (c : List Bool → List Bool → ℚ) (n : ℕ)
    (h h' : List Bool) : pairHigh (fun g => {bitKernel x g}) (fun g => {bitKernel x g})
      (fun g g' => (c g g' : ℝ)) n h h' = bitHigh x c n h h' := by
  have neg (n : ℕ) (h h' : List Bool) :
      bitLow x (fun g g' => -c g g') n h h' = -bitHigh x c n h h' := by
    induction n generalizing h h' with
    | zero => rfl
    | succ n ih =>
      have flip (t : ℚ) (w : Bool → Bool → ℚ) :
          bitMean (x h) (x h') t (fun b b' => -w b b') = -bitMean (x h) (x h') t w := by
        unfold bitMean
        ring
      simp only [bitLow, bitHigh, ih, flip, min_neg_neg]
  have low := pairLow_bits range (fun g g' => -c g g') n h h'
  rw [neg] at low
  push_cast at low
  rw [pairHigh_eq_neg_pairLow, low, neg_neg]

end Bits

end WhichStep.Replay
