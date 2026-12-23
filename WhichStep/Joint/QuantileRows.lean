module

public import Mathlib.Algebra.Order.Star.Real
public import WhichStep.Joint.FrequencyBound
public import WhichStep.Joint.QuantilePassStatement

/-! # Quantiles of scores, and rows that read one uniform number

* `Quantile.scoreQuantile_le_iff`: the quantile at `y` is at most `x` exactly if the answers with
  score at most `x` have at least the probability `y`.
* `lowestPart`: the lowest part of a law, its quantiles and its mean.
* `Quantile.exists_lowRow`: a possible law of a complete row that reads one uniform number. Every
  history other than the recorded one lists its answers by their score, lowest first, and reads
  only the numbers below `α`. At almost every number the score of its answer is the quantile.
* `Quantile.integral_le_mean`: the mean of a score under any law is at least the integral of a
  maximum of functions, if each of them lies below the quantiles of this law.
-/

@[expose] public section

namespace WhichStep.Joint

open MeasureTheory Basic.Sequence Basic.Probability
open Basic.Sampling Basic.Decision
open Replay

namespace Quantile

/-! ### Quantiles -/

section Quantiles

variable {V : Type} [Fintype V] {p c : V → ℝ} {y : ℝ}

/-- The quantile is a score, and it is the smallest number that the level `y` allows. -/
theorem exists_isLeast_level (hp : IsProbVec p) (y0 : 0 < y) (y1 : y ≤ 1) :
    ∃ b, IsLeast {x | y ≤ ∑ b' with c b' ≤ x, p b'} (c b) := by
  classical
  -- the score of some answer is as good as any number
  have round {x : ℝ} (hx : y ≤ ∑ b' with c b' ≤ x, p b') :
      ∃ b, c b ≤ x ∧ y ≤ ∑ b' with c b' ≤ c b, p b' := by
    have ne : (Finset.univ.filter fun b => c b ≤ x).Nonempty := by
      by_contra empty
      rw [Finset.not_nonempty_iff_eq_empty.mp empty, Finset.sum_empty] at hx
      exact y0.not_ge hx
    obtain ⟨b, mem, most⟩ := Finset.exists_max_image _ c ne
    refine ⟨b, (Finset.mem_filter.mp mem).2, hx.trans_eq (Finset.sum_congr ?_ fun _ _ => rfl)⟩
    ext b'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun le => most b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le⟩),
      fun le => le.trans (Finset.mem_filter.mp mem).2⟩
  have good : (Finset.univ.filter fun b => y ≤ ∑ b' with c b' ≤ c b, p b').Nonempty := by
    obtain ⟨a⟩ := hp.nonempty
    obtain ⟨top, -, most⟩ := Finset.exists_max_image Finset.univ c ⟨a, Finset.mem_univ a⟩
    refine ⟨top, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [Finset.filter_true_of_mem fun b _ => most b (Finset.mem_univ b), hp.sum_eq_one]
    exact y1
  obtain ⟨b, mem, least⟩ := Finset.exists_min_image _ c good
  refine ⟨b, (Finset.mem_filter.mp mem).2, fun x hx => ?_⟩
  obtain ⟨b', le, ok⟩ := round hx
  exact (least b' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ok⟩)).trans le

/-- The quantile at the level `y` is at most `x` exactly if the answers with score at most `x` have
at least the probability `y`. -/
theorem scoreQuantile_le_iff (hp : IsProbVec p) (y0 : 0 < y) (y1 : y ≤ 1) {x : ℝ} :
    scoreQuantile p c y ≤ x ↔ y ≤ ∑ b with c b ≤ x, p b := by
  obtain ⟨b, least⟩ := exists_isLeast_level (c := c) hp y0 y1
  rw [scoreQuantile, least.csInf_eq]
  refine ⟨fun le => least.1.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun b' mem => ?_)
    fun b' _ _ => hp.nonneg b'), fun hx => least.2 hx⟩
  rw [Finset.mem_filter] at mem ⊢
  exact ⟨mem.1, mem.2.trans le⟩

/-- An answer that lists the tokens by the score, lowest first, has the quantile as its score at
almost every number. -/
theorem ae_score_eq (hp : IsProbVec p) {e : ℝ → V} (he : Ranks (fun b => -c b) p e) {α : ℝ}
    (α0 : 0 < α) (α1 : α ≤ 1) :
    ∀ᵐ t ∂uniformRank, c (e (α * t)) = scoreQuantile p c (α * t) := by
  let level (x : ℝ) : ℝ := ∑ b with c b ≤ x, p b
  have reach {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) (x : ℝ) : c (e u) ≤ x ↔ u < level x := by
    have key := he.reach u hu (-x)
    rw [neg_le_neg_iff, eventMass_eq_sum_filter] at key
    simpa only [Set.mem_ofPred_eq, neg_le_neg_iff] using key
  have finite : (insert 0 (Set.range fun b => level (c b) / α)).Finite :=
    (Set.finite_range _).insert 0
  have generic : ∀ᵐ t ∂uniformRank, t ∉ insert 0 (Set.range fun b => level (c b) / α) :=
    ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp (finite.measure_zero volume))
  filter_upwards [generic, ae_mem_Ico_uniformRank] with t out ht
  have pos : 0 < t := lt_of_le_of_ne ht.1 fun eq => out (.inl eq.symm)
  have y0 : 0 < α * t := mul_pos α0 pos
  have y1 : α * t < 1 := (mul_le_of_le_one_left ht.1 α1).trans_lt ht.2
  have inside : α * t ∈ Set.Ico (0 : ℝ) 1 := ⟨y0.le, y1⟩
  apply le_antisymm
  · rw [reach inside]
    obtain ⟨b, least⟩ := exists_isLeast_level (c := c) hp y0 y1.le
    rw [scoreQuantile, least.csInf_eq]
    refine lt_of_le_of_ne least.1 fun eq => out (.inr ⟨b, ?_⟩)
    change level (c b) / α = t
    rw [show level (c b) = α * t from eq.symm, mul_div_cancel_left₀ _ α0.ne']
  · rw [scoreQuantile_le_iff hp y0 y1.le]
    exact ((reach inside _).mp le_rfl).le

end Quantiles

/-! ### The mean of a score -/

/-- **A maximum of quantiles lies below the mean.** Let `Y` be a score with the law `d`, and let
each function `Q i` be at most `y` at every number below the chance of `Y ≤ y`. Then the integral of
the maximum of these functions is at most the mean of `Y`. -/
theorem integral_le_mean {A ι : Type} [Fintype A] {d Y : A → ℝ} (hd : IsProbVec d) {B : Finset ι}
    (ne : B.Nonempty) {Q : ι → ℝ → ℝ}
    (int : Integrable (fun t => B.sup' ne fun i => Q i t) uniformRank)
    (below : ∀ i ∈ B, ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ y, t < eventMass d {a | Y a ≤ y} → Q i t ≤ y) :
    ∫ t, (B.sup' ne fun i => Q i t) ∂uniformRank ≤ ∑ a, d a * Y a := by
  obtain ⟨e, he⟩ := exists_ranks hd fun a => -Y a
  have mean : ∫ t, Y (e t) ∂uniformRank = ∑ a, d a * Y a := by
    rw [integral_comp_eq_sum_fibres he.fibres Y]
    exact Finset.sum_congr rfl fun a _ => by rw [he.law a]
  rw [← mean]
  refine integral_mono_ae int (integrable_comp_of_measurableFibres he.fibres Y) ?_
  have open_unit : ∀ᵐ t ∂uniformRank, t ∈ Set.Ioo (0 : ℝ) 1 := by
    rw [← volume_restrict_Ioo_eq_uniformRank]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [open_unit] with t ht
  refine Finset.sup'_le _ _ fun i hi => below i hi t ht _ ?_
  have key := (he.reach t ⟨ht.1.le, ht.2⟩ (-Y (e t))).mp le_rfl
  simpa only [neg_le_neg_iff] using key

end Quantile

open Quantile Frequency in
/-- **The lowest part of a law** is the law of an answer that reads one uniform number, lists the
tokens by the score, lowest first, and reads only the numbers below `α`. -/
theorem lowestPart : LowestPart := by
  intro V _ p hp α α0 α1 c
  classical
  obtain ⟨a, ha⟩ := exists_ranks hp fun b => -c b
  obtain ⟨fibres, e, he, law⟩ :=
    exists_part_of_answer ha.fibres ha.law α0 le_rfl (by rwa [zero_add])
  simp only [zero_add] at fibres law
  have level (x : ℝ) : ∑ b with c b ≤ x, e b = min 1 ((∑ b with c b ≤ x, p b) / α) := by
    have mass := measureReal_mem_eq_eventMass uniformRank fibres {b | c b ≤ x}
    rw [show (fun b => uniformRank.real {u | a (α * u) = b}) = e from funext law,
      eventMass_eq_sum_filter] at mass
    simp only [Set.mem_ofPred_eq] at mass
    have P0 : 0 ≤ (∑ b with c b ≤ x, p b) / α :=
      div_nonneg (Finset.sum_nonneg fun b _ => hp.nonneg b) α0.le
    rw [← mass, ← uniformRank_real_Iio (le_min zero_le_one P0) (min_le_left _ _)]
    refine measureReal_congr ?_
    filter_upwards [ae_mem_Ico_uniformRank] with u hu
    have inside : α * u ∈ Set.Ico (0 : ℝ) 1 :=
      ⟨mul_nonneg α0.le hu.1, (mul_le_of_le_one_left hu.1 α1).trans_lt hu.2⟩
    have key := ha.reach _ inside (-x)
    rw [neg_le_neg_iff, eventMass_eq_sum_filter] at key
    simp only [Set.mem_ofPred_eq, neg_le_neg_iff] at key
    rw [Set.mem_Iio, lt_min_iff, lt_div_iff₀ α0, mul_comm u]
    exact key.trans ⟨fun lt => ⟨hu.2, lt⟩, And.right⟩
  refine ⟨e, he, level, fun t ht => ?_, le_antisymm ?_ (lowerTail_le he c)⟩
  · unfold scoreQuantile
    congr 1
    ext x
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, level, le_min_iff, le_div_iff₀ α0, mul_comm t]
    exact and_iff_right ht.2
  · obtain ⟨d, hd, eq⟩ := exists_eq_lowerTail hp α0 α1 c
    have mean : ∫ u, c (a (α * u)) ∂uniformRank = ∑ b, e b * c b := by
      rw [integral_comp_eq_sum_fibres fibres c]
      exact Finset.sum_congr rfl fun b _ => by rw [law b]
    have same := ae_score_eq (c := c) hp ha α0 α1
    have int : Integrable (fun u => scoreQuantile p c (α * u)) uniformRank :=
      (integrable_comp_of_measurableFibres fibres c).congr same
    rw [← eq, ← mean, integral_congr_ae same]
    simpa using integral_le_mean (Y := c) ⟨fun b => (hd.1 b).1, hd.2⟩
      (Finset.singleton_nonempty ()) (Q := fun _ u => scoreQuantile p c (α * u))
      (by simpa using int) fun _ _ t ht y lt => by
        rw [scoreQuantile_le_iff hp (mul_pos α0 ht.1)
          ((mul_le_of_le_one_left ht.1.le α1).trans ht.2.le)]
        have cap := lt.le.trans (eventMass_le_div_of_mem_rowEnvelope hd {b | c b ≤ y})
        rw [le_div_iff₀ α0, eventMass_eq_sum_filter, mul_comm] at cap
        simpa only [Set.mem_ofPred_eq] using cap

namespace Quantile

open Frequency

/-! ### Rows that read one uniform number -/

section Rows

variable {V : Type} [Fintype V] {T : ℕ} {K : TokenKernel V} {s : Fin T → V}

/-- **The lowest row.** For any scores of the answers there is a possible law of the complete row
of step `r` that reads one uniform number, such that at almost every number the answer to every
history has the quantile as its score. -/
theorem exists_lowRow (hK : IsRowStochastic K) (hs : Observed K s) (r : Fin T)
    (c : (Fin r → V) → V → ℝ) :
    ∃ q : StepRow V r → ℝ, PosteriorRow K s r q ∧ ∃ Z : ℝ → StepRow V r, MeasurableFibres Z ∧
      IsCalibrated uniformRank Z q ∧
      ∀ᵐ t ∂uniformRank, ∀ x, c x (Z t x) = rowQuantile K s r c x t := by
  classical
  have α0 := hs r
  have α1 := (hK (before [] s r)).le_one (s r)
  set α := K (before [] s r) (s r)
  choose e he using fun x : Fin r → V => exists_ranks (hK (List.ofFn x)) fun b => -c x b
  have part (x : Fin r → V) :=
    exists_part_of_answer (he x).fibres (he x).law α0 le_rfl (by rwa [zero_add])
  simp only [zero_add] at part
  let Z (t : ℝ) (x : Fin r → V) : V := if x = past s r then s r else e x (α * t)
  have fibre (x : Fin r → V) : MeasurableFibres fun t => Z t x := by
    intro a
    by_cases fact : x = past s r
    · simp only [Z, fact, ite_true]
      exact MeasurableSet.const _
    · simp only [Z, fact, ite_false]
      exact (part x).1 a
  have fibres : MeasurableFibres Z := by
    intro z
    have eq : {t | Z t = z} = ⋂ x, {t | Z t x = z x} := by
      ext t
      simp [funext_iff]
    rw [eq]
    exact MeasurableSet.iInter fun x => fibre x (z x)
  let q (z : StepRow V r) : ℝ := uniformRank.real {t | Z t = z}
  have law : IsCalibrated uniformRank Z q := fun z => rfl
  refine ⟨q, ⟨law.isProbVec fibres, fun z ne => ?_, fun x a => ?_⟩, Z, fibres, law, ?_⟩
  · by_contra other
    apply ne
    have empty : {t | Z t = z} = ∅ := by
      refine Set.eq_empty_of_forall_notMem fun t eq => other ?_
      rw [← show Z t = z from eq]
      exact ite_eq_left rfl
    change uniformRank.real {t | Z t = z} = 0
    rw [empty, measureReal_empty]
  · have marginal : ∑ z with z x = a, q z = uniformRank.real {t | Z t x = a} := by
      have mass := measureReal_mem_eq_eventMass uniformRank fibres {z | z x = a}
      rw [eventMass_eq_sum_filter] at mass
      exact mass.symm
    rw [marginal]
    by_cases fact : x = past s r
    · simp only [Z, fact, ite_true, ofFn_past]
      by_cases ha : s r = a
      · subst ha
        simp
      · simp only [ha, Set.ofPred_false, measureReal_empty, mul_zero]
        exact (hK _).nonneg a
    · simp only [Z, fact, ite_false]
      obtain ⟨-, d, hd, same⟩ := part x
      rw [same a, mul_comm, ← le_div_iff₀ α0]
      exact (hd.1 a).2
  · refine ae_all_iff.mpr fun x => ?_
    by_cases fact : x = past s r
    · simp [Z, rowQuantile, fact]
    · filter_upwards [ae_score_eq (hK (List.ofFn x)) (he x) α0 α1] with t ht
      simpa only [Z, rowQuantile, fact, ite_false] using ht

/-- The maximum of the quantiles over a set of histories is integrable. -/
theorem integrable_sup_rowQuantile (hK : IsRowStochastic K) (hs : Observed K s) (r : Fin T)
    (c : (Fin r → V) → V → ℝ) {B : Finset (Fin r → V)} (ne : B.Nonempty) :
    Integrable (fun t => B.sup' ne fun x => rowQuantile K s r c x t) uniformRank := by
  classical
  obtain ⟨-, -, Z, fibres, -, eq⟩ := exists_lowRow hK hs r c
  refine (integrable_comp_of_measurableFibres fibres fun z => B.sup' ne fun x => c x (z x)).congr ?_
  filter_upwards [eq] with t ht
  simp only [ht]

open Classical in
/-- **The lowest row attains the integral** for all sets of histories at once. -/
theorem exists_lowRow_mean (hK : IsRowStochastic K) (hs : Observed K s) (r : Fin T)
    (c : (Fin r → V) → V → ℝ) :
    ∃ q : StepRow V r → ℝ, PosteriorRow K s r q ∧ ∀ (B : Finset (Fin r → V)) (ne : B.Nonempty),
      ∑ z, q z * B.sup' ne (fun x => c x (z x)) =
        ∫ t, (B.sup' ne fun x => rowQuantile K s r c x t) ∂uniformRank := by
  obtain ⟨q, hq, Z, fibres, law, eq⟩ := exists_lowRow hK hs r c
  refine ⟨q, hq, fun B ne => ?_⟩
  have mean := integral_comp_eq_sum_fibres (μ := uniformRank) fibres
    fun z => B.sup' ne fun x => c x (z x)
  simp only [law _] at mean
  rw [← mean]
  refine integral_congr_ae ?_
  filter_upwards [eq] with t ht
  simp only [ht]

open Classical in
/-- **No row does better.** Under every possible law of the row, the mean of the largest score among
the answers to the histories in `B` is at least the integral. -/
theorem integral_le_rowMean (hK : IsRowStochastic K) (hs : Observed K s) {r : Fin T}
    (c : (Fin r → V) → V → ℝ) {q : StepRow V r → ℝ} (hq : PosteriorRow K s r q)
    {B : Finset (Fin r → V)} (ne : B.Nonempty) :
    ∫ t, (B.sup' ne fun x => rowQuantile K s r c x t) ∂uniformRank ≤
      ∑ z, q z * B.sup' ne (fun x => c x (z x)) := by
  refine integral_le_mean hq.law ne (integrable_sup_rowQuantile hK hs r c ne)
    fun x hx t ht y lt => ?_
  -- the score of the answer to `x` is at most the largest score
  have less : t < eventMass q {z | c x (z x) ≤ y} := lt.trans_le <|
    eventMass_mono hq.law.nonneg fun z (hz : _ ≤ y) =>
      (Finset.le_sup' (fun x => c x (z x)) hx).trans hz
  by_cases fact : x = past s r
  · subst fact
    rw [rowQuantile, ite_eq_left rfl]
    by_contra high
    have none : eventMass q {z | c (past s r) (z (past s r)) ≤ y} = 0 := by
      rw [eventMass_def]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases zero : q z = 0
      · rw [zero, ite_self]
      · refine ite_eq_right fun (hz : _ ≤ y) => high ?_
        rwa [hq.recorded z zero] at hz
    rw [none] at less
    exact ht.1.not_gt less
  · have α0 := hs r
    have α1 := (hK (before [] s r)).le_one (s r)
    rw [rowQuantile, ite_eq_right fact, scoreQuantile_le_iff (hK _) (mul_pos α0 ht.1)
      ((mul_le_of_le_one_left ht.1.le α1).trans ht.2.le)]
    have cap := eventMass_le_div_of_mem_rowEnvelope (answer_mem_envelope hs hq x) {b | c x b ≤ y}
    have push : eventMass (pushMass (fun z : StepRow V r => z x) q) {b | c x b ≤ y} =
        eventMass q {z | c x (z x) ≤ y} := by
      have mean := pushMass_integral (fun z : StepRow V r => z x) q
        fun b => if c x b ≤ y then 1 else 0
      simpa only [eventMass_def, Set.mem_ofPred_eq, mul_ite, mul_one, mul_zero] using mean
    rw [push, le_div_iff₀ α0, eventMass_eq_sum_filter (K (List.ofFn x))] at cap
    simp only [Set.mem_ofPred_eq] at cap
    nlinarith

end Rows

end Quantile

end WhichStep.Joint
