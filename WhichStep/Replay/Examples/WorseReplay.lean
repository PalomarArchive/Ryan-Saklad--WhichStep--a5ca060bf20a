module

public import WhichStep.Replay.PairingOnLawsStatement

/-! # How often a replay is worse than the run

The tokens `0`, `1` and `2` are scores. A run draws `1` or `2` and its replay `0` or `1`, each with
probability `1/2`. The table shows the probability that the replay gets a lower score than the run
(`worse_replay`).

| replay | probability |
|---|---|
| Gumbel-max with the noise of the run | `2/3` |
| rerun, with fresh noise | `3/4` |
| inverse CDF with the noise of the run | `1` |
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec eventMass_def toMeasure toMeasure_real_setOf)
open Basic.Sampling (IsCalibratedOn ae_mem_Ico_uniformRank agreementCell clocks draw
  draw_measurableFibres draw_respects inverseCDF inverseCDF_eq_iff inverseCDF_isCalibratedOn
  inverseCell measureReal_pair_mem_eq_eventMass raceTable raceTable_coupling raceTable_diag_eq
  raceTable_eq_sharedNoiseTable uniformRank)

/-- The run draws the score `1` or `2`. -/
noncomputable def runScores : Fin 3 → ℝ := ![0, 1 / 2, 1 / 2]

/-- The replay draws the score `0` or `1`. -/
noncomputable def replayScores : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]

theorem isProbVec_runScores : IsProbVec runScores :=
  ⟨fun a => by fin_cases a <;> norm_num [runScores], by
    norm_num [runScores, Fin.sum_univ_three]⟩

theorem isProbVec_replayScores : IsProbVec replayScores :=
  ⟨fun a => by fin_cases a <;> norm_num [replayScores], by
    norm_num [replayScores, Fin.sum_univ_three]⟩

/-- The cell of a token on three tokens, with the cumulative sums written out. -/
private theorem inverseCell_three (p : Fin 3 → ℝ) (w : ℝ) (i : Fin 3) : inverseCell p w i ↔
    ((if 0 < i.val then p 0 else 0) + (if 1 < i.val then p 1 else 0) +
        if 2 < i.val then p 2 else 0) ≤ w ∧
      w < (if 0 < i.val + 1 then p 0 else 0) + (if 1 < i.val + 1 then p 1 else 0) +
        if 2 < i.val + 1 then p 2 else 0 :=
  Iff.of_eq (congrArg₂ (fun x y => x ≤ w ∧ w < y) (Fin.sum_univ_three _) (Fin.sum_univ_three _))

/-- With one uniform number the inverse CDF gives the run the next higher score. -/
private theorem inverseCDF_scores {w : ℝ} (hw : w ∈ Ico (0 : ℝ) 1) :
    inverseCDF runScores w = (if w < 1 / 2 then 1 else 2) ∧
      inverseCDF replayScores w = if w < 1 / 2 then 0 else 1 := by
  obtain ⟨w0, w1⟩ := hw
  rcases lt_or_ge w (1 / 2) with h | h
  · rw [ite_eq_left h, ite_eq_left h]
    constructor
    · refine (inverseCDF_eq_iff _ isProbVec_runScores ⟨w0, w1⟩ _).mpr
        ((inverseCell_three _ _ _).mpr ?_)
      constructor <;> norm_num [runScores] <;> linarith
    · refine (inverseCDF_eq_iff _ isProbVec_replayScores ⟨w0, w1⟩ _).mpr
        ((inverseCell_three _ _ _).mpr ?_)
      constructor <;> norm_num [replayScores] <;> linarith
  · rw [ite_eq_right h.not_gt, ite_eq_right h.not_gt]
    constructor
    · refine (inverseCDF_eq_iff _ isProbVec_runScores ⟨w0, w1⟩ _).mpr
        ((inverseCell_three _ _ _).mpr ?_)
      constructor <;> norm_num [runScores] <;> linarith
    · refine (inverseCDF_eq_iff _ isProbVec_replayScores ⟨w0, w1⟩ _).mpr
        ((inverseCell_three _ _ _).mpr ?_)
      constructor <;> norm_num [replayScores] <;> linarith

/-- **A replay that is worse more often than a rerun.** Under Gumbel-max the replay gets a lower
score than the run with probability `2/3`, and a rerun does with probability `3/4`. The inverse CDF
is exact and stable on the two laws, but its replay gets a lower score for sure. -/
theorem worse_replay :
    (clocks (Fin 3)).real {z | draw replayScores z < draw runScores z} = 2 / 3 ∧
    ((toMeasure runScores isProbVec_runScores).prod
      (toMeasure replayScores isProbVec_replayScores)).real {x | x.2 < x.1} = 3 / 4 ∧
    IsCalibratedOn {runScores, replayScores} uniformRank inverseCDF ∧
    IsStableOn {runScores, replayScores} uniformRank inverseCDF ∧
    ∀ w ∈ Ico (0 : ℝ) 1, inverseCDF replayScores w < inverseCDF runScores w := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have table : (clocks (Fin 3)).real {z | draw replayScores z < draw runScores z} =
        ∑ x : Fin 3 × Fin 3, if x.2 < x.1 then raceTable runScores replayScores x.1 x.2 else 0 := by
      have pair := measureReal_pair_mem_eq_eventMass (clocks (Fin 3))
        (draw_measurableFibres runScores) (draw_measurableFibres replayScores) {x | x.2 < x.1}
      rw [← raceTable_eq_sharedNoiseTable _ _ isProbVec_runScores isProbVec_replayScores _ _
        (draw_respects _) (draw_respects _), eventMass_def] at pair
      exact pair
    have both : raceTable runScores replayScores 1 1 = 1 / 3 := by
      rw [raceTable_diag_eq _ _ isProbVec_runScores.1 isProbVec_replayScores.1]
      norm_num [agreementCell, Fin.sum_univ_three, runScores, replayScores]
    have coupling := raceTable_coupling _ _ isProbVec_runScores isProbVec_replayScores
    have row (a) := coupling.row a
    have col := coupling.col 2
    have r1 := row 1
    have r2 := row 2
    have p1 : runScores 1 = 1 / 2 := rfl
    have p2 : runScores 2 = 1 / 2 := rfl
    have q2 : replayScores 2 = 0 := rfl
    rw [Fin.sum_univ_three] at r1 r2 col
    rw [p1] at r1
    rw [p2] at r2
    rw [q2] at col
    have n (a) := coupling.nonneg a 2
    have t12 : raceTable runScores replayScores 1 2 = 0 := by linarith [n 0, n 1, n 2]
    have t22 : raceTable runScores replayScores 2 2 = 0 := by linarith [n 0, n 1, n 2]
    rw [table, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, Fin.isValue, show ¬(0 : Fin 3) < 0 by decide,
      show ¬(1 : Fin 3) < 0 by decide, show ¬(2 : Fin 3) < 0 by decide,
      show (0 : Fin 3) < 1 by decide, show ¬(1 : Fin 3) < 1 by decide,
      show ¬(2 : Fin 3) < 1 by decide, show (0 : Fin 3) < 2 by decide,
      show (1 : Fin 3) < 2 by decide, show ¬(2 : Fin 3) < 2 by decide, ite_true, ite_false]
    linarith
  · have slices : {x : Fin 3 × Fin 3 | x.2 < x.1} = ⋃ a : Fin 3, {a} ×ˢ Iio a := by
      ext ⟨a, b⟩
      simp
    have apart : Pairwise (Function.onFun Disjoint fun a : Fin 3 =>
        ({a} ×ˢ Iio a : Set (Fin 3 × Fin 3))) := by
      intro a b ab
      refine disjoint_left.mpr fun x (h : x ∈ {a} ×ˢ Iio a) (h' : x ∈ {b} ×ˢ Iio b) => ab ?_
      exact (show x.1 = a from h.1).symm.trans h'.1
    rw [slices, measureReal_iUnion_fintype apart fun a =>
      (measurableSet_singleton a).prod (toFinite _).measurableSet]
    have cell (a : Fin 3) : ((toMeasure runScores isProbVec_runScores).prod
        (toMeasure replayScores isProbVec_replayScores)).real ({a} ×ˢ Iio a) =
        runScores a * ∑ b, if b < a then replayScores b else 0 := by
      rw [measureReal_prod_prod, Basic.Probability.toMeasure_real_singleton]
      exact congrArg (runScores a * ·) (toMeasure_real_setOf isProbVec_replayScores fun b => b < a)
    simp only [cell, Fin.sum_univ_three]
    norm_num [runScores, replayScores, Fin.lt_def]
  · refine inverseCDF_isCalibratedOn.mono ?_
    rintro _ (rfl | rfl)
    · exact isProbVec_runScores
    · exact isProbVec_replayScores
  · intro p hp q hq i j ij odds
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [ae_mem_Ico_uniformRank] with w hw
    obtain ⟨run, replay⟩ := inverseCDF_scores hw
    rintro ⟨h₁, h₂⟩
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
      simp only [run, replay] at h₁ h₂ <;> subst h₁ h₂ <;> split_ifs at ij odds <;>
      first
        | exact ij rfl
        | exact absurd odds (by norm_num [runScores, replayScores])
  · intro w hw
    obtain ⟨run, replay⟩ := inverseCDF_scores hw
    rw [run, replay]
    split_ifs <;> decide

end WhichStep.Replay.Examples
