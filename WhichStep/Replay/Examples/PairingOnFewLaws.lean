module

public import WhichStep.Basic.Relabeling
public import WhichStep.Replay.PairingOnLaws

/-! # Pairings on few laws

`WhichPairing` is about one exact sampler that serves every law. When it is stable on all laws, it
has the joint law of Gumbel-max. On finitely many laws stability can leave more room. Two inverse
CDFs that list the same three tokens in different orders are both stable on the laws
`(1/6, 4/6, 1/6)` and `(1/6, 2/6, 3/6)`, and they pair the answers differently
(`two_stable_pairings`, `joint_laws_differ`).

A third law can remove this choice. The law `(1/8, 4/8, 3/8)` is in the middle between the two.
All samplers that are exact and stable on the three laws pair their answers to the first two in
one way (`third_law_forces_pairing`).
-/

@[expose] public section

namespace WhichStep.Replay.Examples

open MeasureTheory Set
open Basic.Probability (IsProbVec)
open Basic.Sampling (IsCalibratedOn MeasurableFibres ae_mem_Ico_uniformRank cumulative inverseCDF
  inverseCDF_eq_iff inverseCDF_isCalibratedOn inverseCDF_law inverseCell orderInverseCDF
  orderInverseCDF_isCalibratedOn sharedNoiseTable uniformRank)
open Basic.BanInvariance (Exact)
open Basic.Relabeling.IDOrder (orderedDraw orderedDraw_eq_orderInverseCDF)

universe u

/-! ### Two laws on three tokens -/

/-- Stability asked only of the laws in `F`. This is a short name for `IsStableOn`. -/
abbrev StableOn {Ω : Type*} [MeasurableSpace Ω] {n : ℕ} (F : Set (Fin (n + 3) → ℝ))
    (μ : Measure Ω) (S : (Fin (n + 3) → ℝ) → Ω → Fin (n + 3)) : Prop :=
  IsStableOn F μ S

/-- The law `(1/6, 4/6, 1/6)` on three tokens. -/
noncomputable def lawP : Fin 3 → ℝ := ![1 / 6, 4 / 6, 1 / 6]

/-- The law `(1/6, 2/6, 3/6)` on three tokens. -/
noncomputable def lawQ : Fin 3 → ℝ := ![1 / 6, 2 / 6, 3 / 6]

/-- The inverse CDF that lists the three tokens in the order `1, 0, 2`. It is
`fun p z => e (inverseCDF (p ∘ e) z)` for the exchange `e` of the tokens `0` and `1`. -/
noncomputable abbrev swappedInverseCDF : (Fin 3 → ℝ) → ℝ → Fin 3 := orderedDraw (Equiv.swap 0 1)

private theorem isProbVec_lawP : IsProbVec lawP := by
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> norm_num [lawP]
  · norm_num [lawP, Fin.sum_univ_three]

private theorem isProbVec_lawQ : IsProbVec lawQ := by
  refine ⟨fun a => ?_, ?_⟩
  · fin_cases a <;> norm_num [lawQ]
  · norm_num [lawQ, Fin.sum_univ_three]

/-- On three tokens the inverse CDF compares its noise with `p 0` and with `p 0 + p 1`. -/
private theorem inverseCDF_three {p : Fin 3 → ℝ} (hp : IsProbVec p) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) :
    inverseCDF p z = if z < p 0 then 0 else if z < p 0 + p 1 then 1 else 2 := by
  have total := hp.sum_eq_one
  rw [Fin.sum_univ_three] at total
  rw [inverseCDF_eq_iff p hp hz]
  split_ifs with h₀ h₁
  · simpa [inverseCell, cumulative, Fin.sum_univ_three] using ⟨hz.1, h₀⟩
  · simpa [inverseCell, cumulative, Fin.sum_univ_three] using ⟨not_lt.mp h₀, h₁⟩
  · simpa [inverseCell, cumulative, Fin.sum_univ_three, total] using ⟨not_lt.mp h₁, hz.2⟩

/-- In the order `1, 0, 2` the inverse CDF compares its noise with `p 1` and with `p 1 + p 0`. -/
private theorem swappedInverseCDF_three {p : Fin 3 → ℝ} (hp : IsProbVec p) {z : ℝ}
    (hz : z ∈ Ico (0 : ℝ) 1) :
    swappedInverseCDF p z = if z < p 1 then 1 else if z < p 1 + p 0 then 0 else 2 := by
  rw [swappedInverseCDF, orderedDraw, inverseCDF_three (hp.comp_equiv _) hz]
  simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right]
  split_ifs <;> decide

private theorem stableOn_inverseCDF : StableOn {lawP, lawQ} uniformRank inverseCDF := by
  intro p hp q hq i j hij odds
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_mem_Ico_uniformRank] with z hz
  rintro ⟨h₁, h₂⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp only [inverseCDF_three isProbVec_lawP hz, inverseCDF_three isProbVec_lawQ hz] at h₁ h₂ <;>
    subst h₁ h₂ <;> split_ifs at hij odds <;> norm_num [lawP, lawQ] at * <;> linarith

private theorem stableOn_swappedInverseCDF :
    StableOn {lawP, lawQ} uniformRank swappedInverseCDF := by
  intro p hp q hq i j hij odds
  rw [measure_eq_zero_iff_ae_notMem]
  filter_upwards [ae_mem_Ico_uniformRank] with z hz
  rintro ⟨h₁, h₂⟩
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;>
    simp only [swappedInverseCDF_three isProbVec_lawP hz,
      swappedInverseCDF_three isProbVec_lawQ hz] at h₁ h₂ <;>
    subst h₁ h₂ <;> split_ifs at hij odds <;> norm_num [lawP, lawQ] at * <;> linarith

/-- Listing the tokens in another order keeps the inverse CDF exact. -/
private theorem exact_orderedDraw {n : ℕ} (e : Equiv.Perm (Fin (n + 1))) :
    Exact uniformRank (orderedDraw e) := by
  have eq : orderedDraw e =
      @orderInverseCDF _ _ (LinearOrder.lift' e.symm e.symm.injective) _ :=
    funext fun p => funext fun z => orderedDraw_eq_orderInverseCDF e p z
  rw [eq]
  exact @orderInverseCDF_isCalibratedOn _ _ (LinearOrder.lift' e.symm e.symm.injective) _

/-- **Two stable pairings on two laws.** The inverse CDF in the order `0, 1, 2` and the inverse
CDF in the order `1, 0, 2` are exact, and both are stable on the laws `(1/6, 4/6, 1/6)` and
`(1/6, 2/6, 3/6)`, in both directions. When the answer to the first law is the token `0`, the
answer to the second law is almost surely `0` in the order `0, 1, 2`, and it is almost surely `2`
in the order `1, 0, 2`. -/
theorem two_stable_pairings :
    (Exact uniformRank (inverseCDF (n := 2)) ∧ StableOn {lawP, lawQ} uniformRank inverseCDF ∧
      ∀ᵐ z ∂uniformRank, inverseCDF lawP z = 0 → inverseCDF lawQ z = 0) ∧
    Exact uniformRank swappedInverseCDF ∧ StableOn {lawP, lawQ} uniformRank swappedInverseCDF ∧
      ∀ᵐ z ∂uniformRank, swappedInverseCDF lawP z = 0 → swappedInverseCDF lawQ z = 2 := by
  refine ⟨⟨inverseCDF_isCalibratedOn, stableOn_inverseCDF, ?_⟩, exact_orderedDraw _,
    stableOn_swappedInverseCDF, ?_⟩
  · filter_upwards [ae_mem_Ico_uniformRank] with z hz
    rw [inverseCDF_three isProbVec_lawP hz, inverseCDF_three isProbVec_lawQ hz]
    split_ifs <;> norm_num [lawP, lawQ] at * <;> linarith
  · filter_upwards [ae_mem_Ico_uniformRank] with z hz
    rw [swappedInverseCDF_three isProbVec_lawP hz, swappedInverseCDF_three isProbVec_lawQ hz]
    split_ifs <;> norm_num [lawP, lawQ] at * <;> linarith

/-- The two orders give the pair of answers different joint laws. Both answers are the token `0`
with probability `1 / 6` in the order `0, 1, 2` and with probability `0` in the order `1, 0, 2`. -/
theorem joint_laws_differ :
    sharedNoiseTable uniformRank (inverseCDF lawP) (inverseCDF lawQ) 0 0 = 1 / 6 ∧
      sharedNoiseTable uniformRank (swappedInverseCDF lawP) (swappedInverseCDF lawQ) 0 0 = 0 := by
  obtain ⟨⟨-, -, keep⟩, -, -, move⟩ := two_stable_pairings
  constructor
  · have eq : {z | inverseCDF lawP z = 0 ∧ inverseCDF lawQ z = 0} =ᵐ[uniformRank]
        {z | inverseCDF lawP z = 0} := by
      filter_upwards [keep] with z hz
      exact ⟨And.left, fun h => ⟨h, hz h⟩⟩
    rw [sharedNoiseTable, measureReal_congr eq, inverseCDF_law lawP isProbVec_lawP 0]
    norm_num [lawP]
  · refine (measureReal_eq_zero_iff (μ := uniformRank)).mpr
      (measure_eq_zero_iff_ae_notMem.mpr ?_)
    filter_upwards [move] with z hz ⟨h₁, h₂⟩
    exact absurd ((hz h₁).symm.trans h₂) (by decide)

/-! ### A third law in the middle -/

/-- The law `(1/8, 4/8, 3/8)` on three tokens. It is proportional to the larger of `lawP` and
`lawQ`. -/
noncomputable def lawM : Fin 3 → ℝ := ![1 / 8, 4 / 8, 3 / 8]

private theorem laws_pos : ∀ r ∈ ({lawP, lawQ, lawM} : Set (Fin 3 → ℝ)),
    IsProbVec r ∧ ∀ a, 0 < r a := by
  have isProbVec_lawM : IsProbVec lawM := by
    refine ⟨fun a => ?_, ?_⟩
    · fin_cases a <;> norm_num [lawM]
    · norm_num [lawM, Fin.sum_univ_three]
  rintro r (rfl | rfl | rfl)
  · exact ⟨isProbVec_lawP, fun a => by fin_cases a <;> norm_num [lawP]⟩
  · exact ⟨isProbVec_lawQ, fun a => by fin_cases a <;> norm_num [lawQ]⟩
  · exact ⟨isProbVec_lawM, fun a => by fin_cases a <;> norm_num [lawM]⟩

/-- `lawM` is the law in the middle between `lawP` and `lawQ`. They agree at the token `0`, `lawQ`
is larger at `2`, and `lawP` is larger at `1`. -/
private theorem lawM_is_middle :
    (∀ a, a ≠ 2 → a ≠ 1 → lawQ a = 1 * lawP a) ∧ 1 * lawP 2 ≤ lawQ 2 ∧ lawQ 1 ≤ 1 * lawP 1 ∧
      (fun a => max (1 * lawP a) (lawQ a) / ∑ b, max (1 * lawP b) (lawQ b)) = lawM := by
  refine ⟨fun a h₂ h₁ => ?_, by norm_num [lawP, lawQ], by norm_num [lawP, lawQ], funext fun a => ?_⟩
  · obtain rfl : a = 0 := by lia
    norm_num [lawP, lawQ]
  · fin_cases a <;> norm_num [lawP, lawQ, lawM, Fin.sum_univ_three]

/-- **A third law leaves one pairing.** The laws `(1/6, 4/6, 1/6)` and `(1/6, 2/6, 3/6)` alone do
not force the pairing of their answers. Together with the law `(1/8, 4/8, 3/8)` they do. -/
theorem third_law_forces_pairing :
    ¬ PairIsForced.{u} {lawP, lawQ} lawP lawQ ∧
      PairIsForced.{u} {lawP, lawQ, lawM} lawP lawQ := by
  constructor
  · intro forced
    obtain ⟨i, j, ρ, -, rest, gain, lose, mid⟩ := (pairIsForcedIff (toFinite _)
      (fun r hr => laws_pos r (by rcases hr with rfl | rfl <;> simp)) _ (by simp) _ (by simp)).mp
      forced
    have odds {m} (eq : _ = m) := odds_of_middle (isProbVec_lawP.1) (isProbVec_lawQ.1) rest gain
      lose eq.symm
    rcases mid with eq | eq
    · by_cases h : 0 = j
      · have := (odds eq).2 1 (h ▸ by decide) 2
        norm_num [lawP, lawQ] at this
      · have := (odds eq).2 0 h 2
        norm_num [lawP, lawQ] at this
    · by_cases h : 0 = i
      · have := (odds eq).1 2 (h ▸ by decide) 1
        norm_num [lawP, lawQ] at this
      · have := (odds eq).1 0 h 1
        norm_num [lawP, lawQ] at this
  · obtain ⟨rest, gain, lose, eq⟩ := lawM_is_middle
    exact (pairIsForcedIff (toFinite _) laws_pos _ (by simp) _ (by simp)).mpr
      ⟨2, 1, 1, by decide, rest, gain, lose, .inr (.inr eq)⟩

/-- With the third law in the list both answers are the token `0` with probability `1 / 8`. This
holds for every sampler that is exact and stable on the three laws. In `joint_laws_differ` the
same probability is `1 / 6` for one order and `0` for the other. -/
theorem both_zero_of_third_law {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {S : (Fin 3 → ℝ) → Ω → Fin 3} (fib : ∀ r, MeasurableFibres (S r))
    (cal : IsCalibratedOn {lawP, lawQ, lawM} μ S) (stab : StableOn {lawP, lawQ, lawM} μ S) :
    sharedNoiseTable μ (S lawP) (S lawQ) 0 0 = 1 / 8 := by
  obtain ⟨rest, gain, lose, eq⟩ := lawM_is_middle
  obtain ⟨up, down⟩ := odds_of_middle isProbVec_lawP.1 isProbVec_lawQ.1 rest gain lose eq.symm
  rw [sharedNoiseTable, pair_law_of_middle fib cal stab (by simp) (by simp) (by simp) (by decide)
    up down]
  norm_num [lawM]

end WhichStep.Replay.Examples
