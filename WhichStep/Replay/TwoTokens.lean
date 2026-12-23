module

public import WhichStep.Replay.TwoTokensStatement
public import WhichStep.Replay.WhichPairing

/-! # With two tokens all stable samplers are the same

This file proves `TwoTokens`. For two tokens stability and the order property are the same: the odds
of the upper token rise exactly if mass moves upward. So `hasOrderProperty_iff_inverseCDF` applies
to every exact stable sampler, and Gumbel-max is one.
-/

@[expose] public section

namespace WhichStep.Replay

open MeasureTheory Set
open Basic.Probability (IsProbVec)
open Basic.Sampling (clocks draw draw_isCalibratedOn draw_measurable inverseCDF
  measurable_inverseCDF uniformRank)
open Basic.BanInvariance (Exact)

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} {S : (Fin 2 → ℝ) → Ω → Fin 2}

/-- On two tokens a stable sampler has the order property. -/
theorem hasOrderProperty_of_stable_two (stab : ∀ p q, IsProbVec p → IsProbVec q → ∀ i j, i ≠ j →
    q j * p i ≤ q i * p j → μ {ω | S p ω = i ∧ S q ω = j} = 0) : HasOrderProperty μ S := by
  intro p q hp hq up
  have top (r : Fin 2 → ℝ) : ∑ i with (1 : Fin 2) ≤ i, r i = r 1 := by
    rw [show (Finset.univ.filter fun i : Fin 2 => 1 ≤ i) = {1} by decide, Finset.sum_singleton]
  have le := up 1
  rw [top, top] at le
  have p0 := hp.2
  have q0 := hq.2
  rw [Fin.sum_univ_two] at p0 q0
  have null := stab p q hp hq 1 0 (by decide) (by
    rw [show q 0 = 1 - q 1 by linarith, show p 0 = 1 - p 1 by linarith]
    linarith)
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp null] with ω no
  by_contra lt
  refine no ⟨?_, ?_⟩ <;> have := not_le.mp lt <;> simp only [Fin.lt_def] at this <;>
    apply Fin.ext <;> simp <;> omega

/-- An exact stable sampler on two tokens is the inverse CDF of one uniform number. -/
private theorem inverseCDF_of_stable_two [IsProbabilityMeasure μ] (meas : ∀ p, Measurable (S p))
    (cal : Exact μ S) (stab : ∀ p q, IsProbVec p → IsProbVec q → ∀ i j, i ≠ j →
      q j * p i ≤ q i * p j → μ {ω | S p ω = i ∧ S q ω = j} = 0) :
    (∃ W : Ω → ℝ, Measurable W ∧ μ.map W = uniformRank ∧
      ∀ p, IsProbVec p → ∀ᵐ ω ∂μ, S p ω = inverseCDF p (W ω)) ∧
    ∀ (r : ℕ) (p : Fin r → Fin 2 → ℝ), (∀ k, IsProbVec (p k)) → ∀ a : Fin r → Fin 2,
      μ {ω | ∀ k, S (p k) ω = a k} = uniformRank {w | ∀ k, inverseCDF (p k) w = a k} := by
  have cdf := (hasOrderProperty_iff_inverseCDF meas cal).mp (hasOrderProperty_of_stable_two stab)
  refine ⟨cdf, fun r p hp a => ?_⟩
  obtain ⟨W, mW, law, draws⟩ := cdf
  have m : MeasurableSet {w | ∀ k, inverseCDF (p k) w = a k} := by
    rw [ofPred_forall]
    exact .iInter fun k => measurable_inverseCDF (p k) (hp k).1 (measurableSet_singleton (a k))
  rw [← law, Measure.map_apply mW m]
  refine measure_congr ?_
  filter_upwards [ae_all_iff.mpr fun k => draws (p k) (hp k)] with ω h
  exact forall_congr' fun k => by rw [h k]

/-- Gumbel-max on two tokens is stable. -/
private theorem draw_stable_two (p q : Fin 2 → ℝ) (hp : IsProbVec p) (hq : IsProbVec q)
    (i j : Fin 2) (ne : i ≠ j) (odds : q j * p i ≤ q i * p j) :
    clocks (Fin 2) {z | draw p z = i ∧ draw q z = j} = 0 :=
  measure_eq_zero_iff_ae_notMem.mpr <| (Basic.Gumbel.stability p q hp hq).mono
    fun _ h both => h i j ne both.1 odds both.2

theorem twoTokens : TwoTokens.{u} := by
  intro Ω _ μ _ S meas cal stab
  obtain ⟨cdf, laws⟩ := inverseCDF_of_stable_two meas cal stab
  refine ⟨cdf, fun r p hp a => ⟨laws r p hp a, (laws r p hp a).trans ?_⟩⟩
  exact ((inverseCDF_of_stable_two draw_measurable draw_isCalibratedOn draw_stable_two).2
    r p hp a).symm

end WhichStep.Replay
