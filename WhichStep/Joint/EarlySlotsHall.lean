module

public import Mathlib
public import WhichStep.Joint.EarlySlotsHallStatement
public import WhichStep.Joint.PassHallProgram

/-! # Solving for an exact rounded charge with no answer or slack variables -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability
open Finset

variable {E : Type} [Fintype E] [DecidableEq E] {M N α : ℕ}

omit [Fintype E] in
theorem slotCount_le (σ : Fin M → E) (S : Finset E) : slotCount σ S ≤ M := by
  refine le_trans (b := ∑ _ : Fin M, 1) ?_ (by simp)
  exact sum_le_sum fun i _ => by split <;> omega

theorem slotCount_mass (σ : Fin M → E) (S : Finset E) :
    ∑ g ∈ S, pushMass σ (uniformVec (Fin M)) g = (slotCount σ S : ℝ) / M := by
  have eq := pushMass_integral σ (uniformVec (Fin M))
    (fun g => if g ∈ S then (1 : ℝ) else 0)
  rw [show (∑ g ∈ S, pushMass σ (uniformVec (Fin M)) g) =
      ∑ g, pushMass σ (uniformVec (Fin M)) g * (if g ∈ S then (1 : ℝ) else 0) by
    simp [mul_ite], eq]
  simp only [slotCount, Nat.cast_sum, Finset.sum_div, uniformVec_apply, Fintype.card_fin]
  exact sum_congr rfl fun i _ => by split <;> simp

/-- A set of all positive discrepancies witnesses the largest increase in mass. -/
theorem tv_cuts (σ : Fin M → E) (hM : 0 < M) {w : E → ℝ} (hw : IsProbVec w)
    (b : ℝ) :
    totalVariation w (pushMass σ (uniformVec (Fin M))) ≤ b ↔
    ∀ S : Finset E, ∑ g ∈ S, w g ≤ (slotCount σ S : ℝ) / M + b := by
  let : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
  have mass := hw.sum_eq_one.trans (isProbVec_pushMass σ isProbVec_uniformVec).sum_eq_one.symm
  simp_rw [← slotCount_mass]
  constructor
  · intro le S
    exact sub_le_iff_le_add'.mp ((sum_sub_sum_le_totalVariation mass S).trans le)
  intro h
  rw [totalVariation_eq_sum_filter mass, sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr (h _)

omit [Fintype E] in
theorem chargeCap_iff (hM : 0 < M) (hN : 0 < N) (hα : 0 < α)
    (cap : Finset E → ℕ) (σ : Fin M → E) (j : ℕ) (S : Finset E) (v : ℝ) :
    ((α * M * N : ℕ) : ℝ) * v ≤ chargeCap α cap σ N j S ↔
      (α : ℝ) * v ≤ cap S ∧ v ≤ (slotCount σ S : ℝ) / M + (j : ℝ) / N := by
  simp only [chargeCap, Nat.cast_min, Nat.cast_mul, Nat.cast_add, le_min_iff]
  apply and_congr
  · rw [mul_right_comm _ (N : ℝ), mul_le_mul_iff_left₀ (by positivity),
      mul_right_comm _ (M : ℝ), mul_le_mul_iff_left₀ (by positivity)]
  · rw [mul_assoc (α : ℝ) M N, mul_assoc, mul_le_mul_iff_right₀ (by positivity)]
    rw [div_add_div _ _ (by positivity) (by positivity), le_div_iff₀ (by positivity)]
    ring_nf

theorem hallChargeTest : HallChargeTest := by
  intro E _ _ M N α B cap hM hN hα small bound σ j
  have hb := hα.trans_le small
  have hn : α * M * N ≤ B * M * N :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ small)
  have hs (S : Finset E) : chargeCap α cap σ N j S ≤ B * M * N :=
    (min_le_left _ _).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (bound S)))
  obtain ⟨test, work, bits⟩ := hallProgramTest _ _ (fun _ => 0) 0
    (by positivity : 0 < B * M * N) hn hs (fun _ => Nat.zero_le _) (Nat.zero_le _)
  refine ⟨test.trans (exists_congr fun w => ?_), work, bits⟩
  simp only [Nat.cast_zero, mul_zero, sum_const_zero, le_refl, and_true,
    chargeCap_iff hM hN hα, forall_and]
  constructor
  · rintro ⟨hw, hc, hn⟩
    exact ⟨⟨hw, hc⟩, (tv_cuts σ hM hw _).mpr hn⟩
  rintro ⟨⟨hw, hc⟩, hn⟩
  exact ⟨hw, hc, (tv_cuts σ hM hw _).mp hn⟩

end WhichStep.Joint.EarlySlots
