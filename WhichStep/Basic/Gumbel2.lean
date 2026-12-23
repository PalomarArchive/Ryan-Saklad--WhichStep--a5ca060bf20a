module

public import WhichStep.Basic.Coupling

/-! # Disagreement under shared Gumbel clocks

For laws at total variation `d`, the probability of different draws is at most `2d/(1+d)`.
The proof writes disagreement as one minus the sum of the diagonal masses.
The complementary lower bound for the family of laws omitting one label each is
`omit_label_pair_floor` in the section on simultaneous disagreement.
-/

@[expose] public section

noncomputable section

namespace WhichStep.Basic.Gumbel

open MeasureTheory Finset
open Probability
open Sampling
open Coupling

/-- Two Gumbel draws on shared clocks disagree with probability one minus the closed-form
agreement. -/
theorem draw_disagreement {V : Type*} [Fintype V] [Inhabited V] (p q : V → ℝ)
    (hp : IsProbVec p) (hq : IsProbVec q) :
    (clocks V).real {x | draw p x ≠ draw q x} = 1 - ∑ i, agreementCell p q i := by
  classical
  have meas : MeasurableSet {x : V → ℝ | draw p x = draw q x} := by
    have : {x : V → ℝ | draw p x = draw q x} =
        ⋃ a, {x | draw p x = a} ∩ {x | draw q x = a} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
      exact ⟨fun h => ⟨_, rfl, h.symm⟩, fun ⟨_, h1, h2⟩ => h1.trans h2.symm⟩
    rw [this]
    exact MeasurableSet.iUnion fun a =>
      (draw_measurableFibres p a).inter (draw_measurableFibres q a)
  rw [show {x | draw p x ≠ draw q x} = {x : V → ℝ | draw p x = draw q x}ᶜ from rfl,
    probReal_compl_eq_one_sub meas, measureReal_def,
    draw_agreement_mass p q hp hq (draw p) (draw q) (draw_respects p) (draw_respects q),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => agreementCell_nonneg hp.1 i)]

/-- Shared Gumbel clocks disagree with probability at most the envelope of the total
variation. -/
theorem gumbel_disagreement_envelope : GumbelDisagreementEnvelope := by
  intro V _ _ p q hp hq
  rw [draw_disagreement p q hp hq]
  exact agreement_tv_bound p q hp hq

end WhichStep.Basic.Gumbel

end
