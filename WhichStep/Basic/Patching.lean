module

public import WhichStep.Basic.Combinatorics

/-! # Möbius coefficients of a game on coalitions -/

@[expose] public section

noncomputable section

/-! ## Statement: subset Möbius coefficients of a coalition game -/

namespace WhichStep.Basic.Patching

open Finset

variable {I : Type*} [DecidableEq I]

/-- The subset Möbius coefficient of a scalar observation on finite masks. -/
def coalitionInteraction (effect : Finset I → ℝ) (T : Finset I) : ℝ :=
  ∑ A ∈ Iic T, IncidenceAlgebra.mu ℝ A T * effect A

/-- Every mask effect is the sum of its subset coefficients. The change in
one site's conditional effect sums precisely the interactions containing that
site and at least one member of the conditioning mask. -/
def CoalitionEffectReconstruction (effect : Finset I → ℝ) : Prop :=
  (∀ S, effect S = ∑ T ∈ S.powerset, coalitionInteraction effect T) ∧
    ∀ S u, u ∉ S →
      effect (insert u S) - effect S - (effect {u} - effect ∅) =
        ∑ T ∈ S.powerset.erase ∅, coalitionInteraction effect (insert u T)

end WhichStep.Basic.Patching

end

noncomputable section

/-! ## Subset Möbius coefficients of a coalition game

* `sum_powerset_coalitionInteraction`: every game is the sum of its coefficients below each
  coalition, and `coalitionEffectReconstruction` adds the identity for the conditional effects.
* `coalitionInteraction_sum_powerset`: the coefficients of the game `S ↦ ∑ T ⊆ S, e T` are `e`.
-/

namespace WhichStep.Basic.Patching

open Finset
open Combinatorics (sum_Iic_moebius moebius_sum_Iic)

variable {I : Type*} [DecidableEq I]

/-- Every game is the sum of its subset coefficients below each coalition. -/
theorem sum_powerset_coalitionInteraction (effect : Finset I → ℝ) (S : Finset I) :
    ∑ T ∈ S.powerset, coalitionInteraction effect T = effect S := by
  rw [← Iic_eq_powerset]
  exact sum_Iic_moebius effect S

/-- The subset coefficients of the game `S ↦ ∑ T ⊆ S, e T` are `e`. -/
theorem coalitionInteraction_sum_powerset (e : Finset I → ℝ) :
    coalitionInteraction (fun S => ∑ T ∈ S.powerset, e T) = e := by
  funext T
  have h := moebius_sum_Iic e T
  simp only [Iic_eq_powerset] at h
  rw [coalitionInteraction, Iic_eq_powerset]
  exact h

/-- Subset inversion and the conditional effect identity of Gong et al.,
*Conditional Co-Ablation*, Proposition 2, arXiv:2607.01940v3. The scalar
observable can be a logit coordinate, a log-odds contrast, or a loss. -/
theorem coalitionEffectReconstruction (effect : Finset I → ℝ) :
    CoalitionEffectReconstruction effect := by
  have reconstruct (S : Finset I) :
      effect S = ∑ T ∈ S.powerset, coalitionInteraction effect T :=
    (sum_powerset_coalitionInteraction effect S).symm
  refine ⟨reconstruct, fun S u hu => ?_⟩
  let coeff := coalitionInteraction effect
  have conditional (R : Finset I) (hR : u ∉ R) : effect (insert u R) - effect R =
      ∑ T ∈ R.powerset, coeff (insert u T) := by
    rw [reconstruct (insert u R), sum_powerset_insert hR, ← reconstruct R, add_sub_cancel_left]
  have singleton : effect {u} - effect ∅ = coeff {u} := by
    simpa using conditional ∅ (notMem_empty u)
  rw [conditional S hu, singleton]
  have split := sum_erase_add (s := S.powerset) (a := (∅ : Finset I))
    (f := fun T => coeff (insert u T)) (by simp)
  simp only [insert_empty_eq] at split
  rw [← split, add_sub_cancel_right]

end WhichStep.Basic.Patching

end
