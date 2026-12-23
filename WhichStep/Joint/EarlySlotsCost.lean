module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Joint.EarlySlotsGridStatement

/-! # Linear charges and the number of rounded penalty vectors -/

@[expose] public section

namespace WhichStep.Joint.EarlySlots

open Basic.Probability EarlyGrid
open Classical

theorem chargeProgram : ChargeProgram := by
  intro X V _ T m M N K s r B f d hN hd x σ
  obtain ⟨π, ⟨a, lp⟩, opt, eq, bound⟩ := hd x σ
  let e := pushMass σ (uniformVec (Fin M))
  have pos : (0 : ℝ) < N := by exact_mod_cast hN
  refine ⟨totalVariation π e, ⟨?_, ?_⟩, ?_, eq⟩
  · exact ⟨π, a, fun g => |π g - e g|, lp, fun g => ⟨le_abs_self _,
      (le_abs_self _).trans_eq (abs_sub_comm _ _)⟩, rfl⟩
  · rintro t ⟨w, b, u, feas, slack, rfl⟩
    have h : totalVariation π e ≤ totalVariation w e := opt (show w ∈
      feasible K s r m B f x from ⟨b, feas⟩)
    exact h.trans (div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun g _ => abs_sub_le_iff.mpr (slack g)) (by norm_num))
  · have le := bound.2
    rw [eq, div_le_one pos] at le
    exact_mod_cast le

variable {X G : Type} [Fintype G] [DecidableEq G] {N M n : ℕ}
  {A : X → Set (G → ℝ)} {d : X → (Fin M → G) → ℝ}

/-- The penalty vector of an option is coded by one of `(N + 1) ^ (|G| ^ M)` keys. -/
theorem RoundedCharge.codes (hd : RoundedCharge A N d) (hN : 0 < N) :
    ∃ key : X → (Fin M → G) → Fin (N + 1),
      (∀ x σ, d x σ = ((key x σ).val : ℝ) / N) ∧
      Fintype.card ((Fin M → G) → Fin (N + 1)) = (N + 1) ^ (Fintype.card G ^ M) := by
  have coded (x : X) (σ : Fin M → G) : ∃ i : Fin (N + 1), d x σ = (i.val : ℝ) / N := by
    obtain ⟨π, _, _, eq, bound⟩ := hd x σ
    have le := bound.2
    rw [eq, div_le_one (by exact_mod_cast hN : 0 < (N : ℝ))] at le
    refine ⟨⟨⌈(N : ℝ) * totalVariation π (pushMass σ (uniformVec (Fin M)))⌉₊,
      Nat.lt_succ_of_le (by exact_mod_cast le)⟩, eq⟩
  choose key h using coded
  exact ⟨key, h, by simp only [Fintype.card_fun, Fintype.card_fin]⟩

end WhichStep.Joint.EarlySlots
