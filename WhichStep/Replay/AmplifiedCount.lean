module

public import WhichStep.Replay.RoleColouring

/-! # Mean cost of a repeated colouring test

If even a single place disagrees with the pair of claimed colours, the test costs at
least `r`. Every test costs at least `s`. A lower bound on the fraction of monochromatic
edges gives a lower bound on the uniform mean of these costs.
-/

@[expose] public section

namespace WhichStep.Replay.Amplified

/-- A test has two places. At least a `β/4` fraction of tests charge the higher cost
whenever every colouring has at least a `β` fraction of monochromatic edges. -/
theorem many {n c : ℕ} {E : Type} [Fintype E] [Nonempty E] {first second : E → Fin n}
    {β r s : ℝ} (_hβ : 0 ≤ β) (hrs : s ≤ r)
    (bad : ∀ χ : Fin n → Fin c, β * Fintype.card E ≤ badEdges first second χ)
    (x : Bool → Fin n → Fin c) (y : ∀ i : E × Bool, AllowedColours c i.2)
    (D : E × Bool → ℝ) (low : ∀ i, s ≤ D i)
    (fail : ∀ b i, x b (placeVertex first second i b) ≠ placeColour (y i).1 b → r ≤ D i) :
    s + β / 4 * (r - s) ≤ ∑ i, (1 / (Fintype.card (E × Bool) : ℝ)) * D i := by
  classical
  let M := Finset.univ.filter fun p : Bool × E × Bool =>
    x p.1 (placeVertex first second p.2 p.1) ≠ placeColour (y p.2).1 p.1
  have gap : β * Fintype.card E ≤ (M.card : ℝ) :=
    (bad (x false)).trans (Nat.cast_le.mpr
      (badEdges_le_card_misfits (first := first) (second := second) (y := fun i => (y i).1)
        x fun i => (y i).2))
  have total : β * Fintype.card E * (r - s) ≤ 2 * ∑ i, (D i - s) := by
    calc
      _ ≤ M.card * (r - s) := mul_le_mul_of_nonneg_right gap (sub_nonneg.mpr hrs)
      _ = ∑ _ ∈ M, (r - s) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ p ∈ M, (D p.2 - s) := Finset.sum_le_sum fun p hp =>
        sub_le_sub (fail p.1 p.2 (Finset.mem_filter.mp hp).2) le_rfl
      _ ≤ ∑ p : Bool × E × Bool, (D p.2 - s) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ M)
          fun p _ _ => sub_nonneg.mpr (low p.2)
      _ = _ := by rw [Fintype.sum_prod_type, Fintype.sum_bool, two_mul]
  have pos : (0 : ℝ) < Fintype.card (E × Bool) := by exact_mod_cast Fintype.card_pos
  rw [← Finset.mul_sum, one_div, le_inv_mul_iff₀ pos]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at total
  simp only [Fintype.card_prod, Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat] at total ⊢
  linarith only [total]

/-- Every fixed tolerance below one sixteenth is reached after finitely many rounds
for any positive monochromatic edge fraction. -/
theorem rounds {β ε : ℝ} (hp : 0 < β) (hε : ε < 1 / 16) :
    ∃ d : ℕ, ε ≤ (1 - (1 - β / 4) ^ d) / 16 := by
  obtain ⟨d, hd⟩ := exists_pow_lt_of_lt_one (show 0 < 1 - 16 * ε by linarith)
    (show 1 - β / 4 < 1 by linarith)
  exact ⟨d, by linarith⟩

end WhichStep.Replay.Amplified
