module

public import Mathlib.Analysis.SpecialFunctions.Log.RpowTendsto
public import WhichStep.Replay.QuickBound

/-! # Approaching each endpoint bound with two tokens

Fix a probability `β` in `(0, 1]` and a rerun success chance `v` in `[0, 1]`. Every recorded
token after the first has probability `β` in the examples below. The change flips the first
token.

For every `ε > 0`, `blameIsFar_rpow_attained` gives one example with lower endpoint at least
`v ^ (1 / β) - ε` and another with upper endpoint at most `1 - (1 - v) ^ (1 / β) + ε`.
The number of later steps can depend on the desired accuracy. The theorem
`blameIsFarAttained` takes `β = 1 / k` for a positive integer `k`.
-/

@[expose] public section

namespace WhichStep.Replay

open Filter Set
open scoped Topology
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

/-! ### Agents that pass stages -/

/-- Take `n` stages that are passed with probability `v ^ (1 / n)` each. For some `n`, not `0`, the
`n`-th power of `1 - (1 - v ^ (1 / n)) / β`, cut off at `0`, is at least `v ^ (1 / β) - ε`. -/
private theorem exists_stage_count {β v ε : ℝ} (hβ : 0 < β) (hv : 0 ≤ v) (hε : 0 < ε) :
    ∃ n : ℕ, n ≠ 0 ∧ v ^ (1 / β) - ε ≤ max 0 (1 - (1 - v ^ (n⁻¹ : ℝ)) / β) ^ n := by
  rcases hv.eq_or_lt with rfl | pos
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [Real.zero_rpow (one_div_pos.mpr hβ).ne', pow_one]
    exact (by linarith : 0 - ε ≤ 0).trans (le_max_left _ _)
  have root : Tendsto (fun n : ℕ => (n : ℝ) * (-(1 - v ^ (n⁻¹ : ℝ)) / β)) atTop
      (𝓝 (Real.log v * (1 / β))) := by
    have := ((tendsto_rpow_sub_one_log pos).comp
      (tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop)).mul_const (1 / β)
    refine this.congr fun n => ?_
    simp only [Function.comp_apply, inv_inv]
    ring
  have limit := Real.tendsto_one_add_pow_exp_of_tendsto root
  rw [← Real.rpow_def_of_pos pos] at limit
  -- for an odd number of stages a negative factor does not matter
  have odd : Tendsto (fun m : ℕ => 2 * m + 1) atTop atTop :=
    tendsto_atTop_mono (fun m => (by omega : m ≤ 2 * m + 1)) tendsto_id
  obtain ⟨m, hm⟩ := ((limit.comp odd).eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
  refine ⟨2 * m + 1, by omega, hm.le.trans
    ((odd_two_mul_add_one m).strictMono_pow.monotone (le_max_of_le_right (le_of_eq ?_)))⟩
  ring

/-- **Best possible for many steps, for every bound.** For every `β` in `(0, 1]`, every `v` in
`[0, 1]` and every `ε > 0` there are an agent with two tokens and a run whose later tokens all had
probability `β`, such that reruns after a change of the first step succeed with probability `v` and
the lower end of the interval for the blame is at least `v ^ (1 / β) - ε`. There is another one
whose upper end is at most `1 - (1 - v) ^ (1 / β) + ε`. -/
theorem blameIsFar_rpow_attained {β : ℝ} (hβ : β ∈ Ioc (0 : ℝ) 1) {v : ℝ}
    (hv : v ∈ Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 < ε) (upper : Bool) :
    ∃ (K : TokenKernel Bool) (g : List Bool → ℝ) (n : ℕ) (s : Fin (n + 1) → Bool),
      IsRowStochastic K ∧ (∀ h, g h = 0 ∨ g h = 1) ∧ (∀ r, 0 < K (before [] s r) (s r)) ∧
      (∀ r, 0 < r → K (before [] s r) (s r) = β) ∧ rerunBlame K g s 0 (!s 0) = v ∧
      if upper then bestBlame K g s 0 (!s 0) ≤ 1 - (1 - v) ^ (1 / β) + ε
      else v ^ (1 / β) - ε ≤ worstBlame K g s 0 (!s 0) := by
  cases upper
  · obtain ⟨n, hn, close⟩ := exists_stage_count hβ.1 hv.1 hε
    obtain ⟨K, g, s, hK, hg, pos, later, rerun, low, -⟩ :=
      exists_stages (n := n) (α := fun _ => β) (p := fun _ => v ^ (n⁻¹ : ℝ)) (fun _ => hβ)
        fun _ => ⟨Real.rpow_nonneg hv.1 _, Real.rpow_le_one hv.1 hv.2 (by positivity)⟩
    refine ⟨K, g, n, s, hK, hg, pos, fun r hr => ?_, rerun.trans ?_, ?_⟩
    · obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hr.ne'
      exact later i
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Real.rpow_inv_natCast_pow hv.1 hn]
    · simpa [low] using close
  · -- the opposite outcome exchanges the two ends
    obtain ⟨K, g, n, s, hK, hg, pos, later, rerun, low⟩ := blameIsFar_rpow_attained hβ (v := 1 - v)
      ⟨by linarith [hv.2], by linarith [hv.1]⟩ hε false
    refine ⟨K, fun h => 1 - g h, n, s, hK, fun h => ?_, pos, later, ?_, ?_⟩
    · rcases hg h with e | e <;> simp [e]
    · rw [rerunBlame, value_const_sub hK]
      rw [rerunBlame] at rerun
      rw [rerun, sub_sub_cancel]
    · rw [ite_eq_left rfl, bestBlame, best_eq_sub_worst hK (taken_pos pos) (taken_le_one hK s) _ 1]
      simp only [sub_sub_cancel]
      rw [ite_eq_right (by simp), worstBlame] at low
      linarith
termination_by upper.toNat

/-- **Best possible for many steps.** For every positive integer `k`, every `v` in `[0, 1]` and
every `ε > 0`, there is a two-token agent with a run whose later tokens all had probability
`1 / k`. Reruns after a change of the first step succeed with probability `v`, and the lower
endpoint is at least `v ^ k - ε`. Another such example has upper endpoint at most
`1 - (1 - v) ^ k + ε`. -/
theorem blameIsFarAttained : BlameIsFarAttained := by
  intro k hk v hv ε hε upper
  have one_le : (1 : ℝ) ≤ k := by exact_mod_cast hk
  simpa [Real.rpow_natCast] using blameIsFar_rpow_attained (β := 1 / k)
    ⟨by positivity, div_le_one_of_le₀ one_le (by positivity)⟩ hv hε upper

end WhichStep.Replay
