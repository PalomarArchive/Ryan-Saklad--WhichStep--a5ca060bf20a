module

public import WhichStep.Replay.WideInterval

/-! # The interval for the blame of a step when no token matters much

Suppose that no single token after the change can move the success chance of reruns by more than
`κ`. The interval for the blame is still wide: the many small steps add up.

* `worst_le_exp`: let every later step draw from a part of its law of mass at most `β`. Then the
  worst case is at most `exp (-2 * (1 - β) * (1 - v) / κ)`, where `v` is the success chance.
* `blameIsFarInSmallSteps`: the same for the two ends of the interval for the blame. For fixed
  `β < 1` and `v` strictly between `0` and `1`, the ends tend to `0` and `1` as `κ` tends to `0`.
-/

@[expose] public section

namespace WhichStep.Replay

open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

/-- The inequality for one step. If `y` is at least `-2 * (1 - α)` and the weight `1 - y / (2 * α)`
is not negative, then the weight times `exp y - 1` is at most `y`. -/
private theorem weight_mul_exp_sub_one_le {α y : ℝ} (h0 : 0 < α) (h1 : α ≤ 1)
    (low : -2 * (1 - α) ≤ y) (weight : 0 ≤ 1 - y / (2 * α)) :
    (1 - y / (2 * α)) * (Real.exp y - 1) ≤ y := by
  rcases le_total 0 y with hy | hy
  · have le : 1 - y / (2 * α) ≤ 1 - y / 2 :=
      sub_le_sub_left (div_le_div_of_nonneg_left hy (by positivity) (by linarith)) 1
    rcases (weight.trans le).eq_or_lt with zero | pos
    · rw [le_antisymm (le.trans zero.symm.le) weight, zero_mul]
      exact hy
    · refine (mul_le_mul_of_nonneg_right le (sub_nonneg.mpr (Real.one_le_exp hy))).trans ?_
      have := Real.exp_le_two_add_div_two_sub hy (by linarith)
      rw [le_div_iff₀ (by linarith)] at this
      linarith
  · have up : Real.exp y ≤ 1 + y + y ^ 2 / 2 := by
      refine le_of_mul_le_mul_right (a := 1 + -y + (-y) ^ 2 / 2) ?_ (by linarith [sq_nonneg (-y)])
      refine (mul_le_mul_of_nonneg_left (Real.quadratic_le_exp_of_nonneg (neg_nonneg.mpr hy))
        (Real.exp_pos y).le).trans ?_
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (1 / 4) * pow_nonneg (sq_nonneg y) 2
    refine (mul_le_mul_of_nonneg_left (sub_le_sub_right up 1) weight).trans ?_
    have gain : 0 ≤ -y * (2 * (1 - α) + y) / (4 * α) :=
      div_nonneg (mul_nonneg (neg_nonneg.mpr hy) (by linarith)) (by positivity)
    have := mul_nonneg (neg_nonneg.mpr hy) gain
    have expand : (1 - y / (2 * α)) * (1 + y + y ^ 2 / 2 - 1) =
        y - -y * (-y * (2 * (1 - α) + y) / (4 * α)) := by
      field_simp
      ring
    linarith

/-- **Small steps add up.** Let the outcome be `0` or `1`, let every later step draw from a part of
its law of mass at most `β`, and let no possible later token lower the success chance by more than
`κ`. If the success chance is `v`, then the worst case is at most
`exp (-2 * (1 - β) * (1 - v) / κ)`. -/
theorem worst_le_exp {V : Type u} [Fintype V] {K : TokenKernel V} {α : ℕ → ℝ} {g : List V → ℝ}
    (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r) (h1 : ∀ r, α r ≤ 1) (hg : ∀ h, g h = 0 ∨ g h = 1)
    {β κ : ℝ} (hβ : β ≤ 1) (hκ : 0 < κ) {T : ℕ} (n : ℕ) (h : List V) (fits : h.length + n = T)
    (small : ∀ r, h.length ≤ r → r < T → α r ≤ β)
    (steps : ∀ (h' : List V) (b : V), h.length ≤ h'.length → h'.length < T → 0 < K h' b →
      value K g (T - h'.length) h' - κ ≤ value K g (T - (h'.length + 1)) (h' ++ [b])) :
    worst K α g n h ≤ Real.exp (-2 * (1 - β) * (1 - value K g n h) / κ) := by
  induction n generalizing h with
  | zero =>
    rw [worst, value_at_end]
    rcases hg h with e | e
    · rw [e]
      exact (Real.exp_pos _).le
    · simp [e]
  | succ n ih =>
    have len (b : V) : (h ++ [b]).length = h.length + 1 := by simp
    have next (b : V) := ih (h ++ [b]) (by rw [len]; omega)
      (fun r low => small r (by rw [len] at low; omega))
      fun h' b' low => steps h' b' (by rw [len] at low; omega)
    have here (b : V) := steps h b le_rfl (by omega)
    rw [show T - h.length = n + 1 by omega, show T - (h.length + 1) = n by omega] at here
    have hα := small _ le_rfl (by omega : h.length < T)
    have pos := h0 h.length
    set m := value K g (n + 1) h
    let rate := 2 * (1 - β) / κ
    have hrate : 0 ≤ rate := div_nonneg (by linarith) hκ.le
    have low (b : V) (hb : 0 < K h b) :
        -2 * (1 - α h.length) ≤ rate * (value K g n (h ++ [b]) - m) := by
      have := mul_le_mul_of_nonneg_left (here b hb) hrate
      rw [mul_sub, div_mul_cancel₀ _ hκ.ne'] at this
      linarith
    have exponent (x : ℝ) : -2 * (1 - β) * (1 - x) / κ = -(rate * (1 - x)) := by
      simp only [rate]
      ring
    simp only [exponent] at next ⊢
    let C := Real.exp (-(rate * (1 - m)))
    have hC : 0 < C := Real.exp_pos _
    rw [worst]
    refine lowerTail_le_of_tilt (hK h) pos (X := fun b => value K g n (h ++ [b]))
      (θ := rate / (2 * α h.length)) (s := C * rate) (value_one_step K g n h).symm
      (div_nonneg hrate (by positivity)) (mul_nonneg hC.le hrate) (fun b hb => ?_)
      fun b hb weight => ?_ <;> rw [div_mul_eq_mul_div] at *
    · rw [le_div_iff₀ pos, sub_mul, div_mul_eq_mul_div, mul_div_mul_right _ _ pos.ne']
      linarith [low b hb]
    · have split : Real.exp (-(rate * (1 - value K g n (h ++ [b])))) =
          C * Real.exp (rate * (value K g n (h ++ [b]) - m)) := by
        rw [← Real.exp_add]
        congr 1
        ring
      refine (mul_le_mul_of_nonneg_left
        (sub_le_sub_right ((next b).trans_eq split) C) weight).trans ?_
      linear_combination C * weight_mul_exp_sub_one_le pos (h1 _) (low b hb) weight

/-- **Small steps add up.** Let every token that the run took after step `t` have probability at
most `β`, and let reruns after the change succeed with probability `v`. If no possible later token
lowers the success chance by more than `κ`, then the lower end of the interval for the blame is at
most `exp (-2 * (1 - β) * (1 - v) / κ)`. If no possible later token raises the success chance by
more than `κ`, then the upper end is at least `1 - exp (-2 * (1 - β) * v / κ)`. -/
theorem blameIsFarInSmallSteps : BlameIsFarInSmallSteps.{u} := by
  intro V _ K hK g hg T s pos t a β κ hβ hκ small
  have := t.isLt
  have len : (before [] s t ++ [a]).length = t + 1 := by simp [length_before_nil]
  have small' (r : ℕ) (low : (before [] s t ++ [a]).length ≤ r) (high : r < T) :
      taken K s r ≤ β := taken_le_of_later a small r low (by rw [len]; omega)
  refine ⟨fun steps => ?_, fun steps => ?_⟩
  · exact worst_le_exp hK (taken_pos pos) (taken_le_one hK s) hg hβ hκ _ _ (by rw [len]; omega)
      small' fun h b low => steps h b (by rw [len] at low; omega)
  · have low := worst_le_exp hK (taken_pos pos) (taken_le_one hK s) (g := fun h => 1 - g h)
      (fun h => by rcases hg h with e | e <;> simp [e]) hβ hκ (T - (t + 1))
      (before [] s t ++ [a]) (by rw [len]; omega) small' fun h b low high hb => by
        rw [value_const_sub hK, value_const_sub hK]
        linarith [steps h b (by rw [len] at low; omega) high hb]
    rw [value_const_sub hK, sub_sub_cancel] at low
    rw [bestBlame, best_eq_sub_worst hK (taken_pos pos) (taken_le_one hK s) g 1]
    exact sub_le_sub_left low 1

end WhichStep.Replay
