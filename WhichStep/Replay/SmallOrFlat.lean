module

public import WhichStep.Replay.OneRunRemarksStatement
public import WhichStep.Replay.WideInterval

/-! # Steps that change nothing may be left out

If every token that a run took after a change had probability at most `β`, the interval for the
blame reaches from below `v ^ (1 / β)` to above `1 - (1 - v) ^ (1 / β)`, where `v` is the success
chance of plain reruns (`blameIsFar_rpow`). A likely token can break this. It does no harm at a
history after which no possible token changes the expected outcome.

* `worst_le_value_rpow_of_smallOrFlat`, `le_best_of_value_rpow_of_smallOrFlat`: the two bounds for
  the backward pass.
* `blameIsFar_rpow_of_smallOrFlat`, `flatStepsDoNotCount`: the two bounds for the blame.
-/

@[expose] public section

namespace WhichStep.Replay

open Set
open Basic.Probability (IsRowStochastic)
open Basic.Sequence (TokenKernel before)

universe u

variable {V : Type u} [Fintype V] {K : TokenKernel V} {β : ℝ} {g : List V → ℝ}

section Pass

variable {α : ℕ → ℝ}

/-- `SmallOrFlat` is the settled case for a run whose tokens of probability at most `β` count as
certain. -/
theorem smallOrFlat_iff_settled (n : ℕ) (h : List V) :
    SmallOrFlat K α β g n h ↔ Settled K (fun r => if α r ≤ β then 1 else 0) g n h := by
  simp [SmallOrFlat, Settled]

/-- With `n + 1` tokens left the condition says: it holds for this step, and after every possible
next token it holds for the rest. -/
theorem smallOrFlat_succ_iff (hK : IsRowStochastic K) (n : ℕ) (h : List V) :
    SmallOrFlat K α β g (n + 1) h ↔
      (α h.length ≤ β ∨ ∀ b b', 0 < K h b → 0 < K h b' →
        value K g n (h ++ [b]) = value K g n (h ++ [b'])) ∧
      ∀ b, 0 < K h b → SmallOrFlat K α β g n (h ++ [b]) := by
  simp [smallOrFlat_iff_settled, settled_succ_iff hK]

/-- The condition is the same for `c - g`. -/
theorem smallOrFlat_const_sub (hK : IsRowStochastic K) (c : ℝ) (n : ℕ) (h : List V) :
    SmallOrFlat K α β (fun h' => c - g h') n h ↔ SmallOrFlat K α β g n h := by
  simp only [SmallOrFlat, value_const_sub hK, sub_right_inj]

/-- **The worst case is far below, also with flat steps.** Let the outcome be `0` or `1`, and let
every later step draw from a part of its law of mass at most `β`, except where the next token does
not change the success chance. If the success chance is `v`, then the worst case is at most
`v ^ (1 / β)`. -/
theorem worst_le_value_rpow_of_smallOrFlat (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r)
    (h1 : ∀ r, α r ≤ 1) (hg : ∀ h, g h = 0 ∨ g h = 1) (hβ : β ∈ Ioc (0 : ℝ) 1) (n : ℕ)
    (h : List V) (small : SmallOrFlat K α β g n h) :
    worst K α g n h ≤ value K g n h ^ (1 / β) := by
  have nonneg (n : ℕ) (h : List V) : 0 ≤ value K g n h :=
    (le_worst hK h0 h1 (fun h => by rcases hg h with e | e <;> simp [e]) n h).trans
      (worst_le_value hK h0 h1 g n h)
  induction n generalizing h with
  | zero =>
    rw [worst, value_at_end]
    rcases hg h with e | e <;> simp [e, hβ.1.ne']
  | succ n ih =>
    obtain ⟨here, later⟩ := (smallOrFlat_succ_iff hK n h).mp small
    rw [worst, value_one_step]
    refine (lowerTail_mono (hK h) (h0 _) (h1 _) fun b hb => ih _ (later b hb)).trans ?_
    rcases here with le | flat
    · exact lowerTail_le_mean_rpow (hK h) (h0 _) ((one_le_div hβ.1).mpr hβ.2)
        (one_div_le_one_div_of_le (h0 _) le) (fun b => nonneg n (h ++ [b])) fun _ => le_rfl
    · rw [lowerTail_eq_mean (hK h) (h0 _) (h1 _)
        (.inr fun b b' hb hb' => by rw [flat b b' hb hb'])]
      obtain ⟨b, hb⟩ := (hK h).exists_pos
      have const (F : ℝ → ℝ) : ∑ a, K h a * F (value K g n (h ++ [a])) =
          F (value K g n (h ++ [b])) := by
        calc ∑ a, K h a * F (value K g n (h ++ [a]))
            = ∑ a, K h a * F (value K g n (h ++ [b])) := Finset.sum_congr rfl fun a _ => by
              rcases (hK.nonneg h a).eq_or_lt with zero | pos
              · rw [← zero, zero_mul, zero_mul]
              · rw [flat a b pos hb]
          _ = _ := by rw [← Finset.sum_mul, hK.sum_eq_one h, one_mul]
      exact (const (· ^ (1 / β))).le.trans_eq (congrArg (· ^ (1 / β)) (const id).symm)

/-- **The best case is far above, also with flat steps.** Let the outcome be `0` or `1`, and let
every later step draw from a part of its law of mass at most `β`, except where the next token does
not change the success chance. If the success chance is `v`, then the best case is at least
`1 - (1 - v) ^ (1 / β)`. -/
theorem le_best_of_value_rpow_of_smallOrFlat (hK : IsRowStochastic K) (h0 : ∀ r, 0 < α r)
    (h1 : ∀ r, α r ≤ 1) (hg : ∀ h, g h = 0 ∨ g h = 1) (hβ : β ∈ Ioc (0 : ℝ) 1) (n : ℕ)
    (h : List V) (small : SmallOrFlat K α β g n h) :
    1 - (1 - value K g n h) ^ (1 / β) ≤ best K α g n h := by
  have low := worst_le_value_rpow_of_smallOrFlat hK h0 h1 (g := fun h => 1 - g h)
    (fun h => by rcases hg h with e | e <;> simp [e]) hβ n h
    ((smallOrFlat_const_sub hK 1 n h).mpr small)
  rw [value_const_sub hK] at low
  rw [best_eq_sub_worst hK h0 h1 g 1]
  linarith

end Pass

section Run

variable {T : ℕ} {s : Fin T → V}

/-- **The other end is far, for every bound and also with flat steps.** Suppose that every token
that the run took after step `t` had probability at most `β`, except at histories after which no
possible token changes the expected outcome. If reruns after the change succeed with probability
`v`, then the lower end of the interval for the blame is at most `v ^ (1 / β)` and the upper end is
at least `1 - (1 - v) ^ (1 / β)`. -/
theorem blameIsFar_rpow_of_smallOrFlat (hK : IsRowStochastic K) (hg : ∀ h, g h = 0 ∨ g h = 1)
    (pos : ∀ r, 0 < K (before [] s r) (s r)) (t : Fin T) (a : V) (hβ : β ∈ Ioc (0 : ℝ) 1)
    (small : SmallOrFlat K (taken K s) β g (T - (t + 1)) (before [] s t ++ [a])) :
    worstBlame K g s t a ≤ rerunBlame K g s t a ^ (1 / β) ∧
      1 - (1 - rerunBlame K g s t a) ^ (1 / β) ≤ bestBlame K g s t a :=
  ⟨worst_le_value_rpow_of_smallOrFlat hK (taken_pos pos) (taken_le_one hK s) hg hβ _ _ small,
    le_best_of_value_rpow_of_smallOrFlat hK (taken_pos pos) (taken_le_one hK s) hg hβ _ _ small⟩

end Run

/-- **Flat steps may be left out.** Suppose that every token that the run took after step `t` had
probability at most `1 / k`, except at steps where no possible token changes the expected outcome
after the change. If reruns after the change succeed with probability `v`, then the lower end of
the interval for the blame is at most `v ^ k` and the upper end is at least `1 - (1 - v) ^ k`. -/
theorem flatStepsDoNotCount : FlatStepsDoNotCount.{u} := fun hK _ hg _ _ pos t a _ hk small => by
  simpa [Real.rpow_natCast] using
    blameIsFar_rpow_of_smallOrFlat hK hg pos t a (one_div_mem hk) small

end WhichStep.Replay
