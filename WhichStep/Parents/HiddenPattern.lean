module

public import WhichStep.Parents.HiddenPatternStatement

/-! # Only queries on the all-zero path can give the first hit

Until it hits the hidden pattern the decision tree sees exactly its null transcript. Therefore
every pattern that changes the output must occur in an active query on that one path. Counting
the active queries, even with repeats, gives the bound.
-/

@[expose] public section

namespace WhichStep.Parents

open Finset Basic.Probability Basic.Sequence

universe u v w z

variable {I : Type u} [Fintype I] [DecidableEq I] {Q : Type v}
  {O : Type w} [DecidableEq O] {A : Type z} [Fintype A]

/-- For each fixed activation schedule, all patterns changing the output occur among the
active queries on the zero transcript. -/
theorem changed_patterns (tree : QueryTree Q Bool O) (read : Q → I → Bool)
    (active : Q → Bool) :
    #{c : I → Bool | tree.run (patternAnswer read active c) ≠ tree.run (fun _ => false)} ≤
      ((tree.queries (fun _ => false)).filter active).length := by
  let path := tree.queries (fun _ => false)
  refine le_trans (card_le_card (t := ((path.filter active).map read).toFinset) ?_) ?_
  · intro c hc
    by_contra absent
    apply (mem_filter.mp hc).2
    symm
    apply QueryTree.run_congr
    intro q asked
    have not_both : ¬ (active q = true ∧ read q = c) := by
      rintro ⟨on, same⟩
      exact absent (List.mem_toFinset.mpr (List.mem_map.mpr
        ⟨q, List.mem_filter.mpr ⟨asked, on⟩, same⟩))
    simp [patternAnswer, Bool.eq_false_iff, not_both]
  · simpa only [List.length_map] using List.toFinset_card_le ((path.filter active).map read)

private theorem expected_active (path : List Q) (active : A → Q → Bool) {w : A → ℝ} {γ : ℝ}
    (rate : ∀ q, (∑ a, if active a q then w a else 0) ≤ γ) :
    ∑ a, w a * ((path.filter (active a)).length : ℝ) ≤ (path.length : ℝ) * γ := by
  induction path with
  | nil => simp
  | cons q rest ih =>
    have add (a : A) : w a * (((q :: rest).filter (active a)).length : ℝ) =
        w a * ((rest.filter (active a)).length : ℝ) + (if active a q then w a else 0) := by
      cases h : active a q <;> simp [List.filter, h, mul_add]
    simp only [add, sum_add_distrib, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    exact add_le_add ih (rate q)

/-- **Adaptive lower bound.** Each null-path evaluation contributes at most
`γ / 2^r` to the probability of distinguishing the mechanisms. -/
theorem hiddenPatternBound : HiddenPatternBound.{u, v, w, z} := by
  intro I _ _ Q O _ A _ tree read active w γ law rate
  have expected := expected_active (tree.queries (fun _ => false)) active rate
  refine le_trans ?_ (div_le_div_of_nonneg_right expected (by positivity))
  rw [sum_div]
  apply sum_le_sum
  intro a _
  rw [← sum_filter]
  simp only [uniformVec_apply, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
    sum_const, nsmul_eq_mul]
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (changed_patterns tree read (active a))) (law.1 a)) (by positivity)

omit [Fintype I] in
/-- A binary observation transcript of length at most `T` can recover at most `2^T`
distinct supports. One representative oracle per support suffices. -/
theorem correct_supports_le (oracle : Finset I → Q → Bool) (targets : Finset (Finset I))
    (tree : QueryTree Q Bool (Finset I)) {T : ℕ}
    (budget : ∀ S ∈ targets, tree.depth (oracle S) ≤ T) :
    #{S ∈ targets | tree.run (oracle S) = S} ≤ 2 ^ T := by
  refine le_trans (card_le_card ?_) (tree.card_run_image_le_two_pow oracle targets budget)
  intro S hS
  exact mem_image.mpr ⟨S, (mem_filter.mp hS).1, (mem_filter.mp hS).2⟩

end WhichStep.Parents
