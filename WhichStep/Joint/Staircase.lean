module

public import WhichStep.Basic.Probability

/-! # The last two steps of many histories, when the chances of success climb a staircase

Several histories have two steps left. After each of them the next token is uniform in a set `P`
with `N` elements, which have the numbers `0, …, N - 1`. After the token `u` the last step succeeds
with probability `(r + φ) / N`. Here `r` is the number of `u`, and the mark `φ` is one if `u` lies
in a set that depends on the history, and zero otherwise.

How likely is it that at least one of the histories succeeds?

* `staircase_le_mean`: for every joint law of the draws the chance is at least
  `(N - 1) / (2 N) + |S| / N ^ 2`, where `S` is the union of the marked sets.
* `mean_staircase`: this is the chance if all histories draw the same token and one number decides
  about all successes.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open scoped Finset

variable {P : Type*} [Fintype P] [DecidableEq P] {N : ℕ}

omit [DecidableEq P] in
/-- The numbers `0, …, N - 1` have the sum `N (N - 1) / 2`. -/
theorem sum_rank (rank : P ≃ Fin N) : ∑ u, ((rank u : ℕ) : ℝ) = N * (N - 1) / 2 := by
  rw [rank.sum_comp fun i => ((i : ℕ) : ℝ), Fin.sum_univ_eq_sum_range fun i => (i : ℝ)]
  have twice := Finset.sum_range_id_mul_two N
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simp
  · have pred : (N : ℝ) - 1 = (N - 1 : ℕ) := by rw [Nat.cast_sub pos, Nat.cast_one]
    have cast : ((∑ i ∈ Finset.range N, i : ℕ) : ℝ) * 2 = N * (N - 1) := by
      rw [pred]
      exact_mod_cast twice
    rw [← Nat.cast_sum]
    linarith

/-- **The staircase, attained.** The mean chance of success, if the token `u` is uniform and all
tokens in `S` are marked. -/
theorem mean_staircase (rank : P ≃ Fin N) (S : Finset P) :
    ∑ u, uniformVec P u * (((rank u : ℕ) + if u ∈ S then 1 else 0 : ℝ) / N) =
      (N - 1) / (2 * N) + #S / N ^ 2 := by
  have card : (Fintype.card P : ℝ) = N := by rw [Fintype.card_congr rank, Fintype.card_fin]
  have marks : ∑ u, (if u ∈ S then (1 : ℝ) else 0) = #S := by simp
  simp only [uniformVec_apply, card]
  rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib, sum_rank, marks]
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · simp
  · have ne : (N : ℝ) ≠ 0 := by positivity
    field_simp

variable {Z I : Type*} [Fintype Z] [Fintype I] [Nonempty I]

/-- **The staircase, for every joint law.** Let `z` have the law `q`. Every history `i` draws the
token `draw i z`, and each single draw is uniform in `P`. Suppose that `v z` is at least the chance
of success after each of these draws. Then the mean of `v` is at least
`(N - 1) / (2 N) + |S| / N ^ 2`, where `S` is the union of the marked sets.

For every number `m`, one history has a chance of success above `m / N` as often as any joint law
must allow. This is the history that marks the token with the number `m`, if there is one. -/
theorem staircase_le_mean (rank : P ≃ Fin N) {q : Z → ℝ} (nonneg : ∀ z, 0 ≤ q z)
    {draw : I → Z → P} (uniform : ∀ i, pushMass (draw i) q = uniformVec P) (S : I → Finset P)
    {v : Z → ℝ} (bound : ∀ i z, q z ≠ 0 →
      (((rank (draw i z) : ℕ) + if draw i z ∈ S i then 1 else 0 : ℝ) / N) ≤ v z) :
    (N - 1) / (2 * N) + #(Finset.univ.biUnion S) / (N : ℝ) ^ 2 ≤ ∑ z, q z * v z := by
  classical
  have card : (Fintype.card P : ℝ) = N := by rw [Fintype.card_congr rank, Fintype.card_fin]
  rcases Nat.eq_zero_or_pos N with rfl | pos
  · have _ : IsEmpty Z := ⟨fun z => (rank (draw (Classical.arbitrary I) z)).elim0⟩
    simp
  have ne : (N : ℝ) ≠ 0 := by positivity
  let U := Finset.univ.biUnion S
  -- for every number, a history that marks the token with this number
  have pick (m : Fin N) : ∃ i, rank.symm m ∈ S i ↔ rank.symm m ∈ U := by
    by_cases mem : rank.symm m ∈ U
    · obtain ⟨i, -, hi⟩ := Finset.mem_biUnion.mp mem
      exact ⟨i, iff_of_true hi mem⟩
    · exact ⟨Classical.arbitrary I, iff_of_false
        (fun h => mem (Finset.mem_biUnion.mpr ⟨_, Finset.mem_univ _, h⟩)) mem⟩
  choose c hc using pick
  let level (i : I) (u : P) : ℕ := rank u + if u ∈ S i then 1 else 0
  have level_cast (i : I) (u : P) :
      (level i u : ℝ) = (rank u : ℕ) + if u ∈ S i then 1 else 0 := by
    simp only [level]
    split_ifs <;> simp
  -- the largest level is the number of levels below it
  have point (z : Z) (hz : q z ≠ 0) :
      ∑ m : Fin N, (if (m : ℕ) < level (c m) (draw (c m) z) then (1 : ℝ) else 0) ≤ N * v z := by
    obtain ⟨best, max⟩ := Finite.exists_max fun i => level i (draw i z)
    calc ∑ m : Fin N, (if (m : ℕ) < level (c m) (draw (c m) z) then (1 : ℝ) else 0)
        ≤ ∑ m : Fin N, if (m : ℕ) < level best (draw best z) then (1 : ℝ) else 0 := by
          refine Finset.sum_le_sum fun m _ => ?_
          by_cases h : (m : ℕ) < level (c m) (draw (c m) z)
          · rw [ite_eq_left h, ite_eq_left (h.trans_le (max (c m)))]
          · rw [ite_eq_right h]
            split_ifs <;> simp
      _ = #{m : Fin N | (m : ℕ) < level best (draw best z)} := by simp
      _ ≤ level best (draw best z) := by
          rw [Fin.card_filter_val_lt]
          exact_mod_cast min_le_right _ _
      _ ≤ N * v z := by
          have := bound best z hz
          rw [← level_cast, div_le_iff₀ (by positivity)] at this
          linarith
  -- one number and one history: the draw is uniform
  have single (m : Fin N) :
      ∑ z, q z * (if (m : ℕ) < level (c m) (draw (c m) z) then (1 : ℝ) else 0) =
        (∑ u, ((if (m : ℕ) < rank u then (1 : ℝ) else 0) +
          if u = rank.symm m ∧ u ∈ U then 1 else 0)) / N := by
    rw [← pushMass_integral (draw (c m)) q fun u =>
      if (m : ℕ) < level (c m) u then (1 : ℝ) else 0, uniform, Finset.sum_div]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [uniformVec_apply, card, one_div, inv_mul_eq_div]
    congr 1
    by_cases eq : u = rank.symm m
    · subst eq
      by_cases mem : rank.symm m ∈ U
      · simp [level, (hc m).mpr mem, mem]
      · simp [level, mt (hc m).mp mem, mem]
    · have other : (rank u : ℕ) ≠ m := fun h => eq (by
        rw [Equiv.eq_symm_apply]
        exact Fin.ext h)
      have same : (m : ℕ) < level (c m) u ↔ (m : ℕ) < rank u := by
        simp only [level]
        split_ifs <;> omega
      simp [same, eq]
  have total : ∑ m : Fin N, ∑ u, ((if (m : ℕ) < rank u then (1 : ℝ) else 0) +
      if u = rank.symm m ∧ u ∈ U then 1 else 0) = N * (N - 1) / 2 + #U := by
    have marks : ∑ u, (if u ∈ U then (1 : ℝ) else 0) = #U := by simp
    rw [Finset.sum_comm, ← sum_rank rank, ← marks, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_boole, Fin.card_filter_val_lt, min_eq_right (rank u).isLt.le]
    · rw [Finset.sum_eq_single (rank u) (fun m _ other => ite_eq_right fun h =>
        other (by rw [h.1, Equiv.apply_symm_apply])) (by simp)]
      simp
  have key : ∑ m : Fin N, ∑ z, q z *
      (if (m : ℕ) < level (c m) (draw (c m) z) then (1 : ℝ) else 0) ≤ N * ∑ z, q z * v z := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [← Finset.mul_sum]
    by_cases hz : q z = 0
    · simp [hz]
    · calc _ ≤ q z * (N * v z) := mul_le_mul_of_nonneg_left (point z hz) (nonneg z)
        _ = _ := by ring
  simp only [single, ← Finset.sum_div] at key
  rw [total] at key
  have split : (N - 1) / (2 * N) + #U / (N : ℝ) ^ 2 = (N * (N - 1) / 2 + #U) / N / N := by
    field_simp
  exact split.le.trans ((div_le_iff₀' (by positivity)).mpr key)

end WhichStep.Joint
