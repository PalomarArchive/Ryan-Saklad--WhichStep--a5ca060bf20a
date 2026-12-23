module

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.Tuple.Sort
public import WhichStep.Joint.WeightedFrequencyStatement

/-! # A geometric distribution and its marked heights

The ranks have geometrically decreasing masses. Each marked rank increases its height
to the next one. At any given threshold only one rank can be affected by a mark.
-/

@[expose] public section

namespace WhichStep.Joint

open Basic.Probability
open scoped Finset

variable {P : Type} [Fintype P] {N : ℕ}

theorem weighted_den_pos (pos : 0 < N) : 0 < (2 : ℝ) ^ N - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by norm_num) pos.ne')

theorem isProbVec_weightedVec [Nonempty P] (rank : P ≃ Fin N) :
    IsProbVec (weightedVec rank) := by
  have pos := weighted_den_pos (rank (Classical.arbitrary _)).pos
  refine ⟨fun t => div_nonneg (by positivity) pos.le, ?_⟩
  unfold weightedVec
  rw [← Finset.sum_div, rank.sum_comp fun i => (2 : ℝ) ^ (N - 1 - (i : ℕ)),
    Fin.sum_univ_eq_sum_range fun i => (2 : ℝ) ^ (N - 1 - i)]
  have flip : ∑ i ∈ Finset.range N, (2 : ℝ) ^ (N - 1 - i) =
      ∑ i ∈ Finset.range N, (2 : ℝ) ^ i := by
    rw [← Finset.sum_range_reflect (fun i => (2 : ℝ) ^ i) N]
  rw [flip, div_eq_iff pos.ne', one_mul]
  simpa only [show (2 : ℝ) - 1 = 1 by norm_num, mul_one] using geom_sum_mul (2 : ℝ) N

variable [DecidableEq P]

omit [Fintype P] in
theorem weightedLevel_le (rank : P ≃ Fin N) (S : Finset P) (t : P) :
    weightedLevel rank S t ≤ 2 ^ N := by
  unfold weightedLevel
  exact Nat.pow_le_pow_right (by decide) (by have := (rank t).isLt; split_ifs <;> omega)

/-- With one common draw of the rank, each mark adds the same amount. -/
theorem weighted_mean (rank : P ≃ Fin N) (S : Finset P) :
    ∑ t, weightedVec rank t * ((weightedLevel rank S t : ℝ) / 2 ^ N) =
      ((N : ℝ) + #S) / (2 * (2 ^ N - 1)) := by
  have each (t : P) :
      weightedVec rank t * ((weightedLevel rank S t : ℝ) / 2 ^ N) =
        (1 + if t ∈ S then 1 else 0 : ℝ) / (2 * (2 ^ N - 1)) := by
    have hi := (rank t).isLt
    have eq : (N - 1 - (rank t : ℕ)) + (rank t : ℕ) + 1 = N := by omega
    have pow : (2 : ℝ) ^ (N - 1 - (rank t : ℕ)) * 2 ^ (rank t : ℕ) * 2 = 2 ^ N := by
      rw [← pow_add, ← pow_succ, eq]
    have den := weighted_den_pos (rank t).pos
    unfold weightedVec weightedLevel
    split_ifs <;> push_cast <;> simp only [pow_succ, add_zero] <;>
      field_simp <;> linarith
  simp_rw [each]
  rw [← Finset.sum_div, Finset.sum_add_distrib]
  simp [Fintype.card_congr rank]

variable {Z I : Type} [Fintype Z] [Fintype I] [Nonempty I]

omit [Fintype P] in
/-- For any threshold, a single history matches the tail of the pointwise maximum
when the histories all draw the same triple. -/
theorem weighted_tail (rank : P ≃ Fin N) (S : I → Finset P) (m : ℕ) :
    ∃ i, ∀ t, m < weightedLevel rank (Finset.univ.biUnion S) t ↔
      m < weightedLevel rank (S i) t := by
  classical
  let U := Finset.univ.biUnion S
  by_cases hit : ∃ t ∈ U, 2 ^ (rank t : ℕ) ≤ m ∧ m < 2 ^ ((rank t : ℕ) + 1)
  · obtain ⟨x, hx, lo, hi⟩ := hit
    obtain ⟨i, -, mem⟩ := Finset.mem_biUnion.mp hx
    refine ⟨i, fun t => ?_⟩
    rcases lt_trichotomy (rank t : ℕ) (rank x : ℕ) with lt|eq|gt
    · have le : 2 ^ ((rank t : ℕ) + 1) ≤ m :=
        (Nat.pow_le_pow_right (by decide) lt).trans lo
      have := (Nat.pow_le_pow_right (n := 2) (by decide)
        (Nat.le_succ (rank t : ℕ))).trans le
      unfold weightedLevel
      split_ifs <;> simp_all only [Nat.add_zero, not_lt.mpr le, not_lt.mpr this]
    · have e := rank.injective (Fin.ext eq)
      subst t
      simp [weightedLevel, show x ∈ Finset.univ.biUnion S from hx, mem]
    · have le : m < 2 ^ (rank t : ℕ) := hi.trans_le (Nat.pow_le_pow_right (by decide) gt)
      have le' : m < 2 ^ ((rank t : ℕ) + 1) :=
        le.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
      unfold weightedLevel
      split_ifs <;> simp [le, le']
  · refine ⟨Classical.arbitrary _, fun t => ?_⟩
    by_cases h : t ∈ Finset.univ.biUnion S
    · have no : ¬ (2 ^ (rank t : ℕ) ≤ m ∧ m < 2 ^ ((rank t : ℕ) + 1)) :=
        fun e => hit ⟨t, h, e⟩
      have le : (2 : ℕ) ^ (rank t : ℕ) ≤ 2 ^ ((rank t : ℕ) + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
      unfold weightedLevel
      split_ifs <;> simp only [Nat.add_zero]
      omega
    · have neg (i : I) : t ∉ S i :=
        fun e => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, e⟩)
      simp [weightedLevel, h, neg]

/-- Arbitrary couplings pay at least the mean for the common draw. -/
theorem weighted_le_mean (rank : P ≃ Fin N) {q : Z → ℝ} (nonneg : ∀ z, 0 ≤ q z)
    {draw : I → Z → P} (law : ∀ i, pushMass (draw i) q = weightedVec rank) (S : I → Finset P)
    {v : Z → ℝ} (bound : ∀ i z, q z ≠ 0 →
      (weightedLevel rank (S i) (draw i z) : ℝ) / 2 ^ N ≤ v z) :
    ((N : ℝ) + #(Finset.univ.biUnion S)) / (2 * (2 ^ N - 1)) ≤ ∑ z, q z * v z := by
  classical
  let U := Finset.univ.biUnion S
  let D : ℕ := 2 ^ N
  let step (m : Fin D) (k : ℕ) : ℝ := if (m : ℕ) < k then 1 else 0
  have count (k : ℕ) (h : k ≤ D) : ∑ m : Fin D, step m k = (k : ℝ) := by
    simp [step, Fin.card_filter_val_lt, min_eq_right h]
  choose c hc using fun m : Fin D => weighted_tail rank S m
  have each (m : Fin D) :
      ∑ t, weightedVec rank t * step m (weightedLevel rank U t) =
      ∑ z, q z * step m (weightedLevel rank (S (c m)) (draw (c m) z)) := by
    rw [← pushMass_integral (draw (c m)) q (fun t => step m (weightedLevel rank (S (c m)) t)),
      law]
    simp only [step, U, hc]
  rw [← weighted_mean rank U]
  simp only [← mul_div_assoc, ← Finset.sum_div]
  rw [div_le_iff₀ (by positivity)]
  calc _ = ∑ m : Fin D, ∑ t, weightedVec rank t * step m (weightedLevel rank U t) := by
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, fun t => count _ (weightedLevel_le rank U t)]
    _ = ∑ m : Fin D, ∑ z, q z * step m (weightedLevel rank (S (c m)) (draw (c m) z)) :=
      Finset.sum_congr rfl fun m _ => each m
    _ ≤ _ := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_le_sum fun z _ => ?_
      rw [← Finset.mul_sum, mul_assoc]
      by_cases hz : q z = 0
      · simp [hz]
      refine mul_le_mul_of_nonneg_left ?_ (nonneg z)
      obtain ⟨i, best⟩ := Finite.exists_max fun i => weightedLevel rank (S i) (draw i z)
      refine le_trans ?_ ((count _ (weightedLevel_le rank (S i) (draw i z))).le.trans
        ((div_le_iff₀ (by positivity)).mp (bound i z hz)))
      refine Finset.sum_le_sum fun m _ => ?_
      unfold step
      have := best (c m)
      split_ifs <;> norm_num
      omega

end WhichStep.Joint
