module

public import WhichStep.Joint.PassGridBitsStarts
public import WhichStep.Joint.PassGridCosts

/-! # Integer evaluation of every cover constraint of both grid programs

A column ending at `j / N` and having height `l / N` passes precisely when at every
incoming row the scores below the height have enough mass. The recorded row uses
the score of the recorded token. All comparisons use only integer arithmetic.
-/

@[expose] public section

namespace WhichStep.Joint.PassGridBits

open Basic.Sequence Basic.Probability Replay
open Quantile PassGrid

variable {A : AgentTable} {s : Fin A.steps → Fin A.tokens}

/-- Test one incoming row by summing the parts below the proposed height. -/
def row (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (u v : Fin A.steps) (x : Fin u → Fin A.tokens) (N j l : ℕ) : Bool :=
  let e := A.parts (before [] s v) (s v)
  if x = past s u then decide (score A s D u v x (s u) * N ≤ l * e)
  else decide (A.parts (before [] s u) (s u) * j ≤
    (∑ b with score A s D u v x b * N ≤ l * e, A.parts (List.ofFn x) b) * N)

/-- Integer test for a whole column of one history and answer. -/
def column (A : AgentTable) (s : Fin A.steps → Fin A.tokens) (D : Finset (Fin A.steps))
    (r u v : Fin A.steps) (h : Fin r → Fin A.tokens) (b : Fin A.tokens) (N j l : ℕ) : Bool :=
  decide (∀ x ∈ starts A s D r u h b, row A s D u v x N j l)

variable (run : IsFailedRun A s) (c : Fin A.tokens) [Nonempty (Fin A.tokens)]
  (D : Finset (Fin A.steps)) (r u v : Fin A.steps)

local notation "K" => completed A.kernel A.steps c

variable (last : ∀ i, u < i → Varies (completed A.kernel A.steps c) s D i → i = v)

include run last

/-- The cumulative mass comparison evaluates the exact quantile inequality. -/
theorem row_iff (x : Fin u → Fin A.tokens) {N j : ℕ} (pos : 0 < j) (le : j ≤ N) (l : ℕ) :
    row A s D u v x N j l ↔
      rowQuantile K s u (answerScore K s A.success D u) x ((j : ℝ) / N) ≤ (l : ℝ) / N := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr (pos.trans_le le)
  have hd := run.denominator_pos (Nat.zero_lt_of_lt u.isLt)
  have he := Nat.cast_pos (α := ℝ) |>.mpr (recorded_pos run v)
  let e := A.parts (before [] s v) (s v)
  let w := answerScore K s A.success D u x
  have below (b) : score A s D u v x b * N ≤ l * e ↔ w b ≤ (l : ℝ) / N := by
    rw [le_div_iff₀ hn, ← mul_le_mul_iff_left₀ he, mul_right_comm,
      show w b = answerScore K s A.success D u x b from rfl,
      score_eq run c D u v last x b, ← Nat.cast_mul, ← Nat.cast_mul, Nat.cast_le]
  by_cases fact : x = past s u
  · simp only [row, ite_eq_left fact, decide_eq_true_eq, rowQuantile]
    exact below _
  simp only [row, ite_eq_right fact, decide_eq_true_eq, rowQuantile]
  have hp := observed run c u
  have hK : IsRowStochastic K := isRowStochastic_completed c run.rows
  have pt : 0 < (j : ℝ) / N := div_pos (Nat.cast_pos.mpr pos) hn
  have hi : (j : ℝ) / N ≤ 1 := (div_le_one hn).mpr (Nat.cast_le.mpr le)
  let B := Finset.univ.filter fun b => w b ≤ (l : ℝ) / N
  have sum : (∑ b ∈ B, K (List.ofFn x) b) * (A.denominator : ℝ) =
      ↑(∑ b ∈ B, A.parts (List.ofFn x) b) := by
    rw [Finset.sum_mul, Nat.cast_sum]
    exact Finset.sum_congr rfl fun b _ =>
      parts_eq c hd (by rw [List.length_ofFn]; exact u.isLt) b
  have eq : (Finset.univ.filter fun b => score A s D u v x b * N ≤ l * e) = B := by
    ext b
    simp only [B, Finset.mem_filter, below]
  change A.parts (before [] s u) (s u) * j ≤
    (∑ b with score A s D u v x b * N ≤ l * e, A.parts (List.ofFn x) b) * N ↔
      scoreQuantile (K (List.ofFn x)) w (K (before [] s u) (s u) * ((j : ℝ) / N)) ≤ (l : ℝ) / N
  rw [eq, scoreQuantile_le_iff (hK _) (mul_pos hp pt)
    ((mul_le_of_le_one_right hp.le hi).trans ((hK _).le_one _)),
    ← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hd), sum, mul_right_comm,
    parts_eq c hd (by rw [length_before_nil]; exact u.isLt), ← mul_div_assoc, div_le_iff₀ hn]
  norm_cast

/-- One boolean test implements the rational comparison for the profile maximum. -/
theorem column_iff (h : Fin r → Fin A.tokens) (b : Fin A.tokens)
    {N j : ℕ} (pos : 0 < j) (le : j ≤ N) (l : ℕ) :
    column A s D r u v h b N j l ↔
      passProfile K s A.success D r u h b ((j : ℝ) / N) ≤ (l : ℝ) / N := by
  classical
  rw [column, decide_eq_true_eq, starts_eq run c]
  unfold passProfile
  by_cases ne : (profileStarts K s D r u h b).Nonempty
  · simp only [dite_eq_left ne, Finset.sup'_le_iff, row_iff run c D u v last _ pos le]
  · simp only [dite_eq_right ne]
    exact iff_of_true (fun x hx => (ne ⟨x, hx⟩).elim) (by positivity)

/-- Uniform-grid coverage is exactly the conjunction of integer column tests. -/
theorem additive_iff (h : Fin r → Fin A.tokens) (b : Fin A.tokens) {m : ℕ} (R : Grid m) :
    PassGrid.fits (passProfile K s A.success D r u) h b R ↔
      ∀ j : Fin m, column A s D r u v h b m (j.val + 1) (R.val j).val := by
  unfold PassGrid.fits
  refine forall_congr' fun j => ?_
  rw [height, Nat.ceil_le, column_iff run c D r u v last h b (Nat.succ_pos _) j.isLt,
    le_div_iff₀ (Nat.cast_pos.mpr (Nat.zero_lt_of_lt j.isLt)), mul_comm (m : ℝ),
    Nat.cast_succ]

/-- Geometric coverage for `ε = p / q` uses the common denominator `(p + 3q)^m`. -/
theorem geometric_iff (h : Fin r → Fin A.tokens) (b : Fin A.tokens) {p q m : ℕ}
    (hp : 0 < p) (hq : 0 < q) (R : Grid (m + 1)) :
    GeometricGrid.fits (1 + (p : ℝ) / q / 3) m (passProfile K s A.success D r u) h b R ↔
      ∀ j : Fin (m + 1), column A s D r u v h b ((p + 3 * q) ^ m)
        (geometricEdgeNumerator p q m (j.val + 1))
        (geometricLevelNumerator p q m (R.val j).val) := by
  unfold GeometricGrid.fits
  refine forall_congr' fun j => ?_
  obtain ⟨le, edge⟩ := geometricEdge_fraction p hq m (j.val + 1)
  have pos : 0 < geometricEdgeNumerator p q m (j.val + 1) := by
    have gt : (1 : ℝ) < 1 + (p : ℝ) / q / 3 := lt_add_of_pos_right _ (by positivity)
    have posEdge : 0 < GeometricGrid.edge (1 + (p : ℝ) / q / 3) m (j.val + 1) := by
      unfold GeometricGrid.edge
      split
      · exact sub_pos.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ gt) (by omega))
      · exact zero_lt_one
    rw [edge, div_pos_iff_of_pos_right (by positivity), Nat.cast_pos] at posEdge
    exact posEdge
  rw [edge, (geometricLevel_fraction p hq m (R.val j).val).2,
    column_iff run c D r u v last h b pos le]

end WhichStep.Joint.PassGridBits
