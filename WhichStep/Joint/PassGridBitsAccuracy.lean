module

public import WhichStep.Joint.PassEnvelopeThree
public import WhichStep.Joint.PassGridBitsInput
public import WhichStep.Joint.PassGridCosts

/-! # Choosing a uniform grid for rational additive accuracy

Ceiling division gives the least positive resolution for the desired error.
The variable count and coefficient bounds use the length of the binary input.
-/

@[expose] public section

namespace WhichStep.Joint.PassGridBits

open Replay
open Basic.Coding (writeBinary)
open PassGrid

variable {p q : ℕ}

/-- The smallest positive resolution achieving the bound `2/m ≤ p/q` is computable
by ceiling division and fits in one more bit than `q`. -/
theorem additive_resolution (hp : 0 < p) (hq : 0 < q) :
    let m := (2 * q) ⌈/⌉ p
    IsLeast {k : ℕ | 0 < k ∧ 2 / (k : ℝ) ≤ (p : ℝ) / q} m ∧
      m = ⌈2 / ((p : ℝ) / q)⌉₊ ∧ m.size ≤ q.size + 1 := by
  let m := (2 * q) ⌈/⌉ p
  have test (k : ℕ) : m ≤ k ↔ 2 * q ≤ p * k := ceilDiv_le_iff_le_mul hp
  have valid := (test m).mp le_rfl
  have pos : 0 < m := Nat.pos_of_ne_zero fun hz => by rw [hz, mul_zero] at valid; omega
  have err (k : ℕ) (hk : 0 < k) : 2 / (k : ℝ) ≤ (p : ℝ) / q ↔ m ≤ k := by
    rw [test, div_le_div_iff₀ (Nat.cast_pos.mpr hk) (Nat.cast_pos.mpr hq)]
    norm_cast
  refine ⟨⟨⟨pos, (err m pos).mpr le_rfl⟩, fun k hk => (err k hk.1).mp hk.2⟩, ?_, ?_⟩
  · refine eq_of_forall_ge_iff fun k => ?_
    rw [test, Nat.ceil_le, div_div_eq_mul_div, div_le_iff₀ (Nat.cast_pos.mpr hp),
      mul_comm _ (p : ℝ)]
    norm_cast
  · have bound : m ≤ 2 * q := (test _).mpr (Nat.le_mul_of_pos_left _ hp)
    refine (Nat.size_le_size bound).trans ?_
    rw [Nat.size_le, pow_succ, mul_comm]
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self q) (by decide)

open Classical in
/-- At most three variable steps, on binary tables. The stated LP error is at most
the input rational tolerance. Both the variable count and the binary coefficient
bounds refer to that same resolution. -/
theorem additive_binary {A : AgentTable} {s : Fin A.steps → Fin A.tokens}
    (steps : 0 < A.steps) (run : IsFailedRun A s) (D : Finset (Fin A.steps))
    (limit : (Finset.univ.filter (Varies A.kernel s D)).card ≤ 3)
    (question : List ℕ) (hp : 0 < p) (hq : 0 < q) :
    letI : Inhabited (Fin A.tokens) := ⟨s ⟨0, steps⟩⟩
    let K := completed A.kernel A.steps (s ⟨0, steps⟩)
    let n := ((A.numbers ++ question).foldr writeBinary []).length
    let m := (2 * q) ⌈/⌉ p
    attainable K s (Pass A.success D) = attainable A.kernel s (Pass A.success D) ∧
    DepthEstimate K s A.success D m ∧
    2 / (m : ℝ) ≤ (p : ℝ) / q ∧
    (∀ r : Fin A.steps, Fintype.card (Grid m ⊕ Grid m × (Fin r → Fin A.tokens) ×
      Fin A.tokens) ≤ 4 ^ m * (1 + n)) ∧
    (∀ e : Grid m, (gridAreaNumerator e).size ≤ (m ^ 2).size ∧
      (m ^ 2).size ≤ 2 * (q.size + 1)) ∧
    (∀ h : List (Fin A.tokens), h.length < A.steps →
      ∀ b, (A.parts h b).size ≤ n) ∧
    A.denominator.size + m.size ≤ n + (q.size + 1) := by
  classical
  let c := s ⟨0, steps⟩
  let : Inhabited (Fin A.tokens) := ⟨c⟩
  let K := completed A.kernel A.steps c
  let m := (2 * q) ⌈/⌉ p
  have size : (Finset.univ.filter (Varies K s D)).card ≤ 3 := by
    refine le_trans (Finset.card_le_card ?_) limit
    intro i hi
    obtain ⟨mem, out, h, len, diff, a, b, ne, ha, hb⟩ := Finset.mem_filter.mp hi
    have eq : K h = A.kernel h := completed_of_lt c (len.trans_lt i.isLt)
    rw [eq] at ha hb
    exact Finset.mem_filter.mpr ⟨mem, out, h, len, diff, a, b, ne, ha, hb⟩
  obtain ⟨least, -, digits⟩ := additive_resolution hp hq
  have den := (binary_input A question).2
  refine ⟨attainable_completed c s _, threeVariableDepths (isRowStochastic_completed c run.rows)
    (observed run c) run.failed D size least.1.1, least.1.2, ?_, ?_,
    fun _ lt b => (Nat.size_le_size (parts_le run lt b)).trans den, Nat.add_le_add den digits⟩
  · exact fun r => (variables_binary A question (Nat.zero_lt_of_lt c.isLt) (Grid m) r).trans
      (Nat.mul_le_mul_right _ (card_le _))
  · exact fun e => ⟨(gridArea_size e).1, (gridArea_size e).2.trans (Nat.mul_le_mul_left _ digits)⟩

end WhichStep.Joint.PassGridBits
