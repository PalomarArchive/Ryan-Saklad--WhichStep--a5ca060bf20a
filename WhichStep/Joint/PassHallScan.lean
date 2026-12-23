module

public import WhichStep.Replay.RescueProgramStatement

/-! # Searching a finite grid of cost thresholds -/

@[expose] public section

namespace WhichStep.Joint

open Replay Finset

/-- Check every threshold from zero to `M` and return the smallest successful one.
The value defaults to `M` if none succeeds. -/
def hallScan (M : ℕ) (test : ℕ → Counted Bool) : Counted ℕ :=
  Counted.least M fun i : Fin (M + 1) => do
    let ok ← test i.val
    Counted.number (if ok then i.val else M)

/-- If acceptance compares an unknown cost to a multiple of `1/M`, the reported
multiple rounds the cost upwards by less than one unit. -/
theorem hallScan_estimate {M : ℕ} (pos : 0 < M) {test : ℕ → Counted Bool} {U : ℝ}
    (lo : 0 ≤ U) (hi : U ≤ 1)
    (correct : ∀ i ≤ M, (test i).value = true ↔ U ≤ (i : ℝ) / M) :
    U ≤ ((hallScan M test).value : ℝ) / M ∧
      ((hallScan M test).value : ℝ) / M ≤ U + 1 / M := by
  have hM : (0 : ℝ) < M := Nat.cast_pos.mpr pos
  let j := ⌈U * M⌉₊
  have le : j ≤ M := Nat.ceil_le.mpr (mul_le_of_le_one_left hM.le hi)
  have ej : (test j).value = true :=
    (correct _ le).mpr ((le_div_iff₀ hM).mpr (Nat.le_ceil _))
  have eq : (hallScan M test).value = j := by
    change (univ.fold min M fun i : Fin (M + 1) => if (test i.val).value then i.val else M) = j
    apply le_antisymm
    · exact (fold_min_le _).mpr (.inr ⟨⟨j, Nat.lt_succ_of_le le⟩, mem_univ _, by simp [ej]⟩)
    · refine (le_fold_min _).mpr ⟨le, fun i _ => ?_⟩
      split
      · next ok => exact Nat.ceil_le.mpr ((le_div_iff₀ hM).mp
          ((correct _ (Nat.le_of_lt_succ i.isLt)).mp ok))
      · exact le
  rw [eq]
  refine ⟨(correct _ le).mp ej, (div_le_iff₀ hM).mpr ?_⟩
  rw [add_mul, div_mul_cancel₀ _ hM.ne']
  exact (Nat.ceil_lt_add_one (mul_nonneg lo hM.le)).le

/-- Each call is followed by one conditional write and one comparison. The bit bound
also accounts for the threshold indices. -/
theorem hallScan_count (M : ℕ) (test : ℕ → Counted Bool) {steps bits : ℕ}
    (cost : ∀ i ≤ M, (test i).steps ≤ steps ∧ (test i).largest.size ≤ bits) :
    (hallScan M test).steps ≤ (M + 1) * (steps + 2) ∧
      (hallScan M test).largest.size ≤ max (M + 1).size bits := by
  constructor
  · change (∑ i : Fin (M + 1), ((test i.val).steps + 1 + 1)) ≤ _
    refine (sum_le_sum fun i _ => Nat.add_le_add_right
      (cost i.val (Nat.le_of_lt_succ i.isLt)).1 2).trans_eq ?_
    simp
  · let B := max (M + 1).size bits
    have card : M + 1 ≤ 2 ^ B - 1 :=
      Nat.le_sub_one_of_lt (Nat.size_le.mp (le_max_left _ _))
    have small := (Nat.le_succ M).trans card
    apply Nat.size_le.mpr
    refine lt_of_le_of_lt ?_ (show 2 ^ B - 1 < 2 ^ B from Nat.sub_lt (by positivity) (by decide))
    change max M (max (Fintype.card (Fin (M + 1))) (Finset.univ.sup fun i : Fin (M + 1) =>
      max (test i.val).largest (if (test i.val).value then i.val else M))) ≤ _
    refine max_le small (max_le (by simpa using card) (Finset.sup_le fun i _ => ?_))
    have testle : (test i.val).largest ≤ 2 ^ B - 1 := Nat.le_sub_one_of_lt (Nat.size_le.mp
      ((cost _ (Nat.le_of_lt_succ i.isLt)).2.trans (le_max_right _ _)))
    refine max_le testle ?_
    split
    · exact (Nat.le_of_lt_succ i.isLt).trans small
    · exact small

end WhichStep.Joint
