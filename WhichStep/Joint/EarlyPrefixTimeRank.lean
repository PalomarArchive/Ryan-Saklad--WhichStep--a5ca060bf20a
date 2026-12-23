module

public import Mathlib
public import WhichStep.Joint.EarlyPrefixStatement

/-! # Computing cap ranks from binary answer data

All answers at a site share the same positive denominator. Thus comparing their
integer numerators suffices, with an integer index breaking ties. The rank counts
earlier answers with the same tag and the same whole penalty vector.
-/

@[expose] public section

namespace WhichStep.Joint.EarlyLabels.PrefixInput

open scoped Classical

/-- A numerator, a tie index, and a class. -/
abbrev Raw (C : Type) := ℕ × ℕ × C

variable {C : Type}

noncomputable section

/-- Compare candidates only within the target answer's class. -/
def earlier (x y : Raw C) : Prop :=
  y.2.2 = x.2.2 ∧ (x.1 < y.1 ∨ y.1 = x.1 ∧ y.2.1 < x.2.1)

/-- Zero-based rank in the class of `x`. -/
def position (xs : List (Raw C)) (x : Raw C) : ℕ :=
  (xs.map (fun y => if earlier x y then 1 else 0)).sum

end

variable {α : Type} [Fintype C]
variable {V : Type} [Fintype V]

/-- Read ties in the same fixed order as `capOrder`. -/
noncomputable def record (num : V → ℕ) (key : V → C) (x : V) : Raw C :=
  (num x, (Fintype.equivFin V x).val, key x)

omit [Fintype C] in
theorem position_eq (num : V → ℕ) (key : V → C) (cap : V → ℝ) {k : ℕ} (hk : 0 < k)
    (eq : ∀ x, (num x : ℝ) / k = cap x) (x : V) :
    position (Finset.univ.toList.map (record num key)) (record num key x) =
      capRank key cap x := by
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  have cmp (y : V) : earlier (record num key x) (record num key y) ↔
      key y = key x ∧ capOrder cap y < capOrder cap x := by
    simp only [earlier, record, capOrder, Prod.Lex.lt_iff, ofLex_toLex, neg_lt_neg_iff,
      neg_inj, ← eq, div_lt_div_iff_of_pos_right pos, div_left_inj₀ pos.ne', Nat.cast_lt,
      Nat.cast_inj, Fin.lt_def]
  rw [position, List.map_map, Finset.sum_map_toList]
  simp only [Function.comp_apply, cmp, capRank, ← Finset.sum_filter]
  simp

end WhichStep.Joint.EarlyLabels.PrefixInput
